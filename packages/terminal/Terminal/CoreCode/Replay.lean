module

public import Terminal.CoreCode.Vt
import Terminal.CoreCode.Render
-- Replay is a second consumer of the renderer's sealed snapshot. It shares
-- rows; it never changes a terminal or exposes its representation.
import all Terminal.CoreCode.Vt

instance : Repr String.Slice where
  reprPrec s _ := repr (s.str, s.startInclusive.offset.byteIdx, s.endExclusive.offset.byteIdx)

deriving instance DecidableEq for String.Slice

public section

namespace Terminal.Replay

open Terminal.Vt

/-- A history row at width `cols`, as `fitRow` makes it, over a list of columns. -/
def fitList (row : Row) (cols : Nat) : Row :=
  Row.mend ((List.range cols).map (fun i => cellFit (row.at i))).toArray

/-- A history row at width `cols`: `fitRow`. -/
def fitArr (row : Row) (cols : Nat) : Row := fitRow row cols

/-- `fitList` is `fitArr`, which compiled code runs. -/
@[csimp]
theorem fitList_eq_fitArr : @fitList = @fitArr := by
  funext row cols
  unfold fitList fitArr fitRow
  congr 1
  apply Array.ext'
  simp [Array.toList_map, Array.toList_range]

/-- The bytes of `b`, then `tail`. -/
def bytesOnto (b : ByteArray) (tail : Render.Bytes) : Render.Bytes := go b.size (Nat.le_refl _) tail
where
  /-- The first `i` bytes of `b`, then `acc`. -/
  go : (i : Nat) → i ≤ b.size → Render.Bytes → Render.Bytes
    | 0, _, acc => acc
    | i + 1, h, acc => go i (Nat.le_of_succ_le h) (b[i]'h :: acc)

/-- A history row's paint, apart from the pen it starts in: the pen of its first cell that paints,
the bytes from that cell on, the pen it leaves in effect, and what it costs the replay's budget. -/
structure Paint where
  /-- The pen of the row's first cell of nonzero width, `none` when it has none. -/
  lead : Option Pen
  /-- The row's bytes from that cell on. -/
  body : ByteArray
  /-- The pen the row leaves in effect. -/
  last : Pen
  /-- What the row costs the replay's budget, as `Render.sbRowCost` counts it. -/
  cost : Nat

/-- The cells of `row` a replay writes when it ends `e`, as `Render.written` keeps them. -/
def trimmed (row : Row) (e : End) : Row :=
  if e = .hard then (row.toList.reverse.dropWhile (· == Vt.Ref.blank {})).reverse.toArray else row

/-- `trimmed`, over the array. -/
def trimArr (row : Row) (e : End) : Row :=
  if e = .hard then row.popWhile (· == Vt.Ref.blank {}) else row

/-- `trimmed` is `trimArr`, which compiled code runs. -/
@[csimp]
theorem trimmed_eq_trimArr : @trimmed = @trimArr := by
  funext row e
  unfold trimmed trimArr
  by_cases h : e = .hard
  · rw [ite_eq_left h, ite_eq_left h, ← List.popWhile_toArray, Array.toArray_toList]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The paint of a row already at its width that ends `e`: of the cells a replay writes of it
(`trimmed`). -/
def Paint.ofFitted (f : Row) (e : End) : Paint :=
  let w := trimmed f e
  match w.find? (fun c => c.width != 0) with
  | none => { lead := none, body := .empty, last := {}, cost := 6 }
  | some c =>
    let r := Render.rowPaint w c.pen
    { lead := some c.pen, body := r.1.toByteArray, last := r.2,
      cost :=
        (if c.pen == {} then 0 else (Render.penSgr c.pen).length) + r.1.length + 6 +
          (if r.2.bg = .default then 0 else 4) }

/-- The paint of a history row that ends `e` at width `cols`. -/
def Paint.of (row : Row) (e : End) (cols : Nat) : Paint := Paint.ofFitted (fitList row cols) e

/-- The pen in effect after the paint, from pen `pen`. -/
def Paint.after (p : Paint) (pen : Pen) : Pen := if p.lead.isSome then p.last else pen

/-- The paint's line from pen `pen`, then `tail`: its bytes, SGR 0 when the pen they leave has a
background other than the default, and CR LF. -/
def Paint.onto (p : Paint) (pen : Pen) (tail : Render.Bytes) : Render.Bytes :=
  let ended :=
    if (p.after pen).bg = .default then 0x0D :: 0x0A :: tail
    else Render.csiNum 0 0x6D ++ 0x0D :: 0x0A :: tail
  match p.lead with
  | none => ended
  | some q => (if q == pen then [] else Render.penSgr q) ++ bytesOnto p.body ended

/-- The pen in effect after the paint's line, from pen `pen`: the paint's, or the default pen after
the line's SGR 0. -/
def Paint.next (p : Paint) (pen : Pen) : Pen :=
  if (p.after pen).bg = .default then p.after pen else {}

/-- The lines of the paints `ps` from pen `pen` (`Paint.onto`), then `tail`. -/
def paintsOnto : List Paint → Pen → Render.Bytes → Render.Bytes
  | [], _, tail => tail
  | p :: rest, pen, tail => p.onto pen (paintsOnto rest (p.next pen) tail)

/-- The history push of the paints `ps`, oldest first, on a screen `push` rows high, then `tail`:
`tail` alone for no paints, else ED 3, home in the default pen, the lines, the last CR LF of which
is the push's first, and the push's other `push - 1` CR LFs. -/
def hist (ps : List Paint) (push : Nat) (tail : Render.Bytes) : Render.Bytes :=
  match ps with
  | [] => tail
  | _ :: _ =>
    Render.csiNum 3 0x4A ++
      (Render.csiNum 0 0x6D ++
        (Render.csiB ++ [0x48] ++
          paintsOnto ps {} ((List.replicate (push - 1) Render.crlfB).flatten ++ tail)))

/-- The paints at width `cols` of the newest rows of `rows`, newest first, each with how it ends,
that `left` bytes of budget take, each consed onto `acc`. -/
def select (cols : Nat) : Nat → List (Row × End) → List Paint → List Paint
  | _, [], acc => acc
  | left, (row, e) :: rows, acc =>
    let p := Paint.of row e cols
    if p.cost ≤ left then select cols (left - p.cost) rows (p :: acc) else acc

private inductive Part where
  | bytes (value : Render.Bytes)
  | rows (value : List Row) (pen : Pen)
  | text (value : String.Slice)
  | walk (lead after : Render.Bytes) (newest : List (Row × End)) (cols push size oldest : Nat)
  deriving Repr, DecidableEq

/-- A captured repaint. The remaining grids and history share immutable rows with the terminal at
attach time. `pending` holds one stage, row or bounded title chunk. -/
structure PlanRec where
  private parts : List Part
  private pending : Render.Bytes := []
  deriving Repr, DecidableEq

/-- A captured repaint, as the headline theorems name it: a definition over the sealed record
`PlanRec`, because `Challenge.lean` declares the type as a hole the program fills. -/
abbrev Plan : Type := PlanRec

/-- Capture at the pure event point, before later messages can resize or feed the terminal. The
repaint is one synchronized update: its first step sends `Render.syncBegin` alone, and its last
bytes are `Render.syncEnd`. -/
def start (v : Vt) : Plan :=
  let header := Render.csiNum 0 0x6D ++ (Render.csiB ++ [0x48])
  let before := Render.prologueAnsi v ++ Render.csiNum 0 0x6D ++ Render.cleanAnsi
  let trailer := Render.csiNum 4 0x6C ++ Render.modeSet 6 false ++ Render.modeSet 7 true
  let title :=
    Render.savedAnsi v ++ Render.regionAnsi v ++ Render.tabsAnsi v ++ Render.escB ++
      [0x5D, 0x32, 0x3B]
  let after :=
    [0x07] ++ Render.modesAnsi v ++ Render.charsetAnsi v ++ Render.penSgr v.getPen ++
      Render.cursorAnsi v ++
      Render.cursorPendingAnsi v ++
      Render.syncEnd
  let screens :=
    match v.altGrid with
    | none =>
      [Part.walk before
          (trailer ++ Render.csiPriv 47 0x68 ++ Render.csiNum 0 0x6D ++ Render.cleanAnsi ++ header)
          (v.scrollback.reverse.zip v.historyEnds.reverse) v.cols v.rows v.sb.data.size v.sb.start,
        .rows v.altKept.toList {},
        .bytes
          (Render.slotAnsi v.cols v.altKept v.altSaved (Render.escSeq 0x37) ++
            Render.modeSet 47 false ++
            header),
        .rows v.grid.toList {}]
    | some (mainGrid, ms) =>
      [Part.walk before (trailer ++ header) (v.scrollback.reverse.zip v.historyEnds.reverse) v.cols
          v.rows v.sb.data.size v.sb.start,
        .rows mainGrid.toList {},
        .bytes
          (Render.parkAnsi v.cols mainGrid (Render.unjoined v.cols mainGrid ms) ++
            Render.charsetsAround ms (Render.csiPriv 1049 0x68 ++ Keys.pop.bytes) ++
            Render.originOffAnsi ms ++
            header),
        .rows v.grid.toList {}]
  { parts := screens ++ [.bytes title, .text v.title.toSlice, .bytes after]
    pending := Render.syncBegin }

/-- One bounded step. Empty output advances a stage, renders one row or paints the history; callers
continue until there are bytes or `none`. -/
def next (budget : Nat) (p : Plan) : Option (Render.Bytes × Plan) :=
  match p.pending with
  | _ :: _ => some (p.pending.take budget, { p with pending := p.pending.drop budget })
  | [] =>
    match p.parts with
    | [] => none
    | .bytes bytes :: parts => some ([], { parts, pending := bytes })
    | .text text :: parts =>
      if text.isEmpty then some ([], { parts })
      else
        -- At most 4096 scalars (16384 UTF-8 bytes), for a title of any length, though a title
        -- a session holds, or one a checkpoint loads, fits one slice: it is at most 2042 bytes
        -- (`Vt.Ref.titleCap`). The slice keeps the original string shared.
        some
          ([],
            { parts := .text (text.drop 4096) :: parts
              pending := Render.utf8s (text.take 4096).copy.toList })
    | .rows [] _ :: parts => some ([], { parts })
    | .rows (row :: rows) pen :: parts =>
      let (bytes, pen') := Render.rowPaint row pen
      some
        ([],
          { parts := .rows rows pen' :: parts
            pending := bytes ++ (if rows.isEmpty then [] else [0x0D, 0x0A]) })
    | .walk lead after newest cols push _ _ :: parts =>
      some
        ([],
          { parts,
            pending := lead ++ hist (select cols Render.sbReplayBytes newest []) push after })

/-- A history row's paint, with the row, how it ends and the width it was painted at. -/
structure Entry where
  /-- The row, as the history holds it. -/
  raw : Row
  /-- How the row ends. -/
  fin : End
  /-- The width it was painted at. -/
  cols : Nat
  /-- Its paint. -/
  paint : Paint
  /-- The paint is the row's, ending so, at that width. -/
  valid : paint = Paint.of raw fin cols

/-- The paints of a terminal's newest history rows, oldest first from `first`, what they cost, the
history's size and oldest row's index and the width when they were taken, and whether they are
as many as the replay's budget takes. -/
structure CacheRec where
  private entries : Array Entry := #[]
  private first : Nat := 0
  private total : Nat := 0
  private size : Nat := 0
  private start : Nat := 0
  private cols : Nat := 0
  private whole : Bool := false
  deriving Inhabited

/-- The paints of a terminal's newest history rows, as the headline theorems name them. -/
abbrev Cache : Type := CacheRec

/-- The cache that holds no paint. -/
def Cache.empty : Cache := {}

/-- The paint of `row`, ending `e`, at width `cols`: the entry's when it is of that row, ending so,
at that width, else painted now. -/
def Entry.paintOf (en : Entry) (row : Row) (e : End) (cols : Nat) : Paint :=
  if
      en.cols = cols ∧
        en.fin = e ∧
        withPtrEq en.raw row (fun _ => decide (en.raw = row)) decide_eq_true = true then
    en.paint
  else Paint.of row e cols

/-- The paint of `row`, the `age`-th newest history row, ending `e`, at width `cols`: the cache's
when it holds that row, ending so, at that width there, else painted now. -/
def Cache.paint (c : Cache) (row : Row) (e : End) (cols age : Nat) : Paint :=
  if h : age + c.first < c.entries.size then
    (c.entries[c.entries.size - 1 - age]'(by omega)).paintOf row e cols
  else Paint.of row e cols

/-- `select`, with each paint taken from `c` where it holds the row, the first row `age`-th
newest. -/
def selectWith (c : Cache) (cols : Nat) : Nat → Nat → List (Row × End) → List Paint → List Paint
  | _, _, [], acc => acc
  | left, age, (row, e) :: rows, acc =>
    let p := c.paint row e cols age
    if p.cost ≤ left then selectWith c cols (left - p.cost) (age + 1) rows (p :: acc) else acc

/-- The rows appended to a history of `size0` rows, oldest at index `start0`, that now has `size`
rows, oldest at `start`: counted modulo `sbCap` once it is full, and `none` when it has fewer
rows. -/
def pushedSince (size0 start0 size start : Nat) : Option Nat :=
  if size = sbCap then
    some (if size0 < sbCap then sbCap - size0 + start else (start + sbCap - start0) % sbCap)
  else if size0 ≤ size ∧ start = 0 then some (size - size0) else none

/-- `next`, with the history's paints taken from `c` where it holds them. -/
def nextWith (c : Cache) (budget : Nat) (p : Plan) : Option (Render.Bytes × Plan) :=
  match p.pending, p.parts with
  | [], .walk lead after newest cols push size oldest :: parts =>
    let age := (pushedSince size oldest c.size c.start).getD 0
    some
      ([],
        { parts
          pending :=
            lead ++ hist (selectWith c cols Render.sbReplayBytes age newest []) push after })
  | _, _ => next budget p

/-- The `i`-th newest row of the history `r`. -/
private def newestOf (r : Ring) (i : Nat) : Row :=
  let s := if r.start < r.data.size then r.start else 0
  r.data.getD ((s + r.data.size - 1 - i) % r.data.size) #[]

/-- How the `i`-th newest row of the history `r` ends, as `Ring.endsArr` reads it, without building
its array: every row of a history that holds no end for each row is hard. -/
private def newestEndOf (r : Ring) (i : Nat) : End :=
  let s := if r.start < r.data.size then r.start else 0
  if r.ends.size = r.data.size then r.ends.getD ((s + r.data.size - 1 - i) % r.data.size) .hard
  else .hard

/-- The entries at width `cols` of `count` rows of `r` from its `i`-th newest on, newest first, as
many as `left` bytes of budget take, each consed onto `acc`, with their cost added to `total`. -/
private def takeNewest (r : Ring) (cols : Nat) :
    Nat → Nat → Nat → List Entry → Nat → List Entry × Nat
  | 0, _, _, acc, total => (acc, total)
  | count + 1, i, left, acc, total =>
    let row := newestOf r i
    let e := newestEndOf r i
    let p := Paint.of row e cols
    if p.cost ≤ left then
      takeNewest r cols count (i + 1) (left - p.cost) (⟨row, e, cols, p, rfl⟩ :: acc)
        (total + p.cost)
    else (acc, total)

/-- The paints of `v`'s newest history rows at its width, as many as the replay's budget takes. -/
private def Cache.of (v : Vt) : Cache :=
  let (entries, total) := takeNewest v.sb v.cols v.sb.data.size 0 Render.sbReplayBytes [] 0
  { entries := entries.toArray, total, size := v.sb.data.size, start := v.sb.start, cols := v.cols,
    whole := true }

/-- The cache without its entries before `first`, once they are as many as those it keeps. -/
private def CacheRec.compact (c : Cache) : Cache :=
  if c.entries.size ≤ 2 * c.first then
    { c with
      entries := c.entries.extract c.first c.entries.size, first := 0 }
  else c

/-- The cache without its oldest entries, until they cost at most the replay's budget and number
at most `size`. -/
private def CacheRec.trim (c : Cache) (size : Nat) : Cache :=
  if h : c.first < c.entries.size then
    if c.total ≤ Render.sbReplayBytes ∧ c.entries.size - c.first ≤ size then c.compact
    else
      CacheRec.trim
        { c with
          first := c.first + 1, total := c.total - (c.entries[c.first]'h).paint.cost,
          whole := true }
        size
  else c.compact
termination_by c.entries.size - c.first

/-- Whether the newest paint of `c` is of a row other than the `k`-th newest of `r`. -/
private def CacheRec.apart (c : Cache) (r : Ring) (k : Nat) : Bool :=
  c.first < c.entries.size &&
    c.entries.back?.any fun e =>
      !withPtrEq e.raw (newestOf r k) (fun _ => decide (e.raw = newestOf r k)) decide_eq_true

/-- `c` with the paints of the `k` rows appended to `v`'s history since `c` was taken. -/
private def CacheRec.append (c : Cache) (v : Vt) (k : Nat) : Cache :=
  let r := v.sb
  let (fresh, cost) := takeNewest r v.cols k 0 Render.sbReplayBytes [] 0
  if fresh.length < k then
    { entries := fresh.toArray, total := cost, size := r.data.size, start := r.start,
      cols := v.cols, whole := true }
  else
    let first := c.first
    let total := c.total + cost
    let whole := c.whole
    let entries := fresh.foldl (fun es e => es.push e) c.entries
    let c :=
      CacheRec.trim
        { entries, first, total, size := r.data.size, start := r.start, cols := v.cols, whole }
        r.data.size
    { c with whole := c.whole || c.entries.size - c.first == r.data.size }

/-- The cache for `v`, from the cache `c` of an earlier state of the same session: `c` with the
paints of the rows appended since, when `v`'s history is `c`'s with at most a screen of rows
appended at `c`'s width, else no paint. More rows than that at once are a program that writes faster
than anyone reads, which waits for no paint: the next repaint paints those it takes (`Cache.fill`).
-/
def Cache.follow (c : Cache) (v : Vt) : Cache :=
  let r := v.sb
  let blank : Cache :=
    { size := r.data.size, start := r.start, cols := v.cols, whole := r.data.size == 0 }
  if c.cols ≠ v.cols then blank
  else
    match pushedSince c.size c.start r.data.size r.start with
    | none => blank
    | some k => if v.rows < k ∨ c.apart r k then blank else if k = 0 then c else c.append v k

/-- The cache for `v`, from the cache `c` of an earlier state of the same session, holding the
paints of `v`'s newest history rows, as many as the replay's budget takes. -/
def Cache.fill (c : Cache) (v : Vt) : Cache :=
  let c := c.follow v
  if c.whole then c else Cache.of v

end Terminal.Replay
