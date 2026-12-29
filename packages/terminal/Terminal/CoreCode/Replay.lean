module

public import Terminal.CoreCode.Vt
import Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt

instance : Repr String.Slice where
  reprPrec s _ := repr (s.str, s.startInclusive.offset.byteIdx, s.endExclusive.offset.byteIdx)

deriving instance DecidableEq for String.Slice

public section

namespace Terminal.Replay

open Terminal.Vt

def fitList (row : Row) (cols : Nat) : Row :=
  Row.mend ((List.range cols).map (fun i => cellFit (row.at i))).toArray

def fitArr (row : Row) (cols : Nat) : Row := fitRow row cols

@[csimp]
theorem fitList_eq_fitArr : @fitList = @fitArr := by
  funext row cols
  unfold fitList fitArr fitRow
  congr 1
  apply Array.ext'
  simp [Array.toList_map, Array.toList_range]

def bytesOnto (b : ByteArray) (tail : Render.Bytes) : Render.Bytes := go b.size (Nat.le_refl _) tail
where go : (i : Nat) → i ≤ b.size → Render.Bytes → Render.Bytes
    | 0, _, acc => acc
    | i + 1, h, acc => go i (Nat.le_of_succ_le h) (b[i]'h :: acc)

structure Paint where
  lead : Option Pen
  body : ByteArray
  last : Pen
  cost : Nat

def trimmed (row : Row) (e : End) : Row :=
  if e = .hard then (row.toList.reverse.dropWhile (· == Vt.Ref.blank {})).reverse.toArray else row

def trimArr (row : Row) (e : End) : Row :=
  if e = .hard then row.popWhile (· == Vt.Ref.blank {}) else row

@[csimp]
theorem trimmed_eq_trimArr : @trimmed = @trimArr := by
  funext row e
  unfold trimmed trimArr
  by_cases h : e = .hard
  · rw [ite_eq_left h, ite_eq_left h, ← List.popWhile_toArray, Array.toArray_toList]
  · rw [ite_eq_right h, ite_eq_right h]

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

def Paint.of (row : Row) (e : End) (cols : Nat) : Paint := Paint.ofFitted (fitList row cols) e

def Paint.after (p : Paint) (pen : Pen) : Pen := if p.lead.isSome then p.last else pen

def Paint.onto (p : Paint) (pen : Pen) (tail : Render.Bytes) : Render.Bytes :=
  let ended :=
    if (p.after pen).bg = .default then 0x0D :: 0x0A :: tail
    else Render.csiNum 0 0x6D ++ 0x0D :: 0x0A :: tail
  match p.lead with
  | none => ended
  | some q => (if q == pen then [] else Render.penSgr q) ++ bytesOnto p.body ended

def Paint.next (p : Paint) (pen : Pen) : Pen :=
  if (p.after pen).bg = .default then p.after pen else {}

def paintsOnto : List Paint → Pen → Render.Bytes → Render.Bytes
  | [], _, tail => tail
  | p :: rest, pen, tail => p.onto pen (paintsOnto rest (p.next pen) tail)

def hist (ps : List Paint) (push : Nat) (tail : Render.Bytes) : Render.Bytes :=
  match ps with
  | [] => tail
  | _ :: _ =>
    Render.csiNum 3 0x4A ++
      (Render.csiNum 0 0x6D ++
        (Render.csiB ++ [0x48] ++
          paintsOnto ps {} ((List.replicate (push - 1) Render.crlfB).flatten ++ tail)))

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

structure PlanRec where
  private parts : List Part
  private pending : Render.Bytes := []
  deriving Repr, DecidableEq

abbrev Plan : Type := PlanRec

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

structure Entry where
  raw : Row
  fin : End
  cols : Nat
  paint : Paint
  valid : paint = Paint.of raw fin cols

structure CacheRec where
  private entries : Array Entry := #[]
  private first : Nat := 0
  private total : Nat := 0
  private size : Nat := 0
  private start : Nat := 0
  private cols : Nat := 0
  private whole : Bool := false
  deriving Inhabited

abbrev Cache : Type := CacheRec

def Cache.empty : Cache := {}

def Entry.paintOf (en : Entry) (row : Row) (e : End) (cols : Nat) : Paint :=
  if
      en.cols = cols ∧
        en.fin = e ∧
        withPtrEq en.raw row (fun _ => decide (en.raw = row)) decide_eq_true = true then
    en.paint
  else Paint.of row e cols

def Cache.paint (c : Cache) (row : Row) (e : End) (cols age : Nat) : Paint :=
  if h : age + c.first < c.entries.size then
    (c.entries[c.entries.size - 1 - age]'(by omega)).paintOf row e cols
  else Paint.of row e cols

def selectWith (c : Cache) (cols : Nat) : Nat → Nat → List (Row × End) → List Paint → List Paint
  | _, _, [], acc => acc
  | left, age, (row, e) :: rows, acc =>
    let p := c.paint row e cols age
    if p.cost ≤ left then selectWith c cols (left - p.cost) (age + 1) rows (p :: acc) else acc

def pushedSince (size0 start0 size start : Nat) : Option Nat :=
  if size = sbCap then
    some (if size0 < sbCap then sbCap - size0 + start else (start + sbCap - start0) % sbCap)
  else if size0 ≤ size ∧ start = 0 then some (size - size0) else none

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

private def newestOf (r : Ring) (i : Nat) : Row :=
  let s := if r.start < r.data.size then r.start else 0
  r.data.getD ((s + r.data.size - 1 - i) % r.data.size) #[]

private def newestEndOf (r : Ring) (i : Nat) : End :=
  let s := if r.start < r.data.size then r.start else 0
  if r.ends.size = r.data.size then r.ends.getD ((s + r.data.size - 1 - i) % r.data.size) .hard
  else .hard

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

private def Cache.of (v : Vt) : Cache :=
  let (entries, total) := takeNewest v.sb v.cols v.sb.data.size 0 Render.sbReplayBytes [] 0
  { entries := entries.toArray, total, size := v.sb.data.size, start := v.sb.start, cols := v.cols,
    whole := true }

private def CacheRec.compact (c : Cache) : Cache :=
  if c.entries.size ≤ 2 * c.first then
    { c with
      entries := c.entries.extract c.first c.entries.size, first := 0 }
  else c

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

private def CacheRec.apart (c : Cache) (r : Ring) (k : Nat) : Bool :=
  c.first < c.entries.size &&
    c.entries.back?.any fun e =>
      !withPtrEq e.raw (newestOf r k) (fun _ => decide (e.raw = newestOf r k)) decide_eq_true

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

def Cache.follow (c : Cache) (v : Vt) : Cache :=
  let r := v.sb
  let blank : Cache :=
    { size := r.data.size, start := r.start, cols := v.cols, whole := r.data.size == 0 }
  if c.cols ≠ v.cols then blank
  else
    match pushedSince c.size c.start r.data.size r.start with
    | none => blank
    | some k => if v.rows < k ∨ c.apart r k then blank else if k = 0 then c else c.append v k

def Cache.fill (c : Cache) (v : Vt) : Cache :=
  let c := c.follow v
  if c.whole then c else Cache.of v

end Terminal.Replay
