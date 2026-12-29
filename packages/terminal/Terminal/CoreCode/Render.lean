module

public import Terminal.CoreCode.Vt
import all Terminal.CoreCode.Vt

public section

namespace Terminal.Render

open Terminal.Vt

def escB : Bytes := [0x1B]

def csiB : Bytes := [0x1B, 0x5B]

def digits (n : Nat) : Bytes :=
  if n < 10 then [UInt8.ofNat (0x30 + n)] else digits (n / 10) ++ [UInt8.ofNat (0x30 + n % 10)]
termination_by n
decreasing_by omega

private def safeChar (c : Char) : Char :=
  if c.toNat < 0x20 || c.toNat == 0x7F || (0x80 ≤ c.toNat && c.toNat < 0xA0) then '\uFFFD' else c

def textChar (c : Char) : Char := if 0x80 ≤ c.toNat && c.toNat < 0xA0 then '\uFFFD' else safeChar c

private def utf8 (c : Char) : Bytes :=
  let n := min c.toNat 0x10FFFF
  if n < 0x80 then [UInt8.ofNat n]
  else
    if n < 0x800 then [UInt8.ofNat (0xC0 + n / 64), UInt8.ofNat (0x80 + n % 64)]
    else
      if n < 0x10000 then
        [UInt8.ofNat (0xE0 + n / 4096), UInt8.ofNat (0x80 + n / 64 % 64),
          UInt8.ofNat (0x80 + n % 64)]
      else
        [UInt8.ofNat (0xF0 + n / 262144), UInt8.ofNat (0x80 + n / 4096 % 64),
          UInt8.ofNat (0x80 + n / 64 % 64), UInt8.ofNat (0x80 + n % 64)]

def utf8s (cs : List Char) : Bytes := cs.flatMap (fun c => utf8 (safeChar c))

def csiNum (n : Nat) (final : UInt8) : Bytes := csiB ++ digits n ++ [final]

def csiNum2 (a b : Nat) (final : UInt8) : Bytes := csiB ++ digits a ++ [0x3B] ++ digits b ++ [final]

def csiPriv (n : Nat) (final : UInt8) : Bytes := csiB ++ [0x3F] ++ digits n ++ [final]

def csiPlain (final : UInt8) : Bytes := csiB ++ [final]

def escSeq (final : UInt8) : Bytes := escB ++ [final]

def escCharset (i x : UInt8) : Bytes := escB ++ [i, x]

def shapeAnsi (n : Nat) : Bytes := csiB ++ digits n ++ [0x20, 0x71]

private def colorCodes (c : Color) (isFg : Bool) : List Nat :=
  match c with
  | .default => []
  | .idx i =>
    let n := i.toNat
    if n < 8 then [(if isFg then 30 else 40) + n]
    else if n < 16 then [(if isFg then 90 else 100) + n - 8] else [if isFg then 38 else 48, 5, n]
  | .rgb r g b => [if isFg then 38 else 48, 2, r.toNat, g.toNat, b.toNat]

private def penAttrCodes (p : Pen) : List Nat :=
  0 ::
    ((if p.bold then [1] else []) ++ (if p.dim then [2] else []) ++
      (if p.italic then [3] else []) ++
      (if p.underline then [4] else []) ++
      (if p.blink then [5] else []) ++
      (if p.reverse then [7] else []) ++
      (if p.strike then [9] else []) ++
      (if p.conceal then [8] else []) ++
      (if p.doubleUnderline then [21] else []))

private def joinSemi : List Nat → Bytes
  | [] => []
  | [n] => digits n
  | n :: ns => digits n ++ [0x3B] ++ joinSemi ns

private def sgrOf (codes : List Nat) : Bytes := csiB ++ joinSemi codes ++ [0x6D]

private def sgrColorSeq (c : Color) (isFg : Bool) : Bytes :=
  match colorCodes c isFg with
  | [] => []
  | codes => sgrOf codes

def penSgr (p : Pen) : Bytes :=
  sgrOf (penAttrCodes p) ++ sgrColorSeq p.fg true ++ sgrColorSeq p.bg false

private def baseGlyph (c : Char) : Char := if charWidth c == 0 then '\uFFFD' else c

private def cellText (c : Cell) : Bytes := utf8 (safeChar (baseGlyph c.base)) ++ utf8s c.marks

private def rowSlot (acc : Bytes × Pen) (c : Cell) : Bytes × Pen :=
  let (s, pen) := acc
  if c.width == 0 then (s, pen)
  else ((if c.pen == pen then s else s ++ penSgr c.pen) ++ cellText c, c.pen)

def rowAnsi (row : Row) (startPen : Pen) : Bytes × Pen := row.foldl rowSlot ([], startPen)

def rowAnsiLinear (row : Row) (startPen : Pen) : Bytes × Pen :=
  let (bs, pen) :=
    row.foldl
      (fun (acc : Bytes × Pen) c =>
        let (chunk, pen) := rowSlot ([], acc.2) c
        (chunk.reverseAux acc.1, pen))
      ([], startPen)
  (bs.reverse, pen)

@[csimp]
theorem rowAnsi_eq_rowAnsiLinear : rowAnsi = rowAnsiLinear := by
  funext row startPen
  let rev := fun (acc : Bytes × Pen) => (acc.1.reverse, acc.2)
  let step := fun (acc : Bytes × Pen) c =>
    let (chunk, pen) := rowSlot ([], acc.2) c
    (chunk.reverseAux acc.1, pen)
  have h :=
    Array.foldl_hom rev (g₁ := rowSlot) (g₂ := step) (xs := row) (init := ([], startPen))
      (by
        rintro ⟨bs, pen⟩ c
        by_cases hw : c.width = 0 <;> by_cases hp : c.pen = pen <;>
          simp [rev, step, rowSlot, hw, hp, List.reverse_append, List.append_assoc])
  simp only [rev, List.reverse_nil] at h
  change
    ((row.foldl rowSlot ([], startPen)).1, (row.foldl rowSlot ([], startPen)).2) =
      ((row.foldl step ([], startPen)).1.reverse, (row.foldl step ([], startPen)).2)
  rw [h]
  simp

def heldBack (row : Row) (x : Nat) : Bool :=
  let c := row.at x
  c.width == 2 && Vt.Ref.regional c.base && c.marks.isEmpty && (row.at (x + 2)).width != 0 &&
    Vt.Ref.regional (row.at (x + 2)).base

def withHeld (row : Row) : Row :=
  Array.ofFn (n := row.size) fun x =>
    let c := row.at x.val
    if heldBack row x.val || x.val != 0 && heldBack row (x.val - 1) then
      { base := ' ', marks := [], width := 1, pen := c.pen }
    else c

def heldAnsi (row : Row) (pen : Pen) : Bytes × Pen :=
  ((List.range row.size).reverse.filter (heldBack row)).foldl
    (fun (acc : Bytes × Pen) x =>
      let c := row.at x
      (acc.1 ++ csiNum (x + 1) 0x47 ++ (if c.pen == acc.2 then [] else penSgr c.pen) ++ cellText c,
        c.pen))
    ([], pen)

def rowPaint (row : Row) (startPen : Pen) : Bytes × Pen :=
  let (s, pen) := rowAnsi (withHeld row) startPen
  let (t, pen') := heldAnsi row pen
  (s ++ t, pen')

def endsJoining (row : Row) (cols : Nat) : Bool :=
  4 ≤ cols && Vt.Ref.regional (row.at (cols - 2)).base && (row.at (cols - 3)).width == 0 &&
    Vt.Ref.regional (row.at (cols - 4)).base &&
    (row.at (cols - 4)).marks.isEmpty

private def joinCRLF : List Bytes → Bytes
  | [] => []
  | [b] => b
  | b :: bs => b ++ [0x0D, 0x0A] ++ joinCRLF bs

private def gridAnsi (grid : Array Row) : Bytes :=
  let (rows, _) :=
    grid.foldl
      (fun (acc : List Bytes × Pen) row =>
        let (line, pen') := rowPaint row acc.2
        (line :: acc.1, pen'))
      (([], ({} : Pen)))
  csiNum 0 0x6D ++ (csiB ++ [0x48] ++ joinCRLF rows.reverse)

def modeSet (n : Nat) (on : Bool) : Bytes := csiPriv n (if on then 0x68 else 0x6C)

def crlfB : Bytes := [0x0D, 0x0A]

def sbReplayBytes : Nat := 262144

private def sbRowCost (row : Row) (e : End) : Nat :=
  (rowPaint (written row e) {}).1.length + 6 +
    (if (rowPaint (written row e) {}).2.bg = .default then 0 else 4)

private def sbTake (cols budget : Nat) : List (Row × End) → List (Row × End)
  | [] => []
  | (r, e) :: rs =>
    let f := fitRow r cols
    let c := sbRowCost f e
    if c ≤ budget then (f, e) :: sbTake cols (budget - c) rs else []

def sbLines (v : Vt) : List (Row × End) :=
  (sbTake v.cols sbReplayBytes (v.scrollback.reverse.zip v.historyEnds.reverse)).reverse

def sbRows (v : Vt) : Array Row := ((sbLines v).map Prod.fst).toArray

def scrollbackAnsi (v : Vt) : Bytes :=
  (if (sbRows v).isEmpty then []
    else
      csiNum 3 0x4A ++
        (csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint (sbLines v) {})) ++
        (List.replicate (v.rows - 1) crlfB).flatten) ++
    csiNum 4 0x6C ++
    modeSet 6 false ++
    modeSet 7 true

def prologueAnsi (v : Vt) : Bytes :=
  lead.flatMap Write.bytes ++ csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true ++
    csiNum2 1 v.rows 0x72 ++
    escCharset 0x28 0x42 ++
    escCharset 0x29 0x42 ++
    [0x0F]

def mouseAnsi (p : Nat) : Bytes :=
  modeSet 9 false ++ modeSet 1000 false ++ modeSet 1001 false ++ modeSet 1002 false ++
    modeSet 1003 false ++
    (if p == 9 || p == 1000 || p == 1002 || p == 1003 then modeSet p true else [])

def encodingAnsi (e : Encoding) : Bytes :=
  modeSet 1005 false ++ modeSet 1006 false ++ modeSet 1015 false ++ modeSet 1016 false ++
    (if e = .none then [] else modeSet e.mode true)

def modesAnsi (v : Vt) : Bytes :=
  modeSet 7 v.modes.wrap ++ modeSet 1 v.modes.appCursor ++
    (if v.modes.appKeypad then escSeq 0x3D else escSeq 0x3E) ++
    modeSet 5 v.modes.reverseVideo ++
    modeSet 25 v.modes.cursorVisible ++
    shapeAnsi v.modes.cursorShape.val ++
    modeSet 12 v.modes.cursorBlink ++
    modeSet 2004 v.modes.bracketedPaste ++
    mouseAnsi v.modes.mouse ++
    encodingAnsi v.modes.mouseEncoding ++
    modeSet 1004 v.modes.focusEvents ++
    modeSet 6 v.modes.origin ++
    csiNum 4 (if v.modes.insert then 0x68 else 0x6C)

def heldText (cur : Cursor) (cell : Cell) : Bytes :=
  if cur.armed then cellText cell else modeSet 7 false ++ cellText cell ++ modeSet 7 true

def pendingAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (row : Nat) (pen : Pen) : Bytes :=
  let cells := grid.getD cur.y #[]
  let x := if (cells.at cur.x).width == 0 then cur.x - 1 else cur.x
  let cell := cellFit (cells.at x)
  if
      cur.pending && cur.y < grid.size && cur.x < cells.size && cur.x + 1 == cols &&
        cell.width != 0 &&
        x + cell.width == cols then
    csiNum2 row (x + 1) 0x48 ++ penSgr cell.pen ++ heldText cur cell ++ penSgr pen
  else []

def pendingColAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (pen : Pen) : Bytes :=
  let cells := grid.getD cur.y #[]
  let x := if (cells.at cur.x).width == 0 then cur.x - 1 else cur.x
  let cell := cellFit (cells.at x)
  if
      cur.pending && cur.y < grid.size && cur.x < cells.size && cur.x + 1 == cols &&
        cell.width != 0 &&
        x + cell.width == cols then
    csiNum (x + 1) 0x47 ++ penSgr cell.pen ++ heldText cur cell ++ penSgr pen
  else []

def parkAnsi (cols : Nat) (grid : Array Row) (s : Saved) : Bytes :=
  (if s.origin then modeSet 6 true else []) ++ penSgr s.pen ++
    csiNum2 (s.cur.y + 1) (s.cur.x + 1) 0x48 ++
    pendingAnsi cols grid s.cur (s.cur.y + 1) s.pen

def originOffAnsi (s : Saved) : Bytes := if s.origin then modeSet 6 false else []

def charsetsAround (s : Saved) (save : Bytes) : Bytes :=
  if s.g0Line || s.g1Line || s.shiftOut then
    (if s.g0Line then escCharset 0x28 0x30 else []) ++
      (if s.g1Line then escCharset 0x29 0x30 else []) ++
      (if s.shiftOut then [0x0E] else []) ++
      save ++
      escCharset 0x28 0x42 ++
      escCharset 0x29 0x42 ++
      [0x0F]
  else save

def heldEraseAnsi (row : Row) (y : Nat) : Bytes :=
  ((List.range row.size).filter (heldBack row)).flatMap fun x =>
    csiNum2 (y + 1) (x + 1) 0x48 ++ csiNum 2 0x58

def slotAnsi (cols : Nat) (grid : Array Row) (s : Saved) (save : Bytes) : Bytes :=
  let row := grid.getD s.cur.y #[]
  if s.cur.pending && endsJoining row cols then
    heldEraseAnsi row s.cur.y ++ parkAnsi cols grid s ++ charsetsAround s save ++ originOffAnsi s ++
      csiNum2 (s.cur.y + 1) 1 0x48 ++
      (heldAnsi row s.pen).1
  else parkAnsi cols grid s ++ charsetsAround s save ++ originOffAnsi s

def cleanAnsi : Bytes := csiNum2 9999 9999 0x48 ++ csiNum 1 0x4A ++ csiPlain 0x48

def keptAnsi (v : Vt) : Bytes :=
  csiPriv 47 0x68 ++ csiNum 0 0x6D ++ cleanAnsi ++ gridAnsi v.altKept ++
    slotAnsi v.cols v.altKept v.altSaved (escSeq 0x37) ++
    modeSet 47 false

def unjoined (cols : Nat) (grid : Array Row) (s : Saved) : Saved :=
  if s.cur.pending && endsJoining (grid.getD s.cur.y #[]) cols then
    { s with
      cur :=
        { s.cur with
          pending := false, armed := false } }
  else s

private def screensAnsi (v : Vt) : Bytes :=
  scrollbackAnsi v ++
    match v.altGrid with
    | none => keptAnsi v ++ gridAnsi v.grid
    | some (mainGrid, ms) =>
      gridAnsi mainGrid ++ parkAnsi v.cols mainGrid (unjoined v.cols mainGrid ms) ++
        charsetsAround ms (csiPriv 1049 0x68 ++ Keys.pop.bytes) ++
        originOffAnsi ms ++
        gridAnsi v.grid

def regionAnsi (v : Vt) : Bytes :=
  if v.top == 0 && v.bot == v.rows - 1 then [] else csiNum2 (v.top + 1) (v.bot + 1) 0x72

def tabsAnsi (v : Vt) : Bytes :=
  csiNum 3 0x67 ++
    (((List.range v.cols).filter (fun i => v.tabs.getD i false)).flatMap
      (fun i => csiNum (i + 1) 0x47 ++ escSeq 0x48))

def savedAnsi (v : Vt) : Bytes := slotAnsi v.cols v.grid v.saved (escSeq 0x37)

def charsetAnsi (v : Vt) : Bytes :=
  (if v.g0Line then escCharset 0x28 0x30 else escCharset 0x28 0x42) ++
    (if v.g1Line then escCharset 0x29 0x30 else escCharset 0x29 0x42) ++
    (if v.shiftOut then [0x0E] else [])

def titleAnsi (v : Vt) : Bytes := escB ++ [0x5D, 0x32, 0x3B] ++ utf8s v.title.toList ++ [0x07]

def cursorAnsi (v : Vt) : Bytes :=
  if v.modes.origin then csiNum2 (v.cursor.y - v.top + 1) (v.cursor.x + 1) 0x48
  else csiNum2 (v.cursor.y + 1) (v.cursor.x + 1) 0x48

def outsideRegion (v : Vt) : Bool :=
  v.modes.origin &&
    (Vt.anchors v.top v.bot v.cursor.y v.saved ||
      Vt.anchors v.top v.bot v.cursor.y (Vt.otherOf v.altGrid v.altSaved))

def anchorSlot (v : Vt) : Saved :=
  if Vt.anchors v.top v.bot v.cursor.y v.saved then v.saved else Vt.otherOf v.altGrid v.altSaved

def anchorAnsi (v : Vt) : Bytes :=
  if Vt.anchors v.top v.bot v.cursor.y v.saved then escSeq 0x38
  else
    match v.altGrid with
    | none => modeSet 47 true ++ escSeq 0x38 ++ modeSet 47 false
    | some _ => modeSet 47 false ++ escSeq 0x38 ++ modeSet 47 true

def rowMoveAnsi (a b : Nat) : Bytes :=
  if b < a then csiNum (a - b) 0x41 else if a < b then csiNum (b - a) 0x42 else []

def outsideAnsi (v : Vt) : Bytes :=
  if outsideRegion v then
    anchorAnsi v ++ rowMoveAnsi (anchorSlot v).cur.y v.cursor.y ++ csiNum (v.cursor.x + 1) 0x47 ++
      (if v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols then
        modeSet 7 true ++ csiNum 4 0x6C ++ escCharset 0x28 0x42 ++ escCharset 0x29 0x42 ++ [0x0F] ++
          pendingColAnsi v.cols v.grid v.cursor v.pen ++
          modeSet 7 v.modes.wrap ++
          csiNum 4 (if v.modes.insert then 0x68 else 0x6C)
      else [0x0F]) ++
      charsetAnsi v ++
      penSgr v.pen
  else []

def cursorPendingAnsi (v : Vt) : Bytes :=
  if
      v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols &&
        (!v.modes.origin ||
          (((v.top == 0 && v.bot == v.rows - 1) || (v.top < v.bot && v.bot < v.rows)) &&
            v.top ≤ v.cursor.y &&
            v.cursor.y ≤ v.bot)) then
    modeSet 7 true ++ csiNum 4 0x6C ++ escCharset 0x28 0x42 ++ escCharset 0x29 0x42 ++ [0x0F] ++
      pendingAnsi v.cols v.grid v.cursor
        (if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1) v.pen ++
      modeSet 7 v.modes.wrap ++
      csiNum 4 (if v.modes.insert then 0x68 else 0x6C) ++
      charsetAnsi v ++
      penSgr v.pen
  else outsideAnsi v

private def restoreBody (v : Vt) : Bytes :=
  prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v ++ savedAnsi v ++ regionAnsi v ++
    tabsAnsi v ++
    titleAnsi v ++
    modesAnsi v ++
    charsetAnsi v ++
    penSgr v.pen

def restore (v : Vt) : Bytes := restoreBody v ++ cursorAnsi v ++ cursorPendingAnsi v

def synced (v : Vt) : Bytes := syncBegin ++ restore v ++ syncEnd

def defaultTitleAnsi : Bytes := escB ++ [0x5D, 0x32, 0x3B, 0x07]

def leaveAnsi (width : Nat) : Bytes := (handback width).flatMap Write.bytes

def leaveFrom (atBoundary : Bool) (width : Nat) : Bytes :=
  (if atBoundary then [] else [0x18]) ++ leaveAnsi width

private def rowChars (row : Row) : List Char :=
  row.toList.flatMap fun c => if c.width == 0 then [] else textChar c.base :: c.marks.map textChar

def dropTrailingBlanks (cs : List Char) : List Char := (cs.reverse.dropWhile (· == ' ')).reverse

def rowText (row : Row) : Bytes := utf8s (dropTrailingBlanks (rowChars row))

def history (v : Vt) : Bytes :=
  (v.sb.toList ++ v.grid.toList).flatMap (fun row => rowText row ++ [0x0A])

def screenText (v : Vt) : Bytes := v.grid.toList.flatMap (fun row => rowText row ++ [0x0A])

private def linesLF : Bytes → List Bytes
  | [] => []
  | b :: rest =>
    if b == 0x0A then [] :: linesLF rest
    else
      match linesLF rest with
      | [] => [[b]]
      | l :: ls => (b :: l) :: ls

end Terminal.Render
