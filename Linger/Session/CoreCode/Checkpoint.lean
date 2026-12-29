module

public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Vt
public import Linger.Session.CoreCode.Record
import all Terminal.CoreCode.Vt

namespace Linger.Session.Checkpoint

open Terminal
open Terminal.Vt

public abbrev R (α : Type) : Type := List UInt8 → Option (α × List UInt8)

public def wNat (n : Nat) : List UInt8 :=
  if h : n < 128 then [UInt8.ofNat n] else UInt8.ofNat (128 + n % 128) :: wNat (n / 128)
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

public def rNat : R Nat := fun l =>
  match l with
  | [] => none
  | b :: rest =>
    if b < 128 then some (b.toNat, rest)
    else
      match rNat rest with
      | none => none
      | some (hi, rest') => some ((b.toNat - 128) + 128 * hi, rest')

public def wBool (b : Bool) : List UInt8 := [if b then 1 else 0]

public def rBool : R Bool := fun l =>
  match l with
  | [] => none
  | b :: rest => some (b != 0, rest)

public def wChar (c : Char) : List UInt8 := wNat c.toNat

public def rChar : R Char := fun l => do
  let (n, rest) ← rNat l
  if h : n.isValidChar then
    some (Char.ofNatAux n h, rest)
  else
    none

public def wList {α : Type} (w : α → List UInt8) (l : List α) : List UInt8 :=
  wNat l.length ++ l.flatMap w

public def rListAux {α : Type} (r : R α) : Nat → R (List α)
  | 0 => fun l => some ([], l)
  | k + 1 => fun l => do
    let (x, rest) ← r l
    let (xs, rest') ← rListAux r k rest
    some (x :: xs, rest')

public def rList {α : Type} (r : R α) (l : List UInt8) (maxCount : Option Nat := none) :
    Option (List α × List UInt8) := do
  let (n, rest) ← rNat l
  if maxCount.all (fun limit => n ≤ limit) then
    rListAux r n rest
  else
    none

public def wStr (s : String) : List UInt8 := wList wChar s.toList

public def rStr : R String := fun l => do
  let (cs, rest) ← rList rChar l
  some (String.ofList cs, rest)

public def wPair {α β : Type} (wa : α → List UInt8) (wb : β → List UInt8) (p : α × β) :
    List UInt8 := wa p.1 ++ wb p.2

public def rPair {α β : Type} (ra : R α) (rb : R β) : R (α × β) := fun l => do
  let (a, rest) ← ra l
  let (b, rest') ← rb rest
  some ((a, b), rest')

public def wOpt {α : Type} (w : α → List UInt8) : Option α → List UInt8
  | none => [0]
  | some a => 1 :: w a

public def rOpt {α : Type} (r : R α) : R (Option α) := fun l =>
  match l with
  | [] => none
  | 0 :: rest => some (none, rest)
  | 1 :: rest => do
    let (a, rest') ← r rest
    some (some a, rest')
  | _ => none

def wColor : Color → List UInt8
  | .default => [0]
  | .idx i => [1, i]
  | .rgb r g b => [2, r, g, b]

def rColor : R Color := fun l =>
  match l with
  | 0 :: rest => some (.default, rest)
  | 1 :: i :: rest => some (.idx i, rest)
  | 2 :: r :: g :: b :: rest => some (.rgb r g b, rest)
  | _ => none

def wPenTail (strike conceal double : Bool) : List UInt8 :=
  if conceal || double then
    [(if strike then 1 else 0) + 2, (if conceal then 1 else 0) + (if double then 2 else 0)]
  else wBool strike

def rPenTail : R (Bool × Bool × Bool) := fun l =>
  match l with
  | [] => none
  | b :: rest =>
    if b &&& 2 != 0 then
      match rest with
      | [] => none
      | e :: rest => some ((b &&& 1 != 0, e &&& 1 != 0, e &&& 2 != 0), rest)
    else some ((b &&& 1 != 0, false, false), rest)

def wPen (p : Pen) : List UInt8 :=
  wColor p.fg ++ wColor p.bg ++ wBool p.bold ++ wBool p.dim ++ wBool p.italic ++
    wBool p.underline ++
    wBool p.blink ++
    wBool p.reverse ++
    wPenTail p.strike p.conceal p.doubleUnderline

def rPen : R Pen := fun l => do
  let (fg, l) ← rColor l
  let (bg, l) ← rColor l
  let (bold, l) ← rBool l
  let (dim, l) ← rBool l
  let (italic, l) ← rBool l
  let (underline, l) ← rBool l
  let (blink, l) ← rBool l
  let (reverse, l) ← rBool l
  let ((strike, conceal, doubleUnderline), l) ← rPenTail l
  some
      ({ fg, bg, bold, dim, italic, underline, blink, reverse, strike, conceal, doubleUnderline },
        l)

def wCell (c : Cell) : List UInt8 :=
  wChar c.base ++ wList wChar c.marks ++ wNat c.width ++ wPen c.pen

public def cellWithin (c : Cell) : Bool :=
  decide (c.marks.length ≤ 8) && c.marks.all (fun m => decide (Render.Printable m)) &&
    decide (c.width ≤ 2)

def rCell : R Cell := fun l => do
  let (base, l) ← rChar l
  let (marks, l) ← rList rChar l (some 8)
  let (width, l) ← rNat l
  let (pen, l) ← rPen l
  let c : Cell := { base, marks, width, pen }
  if cellWithin c then
    some (c, l)
  else
    none

def runs {α : Type} [DecidableEq α] : List α → List (Nat × α)
  | [] => []
  | a :: t =>
    match runs t with
    | (n, b) :: rest => if a = b then (n + 1, b) :: rest else (1, a) :: (n, b) :: rest
    | [] => [(1, a)]

def expand {α : Type} : List (Nat × α) → List α
  | [] => []
  | (n, a) :: rest => List.replicate n a ++ expand rest

def wRLE {α : Type} [DecidableEq α] (w : α → List UInt8) (l : List α) : List UInt8 :=
  wList (wPair wNat w) (runs l)

def rRLE {α : Type} (r : R α) (bytes : List UInt8) (maxLength : Option Nat := none) :
    Option (List α × List UInt8) := do
  let (groups, rest) ← rList (rPair rNat r) bytes
  if maxLength.all (fun limit => (groups.map Prod.fst).sum ≤ limit) then
    some (expand groups, rest)
  else
    none

def wRow (r : Row) : List UInt8 := wRLE wCell r.toList

def rRow (l : List UInt8) (maxLength : Option Nat := none) : Option (Row × List UInt8) := do
  let (cs, l) ← rRLE rCell l maxLength
  some (cs.toArray, l)

def waitByte (c : Cursor) : UInt8 :=
  if c.pending then if c.armed then 1 else 2 else if c.armed then 3 else 0

def waitOf (b : UInt8) : Option (Bool × Bool) :=
  if b = 0 then some (false, false)
  else
    if b = 1 then some (true, true)
    else if b = 2 then some (true, false) else if b = 3 then some (false, true) else none

def rWait : R (Bool × Bool) := fun l =>
  match l with
  | [] => none
  | b :: rest => (waitOf b).map (·, rest)

def wCursor (c : Cursor) : List UInt8 := wNat c.x ++ wNat c.y ++ [waitByte c]

def rCursor : R Cursor := fun l => do
  let (x, l) ← rNat l
  let (y, l) ← rNat l
  let ((pending, armed), l) ← rWait l
  some ({ x, y, pending, armed }, l)

def encodingByte : Encoding → UInt8
  | .none => 0
  | .utf8 => 1
  | .sgr => 2
  | .urxvt => 3
  | .pixels => 4

def encodingOf (b : UInt8) : Option Encoding :=
  if b = 0 then some .none
  else
    if b = 1 then some .utf8
    else
      if b = 2 then some .sgr
      else if b = 3 then some .urxvt else if b = 4 then some .pixels else none

def wEncodingTail (e : Encoding) (blink reversed synced : Bool) : List UInt8 :=
  if (e == .none || e == .sgr) && !(blink || reversed || synced) then wBool (e == .sgr)
  else
    [(if e == .sgr then 1 else 0) + 2,
      encodingByte e + (if blink then 8 else 0) + (if reversed then 16 else 0) +
        (if synced then 64 else 0)]

def rEncodingTail : R (Encoding × Bool × Bool × Bool) := fun l =>
  match l with
  | [] => none
  | b :: rest =>
    if b &&& 2 != 0 then
      match rest with
      | [] => none
      | x :: rest => do
        let e ← encodingOf (x &&& 7)
        some ((e, x &&& 8 != 0, x &&& 16 != 0, x &&& 64 != 0), rest)
    else some ((if b &&& 1 != 0 then .sgr else .none, false, false, false), rest)

def wModes (m : Modes) : List UInt8 :=
  wBool m.wrap ++ wBool m.origin ++ wBool m.insert ++ wBool m.cursorVisible ++ wBool m.appCursor ++
    wBool m.appKeypad ++
    wBool m.bracketedPaste ++
    wNat m.mouse ++
    wEncodingTail m.mouseEncoding m.cursorBlink m.reverseVideo m.synchronized ++
    wBool m.focusEvents ++
    wNat m.cursorShape.val

def rModes : R Modes := fun l => do
  let (wrap, l) ← rBool l
  let (origin, l) ← rBool l
  let (insert, l) ← rBool l
  let (cursorVisible, l) ← rBool l
  let (appCursor, l) ← rBool l
  let (appKeypad, l) ← rBool l
  let (bracketedPaste, l) ← rBool l
  let (mouse, l) ← rNat l
  let ((mouseEncoding, cursorBlink, reverseVideo, synchronized), l) ← rEncodingTail l
  let (focusEvents, l) ← rBool l
  let (n, l) ← rNat l
  if h : n < 7 then
    some
        ({ wrap, origin, insert, cursorVisible, appCursor, appKeypad, bracketedPaste, mouse,
           mouseEncoding, focusEvents, cursorShape := ⟨n, h⟩, cursorBlink, reverseVideo,
           synchronized },
          l)
  else
    none

def wOriginTail (origin g0 g1 so : Bool) : List UInt8 :=
  if g0 || g1 || so then
    [(if origin then 1 else 0) + 2,
      (if g0 then 1 else 0) + (if g1 then 2 else 0) + (if so then 4 else 0)]
  else wBool origin

def rOriginTail : R (Bool × Bool × Bool × Bool) := fun l =>
  match l with
  | [] => none
  | b :: rest =>
    if b &&& 2 != 0 then
      match rest with
      | [] => none
      | e :: rest => some ((b &&& 1 != 0, e &&& 1 != 0, e &&& 2 != 0, e &&& 4 != 0), rest)
    else some ((b &&& 1 != 0, false, false, false), rest)

def wSaved (s : Saved) : List UInt8 :=
  wCursor s.cur ++ wPen s.pen ++ wOriginTail s.origin s.g0Line s.g1Line s.shiftOut

def rSaved : R Saved := fun l => do
  let (cur, l) ← rCursor l
  let (pen, l) ← rPen l
  let ((origin, g0Line, g1Line, shiftOut), l) ← rOriginTail l
  some ({ cur, pen, origin, g0Line, g1Line, shiftOut }, l)

def wRing (r : Ring) : List UInt8 := wNat r.start ++ wList wRow r.data.toList

def rRing (l : List UInt8) (maxRows : Option Nat := none) (maxLength : Option Nat := none) :
    Option (Ring × List UInt8) := do
  let (start, l) ← rNat l
  let (rows, l) ← rList (fun bytes => rRow bytes maxLength) l maxRows
  some ({ data := rows.toArray, start }, l)

def wAlt (alt : Option (Array Row × Saved)) : List UInt8 :=
  wOpt (fun (g, s) => wList wRow g.toList ++ wSaved s) alt

def rAlt (l : List UInt8) (maxCols : Option Nat := none) (maxRows : Option Nat := none) :
    Option (Option (Array Row × Saved) × List UInt8) :=
  rOpt
    (fun l => do
      let (rows, l) ← rList (fun bytes => rRow bytes maxCols) l maxRows
      let (s, l) ← rSaved l
      some ((rows.toArray, s), l))
    l

def wEncoding (e : Encoding) : List UInt8 := [encodingByte e]

def rEncoding : R Encoding := fun l =>
  match l with
  | [] => none
  | b :: rest => (encodingOf b).map (·, rest)

def wSlots (s : Slots) : List UInt8 :=
  wBool s.appCursor ++ wBool s.reverseVideo ++ wBool s.origin ++ wBool s.wrap ++
    wBool s.cursorBlink ++
    wBool s.cursorVisible ++
    wBool s.appKeypad ++
    wBool s.focusEvents ++
    wBool false ++
    wBool s.bracketedPaste ++
    wNat s.x10 ++
    wNat s.mouse ++
    wEncoding s.mouseEncoding

def rSlots : R Slots := fun l => do
  let (appCursor, l) ← rBool l
  let (reverseVideo, l) ← rBool l
  let (origin, l) ← rBool l
  let (wrap, l) ← rBool l
  let (cursorBlink, l) ← rBool l
  let (cursorVisible, l) ← rBool l
  let (appKeypad, l) ← rBool l
  let (focusEvents, l) ← rBool l
  let (_, l) ← rBool l
  let (bracketedPaste, l) ← rBool l
  let (x10, l) ← rNat l
  let (mouse, l) ← rNat l
  let (mouseEncoding, l) ← rEncoding l
  some
      ({ appCursor, reverseVideo, origin, wrap, cursorBlink, cursorVisible, appKeypad,
         focusEvents, bracketedPaste, x10, mouse, mouseEncoding },
        l)

def wBellTail (bell : Bool) (last : Option Char) (slots : Slots) (kept ends : Bool) : List UInt8 :=
  [(if bell then 1 else 0) + (if last.isSome then 2 else 0) + (if slots == {} then 0 else 4) +
        (if kept then 8 else 0) +
        (if ends then 16 else 0)] ++
    (match last with
    | some c => wChar c
    | none => []) ++
    if slots == {} then [] else wSlots slots

def rBellTail : R (Bool × Option Char × Slots × Bool × Bool) := fun l =>
  match l with
  | [] => none
  | b :: rest => do
    let (last, rest) ←
      if b &&& 2 != 0 then
        (rChar rest).map fun (c, rest) => (some c, rest)
      else
        some (none, rest)
    let (slots, rest) ←
      if b &&& 4 != 0 then
        rSlots rest
      else
        some ({}, rest)
    some ((b &&& 1 != 0, last, slots, b &&& 8 != 0, b &&& 16 != 0), rest)

def keptDefault (cols rows : Nat) (alt : Option (Array Row × Saved)) : Array Row × Saved :=
  if alt.isSome then (#[], {}) else (Array.replicate rows (blankRow cols {}), {})

def keptOf (v : Vt) : Option (Array Row × Saved) :=
  if (v.altKept, v.altSaved) = keptDefault v.cols v.rows v.altGrid then none
  else some (v.altKept, v.altSaved)

def wKept : Option (Array Row × Saved) → List UInt8
  | none => []
  | some (g, s) => wList wRow g.toList ++ wSaved s

def rKept (follows : Bool) (l : List UInt8) (maxCols : Option Nat := none)
    (maxRows : Option Nat := none) : Option (Option (Array Row × Saved) × List UInt8) :=
  if follows then do
    let (rows, l) ← rList (fun bytes => rRow bytes maxCols) l maxRows
    let (s, l) ← rSaved l
    some (some (rows.toArray, s), l)
  else some (none, l)

def endByte : End → UInt8
  | .hard => 0
  | .soft => 1
  | .padded => 2

def endNamed (b : UInt8) : Option End :=
  if b = 0 then some .hard else if b = 1 then some .soft else if b = 2 then some .padded else none

def wEnd (e : End) : List UInt8 := [endByte e]

def rEnd : R End := fun l =>
  match l with
  | [] => none
  | b :: rest => (endNamed b).map (·, rest)

def endsOf (v : Vt) : Option (Array End × Array End × Array End × Array End) :=
  if (v.ends, v.stashEnds, v.keptEnds, v.sb.ends) = (#[], #[], #[], #[]) then none
  else some (v.ends, v.stashEnds, v.keptEnds, v.sb.ends)

def wEnds : Option (Array End × Array End × Array End × Array End) → List UInt8
  | none => []
  | some (shown, stashed, kept, history) =>
    wList wEnd shown.toList ++ wList wEnd stashed.toList ++ wList wEnd kept.toList ++
      wList wEnd history.toList

def rEnds (follows : Bool) (l : List UInt8) :
    Option (Option (Array End × Array End × Array End × Array End) × List UInt8) :=
  if follows then do
    let (shown, l) ← rList rEnd l
    let (stashed, l) ← rList rEnd l
    let (kept, l) ← rList rEnd l
    let (history, l) ← rList rEnd l
    some (some (shown.toArray, stashed.toArray, kept.toArray, history.toArray), l)
  else some (none, l)

def wCounts (v : Vt) : List UInt8 := wNat v.pushes ++ wNat v.takes ++ wNat v.erases

def rCounts : R (Nat × Nat × Nat) := fun l => do
  let (pushed, l) ← rNat l
  let (taken, l) ← rNat l
  let (erased, l) ← rNat l
  some ((pushed, taken, erased), l)

def wAsked (asked : Option Nat) : List UInt8 := wOpt wNat asked

def rAsked : R (Option Nat) := fun l =>
  match rOpt rNat l with
  | some (some n, rest) =>
    if (wNat n).length + rest.length + 1 = l.length then some (some n, rest) else none
  | r => r

def wVt (v : Vt) : List UInt8 :=
  wNat v.cols ++ wNat v.rows ++ wList wRow v.grid.toList ++ wCursor v.cursor ++ wPen v.pen ++
    wModes v.modes ++
    wNat v.top ++
    wNat v.bot ++
    wList wBool v.tabs.toList ++
    wRing v.sb ++
    wAlt v.altGrid ++
    wSaved v.saved ++
    wStr v.title ++
    wBool v.g0Line ++
    wBool v.g1Line ++
    wBool v.shiftOut ++
    wBellTail v.bell v.last v.slots (keptOf v).isSome (endsOf v).isSome ++
    wKept (keptOf v) ++
    wEnds (endsOf v)

def screenWithin (cols rows : Nat) (g : Array Row) : Bool :=
  g.toList.all (fun row => row.size ≤ cols) && g.size ≤ rows

def fieldsWithin (cols rows : Nat) (grid : Array Row) (tabs : Array Bool) (sb : Ring)
    (alt kept : Option (Array Row × Saved)) : Bool :=
  screenWithin cols rows grid && decide (tabs.size ≤ cols) &&
    (sb.data.toList.all (fun row => row.size ≤ 1000) && decide (sb.size ≤ sbCap)) &&
    alt.all (fun screen => screenWithin cols rows screen.1) &&
    kept.all (fun screen => screenWithin cols rows screen.1)

def rowsWithin (g : Array Row) : Bool := g.toList.all fun row => row.toList.all cellWithin

def cellsWithin (grid : Array Row) (sb : Ring) (alt kept : Option (Array Row × Saved)) : Bool :=
  rowsWithin grid && rowsWithin sb.data && alt.all (fun screen => rowsWithin screen.1) &&
    kept.all (fun screen => rowsWithin screen.1)

public def within (v : Vt) : Bool :=
  (v.cols == clampDim v.cols && v.rows == clampDim v.rows) &&
    fieldsWithin v.cols v.rows v.grid v.tabs v.sb v.altGrid (some (v.altKept, v.altSaved)) &&
    cellsWithin v.grid v.sb v.altGrid (some (v.altKept, v.altSaved))

def rVt (pushed taken erased : Nat) : R Vt := fun l => do
  let (cols, l) ← rNat l
  let (rows, l) ← rNat l
  if cols != clampDim cols || rows != clampDim rows then
    none
  else
    do
      let (grid, l) ← rList (fun bytes => rRow bytes (some cols)) l (some rows)
      let (cursor, l) ← rCursor l
      let (pen, l) ← rPen l
      let (modes, l) ← rModes l
      let (top, l) ← rNat l
      let (bot, l) ← rNat l
      let (tabs, l) ← rList rBool l (some cols)
      let (sb, l) ← rRing l (some sbCap) (some 1000)
      let (altGrid, l) ← rAlt l (some cols) (some rows)
      let (saved, l) ← rSaved l
      let (title, l) ← rStr l
      let (g0Line, l) ← rBool l
      let (g1Line, l) ← rBool l
      let (shiftOut, l) ← rBool l
      let ((bell, last, slots, follows, endsFollow), l) ← rBellTail l
      let (kept, l) ← rKept follows l (some cols) (some rows)
      let (endings, l) ← rEnds endsFollow l
      let k := kept.getD (keptDefault cols rows altGrid)
      let e := endings.getD (#[], #[], #[], #[])
      let v ←
        Vt.ofDecoded cols rows grid.toArray cursor pen modes top bot tabs.toArray
            { sb with ends := e.2.2.2 } altGrid saved title g0Line g1Line shiftOut bell last slots
            k.1 k.2 e.1 e.2.1 e.2.2.1 pushed taken erased
      some (v, l)

public def magic : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 13]

def save (c : Ckpt Vt.Vt) : List UInt8 :=
  magic ++ wAsked c.asked ++ wCounts c.vt ++ wVt c.vt ++ wStr c.cwd ++
    wList (wPair wStr wStr) c.fields

def stripMagic (l : List UInt8) : Option (List UInt8) := magic.isPrefixOf? l

def load (l : List UInt8) : Option (Ckpt Vt.Vt) := do
  let rest ← stripMagic l
  let (asked, rest) ← rAsked rest
  let (counts, rest) ← rCounts rest
  let (vt, rest) ← rVt counts.1 counts.2.1 counts.2.2 rest
  let (cwd, rest) ← rStr rest
  let (fields, rest) ← rList (rPair rStr rStr) rest
  if rest.isEmpty then
    some { vt, cwd, fields, asked }
  else
    none

public def askedOf (l : List UInt8) : Option Nat := do
  let rest ← stripMagic l
  let (asked, _) ← rAsked rest
  asked

public def natB (acc : ByteArray) (n : Nat) : ByteArray :=
  if h : n < 128 then acc.push (UInt8.ofNat n)
  else natB (acc.push (UInt8.ofNat (128 + n % 128))) (n / 128)
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

public def boolB (acc : ByteArray) (b : Bool) : ByteArray := acc.push (if b then 1 else 0)

def charB (acc : ByteArray) (c : Char) : ByteArray := natB acc c.toNat

@[specialize]
def listB {α : Type} (f : ByteArray → α → ByteArray) (acc : ByteArray) (l : List α) :
    ByteArray := l.foldl f (natB acc l.length)

def colorB (acc : ByteArray) : Color → ByteArray
  | .default => acc.push 0
  | .idx i => (acc.push 1).push i
  | .rgb r g b => (((acc.push 2).push r).push g).push b

def penTailB (acc : ByteArray) (strike conceal double : Bool) : ByteArray :=
  if conceal || double then
    (acc.push ((if strike then 1 else 0) + 2)).push
      ((if conceal then 1 else 0) + (if double then 2 else 0))
  else boolB acc strike

def penB (acc : ByteArray) (p : Pen) : ByteArray :=
  let acc := colorB (colorB acc p.fg) p.bg
  let acc := boolB (boolB (boolB (boolB acc p.bold) p.dim) p.italic) p.underline
  penTailB (boolB (boolB acc p.blink) p.reverse) p.strike p.conceal p.doubleUnderline

def cellB (acc : ByteArray) (c : Cell) : ByteArray :=
  penB (natB (listB charB (charB acc c.base) c.marks) c.width) c.pen

@[specialize]
def rleB {α : Type} [DecidableEq α] (f : ByteArray → α → ByteArray) (acc : ByteArray) (l : List α) :
    ByteArray := listB (fun acc (n, a) => f (natB acc n) a) acc (runs l)

def rowB (acc : ByteArray) (r : Row) : ByteArray := rleB cellB acc r.toList

public def saveBytes (c : Ckpt Vt.Vt) : ByteArray :=
  let v := c.vt
  let acc := (magic ++ wAsked c.asked ++ wCounts v ++ wNat v.cols ++ wNat v.rows).toByteArray
  let acc := listB rowB acc v.grid.toList
  let acc :=
    acc ++
      (wCursor v.cursor ++ wPen v.pen ++ wModes v.modes ++ wNat v.top ++ wNat v.bot ++
          wList wBool v.tabs.toList ++
          wNat v.sb.start).toByteArray
  let acc := listB rowB acc v.sb.data.toList
  let acc :=
    match v.altGrid with
    | none => acc.push 0
    | some (screen, s) => listB rowB (acc.push 1) screen.toList ++ (wSaved s).toByteArray
  let acc :=
    acc ++
      (wSaved v.saved ++ wStr v.title ++ wBool v.g0Line ++ wBool v.g1Line ++ wBool v.shiftOut ++
          wBellTail v.bell v.last v.slots (keptOf v).isSome (endsOf v).isSome).toByteArray
  let acc :=
    match keptOf v with
    | none => acc
    | some (screen, s) => listB rowB acc screen.toList ++ (wSaved s).toByteArray
  acc ++ (wEnds (endsOf v) ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields).toByteArray

public abbrev RB (α : Type) : Type := ByteArray → Nat → Option (α × Nat)

public def rNatLongB (b : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  if h : i < b.size then
    if b[i] < 128 then some (b[i].toNat, i + 1)
    else
      match rNatLongB b (i + 1) with
      | none => none
      | some (hi, j) => some ((b[i].toNat - 128) + 128 * hi, j)
  else none
termination_by b.size - i

@[inline]
public def rNatB (b : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  if h : i < b.size then
    if b[i] < 128 then some (b[i].toNat, i + 1)
    else
      match rNatLongB b (i + 1) with
      | none => none
      | some (hi, j) => some ((b[i].toNat - 128) + 128 * hi, j)
  else none

@[inline]
public def rBoolB : RB Bool := fun b i => if h : i < b.size then some (b[i] != 0, i + 1) else none

@[inline]
def rCharB : RB Char := fun b i => do
  let (n, i) ← rNatB b i
  if h : n.isValidChar then
    some (Char.ofNatAux n h, i)
  else
    none

@[specialize]
def rListAuxB {α : Type} (r : RB α) : Nat → RB (List α)
  | 0 => fun _ i => some ([], i)
  | k + 1 => fun b i => do
    let (x, i) ← r b i
    let (xs, i) ← rListAuxB r k b i
    some (x :: xs, i)

@[specialize]
def rListB {α : Type} (r : RB α) (b : ByteArray) (i : Nat) (maxCount : Option Nat := none) :
    Option (List α × Nat) := do
  let (n, j) ← rNatB b i
  if maxCount.all (fun limit => n ≤ limit) then
    rListAuxB r n b j
  else
    none

def rStrB : RB String := fun b i => do
  let (cs, i) ← rListB rCharB b i
  some (String.ofList cs, i)

@[specialize]
def rPairB {α β : Type} (ra : RB α) (rb : RB β) : RB (α × β) := fun b i => do
  let (a, i) ← ra b i
  let (c, i) ← rb b i
  some ((a, c), i)

@[specialize]
def rOptB {α : Type} (r : RB α) : RB (Option α) := fun b i =>
  if h : i < b.size then
    if b[i] = 0 then some (none, i + 1)
    else
      if b[i] = 1 then do
        let (a, j) ← r b (i + 1)
        some (some a, j)
      else none
  else none

@[inline]
def rColorB : RB Color := fun b i =>
  if h : i < b.size then
    if b[i] = 0 then some (.default, i + 1)
    else
      if b[i] = 1 then if h1 : i + 1 < b.size then some (.idx b[i + 1], i + 2) else none
      else
        if b[i] = 2 then
          if h3 : i + 3 < b.size then some (.rgb b[i + 1] b[i + 2] b[i + 3], i + 4) else none
        else none
  else none

@[inline]
def rPenTailB : RB (Bool × Bool × Bool) := fun b i =>
  if h : i < b.size then
    if b[i] &&& 2 != 0 then
      if h1 : i + 1 < b.size then
        some ((b[i] &&& 1 != 0, b[i + 1] &&& 1 != 0, b[i + 1] &&& 2 != 0), i + 2)
      else none
    else some ((b[i] &&& 1 != 0, false, false), i + 1)
  else none

@[inline]
def ownPen (p : Pen) : Pen := if p = {} then {} else p

def rPenB : RB Pen := fun b i => do
  let (fg, i) ← rColorB b i
  let (bg, i) ← rColorB b i
  let (bold, i) ← rBoolB b i
  let (dim, i) ← rBoolB b i
  let (italic, i) ← rBoolB b i
  let (underline, i) ← rBoolB b i
  let (blink, i) ← rBoolB b i
  let (reverse, i) ← rBoolB b i
  let ((strike, conceal, doubleUnderline), i) ← rPenTailB b i
  some
      (ownPen
          { fg, bg, bold, dim, italic, underline, blink, reverse, strike, conceal,
            doubleUnderline },
        i)

def rCellB : RB Cell := fun b i => do
  let (base, i) ← rCharB b i
  let (marks, i) ← rListB rCharB b i (some 8)
  let (width, i) ← rNatB b i
  let (pen, i) ← rPenB b i
  let c : Cell := { base, marks, width, pen }
  if cellWithin c then
    some (c, i)
  else
    none

def pushRun {α : Type} (acc : Array α) (a : α) : Nat → Array α
  | 0 => acc
  | n + 1 => pushRun (acc.push a) a n

def expandB {α : Type} (acc : Array α) : List (Nat × α) → Array α
  | [] => acc
  | (n, a) :: rest => expandB (pushRun acc a n) rest

@[specialize]
def rRLEB {α : Type} (r : RB α) (b : ByteArray) (i : Nat) (maxLength : Option Nat := none) :
    Option (Array α × Nat) := do
  let (groups, j) ← rListB (rPairB rNatB r) b i
  let total := groups.foldl (fun n g => n + g.1) 0
  if maxLength.all (fun limit => total ≤ limit) then
    some (expandB (Array.emptyWithCapacity total) groups, j)
  else
    none

def rRowB (b : ByteArray) (i : Nat) (maxLength : Option Nat := none) : Option (Row × Nat) :=
  rRLEB rCellB b i maxLength

def rWaitB : RB (Bool × Bool) := fun b i =>
  if h : i < b.size then (waitOf b[i]).map (·, i + 1) else none

def rCursorB : RB Cursor := fun b i => do
  let (x, i) ← rNatB b i
  let (y, i) ← rNatB b i
  let ((pending, armed), i) ← rWaitB b i
  some ({ x, y, pending, armed }, i)

def rEncodingTailB : RB (Encoding × Bool × Bool × Bool) := fun b i =>
  if h : i < b.size then
    if b[i] &&& 2 != 0 then
      if h1 : i + 1 < b.size then do
        let e ← encodingOf (b[i + 1] &&& 7)
        some ((e, b[i + 1] &&& 8 != 0, b[i + 1] &&& 16 != 0, b[i + 1] &&& 64 != 0), i + 2)
      else none
    else some ((if b[i] &&& 1 != 0 then .sgr else .none, false, false, false), i + 1)
  else none

def rModesB : RB Modes := fun b i => do
  let (wrap, i) ← rBoolB b i
  let (origin, i) ← rBoolB b i
  let (insert, i) ← rBoolB b i
  let (cursorVisible, i) ← rBoolB b i
  let (appCursor, i) ← rBoolB b i
  let (appKeypad, i) ← rBoolB b i
  let (bracketedPaste, i) ← rBoolB b i
  let (mouse, i) ← rNatB b i
  let ((mouseEncoding, cursorBlink, reverseVideo, synchronized), i) ← rEncodingTailB b i
  let (focusEvents, i) ← rBoolB b i
  let (n, i) ← rNatB b i
  if h : n < 7 then
    some
        ({ wrap, origin, insert, cursorVisible, appCursor, appKeypad, bracketedPaste, mouse,
           mouseEncoding, focusEvents, cursorShape := ⟨n, h⟩, cursorBlink, reverseVideo,
           synchronized },
          i)
  else
    none

def rOriginTailB : RB (Bool × Bool × Bool × Bool) := fun b i =>
  if h : i < b.size then
    if b[i] &&& 2 != 0 then
      if h1 : i + 1 < b.size then
        some
          ((b[i] &&& 1 != 0, b[i + 1] &&& 1 != 0, b[i + 1] &&& 2 != 0, b[i + 1] &&& 4 != 0), i + 2)
      else none
    else some ((b[i] &&& 1 != 0, false, false, false), i + 1)
  else none

def rSavedB : RB Saved := fun b i => do
  let (cur, i) ← rCursorB b i
  let (pen, i) ← rPenB b i
  let ((origin, g0Line, g1Line, shiftOut), i) ← rOriginTailB b i
  some ({ cur, pen, origin, g0Line, g1Line, shiftOut }, i)

def rRingB (b : ByteArray) (i : Nat) (maxRows : Option Nat := none)
    (maxLength : Option Nat := none) : Option (Ring × Nat) := do
  let (start, j) ← rNatB b i
  let (rows, j) ← rListB (fun bytes j => rRowB bytes j maxLength) b j maxRows
  some ({ data := rows.toArray, start }, j)

def rAltB (b : ByteArray) (i : Nat) (maxCols : Option Nat := none) (maxRows : Option Nat := none) :
    Option (Option (Array Row × Saved) × Nat) :=
  rOptB
    (fun bytes j => do
      let (rows, j) ← rListB (fun bytes j => rRowB bytes j maxCols) bytes j maxRows
      let (s, j) ← rSavedB bytes j
      some ((rows.toArray, s), j))
    b i

def rEncodingB : RB Encoding := fun b i =>
  if h : i < b.size then (encodingOf b[i]).map (·, i + 1) else none

def rSlotsB : RB Slots := fun b i => do
  let (appCursor, i) ← rBoolB b i
  let (reverseVideo, i) ← rBoolB b i
  let (origin, i) ← rBoolB b i
  let (wrap, i) ← rBoolB b i
  let (cursorBlink, i) ← rBoolB b i
  let (cursorVisible, i) ← rBoolB b i
  let (appKeypad, i) ← rBoolB b i
  let (focusEvents, i) ← rBoolB b i
  let (_, i) ← rBoolB b i
  let (bracketedPaste, i) ← rBoolB b i
  let (x10, i) ← rNatB b i
  let (mouse, i) ← rNatB b i
  let (mouseEncoding, i) ← rEncodingB b i
  some
      ({ appCursor, reverseVideo, origin, wrap, cursorBlink, cursorVisible, appKeypad,
         focusEvents, bracketedPaste, x10, mouse, mouseEncoding },
        i)

def rBellTailB : RB (Bool × Option Char × Slots × Bool × Bool) := fun b i =>
  if h : i < b.size then do
    let (last, j) ←
      if b[i] &&& 2 != 0 then
        (rCharB b (i + 1)).map fun (c, j) => (some c, j)
      else
        some (none, i + 1)
    let (slots, j) ←
      if b[i] &&& 4 != 0 then
        rSlotsB b j
      else
        some ({}, j)
    some ((b[i] &&& 1 != 0, last, slots, b[i] &&& 8 != 0, b[i] &&& 16 != 0), j)
  else none

def rKeptB (follows : Bool) (b : ByteArray) (i : Nat) (maxCols : Option Nat := none)
    (maxRows : Option Nat := none) : Option (Option (Array Row × Saved) × Nat) :=
  if follows then do
    let (rows, j) ← rListB (fun bytes j => rRowB bytes j maxCols) b i maxRows
    let (s, j) ← rSavedB b j
    some (some (rows.toArray, s), j)
  else some (none, i)

def rEndB : RB End := fun b i => if h : i < b.size then (endNamed b[i]).map (·, i + 1) else none

def rEndsB (follows : Bool) (b : ByteArray) (i : Nat) :
    Option (Option (Array End × Array End × Array End × Array End) × Nat) :=
  if follows then do
    let (shown, j) ← rListB rEndB b i
    let (stashed, j) ← rListB rEndB b j
    let (kept, j) ← rListB rEndB b j
    let (history, j) ← rListB rEndB b j
    some (some (shown.toArray, stashed.toArray, kept.toArray, history.toArray), j)
  else some (none, i)

def rCountsB : RB (Nat × Nat × Nat) := fun b i => do
  let (pushed, i) ← rNatB b i
  let (taken, i) ← rNatB b i
  let (erased, i) ← rNatB b i
  some ((pushed, taken, erased), i)

def rAskedB : RB (Option Nat) := fun b i =>
  match rOptB rNatB b i with
  | some (some n, j) =>
    if (wNat n).length + (b.size - j) + 1 = b.size - i then some (some n, j) else none
  | r => r

def rVtB (pushed taken erased : Nat) : RB Vt := fun b i => do
  let (cols, i) ← rNatB b i
  let (rows, i) ← rNatB b i
  if cols != clampDim cols || rows != clampDim rows then
    none
  else
    do
      let (grid, i) ← rListB (fun bytes j => rRowB bytes j (some cols)) b i (some rows)
      let (cursor, i) ← rCursorB b i
      let (pen, i) ← rPenB b i
      let (modes, i) ← rModesB b i
      let (top, i) ← rNatB b i
      let (bot, i) ← rNatB b i
      let (tabs, i) ← rListB rBoolB b i (some cols)
      let (sb, i) ← rRingB b i (some sbCap) (some 1000)
      let (altGrid, i) ← rAltB b i (some cols) (some rows)
      let (saved, i) ← rSavedB b i
      let (title, i) ← rStrB b i
      let (g0Line, i) ← rBoolB b i
      let (g1Line, i) ← rBoolB b i
      let (shiftOut, i) ← rBoolB b i
      let ((bell, last, slots, follows, endsFollow), i) ← rBellTailB b i
      let (kept, i) ← rKeptB follows b i (some cols) (some rows)
      let (endings, i) ← rEndsB endsFollow b i
      let k := kept.getD (keptDefault cols rows altGrid)
      let e := endings.getD (#[], #[], #[], #[])
      let v ←
        Vt.ofDecoded cols rows grid.toArray cursor pen modes top bot tabs.toArray
            { sb with ends := e.2.2.2 } altGrid saved title g0Line g1Line shiftOut bell last slots
            k.1 k.2 e.1 e.2.1 e.2.2.1 pushed taken erased
      some (v, i)

def prefixB : List UInt8 → ByteArray → Nat → Option Nat
  | [], _, i => some i
  | x :: p, b, i => if h : i < b.size then if x == b[i] then prefixB p b (i + 1) else none else none

def stripMagicB (b : ByteArray) : Option Nat := prefixB magic b 0

public def loadBytes (b : ByteArray) : Option (Ckpt Vt.Vt) := do
  let i ← stripMagicB b
  let (asked, i) ← rAskedB b i
  let (counts, i) ← rCountsB b i
  let (vt, i) ← rVtB counts.1 counts.2.1 counts.2.2 b i
  let (cwd, i) ← rStrB b i
  let (fields, i) ← rListB (rPairB rStrB rStrB) b i
  if b.size ≤ i then
    some { vt, cwd, fields, asked }
  else
    none

end Linger.Session.Checkpoint

namespace Linger.Session

public def Record.lastsave (head : List UInt8) : List (String × String) :=
  (Checkpoint.askedOf (head.take Checkpoint.askedSpan)).toList.map fun t => ("lastsave", toString t)

public def Record.savedRow :
    Os.Found (List UInt8) → List UInt8 → Linger.Display.Listing.Row × List (String × String)
  | .failed _, _ => (.broken, [])
  | .missing, head => (.stale, Record.lastsave head)
  | .found bytes, head =>
    match Record.decode bytes with
    | some (.ended outcome) =>
      if outcome.interrupts then (.stale, outcomeFields outcome ++ Record.lastsave head)
      else (.ended outcome.status.toNat, outcomeFields outcome)
    | some (.saved signal) => (.stale, endingFields (.saved signal) ++ Record.lastsave head)
    | _ => (.stale, Record.lastsave head)

@[expose]
public def store : Checkpoint.Store Terminal.Vt.Vt where
  save := Checkpoint.saveBytes
  load := Checkpoint.loadBytes
  within := Checkpoint.within
  writeRecord := Record.encode
  published := Record.published
  told := Record.told
  savedRow := Record.savedRow
  asked := Checkpoint.askedOf

end Linger.Session
