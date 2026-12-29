module

public import Terminal.CoreSpec.Width

public section

namespace Terminal.Vt

inductive Color where
  | default
  | idx (i : UInt8)
  | rgb (r g b : UInt8)
  deriving Repr, DecidableEq, Inhabited

structure Pen where
  fg : Color := .default
  bg : Color := .default
  bold : Bool := false
  dim : Bool := false
  italic : Bool := false
  underline : Bool := false
  blink : Bool := false
  reverse : Bool := false
  strike : Bool := false
  conceal : Bool := false
  doubleUnderline : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure Cell where
  base : Char := ' '
  marks : List Char := []
  width : Nat := 1
  pen : Pen := {}
  deriving Repr, DecidableEq, Inhabited

abbrev Row := Array Cell

inductive End where
  | hard
  | soft
  | padded
  deriving Repr, DecidableEq, Inhabited

inductive Encoding where
  | none
  | utf8
  | sgr
  | urxvt
  | pixels
  deriving Repr, DecidableEq, Inhabited

@[expose]
def Encoding.mode : Encoding → Nat
  | .none => 0
  | .utf8 => 1005
  | .sgr => 1006
  | .urxvt => 1015
  | .pixels => 1016

@[expose]
def Encoding.ofMode : Nat → Option Encoding
  | 1005 => some .utf8
  | 1006 => some .sgr
  | 1015 => some .urxvt
  | 1016 => some .pixels
  | _ => Option.none

structure Modes where
  wrap : Bool := true
  origin : Bool := false
  insert : Bool := false
  cursorVisible : Bool := true
  appCursor : Bool := false
  appKeypad : Bool := false
  bracketedPaste : Bool := false
  mouse : Nat := 0
  mouseEncoding : Encoding := .none
  focusEvents : Bool := false
  cursorShape : Fin 7 := 0
  cursorBlink : Bool := false
  reverseVideo : Bool := false
  synchronized : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure Slots where
  appCursor : Bool := false
  reverseVideo : Bool := false
  origin : Bool := false
  wrap : Bool := false
  cursorBlink : Bool := false
  cursorVisible : Bool := false
  appKeypad : Bool := false
  focusEvents : Bool := false
  bracketedPaste : Bool := false
  x10 : Nat := 0
  mouse : Nat := 0
  mouseEncoding : Encoding := .none
  deriving Repr, DecidableEq, Inhabited

@[expose]
def clampDim (n : Nat) : Nat := min (max n 1) 1000

@[expose]
def newest {α : Type} (n : Nat) (l : List α) : List α := l.drop (l.length - n)

@[expose]
def fold (b : UInt8) : UInt8 := if 0xA0 ≤ b ∧ b < 0xFF then b - 0x80 else b

inductive EraseScan where
  | outside
  | inside (three : Bool)
  | escape
  deriving DecidableEq

@[expose]
def EraseScan.next (scan : EraseScan) (b : UInt8) : EraseScan :=
  if b = 0x1B then .escape
  else
    if b = 0x18 ∨ b = 0x1A then .outside
    else
      if fold b = 0x5B then .inside false
      else
        match scan with
        | .inside three =>
          if fold b < 0x40 ∨ fold b = 0x7F ∨ 0x80 ≤ fold b then .inside (three || fold b == 0x33)
          else .outside
        | .escape => if fold b < 0x20 ∨ fold b = 0x7F ∨ 0x80 ≤ fold b then .escape else .outside
        | .outside => .outside

@[expose]
def EraseScan.finds (scan : EraseScan) : List UInt8 → Bool
  | [] => false
  | b :: bs =>
    decide (scan = .inside true ∧ fold b = 0x4A) || decide (scan = .escape ∧ fold b = 0x63) ||
      (scan.next b).finds bs

@[expose]
def mayErase (bytes : List UInt8) : Bool := EraseScan.outside.finds bytes

inductive RepScan where
  | ground
  | esc
  | inter
  | csi (acts : Bool) (seps : Nat)
  | str
  deriving DecidableEq

@[expose]
def RepScan.held (bs : List UInt8) (inside outside : Bool) : Bool :=
  match bs with
  | b :: _ => if 0x21 ≤ b ∧ b ≤ 0x7F then inside else outside
  | [] => false

@[expose]
def RepScan.finds : RepScan → List UInt8 → Bool
  | _, [] => false
  | .ground, b :: bs =>
    if b = 0x1B then RepScan.esc.finds bs else if b < 0x80 then false else RepScan.ground.finds bs
  | .esc, b :: bs =>
    if b = 0x18 ∨ b = 0x1A ∨ b = 0xFF then false
    else
      if 0x80 ≤ b ∧ b < 0xA0 then RepScan.held bs (RepScan.esc.finds bs) (RepScan.ground.finds bs)
      else
        if fold b = 0x5B then (RepScan.csi true 0).finds bs
        else
          if fold b = 0x5D ∨ fold b = 0x50 ∨ fold b = 0x58 ∨ fold b = 0x5E ∨ fold b = 0x5F then
            RepScan.str.finds bs
          else
            if 0x20 ≤ fold b ∧ fold b ≤ 0x2F then RepScan.inter.finds bs
            else if 0x30 ≤ fold b ∧ fold b ≤ 0x7E then false else RepScan.esc.finds bs
  | .inter, b :: bs =>
    if b = 0x18 ∨ b = 0x1A ∨ b = 0xFF then false
    else
      if 0x80 ≤ b ∧ b < 0xA0 then RepScan.held bs (RepScan.inter.finds bs) (RepScan.ground.finds bs)
      else
        if 0x30 ≤ fold b ∧ fold b ≤ 0x7E then false
        else if b = 0x1B then RepScan.esc.finds bs else RepScan.inter.finds bs
  | .csi acts seps, b :: bs =>
    if b = 0x18 ∨ b = 0x1A ∨ b = 0xFF then false
    else
      if 0x80 ≤ b ∧ b < 0xA0 then
        RepScan.held bs ((RepScan.csi acts seps).finds bs) (RepScan.ground.finds bs)
      else
        if fold b = 0x62 then acts && decide (seps < 30)
        else
          if 0x40 ≤ fold b ∧ fold b ≤ 0x7E then false
          else
            if 0x30 ≤ fold b ∧ fold b ≤ 0x39 then (RepScan.csi acts seps).finds bs
            else
              if fold b = 0x3A ∨ fold b = 0x3B then (RepScan.csi acts (seps + 1)).finds bs
              else
                if 0x3C ≤ fold b ∧ fold b ≤ 0x3F ∨ 0x20 ≤ fold b ∧ fold b ≤ 0x2F then
                  (RepScan.csi false seps).finds bs
                else if b = 0x1B then RepScan.esc.finds bs else (RepScan.csi acts seps).finds bs
  | .str, b :: bs =>
    if b = 0x18 ∨ b = 0x1A then false
    else if b = 0x1B then RepScan.esc.finds bs else RepScan.str.finds bs

@[expose]
def repLed (bytes : List UInt8) : Bool := RepScan.ground.finds bytes

@[expose]
def Unfinished (pre : List UInt8) : Prop :=
  (∃ inter, pre = 0x1B :: inter ∧ ∀ b ∈ inter, 0x20 ≤ b ∧ b ≤ 0x2F) ∨
    (∃ body, pre = 0x1B :: 0x5B :: body ∧ ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) ∨
    (∃ payload st,
      pre = 0x1B :: 0x5D :: (payload ++ st) ∧
        (∀ b ∈ payload, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧ (st = [] ∨ st = [0x1B])) ∨
    (∃ intro data st,
      pre = 0x1B :: intro :: (data ++ st) ∧
        (intro = 0x50 ∨ intro = 0x58 ∨ intro = 0x5E ∨ intro = 0x5F) ∧
        (∀ b ∈ data, b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A ∧ (intro = 0x58 ∨ b ≠ 0x07)) ∧
        (st = [] ∨ st = [0x1B])) ∨
    ∃ (c : Char) (n : Nat),
      0 < n ∧ n < (String.utf8EncodeChar c).length ∧ pre = (String.utf8EncodeChar c).take n

@[expose]
def Unimplemented (marker : Option UInt8) (params : List Nat) (final : UInt8) : Prop :=
  0x40 ≤ final ∧
    final ≤ 0x7E ∧
    ((∃ k,
        marker = some k ∧
          0x3C ≤ k ∧
          k ≤ 0x3F ∧
          ¬(k = 0x3F ∧
              (final = 0x68 ∨
                final = 0x6C ∨ final = 0x4A ∨ final = 0x4B ∨ final = 0x72 ∨ final = 0x73))) ∨
      marker = none ∧ final = 0x54 ∧ 2 ≤ params.length)

@[expose]
def LateMarked (body : List UInt8) : Prop :=
  (∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) ∧
    ∃ head k tail, body = head ++ k :: tail ∧ head ≠ [] ∧ 0x3C ≤ k ∧ k ≤ 0x3F

structure Sticky where
  rows : Nat
  top : Nat
  bot : Nat
  g0 : Bool
  g1 : Bool
  so : Bool
  alt : Bool

inductive Live {S : Type} (init : Nat → Nat → S) (feed : S → List UInt8 → S)
    (resize : S → Nat → Nat → S) (quiesce : S → S) (decodable : S → Prop) : S → Prop where
  | init (cols rows : Nat) : Live init feed resize quiesce decodable (init cols rows)
  |
  feed {v : S} (h : Live init feed resize quiesce decodable v) (bytes : List UInt8) :
    Live init feed resize quiesce decodable (feed v bytes)
  |
  resize {v : S} (h : Live init feed resize quiesce decodable v) (cols rows : Nat) :
    Live init feed resize quiesce decodable (resize v cols rows)
  |
  quiesce {v : S} (h : Live init feed resize quiesce decodable v) :
    Live init feed resize quiesce decodable (quiesce v)
  | ofDecoded {v : S} (h : decodable v) : Live init feed resize quiesce decodable v

inductive Steps {S : Type} (feed : S → List UInt8 → S) (resize : S → Nat → Nat → S)
    (quiesce : S → S) (v : S) : S → Prop where
  | refl : Steps feed resize quiesce v v
  |
  feed {w : S} (h : Steps feed resize quiesce v w) (bytes : List UInt8) :
    Steps feed resize quiesce v (feed w bytes)
  |
  resize {w : S} (h : Steps feed resize quiesce v w) (cols rows : Nat) :
    Steps feed resize quiesce v (resize w cols rows)
  | quiesce {w : S} (h : Steps feed resize quiesce v w) : Steps feed resize quiesce v (quiesce w)

@[expose]
def Counted {S : Type} (scrollback : S → List Row) (pushes takes erases : S → Nat) (v w : S) :
    Prop :=
  pushes v ≤ pushes w ∧
    takes v ≤ takes w ∧
    erases v ≤ erases w ∧
    (∃ added : List Row,
      added.length = pushes w - pushes v ∧
        scrollback w <:+
          (scrollback v).take ((scrollback v).length - (takes w - takes v)) ++ added) ∧
    (pushes w = pushes v → takes w = takes v → erases w = erases v → scrollback w = scrollback v)

@[expose]
def Shows {S : Type} (colCount rowCount : S → Nat) (getRow : S → Nat → Row)
    (cursorPos : S → Nat × Nat) (stick : S → Sticky) (v u : S) : Prop :=
  colCount u = colCount v ∧
    rowCount u = rowCount v ∧
    (∀ y < rowCount v, getRow u y = getRow v y) ∧ cursorPos u = cursorPos v ∧ stick u = stick v

@[expose]
def Cell.Plain (c : Cell) : Prop :=
  c.width = 1 ∧
    Render.Printable c.base ∧
    Ref.width c.base = 1 ∧ c.marks.length ≤ 8 ∧ ∀ m ∈ c.marks, Render.Printable m ∧ Ref.width m = 0

@[expose]
def RowKept (cols : Nat) (w u : Row) : Prop :=
  u.size = cols ∧
    ∀ x < cols,
      (x < w.size → (w.getD x default).Plain → u.getD x default = w.getD x default) ∧
        (w.size ≤ x → u.getD x default = {})

@[expose]
def PairsKept (cols : Nat) (w u : Row) : Prop :=
  ∀ x,
    x + 1 < cols →
      (w.getD x default).width = 2 →
      (w.getD (x + 1) default).width = 0 →
      u.getD x default = w.getD x default ∧ u.getD (x + 1) default = w.getD (x + 1) default

@[expose]
def Resized {S : Type} (cap : Nat) (colCount rowCount : S → Nat) (getRow : S → Nat → Row)
    (cursorPos : S → Nat × Nat) (scrollback : S → List Row) (stick : S → Sticky) (v u : S) : Prop :=
  let y := (cursorPos v).2
  let H := scrollback v
  let k := y + 1 - rowCount u
  let p := if (stick v).alt then 0 else min (rowCount u - rowCount v) H.length
  (cursorPos u).2 = y + p - k ∧
    (∀ i < rowCount u,
      RowKept (colCount u)
        (if i < p then H.getD (H.length - p + i) #[]
        else if i - p + k < rowCount v then getRow v (i - p + k) else #[])
        (getRow u i)) ∧
    (∀ i < rowCount u,
      p ≤ i → i - p + k < rowCount v → PairsKept (colCount u) (getRow v (i - p + k)) (getRow u i)) ∧
    ((stick v).alt = false →
      scrollback u = newest cap (H.take (H.length - p) ++ (List.range k).map (getRow v))) ∧
    ((stick v).alt = true →
      ∃ added,
        scrollback u =
          newest cap (H.take (H.length - min (rowCount u - rowCount v) H.length) ++ added))

-- \cite{ecma48, dec070, vt100, vt510, vt520, ctlseqs, kitty-underlines}
namespace Ref

structure Saved where
  x : Nat := 0
  y : Nat := 0
  pending : Bool := false
  armed : Bool := false
  pen : Pen := {}
  origin : Bool := false
  g0 : Bool := false
  g1 : Bool := false
  so : Bool := false
  deriving DecidableEq

abbrev Grid := Nat → Nat → Cell

structure Screen where
  cols : Nat
  rows : Nat
  cell : Grid
  ends : Nat → End := fun _ => .hard
  x : Nat
  y : Nat
  pending : Bool
  armed : Bool := false
  pen : Pen
  modes : Modes
  top : Nat
  bot : Nat
  tabs : Nat → Bool
  saved : Saved
  main : Option (Grid × (Nat → End) × Saved)
  title : String
  bell : Bool
  last : Option Char := none
  g0 : Bool := false
  g1 : Bool := false
  so : Bool := false
  slots : Slots := {}
  altCell : Grid := fun _ _ => {}
  altEnds : Nat → End := fun _ => .hard
  altSaved : Saved := {}
  cap : Nat
  history : List (Row × End) := []

@[expose]
def decGraphic (c : Char) : Char :=
  match c with
  | '_' => ' '
  | '`' => '◆'
  | 'a' => '▒'
  | 'b' => '␉'
  | 'c' => '␌'
  | 'd' => '␍'
  | 'e' => '␊'
  | 'f' => '°'
  | 'g' => '±'
  | 'h' => '␤'
  | 'i' => '␋'
  | 'j' => '┘'
  | 'k' => '┐'
  | 'l' => '┌'
  | 'm' => '└'
  | 'n' => '┼'
  | 'o' => '⎺'
  | 'p' => '⎻'
  | 'q' => '─'
  | 'r' => '⎼'
  | 's' => '⎽'
  | 't' => '├'
  | 'u' => '┤'
  | 'v' => '┴'
  | 'w' => '┬'
  | 'x' => '│'
  | 'y' => '≤'
  | 'z' => '≥'
  | '{' => 'π'
  | '|' => '≠'
  | '}' => '£'
  | '~' => '·'
  | _ => c

@[expose]
def blank (p : Pen) : Cell := { pen := { bg := p.bg } }

@[expose]
def count (n : Nat) : Nat := if n = 0 then 1 else n

@[expose]
def prints (c : Char) (k : Nat) : List UInt8 := (List.replicate k (String.utf8EncodeChar c)).flatten

@[expose]
def nextStop (tabs : Nat → Bool) (cols i : Nat) : Nat :=
  ((List.range' i (cols - i)).find? tabs).getD (cols - 1)

@[expose]
def unpadded : End → End
  | .padded => .soft
  | e => e

@[expose]
def unpadNewest (h : List (Row × End)) : List (Row × End) :=
  h.dropLast ++ h.getLast?.toList.map fun p => (p.1, unpadded p.2)

@[expose]
def padsBefore (row next : Row) : Bool :=
  decide (2 ≤ row.size) &&
    decide (row.getD (row.size - 1) default = blank (row.getD (row.size - 1) default).pen) &&
    (next.getD 0 default).width == 2

namespace Screen

@[expose]
def put (s : Screen) (x y : Nat) (c : Cell) : Screen :=
  { s with cell := fun x' y' => if x' = x ∧ y' = y then c else s.cell x' y' }

@[expose]
def setEnd (s : Screen) (y : Nat) (e : End) : Screen :=
  { s with ends := fun y' => if y' = y then e else s.ends y' }

@[expose]
def rowOf (s : Screen) (y : Nat) : Row := Array.ofFn (n := s.cols) fun x => s.cell x y

@[expose]
def cursor (s : Screen) : Saved :=
  { x := s.x, y := s.y, pending := s.pending, armed := s.armed, pen := s.pen,
    origin := s.modes.origin, g0 := s.g0, g1 := s.g1, so := s.so }

@[expose]
def scrollUp (s : Screen) : Screen :=
  let cell := fun x y =>
    if s.top ≤ y ∧ y < s.bot then s.cell x (y + 1)
    else if y = s.bot then blank s.pen else s.cell x y
  { s with
    cell,
    ends := fun y =>
      if s.top ≤ y ∧ y < s.bot then
        if y + 1 < s.bot then s.ends (y + 1) else unpadded (s.ends s.bot)
      else
        if y = s.bot then .hard
        else
          if y + 1 = s.top then
            if padsBefore (s.rowOf y) (Array.ofFn (n := s.cols) fun x => cell x s.top) then s.ends y
            else unpadded (s.ends y)
          else s.ends y,
    history :=
      if s.top = 0 ∧ s.main.isNone then newest s.cap (s.history ++ [(s.rowOf 0, s.ends 0)])
      else s.history }

@[expose]
def scrollDown (s : Screen) : Screen :=
  { s with
    cell := fun x y =>
      if s.top < y ∧ y ≤ s.bot then s.cell x (y - 1)
      else if y = s.top then blank s.pen else s.cell x y,
    ends := fun y =>
      if s.top < y ∧ y < s.bot then s.ends (y - 1)
      else
        if s.top ≤ y ∧ y ≤ s.bot then .hard
        else if y + 1 = s.top then unpadded (s.ends y) else s.ends y,
    history := if s.top = 0 ∧ s.main.isNone then unpadNewest s.history else s.history }

@[expose]
def keepsDl (s : Screen) (row : Row) (n : Nat) : Bool :=
  decide (s.y + count n ≤ s.bot) &&
    (List.range (count n)).all fun i => padsBefore row (s.rowOf (s.y + i + 1))

@[expose]
def cr (s : Screen) :
    Screen := { s with
    x := 0, pending := false, armed := false }

@[expose]
def lineFeed (s : Screen) : Screen :=
  if s.y = s.bot then
    { s.scrollUp with
      pending := false, armed := false }
  else
    if s.y + 1 < s.rows then
      { s with
        y := s.y + 1, pending := false, armed := false }
    else
      { s with
        pending := false, armed := false }

@[expose]
def reverseIndex (s : Screen) : Screen :=
  if s.y = s.top then
    { s.scrollDown with
      pending := false, armed := false }
  else
    { s with
      y := s.y - 1, pending := false, armed := false }

@[expose]
def wrapEnding (s : Screen) (e : End) : Screen :=
  if s.y = s.bot then
    if s.top < s.bot then s.cr.lineFeed.setEnd (s.bot - 1) e else (s.setEnd s.y e).cr.lineFeed
  else if s.y + 1 < s.rows then s.cr.lineFeed.setEnd s.y e else s.cr.lineFeed

@[expose]
def print (s : Screen) (c : Char) : Screen :=
  let drawn := if (s.so && s.g1) || (!s.so && s.g0) then decGraphic c else c
  let s := if s.armed ∧ s.modes.wrap then s.wrapEnding .soft else { s with pending := false }
  let s : Screen := { s.put s.x s.y { base := drawn, pen := s.pen } with last := some c }
  let s := if s.cols ≤ s.x + 1 ∧ s.ends s.y = .padded then s.setEnd s.y .soft else s
  if s.cols ≤ s.x + 1 then
    { s with
      x := s.cols - 1, pending := true, armed := s.modes.wrap || s.armed }
  else
    { s with
      x := s.x + 1, armed := false }

@[expose]
def attach (s : Screen) (c : Char) : Screen :=
  let x := if s.pending then s.x else s.x - 1
  if 8 ≤ (s.cell x s.y).marks.length then s
  else s.put x s.y { s.cell x s.y with marks := (s.cell x s.y).marks ++ [c] }

@[expose]
def backspace (s : Screen) :
    Screen := { s with
    x := s.x - 1, pending := false, armed := false }

@[expose]
def tab (s : Screen) : Screen := { s with x := min (nextStop s.tabs s.cols (s.x + 1)) (s.cols - 1) }

@[expose]
def rowAt (s : Screen) (row : Nat) : Nat :=
  if s.modes.origin then min (s.top + (count row - 1)) s.bot else min (count row - 1) (s.rows - 1)

@[expose]
def home (s : Screen) :
    Screen := { s with
    x := 0, y := s.rowAt 1, pending := false, armed := false }

@[expose]
def erase (s : Screen) (erases : Nat → Nat → Bool) : Screen :=
  { s with
    cell := fun x y => if erases x y then blank s.pen else s.cell x y,
    ends := fun y => if erases (s.cols - 1) y then .hard else s.ends y, pending := false,
    armed := false }

@[expose]
def toAlt (s : Screen) : Screen :=
  match s.main with
  | some _ => s
  | none =>
    { s with
      main := some (s.cell, s.ends, s.saved), cell := s.altCell, ends := s.altEnds,
      saved := s.altSaved, altCell := fun _ _ => {}, altEnds := fun _ => .hard, altSaved := {} }

@[expose]
def toMain (s : Screen) : Screen :=
  match s.main with
  | none => s
  | some (g, e, c) =>
    { s with
      main := none, cell := g, ends := e, saved := c, altCell := s.cell, altEnds := s.ends,
      altSaved := s.saved }

@[expose]
def enterAlt (s : Screen) : Screen :=
  { ({ s with saved := s.cursor } : Screen).toAlt with
    cell := fun _ _ => blank s.pen, ends := fun _ => .hard, pending := false, armed := false }

@[expose]
def leaveAltClear (s : Screen) : Screen :=
  (match s.main with
    | some _ =>
      { s with
        cell := fun _ _ => blank s.pen, ends := fun _ => .hard, pending := false, armed := false }
    | none => s).toMain

@[expose]
def restore (s : Screen) : Screen :=
  { s with
    x := s.saved.x, y := s.saved.y, pending := s.saved.pending, armed := s.saved.armed,
    pen := s.saved.pen, modes := { s.modes with origin := s.saved.origin }, g0 := s.saved.g0,
    g1 := s.saved.g1, so := s.saved.so }

@[expose]
def leaveAlt (s : Screen) : Screen := s.toMain.restore

end Screen

inductive Sgr where
  | reset
  | bold
  | faint
  | italic
  | underline
  | inverse
  | conceal
  | doubleUnderline
  | notUnderlined
  | reveal
  | fg8 (i : Fin 8)
  | bg8 (i : Fin 8)
  | fg256 (i : UInt8)
  | bg256 (i : UInt8)
  | fgRgb (r g b : UInt8)
  | bgRgb (r g b : UInt8)
  | fgDefault
  | bgDefault

@[expose]
def Sgr.params : Sgr → List Nat
  | .reset => [0]
  | .bold => [1]
  | .faint => [2]
  | .italic => [3]
  | .underline => [4]
  | .inverse => [7]
  | .conceal => [8]
  | .doubleUnderline => [21]
  | .notUnderlined => [24]
  | .reveal => [28]
  | .fg8 i => [30 + i.val]
  | .bg8 i => [40 + i.val]
  | .fg256 i => [38, 5, i.toNat]
  | .bg256 i => [48, 5, i.toNat]
  | .fgRgb r g b => [38, 2, r.toNat, g.toNat, b.toNat]
  | .bgRgb r g b => [48, 2, r.toNat, g.toNat, b.toNat]
  | .fgDefault => [39]
  | .bgDefault => [49]

@[expose]
def Sgr.apply (p : Pen) : Sgr → Pen
  | .reset => {}
  | .bold => { p with bold := true }
  | .faint => { p with dim := true }
  | .italic => { p with italic := true }
  | .underline => { p with underline := true }
  | .inverse => { p with reverse := true }
  | .conceal => { p with conceal := true }
  | .doubleUnderline => { p with doubleUnderline := true }
  | .notUnderlined =>
    { p with
      underline := false, doubleUnderline := false }
  | .reveal => { p with conceal := false }
  | .fg8 i => { p with fg := .idx (UInt8.ofNat i.val) }
  | .bg8 i => { p with bg := .idx (UInt8.ofNat i.val) }
  | .fg256 i => { p with fg := .idx i }
  | .bg256 i => { p with bg := .idx i }
  | .fgRgb r g b => { p with fg := .rgb r g b }
  | .bgRgb r g b => { p with bg := .rgb r g b }
  | .fgDefault => { p with fg := .default }
  | .bgDefault => { p with bg := .default }

inductive Mode where
  | cursor
  | wrap
  | alt
  | altScreen
  | altScreenClear
  | paste
  | sync
  | keys
  | reverse
  | origin
  | blink
  | focus
  | mouse (n : Nat)
  | encoding (e : Encoding)

@[expose]
def Mode.number : Mode → Nat
  | .cursor => 25
  | .wrap => 7
  | .alt => 1049
  | .altScreen => 47
  | .altScreenClear => 1047
  | .paste => 2004
  | .sync => 2026
  | .keys => 1
  | .reverse => 5
  | .origin => 6
  | .blink => 12
  | .focus => 1004
  | .mouse n => n
  | .encoding e => e.mode

@[expose]
def saveSlot (m : Modes) (sl : Slots) : Nat → Slots
  | 1 => { sl with appCursor := m.appCursor }
  | 5 => { sl with reverseVideo := m.reverseVideo }
  | 6 => { sl with origin := m.origin }
  | 7 => { sl with wrap := m.wrap }
  | 9 => { sl with x10 := m.mouse }
  | 12 => { sl with cursorBlink := m.cursorBlink }
  | 25 => { sl with cursorVisible := m.cursorVisible }
  | 66 => { sl with appKeypad := m.appKeypad }
  | 1000 | 1001 | 1002 | 1003 => { sl with mouse := m.mouse }
  | 1004 => { sl with focusEvents := m.focusEvents }
  | 1005 | 1006 | 1015 | 1016 => { sl with mouseEncoding := m.mouseEncoding }
  | 2004 => { sl with bracketedPaste := m.bracketedPaste }
  | _ => sl

@[expose]
def dec (n : Nat) : List UInt8 :=
  if n < 10 then [UInt8.ofNat (0x30 + n)] else dec (n / 10) ++ [UInt8.ofNat (0x30 + n % 10)]
termination_by n
decreasing_by omega

@[expose]
def params : List Nat → List UInt8
  | [] => []
  | [n] => dec n
  | n :: ns => dec n ++ [0x3B] ++ params ns

@[expose]
def csi (ps : List Nat) (final : UInt8) : List UInt8 := [0x1B, 0x5B] ++ params ps ++ [final]

@[expose]
def eraseSaved : List UInt8 := csi [3] 0x4A

inductive Seq where
  | print (c : Char)
  | cr
  | lf
  | bs
  | ht
  | bel
  | cuu (n : Nat)
  | cud (n : Nat)
  | cuf (n : Nat)
  | cub (n : Nat)
  | cup (row col : Nat)
  | cha (col : Nat)
  | vpa (row : Nat)
  | ed (mode : Fin 3)
  | el (mode : Fin 3)
  | il (n : Nat)
  | dl (n : Nat)
  | su (n : Nat)
  | sd (n : Nat)
  | ich (n : Nat)
  | dch (n : Nat)
  | ech (n : Nat)
  | sgr (attrs : List Sgr)
  | decstbm (top bot : Nat)
  | ind
  | nel
  | ri
  | decsc
  | decrc
  | set (mode : Mode) (on : Bool)
  | title (both : Bool) (text : String)
  | rep (n : Nat)
  | decstr
  | ris
  | designate (g1 graphics : Bool)
  | shift (out : Bool)
  | scosc (ps : List Nat)
  | scorc (ps : List Nat)
  | underlineStyle (k : Nat)
  | sub
  | format (c : Char)
  | keypad (on : Bool)
  | shape (k : Fin 7)
  | save (ns : List Nat)

@[expose]
def Seq.bytes : Seq → List UInt8
  | .print c => String.utf8EncodeChar c
  | .cr => [0x0D]
  | .lf => [0x0A]
  | .bs => [0x08]
  | .ht => [0x09]
  | .bel => [0x07]
  | .cuu n => csi [n] 0x41
  | .cud n => csi [n] 0x42
  | .cuf n => csi [n] 0x43
  | .cub n => csi [n] 0x44
  | .cup row col => csi [row, col] 0x48
  | .cha col => csi [col] 0x47
  | .vpa row => csi [row] 0x64
  | .ed m => csi [m.val] 0x4A
  | .el m => csi [m.val] 0x4B
  | .il n => csi [n] 0x4C
  | .dl n => csi [n] 0x4D
  | .su n => csi [n] 0x53
  | .sd n => csi [n] 0x54
  | .ich n => csi [n] 0x40
  | .dch n => csi [n] 0x50
  | .ech n => csi [n] 0x58
  | .sgr attrs => csi (attrs.flatMap Sgr.params) 0x6D
  | .decstbm t b => if t = 0 ∧ b = 0 then csi [] 0x72 else csi [t, b] 0x72
  | .ind => [0x1B, 0x44]
  | .nel => [0x1B, 0x45]
  | .ri => [0x1B, 0x4D]
  | .decsc => [0x1B, 0x37]
  | .decrc => [0x1B, 0x38]
  | .set m on => [0x1B, 0x5B, 0x3F] ++ dec m.number ++ [if on then 0x68 else 0x6C]
  | .title both text =>
    [0x1B, 0x5D, if both then 0x30 else 0x32, 0x3B] ++ text.toUTF8.data.toList ++ [0x07]
  | .rep n => csi [n] 0x62
  | .decstr => [0x1B, 0x5B, 0x21, 0x70]
  | .ris => [0x1B, 0x63]
  | .designate g1 graphics => [0x1B, if g1 then 0x29 else 0x28, if graphics then 0x30 else 0x42]
  | .shift out => [if out then 0x0E else 0x0F]
  | .scosc ps => csi ps 0x73
  | .scorc ps => csi ps 0x75
  | .underlineStyle k => [0x1B, 0x5B, 0x34, 0x3A] ++ dec k ++ [0x6D]
  | .sub => [0x1A]
  | .format c => String.utf8EncodeChar c
  | .keypad on => [0x1B, if on then 0x3D else 0x3E]
  | .shape k => [0x1B, 0x5B] ++ dec k.val ++ [0x20, 0x71]
  | .save ns => [0x1B, 0x5B, 0x3F] ++ params ns ++ [0x73]

@[expose]
def titleCap : Nat := 2042

@[expose]
def Seq.Ok : Seq → Prop
  | .print c => Render.Printable c ∧ width c = 1
  | .cuu n | .cud n | .cuf n | .cub n | .cha n | .vpa n | .il n | .dl n | .su n | .sd n | .ich n |
    .dch n | .ech n | .rep n | .underlineStyle n => n ≤ 65535
  | .scosc ps | .scorc ps | .save ps => ps.length ≤ 30 ∧ ∀ n ∈ ps, n ≤ 65535
  | .set (.mouse n) on => n = 9 ∨ n = 1000 ∨ n = 1002 ∨ n = 1003 ∨ n = 1001 ∧ on = false
  | .set (.encoding e) _ => e ≠ .none
  | .cup a b | .decstbm a b => a ≤ 65535 ∧ b ≤ 65535
  | .sgr attrs => (attrs.flatMap Sgr.params).length ≤ 30
  | .title _ text =>
    (∀ b ∈ text.toUTF8.data.toList, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧
      text.utf8ByteSize ≤ titleCap
  | .format c => Format c
  | _ => True

@[expose]
def Seq.act (s : Screen) : Seq → Screen
  | .print c => s.print c
  | .cr => s.cr
  | .lf | .ind => s.lineFeed
  | .nel => s.cr.lineFeed
  | .bs => s.backspace
  | .ht => s.tab
  | .bel => { s with bell := true }
  | .cuu n =>
    { s with
      y := max (s.y - count n) (if s.top ≤ s.y then s.top else 0), pending := false,
      armed := false }
  | .cud n =>
    { s with
      y := min (s.y + count n) (if s.y ≤ s.bot then s.bot else s.rows - 1), pending := false,
      armed := false }
  | .cuf n =>
    { s with
      x := min (s.x + count n) (s.cols - 1), pending := false, armed := false }
  | .cub n =>
    { s with
      x := s.x - count n, pending := false, armed := false }
  | .cup row col =>
    { s with
      x := min (count col - 1) (s.cols - 1), y := s.rowAt row, pending := false, armed := false }
  | .cha col =>
    { s with
      x := min (count col - 1) (s.cols - 1), pending := false, armed := false }
  | .vpa row =>
    { s with
      y := s.rowAt row, pending := false, armed := false }
  | .ed m =>
    s.erase fun x y =>
      (m.val = 0 && (y == s.y && decide (s.x ≤ x) || decide (s.y < y))) ||
        (m.val = 1 && (y == s.y && decide (x ≤ s.x) || decide (y < s.y))) ||
        m.val = 2
  | .el m =>
    s.erase fun x y =>
      y == s.y && ((m.val = 0 && decide (s.x ≤ x)) || (m.val = 1 && decide (x ≤ s.x)) || m.val = 2)
  | .il n =>
    if s.y < s.top ∨ s.bot < s.y then s
    else
      { s with
        cell := fun x y =>
          if s.y ≤ y ∧ y ≤ s.bot then
            if y < s.y + count n then blank s.pen else s.cell x (y - count n)
          else s.cell x y,
        ends := fun y =>
          if s.y ≤ y ∧ y ≤ s.bot then
            if s.y + count n ≤ y ∧ y < s.bot then s.ends (y - count n) else .hard
          else if y + 1 = s.y then unpadded (s.ends y) else s.ends y,
        history := if s.y = 0 ∧ s.main.isNone then unpadNewest s.history else s.history, x := 0,
        pending := false, armed := false }
  | .dl n =>
    if s.y < s.top ∨ s.bot < s.y then s
    else
      { s with
        cell := fun x y =>
          if s.y ≤ y ∧ y ≤ s.bot then
            if y + count n ≤ s.bot then s.cell x (y + count n) else blank s.pen
          else s.cell x y,
        ends := fun y =>
          if s.y ≤ y ∧ y ≤ s.bot then if y + count n < s.bot then s.ends (y + count n) else .hard
          else
            if y + 1 = s.y then if s.keepsDl (s.rowOf y) n then s.ends y else unpadded (s.ends y)
            else s.ends y,
        history :=
          if s.y = 0 ∧ s.main.isNone then
            if s.keepsDl ((s.history.getLast?.map Prod.fst).getD #[]) n then s.history
            else unpadNewest s.history
          else s.history,
        x := 0, pending := false, armed := false }
  | .su n => Nat.repeat Screen.scrollUp (min (count n) (s.bot - s.top + 1)) s
  | .sd n => Nat.repeat Screen.scrollDown (min (count n) (s.bot - s.top + 1)) s
  | .ich n =>
    { s with
      cell := fun x y =>
        if y = s.y ∧ s.x ≤ x then if s.x + count n ≤ x then s.cell (x - count n) y else blank s.pen
        else s.cell x y,
      ends := fun y =>
        if y = s.y then
          if s.cols ≤ s.x + count n then .hard else if s.ends y = .padded then .soft else s.ends y
        else s.ends y,
      pending := false, armed := false }
  | .dch n =>
    { s with
      cell := fun x y =>
        if y = s.y ∧ s.x ≤ x then
          if x + count n < s.cols then s.cell (x + count n) y else blank s.pen
        else s.cell x y,
      ends := fun y => if y = s.y then .hard else s.ends y, pending := false, armed := false }
  | .ech n => s.erase fun x y => y == s.y && decide (s.x ≤ x) && decide (x < s.x + count n)
  | .sgr attrs =>
    { s with pen := (if attrs.isEmpty then [Sgr.reset] else attrs).foldl Sgr.apply s.pen }
  | .decstbm t b =>
    if count t - 1 < min (if b = 0 then s.rows else b) s.rows - 1 then
      { s with
          top := count t - 1, bot := min (if b = 0 then s.rows else b) s.rows - 1 }.home
    else s
  | .decsc => { s with saved := s.cursor }
  | .decrc => s.restore
  | .ri => s.reverseIndex
  | .set .cursor on => { s with modes := { s.modes with cursorVisible := on } }
  | .set .wrap on => { s with modes := { s.modes with wrap := on } }
  | .set .paste on => { s with modes := { s.modes with bracketedPaste := on } }
  | .set .sync on => { s with modes := { s.modes with synchronized := on } }
  | .set .alt on => if on then s.enterAlt else s.leaveAlt
  | .set .altScreen on => if on then s.toAlt else s.toMain
  | .set .altScreenClear on => if on then s.toAlt else s.leaveAltClear
  | .set .keys on => { s with modes := { s.modes with appCursor := on } }
  | .set .reverse on => { s with modes := { s.modes with reverseVideo := on } }
  | .set .origin on => { s with modes := { s.modes with origin := on } }.home
  | .set .blink on => { s with modes := { s.modes with cursorBlink := on } }
  | .set .focus on => { s with modes := { s.modes with focusEvents := on } }
  | .set (.mouse n) on => { s with modes := { s.modes with mouse := if on then n else 0 } }
  | .set (.encoding e) on =>
    { s with
      modes :=
        { s.modes with
          mouseEncoding :=
            if on then e else if s.modes.mouseEncoding = e then .none else s.modes.mouseEncoding } }
  | .title _ text => { s with title := text }
  | .rep n =>
    match s.last with
    | some c => Nat.repeat (fun t => t.print c) (min (count n) (s.cols * s.rows)) s
    | none => s
  | .decstr =>
    { s with
      pen := {},
      modes :=
        { s.modes with
          wrap := true, origin := false, insert := false, cursorVisible := true, appCursor := false,
          appKeypad := false, cursorShape := 0, cursorBlink := false },
      top := 0, bot := s.rows - 1, saved := {}, g0 := false, g1 := false, so := false }
  | .ris =>
    { cols := s.cols, rows := s.rows, cell := fun _ _ => {}, x := 0, y := 0, pending := false,
      pen := {}, modes := {}, top := 0, bot := s.rows - 1, tabs := fun i => i % 8 == 0 && i != 0,
      saved := {}, main := none, title := s.title, bell := s.bell, slots := {}, cap := s.cap,
      history := [] }
  | .designate g1 graphics => if g1 then { s with g1 := graphics } else { s with g0 := graphics }
  | .shift out => { s with so := out }
  | .scosc ps => if ps = [] then { s with saved := s.cursor } else s
  | .scorc _ => s.restore
  | .underlineStyle k =>
    { s with
      pen :=
        if k = 0 then
          { s.pen with
            underline := false, doubleUnderline := false }
        else
          if k = 2 then
            { s.pen with
              underline := false, doubleUnderline := true }
          else
            if k ≤ 5 then
              { s.pen with
                underline := true, doubleUnderline := false }
            else s.pen }
  | .sub => s.print '\u2426'
  | .format c => s.attach c
  | .keypad on => { s with modes := { s.modes with appKeypad := on } }
  | .shape k =>
    { s with
      modes :=
        { s.modes with
          cursorShape := k, cursorBlink := k.val == 0 || k.val % 2 == 1 } }
  | .save ns => { s with slots := ns.foldl (saveSlot s.modes) s.slots }

@[expose]
def Seq.apply (s : Screen) : Seq → Screen
  | .print c => s.print c
  | q => { Seq.act s q with last := none }

@[expose]
def Reads {V : Type} (colCount rowCount : V → Nat) (getRow : V → Nat → Row) (rowEnd : V → Nat → End)
    (cursorPos : V → Nat × Nat) (getPen : V → Pen) (getModes : V → Modes) (getSlots : V → Slots)
    (stick : V → Sticky) (windowTitle : V → String) (repeats : V → Option Char)
    (scrollback : V → List Row) (historyEnds : V → List End) (savedCursor : V → Saved)
    (stashedCursor : V → Option Saved) (cap : Nat) (v : V) (s : Screen) : Prop :=
  s.cols = colCount v ∧
    s.rows = rowCount v ∧
    (∀ y < s.rows, ∀ x < s.cols, s.cell x y = (getRow v y).getD x default) ∧
    s.x = (cursorPos v).1 ∧
    s.y = (cursorPos v).2 ∧
    s.pen = getPen v ∧
    s.modes = getModes v ∧
    s.top = (stick v).top ∧
    s.bot = (stick v).bot ∧
    s.main.isSome = (stick v).alt ∧
    s.title = windowTitle v ∧
    s.last = repeats v ∧
    s.g0 = (stick v).g0 ∧
    s.g1 = (stick v).g1 ∧
    s.so = (stick v).so ∧
    s.slots = getSlots v ∧
    (∀ y < s.rows, s.ends y = rowEnd v y) ∧
    s.history.map Prod.fst = scrollback v ∧
    s.history.map Prod.snd = historyEnds v ∧
    s.cap = cap ∧ s.saved = savedCursor v ∧ s.main.map (·.2.2) = stashedCursor v

@[expose]
def Same (a b : Screen) : Prop :=
  a.cols = b.cols ∧
    a.rows = b.rows ∧
    (∀ y < a.rows, ∀ x < a.cols, a.cell x y = b.cell x y) ∧
    a.x = b.x ∧
    a.y = b.y ∧
    a.pending = b.pending ∧
    a.pen = b.pen ∧
    a.modes = b.modes ∧
    a.top = b.top ∧
    a.bot = b.bot ∧
    (∀ x < a.cols, a.tabs x = b.tabs x) ∧
    a.saved = b.saved ∧
    (∀ g e c,
      a.main = some (g, e, c) →
        ∃ g' e',
          b.main = some (g', e', c) ∧
            (∀ y < a.rows, ∀ x < a.cols, g x y = g' x y) ∧ ∀ y < a.rows, e y = e' y) ∧
    (a.main = none → b.main = none) ∧
    a.title = b.title ∧
    a.bell = b.bell ∧
    a.last = b.last ∧
    a.g0 = b.g0 ∧
    a.g1 = b.g1 ∧
    a.so = b.so ∧
    a.slots = b.slots ∧
    (∀ y < a.rows, ∀ x < a.cols, a.altCell x y = b.altCell x y) ∧
    a.altSaved = b.altSaved ∧
    (∀ y < a.rows, a.ends y = b.ends y) ∧
    (∀ y < a.rows, a.altEnds y = b.altEnds y) ∧
    a.cap = b.cap ∧ a.history = b.history ∧ a.armed = b.armed

@[expose]
def Plain {V : Type} (colCount rowCount : V → Nat) (getRow : V → Nat → Row) (getModes : V → Modes)
    (repeats : V → Option Char) (v : V) (s : Seq) : Prop :=
  (∀ y < rowCount v, ∀ x < colCount v, ((getRow v y).getD x default).width = 1) ∧
    (getModes v).insert = false ∧
    ((∀ c, repeats v = some c → Render.Printable c ∧ width c = 1) ∨ ∀ n, s ≠ .rep n)

@[expose]
def shadowOf (c : Cell) : Cell := { width := 0, pen := c.pen }

@[expose]
def WrapsEarly {V : Type} (colCount : V → Nat) (getRow : V → Nat → Row) (rowEnd : V → Nat → End)
    (stick : V → Sticky) (g : Cell) (y : Nat) (v u : V) : Prop :=
  let left := if y = (stick v).bot then y - 1 else y
  let next := if y = (stick v).bot then y else y + 1
  rowEnd u left = .padded ∧
    (getRow u left).getD (colCount v - 1) default = blank g.pen ∧
    (getRow u next).getD 0 default = g ∧ (getRow u next).getD 1 default = shadowOf g

@[expose]
def loadedEnd (row next : Row) : End → End
  | .soft => if row.size = next.size then .soft else .hard
  | .padded =>
    if row.size = next.size then if Ref.padsBefore row next then .padded else .soft else .hard
  | .hard => .hard

@[expose]
def loadedEnds : List (Row × End) → List (Row × End)
  | [] => []
  | [(row, _)] => [(row, .hard)]
  | (row, e) :: next :: rest => (row, loadedEnd row next.1 e) :: loadedEnds (next :: rest)

namespace Screen

@[expose]
def half (s : Screen) (x y : Nat) : Bool :=
  (s.cell x y).width == 2 && (decide (s.cols ≤ x + 1) || (s.cell (x + 1) y).width != 0) ||
    (s.cell x y).width == 0 && (x == 0 || (s.cell (x - 1) y).width != 2)

@[expose]
def mend (s : Screen) (y : Nat) : Screen :=
  { s with
    cell := fun x y' =>
      if y' = y ∧ x < s.cols then
        if s.half x y then blank (s.cell x y).pen
        else if (s.cell x y).width = 0 then shadowOf (s.cell (x - 1) y) else s.cell x y
      else s.cell x y' }

@[expose]
def unpadAbove (s : Screen) (y : Nat) : Screen :=
  if y = 0 then
    if s.main.isNone && s.history.getLast?.all (fun p => !padsBefore p.1 (s.rowOf 0)) then
      { s with history := unpadNewest s.history }
    else s
  else
    if padsBefore (s.rowOf (y - 1)) (s.rowOf y) then s
    else s.setEnd (y - 1) (unpadded (s.ends (y - 1)))

@[expose]
def shift (s : Screen) (n : Nat) : Screen :=
  ({ s with cell := fun x y => if y = s.y ∧ s.x + n ≤ x then s.cell (x - n) y else s.cell x y } :
        Screen).mend
    s.y

@[expose]
def wrapEarly (s : Screen) (p : Pen) : Screen :=
  (((s.put s.x s.y (blank p)).mend s.y).unpadAbove s.y).wrapEnding .padded

@[expose]
def lay (s : Screen) (g : Cell) : Screen :=
  let s :=
    if g.width = 2 ∧ s.cols ≤ s.x + 1 then s.put s.x s.y { base := ' ', pen := g.pen }
    else if g.width = 2 then (s.put s.x s.y g).put (s.x + 1) s.y (shadowOf g) else s.put s.x s.y g
  let s := s.mend s.y
  let s := if s.cols ≤ s.x + g.width ∧ s.ends s.y = .padded then s.setEnd s.y .soft else s
  let s :=
    if s.cols ≤ s.x + g.width then
      { s with
        x := s.cols - 1, pending := true, armed := s.modes.wrap || s.armed }
    else
      { s with
        x := s.x + g.width, pending := false, armed := false }
  s.unpadAbove s.y

@[expose]
def place (s : Screen) (g : Cell) : Screen :=
  let s := if s.armed ∧ s.modes.wrap then s.wrapEnding .soft else { s with pending := false }
  let s :=
    if g.width = 2 ∧ 2 ≤ s.cols ∧ s.cols ≤ s.x + 1 ∧ s.modes.wrap then s.wrapEarly g.pen else s
  let s :=
    if s.modes.insert then
      let s := s.shift g.width
      if s.ends s.y = .padded then s.setEnd s.y .soft else s
    else s
  s.lay g

@[expose]
def target (s : Screen) : Nat :=
  let x := if s.pending then s.x else s.x - 1
  if (s.cell x s.y).width = 0 ∧ x ≠ 0 then x - 1 else x

@[expose]
def join (s : Screen) (t : Nat) (m : Char) : Screen :=
  let s := (s.put t s.y { s.cell t s.y with marks := (s.cell t s.y).marks ++ [m] }).mend s.y
  if s.cols ≤ t + 1 ∧ s.ends s.y = .padded then s.setEnd s.y .soft else s

@[expose]
def widen (s : Screen) (t : Nat) (g : Cell) : Screen :=
  if t + 1 < s.cols then { s with x := t }.lay { g with width := 2 }
  else
    if 2 ≤ s.cols ∧ s.modes.wrap then ({ s with x := t }.wrapEarly g.pen).lay { g with width := 2 }
    else s

@[expose]
def type (s : Screen) (c : Char) : Screen :=
  let drawn := if (s.so && s.g1) || (!s.so && s.g0) then decGraphic c else c
  let t := s.target
  let g := s.cell t s.y
  if
      width drawn = 0 ∨
        regional drawn = true ∧
          (s.pending = true ∨ s.x ≠ 0) ∧ regional g.base = true ∧ g.marks = [] then
    let s : Screen := { s with last := if Format drawn then none else s.last }
    if 8 ≤ g.marks.length then s
    else
      if g.width = 1 ∧ glyphWidth g.base (g.marks ++ [drawn]) = 2 then
        s.widen t { g with marks := g.marks ++ [drawn] }
      else s.join t drawn
  else { s.place { base := drawn, width := width drawn, pen := s.pen } with last := some c }

end Screen

structure Typing where
  columns : Nat
  base : Char
  marks : List Char
  width : Nat
  deriving Repr, DecidableEq

@[expose]
def Typing.start : Typing := { columns := 0, base := ' ', marks := [], width := 1 }

@[expose]
def Typing.joins (t : Typing) (c : Char) : Bool :=
  Ref.width c == 0 || regional c && regional t.base && t.marks.isEmpty

@[expose]
def Typing.type (t : Typing) (c : Char) : Typing :=
  if t.joins c then
    if 8 ≤ t.marks.length then t
    else
      if t.width = 1 ∧ glyphWidth t.base (t.marks ++ [c]) = 2 then
        { t with
          columns := t.columns + 1, marks := t.marks ++ [c], width := 2 }
      else { t with marks := t.marks ++ [c] }
  else { columns := t.columns + Ref.width c, base := c, marks := [], width := Ref.width c }

@[expose]
def columns (text : List Char) : Nat := (text.foldl Typing.type Typing.start).columns

@[expose]
def Typing.begins : Typing → List Char → List Bool
  | _, [] => []
  | t, c :: cs => (!t.joins c) :: Typing.begins (t.type c) cs

@[expose]
def cuts (text : List Char) (n : Nat) : Bool := n == 0 || (Typing.start.begins text).getD n true

@[expose]
def glyphsWithin (size : Char → Nat) (room : Nat) (text : List Char) : List Char :=
  text.take
    (((List.range (text.length + 1)).filter fun n =>
          decide (((text.take n).map size).sum ≤ room) && cuts text n).foldl
      max 0)

inductive Unpad where
  | print (y x : Nat) (c : Char)
  | insert (y x : Nat) (c : Char)
  | el (y x : Nat) (m : Fin 3)
  | ed (y x : Nat)
  | ech (y x n : Nat)
  | ich (y x n : Nat)
  | dch (y x n : Nat)
  | il (y n : Nat)
  | dl (y n : Nat)
  | clear
  | su (below : Bool) (n : Nat)
  | ind (below : Bool)
  | lf (below : Bool)
  | nel (below : Bool)
  | sd (n : Nat)
  | ri

@[expose]
def Unpad.next (s : Sticky) : Unpad → Nat
  | .print y _ _ | .insert y _ _ | .el y _ _ | .ed y _ | .ech y _ _ | .ich y _ _ | .dch y _ _ |
    .il y _ | .dl y _ => y
  | .clear => 0
  | .su b _ | .ind b | .lf b | .nel b => if b then s.bot + 1 else s.top
  | .sd _ | .ri => s.top

@[expose]
def Unpad.rise : Unpad → Nat
  | .su true n => count n
  | .ind true | .lf true | .nel true => 1
  | _ => 0

@[expose]
def Unpad.bytes (s : Sticky) : Unpad → List UInt8
  | .print y x c => Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.print c)
  | .insert y x c =>
    csi [4] 0x68 ++ Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.print c) ++ csi [4] 0x6C
  | .el y x m => Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.el m)
  | .ed y x => Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.ed 0)
  | .ech y x n => Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.ech n)
  | .ich y x n => Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.ich n)
  | .dch y x n => Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.dch n)
  | .il y n => Seq.bytes (.cup (y + 1) 1) ++ Seq.bytes (.il n)
  | .dl y n => Seq.bytes (.cup (y + 1) 1) ++ Seq.bytes (.dl n)
  | .clear => Seq.bytes (.ed 2)
  | .su _ n => Seq.bytes (.su n)
  | .ind _ => Seq.bytes (.cup (s.bot + 1) 1) ++ Seq.bytes .ind
  | .lf _ => Seq.bytes (.cup (s.bot + 1) 1) ++ Seq.bytes .lf
  | .nel _ => Seq.bytes (.cup (s.bot + 1) 1) ++ Seq.bytes .nel
  | .sd n => Seq.bytes (.sd n)
  | .ri => Seq.bytes (.cup (s.top + 1) 1) ++ Seq.bytes .ri

@[expose]
def Unpad.Fits (cols rows : Nat) (s : Sticky) : Unpad → Prop
  | .print y x c | .insert y x c =>
    y < rows ∧ Render.Printable c ∧ (width c = 1 ∧ x ≤ 1 ∨ width c = 2 ∧ x = 1 ∧ 3 ≤ cols)
  | .el y x _ | .ed y x | .ech y x _ | .ich y x _ | .dch y x _ => y < rows ∧ x ≤ 1
  | .il y _ | .dl y _ => s.top ≤ y ∧ y ≤ s.bot
  | .clear | .sd _ | .ri => True
  | .su b n => if b then s.top + count n ≤ s.bot ∧ s.bot + 1 < rows else 0 < s.top
  | .ind b | .lf b | .nel b => if b then s.top < s.bot ∧ s.bot + 1 < rows else 0 < s.top

@[expose]
def Unpad.Padded {V : Type} (colCount rowCount : V → Nat) (rowEnd : V → Nat → End)
    (historyEnds : V → List End) (getModes : V → Modes) (stick : V → Sticky) (k : Unpad) (v : V) :
    Prop :=
  (getModes v).origin = false ∧
    k.Fits (colCount v) (rowCount v) (stick v) ∧
    if k.next (stick v) = 0 then (stick v).alt = false ∧ (historyEnds v).getLast? = some .padded
    else rowEnd v (k.next (stick v) - 1) = .padded

@[expose]
def Unpad.Unpadded {V : Type} (getRow : V → Nat → Row) (rowEnd : V → Nat → End)
    (historyEnds : V → List End) (stick : V → Sticky) (k : Unpad) (v u : V) : Prop :=
  if k.next (stick v) = 0 then
    (historyEnds u).getLast? = some .soft ∨
      (historyEnds u).getLast? = some .padded ∧ ((getRow u 0).getD 0 default).width = 2
  else
    rowEnd u (k.next (stick v) - 1 - k.rise) = .soft ∨
      rowEnd u (k.next (stick v) - 1 - k.rise) = .padded ∧
        ((getRow u (k.next (stick v) - k.rise)).getD 0 default).width = 2

@[expose]
def Unpad.Softens {V : Type} (rowEnd : V → Nat → End) (historyEnds : V → List End)
    (stick : V → Sticky) (k : Unpad) (v u : V) : Prop :=
  if k.next (stick v) = 0 then (historyEnds u).getLast? = some .soft
  else rowEnd u (k.next (stick v) - 1 - k.rise) = .soft

@[expose]
def Unpad.like : Unpad → Unpad → Bool
  | .print _ _ c, .print _ _ d | .insert _ _ c, .insert _ _ d => (width c == 2) == (width d == 2)
  | .el _ _ m, .el _ _ n => m == n
  | .ed .., .ed .. | .ech .., .ech .. | .ich .., .ich .. | .dch .., .dch .. | .il .., .il .. |
    .dl .., .dl .. | .clear, .clear | .sd _, .sd _ | .ri, .ri => true
  | .su b _, .su c _ | .ind b, .ind c | .lf b, .lf c | .nel b, .nel c => b == c
  | _, _ => false

@[expose]
def Tracking (p : Nat) : Prop := p = 0 ∨ p = 9 ∨ p = 1000 ∨ p = 1002 ∨ p = 1003

@[expose]
def titleStop (c : Char) : Bool := c == '\x07' || c == '\x1B' || c == '\x18' || c == '\x1A'

@[expose]
def Titled (t : String) : Prop := t.utf8ByteSize ≤ titleCap ∧ ∀ c ∈ t.toList, titleStop c = false

@[expose]
def titleCut (text : List Char) : List Char := glyphsWithin Char.utf8Size titleCap text

@[expose]
def titleText (bs : List UInt8) : Option (List Char) :=
  (if bs.length < titleCap + 4 then [0] else [0, 1, 2, 3]).findSome? fun cut =>
    (String.fromUTF8? ⟨(bs.take (bs.length - cut)).toArray⟩).map String.toList

@[expose]
def mouseOff : List Seq := [9, 1000, 1001, 1002, 1003].map fun n => .set (.mouse n) false

@[expose]
def encodingOff : List Seq :=
  [Encoding.utf8, .sgr, .urxvt, .pixels].map fun e => .set (.encoding e) false

@[expose]
def mouseTo (p : Nat) : List Seq :=
  mouseOff ++ if p = 9 ∨ p = 1000 ∨ p = 1002 ∨ p = 1003 then [.set (.mouse p) true] else []

@[expose]
def encodingTo (e : Encoding) : List Seq :=
  encodingOff ++ if e = .none then [] else [.set (.encoding e) true]

inductive Kept where
  | sixel (data : List UInt8)
  | apc (data : List UInt8)
  | hyperlink (params uri : List UInt8)

@[expose]
def Kept.bytes : Kept → List UInt8
  | .sixel d => [0x1B, 0x50, 0x71] ++ d ++ [0x1B, 0x5C]
  | .apc d => [0x1B, 0x5F] ++ d ++ [0x1B, 0x5C]
  | .hyperlink p u => [0x1B, 0x5D, 0x38, 0x3B] ++ p ++ [0x3B] ++ u ++ [0x07]

@[expose]
def Kept.Ok : Kept → Prop
  | .sixel d | .apc d => ∀ b ∈ d, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A
  | .hyperlink p u => ∀ b ∈ p ++ u, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A

@[expose]
def isMark (m : Char) : Bool := decide (Render.Printable m) && width m == 0

@[expose]
def keptMarks (base : Char) : List Char → List Char
  | m :: rest =>
    if regional base && regional m then (m :: rest.filter isMark).take 8
    else ((m :: rest).filter isMark).take 8
  | [] => []

end Ref

@[expose]
def ended : List Row → List End → List (Row × End)
  | [], _ => []
  | row :: rows, [] => (row, .hard) :: ended rows []
  | row :: rows, e :: es => (row, e) :: ended rows es

@[expose]
def trimBlanks (cells : List Cell) : List Cell := (cells.reverse.dropWhile (· == default)).reverse

@[expose]
def linesOf (keep : Bool) : Option (List Cell) → List (Row × End) → List (List Cell)
  | none, [] => []
  | some acc, [] => [if keep then acc else trimBlanks acc]
  | acc, (row, .soft) :: rest => linesOf keep (some (acc.getD [] ++ row.toList)) rest
  | acc, (row, .padded) :: rest => linesOf keep (some (acc.getD [] ++ row.toList.dropLast)) rest
  | acc, (row, .hard) :: rest => trimBlanks (acc.getD [] ++ row.toList) :: linesOf keep none rest

@[expose]
def lines (rows : List (Row × End)) : List (List Cell) := linesOf false none rows

structure LinePrint where
  done : List (Row × End)
  row : Row
  x : Nat
  pending : Bool

@[expose]
def LinePrint.start (cols : Nat) : LinePrint :=
  { done := [], row := Array.replicate cols default, x := 0, pending := false }

@[expose]
def LinePrint.next (cols : Nat) (s : LinePrint) (row : Row) (e : End) : LinePrint :=
  { done := s.done ++ [(row, e)], row := Array.replicate cols default, x := 0, pending := false }

@[expose]
def LinePrint.print (cols : Nat) (s : LinePrint) (c : Cell) : LinePrint :=
  if c.width = 0 then s
  else
    let s := if s.pending then s.next cols s.row .soft else s
    let s :=
      if c.width = 2 ∧ 2 ≤ cols ∧ cols ≤ s.x + 1 then
        s.next cols (s.row.setIfInBounds s.x (Ref.blank c.pen)) .padded
      else s
    let row :=
      if c.width = 2 ∧ cols ≤ s.x + 1 then
        s.row.setIfInBounds s.x
          { c with
            base := ' ', marks := (Ref.keptMarks ' ' c.marks).filter (· != '\uFE0F'), width := 1 }
      else
        if c.width = 2 then
          (s.row.setIfInBounds s.x c).setIfInBounds (s.x + 1) { width := 0, pen := c.pen }
        else s.row.setIfInBounds s.x c
    if cols ≤ s.x + c.width then
      { s with
        row := row, x := cols - 1, pending := true }
    else
      { s with
        row := row, x := s.x + c.width, pending := false }

@[expose]
def LinePrint.close (cols : Nat) (e : End) (pad : Pen) (s : LinePrint) : List (Row × End) :=
  if e ≠ .hard ∧ s.pending then s.done ++ [(s.row, .soft)]
  else
    if e ≠ .hard ∧ 2 ≤ cols ∧ s.x + 1 = cols then
      s.done ++ [(s.row.setIfInBounds s.x (Ref.blank pad), .padded)]
    else s.done ++ [(s.row, .hard)]

@[expose]
def wrapLine (cols : Nat) (e : End) (pad : Pen) (line : List Cell) : List (Row × End) :=
  (line.foldl (LinePrint.print cols) (LinePrint.start cols)).close cols e pad

namespace Ref

@[expose]
def glyphOf (c : Cell) : Cell :=
  if Render.Printable c.base ∧ width c.base ≠ 0 then
    { base := c.base, marks := keptMarks c.base c.marks,
      width := glyphWidth c.base (keptMarks c.base c.marks), pen := c.pen }
  else { pen := c.pen }

@[expose]
def paired : List Cell → List Cell
  | a :: b :: rest =>
    if regional a.base && a.marks.isEmpty && regional b.base then
      { a with marks := keptMarks a.base (b.base :: b.marks) } :: paired rest
    else a :: paired (b :: rest)
  | l => l

@[expose]
def glyphsOf (cells : List Cell) : List Cell :=
  paired ((cells.filter fun c => c.width != 0).map glyphOf)

@[expose]
def glyphs (row : Row) : List Cell := glyphsOf row.toList

@[expose]
def placeFrom (n : Nat) : Nat → List Cell → List Cell
  | x, [] => List.replicate (n - x) {}
  | x, g :: rest =>
    if x + g.width ≤ n then
      (if g.width = 2 then [g, shadowOf g] else [g]) ++ placeFrom n (x + g.width) rest
    else List.replicate (n - x) (blank g.pen)

@[expose]
def laid (row : Row) : Bool :=
  (List.range row.size).all fun x =>
    let c := row.getD x default
    if c.width = 0 then
      x != 0 && (row.getD (x - 1) default).width == 2 &&
        decide (c = shadowOf (row.getD (x - 1) default))
    else
      decide (c = glyphOf c) &&
        (c.width != 2 || decide (x + 1 < row.size) && (row.getD (x + 1) default).width == 0)

@[expose]
def pends {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat) (cursorPos : V → Nat × Nat)
    (getRow : V → Nat → Row) (v : V) : Bool :=
  let x := (cursorPos v).1
  let y := (cursorPos v).2
  let c := if ((getRow v y).getD x default).base = 'A' then 'B' else 'A'
  let w := feed v (Seq.bytes (.set .wrap true) ++ csi [4] 0x6C ++ Seq.bytes (.print c))
  x + 1 == colCount v && ((getRow w y).getD x default).base != c

@[expose]
def clipped (row : Row) (e : End) : Row × End :=
  if laid row then (row, e) else ((placeFrom row.size 0 (glyphs row)).toArray, .hard)

@[expose]
def altRelaid (rows : List (Row × End)) : List (Row × End) :=
  loadedEnds (rows.map fun r => clipped r.1 r.2)

@[expose]
def clippedAt (row : Row) (x : Nat) (pending : Bool) : Nat × Bool :=
  let before := glyphs (row.extract 0 x)
  let through := glyphs (row.extract 0 (x + 1))
  let col :=
    min (row.size - 1)
      (if through.length = before.length then (through.map Cell.width).sum - 1
      else (before.map Cell.width).sum)
  if laid row then (x, pending) else (col, pending && col + 1 == row.size)

@[expose]
def runsOf : List (Row × End) → List (Row × End) → List (List (Row × End))
  | acc, [] => if acc.isEmpty then [] else [acc]
  | acc, r :: rest =>
    if r.2 = .hard then (acc ++ [r]) :: runsOf [] rest else runsOf (acc ++ [r]) rest

@[expose]
def runs (rows : List (Row × End)) : List (List (Row × End)) := runsOf [] rows

@[expose]
def runWidth (run : List (Row × End)) : Nat := (run.getLast?.map fun r => r.1.size).getD 0

@[expose]
def relaidRun (least : Nat) (run : List (Row × End)) : List (Row × End) :=
  if run.all fun r => laid r.1 then run
  else
    wrapLine (max least (runWidth run)) .hard default (glyphsOf (lines run).flatten) ++
      List.replicate
        (run.length -
          (wrapLine (max least (runWidth run)) .hard default (glyphsOf (lines run).flatten)).length)
        (Array.replicate (max least (runWidth run)) default, End.hard)

@[expose]
def relay (least : Nat) (rows : List (Row × End)) : List (Row × End) :=
  (runs (loadedEnds rows)).flatMap (relaidRun least)

@[expose]
def mainShown (least : Nat) (H S : List (Row × End)) : List (Row × End) :=
  newest S.length (relay least (H ++ S))

@[expose]
def mainKept (cap least : Nat) (H S : List (Row × End)) : List (Row × End) :=
  newest cap ((relay least (H ++ S)).take ((relay least (H ++ S)).length - S.length))

@[expose]
def printed (cols : Nat) (cells : List Cell) : LinePrint :=
  (glyphsOf cells).foldl (LinePrint.print cols) (LinePrint.start cols)

@[expose]
def wrappedAt (cols : Nat) (text : List Cell) (o : Nat) (pending : Bool) : Nat × Nat × Bool :=
  if o < text.length then
    let s := printed cols (text.take (o + 1))
    let g := glyphsOf (text.take (o + 1))
    let w := if (g.getLast?.map Cell.width) = some 2 ∧ 2 ≤ cols then 2 else 1
    let second := if g.length = (glyphsOf (text.take o)).length then 1 else 0
    if pending then (s.done.length, s.x, s.pending)
    else (s.done.length, min (cols - 1) ((if s.pending then cols else s.x) - w + second), false)
  else
    let s := printed cols text
    let b := o - text.length
    if s.pending ∨ cols ≤ s.x + b then (s.done.length, cols - 1, true)
    else (s.done.length, s.x + b, false)

@[expose]
def placeIn (least : Nat) : List (List (Row × End)) → Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | [], before, i, x, pending => (before + i, x, pending)
  | run :: rest, before, i, x, pending =>
    if i < run.length then
      if run.all fun r => laid r.1 then (before + i, x, pending)
      else
        let p :=
          wrappedAt (max least (runWidth run)) (lines run).flatten
            ((linesOf true none (run.take i)).flatten.length + x) pending
        (before + p.1, p.2)
    else placeIn least rest (before + (relaidRun least run).length) (i - run.length) x pending

@[expose]
def fitCursor (cols : Nat) (H S : List (Row × End)) (x y : Nat) (pending : Bool) :
    Nat × Nat × Bool :=
  let p := placeIn (min 2 cols) (runs (loadedEnds (H ++ S))) 0 (H.length + y) x pending
  (p.1 - ((relay (min 2 cols) (H ++ S)).length - S.length), p.2)

@[expose]
def screenOf {V : Type} (rowCount : V → Nat) (getRow : V → Nat → Row) (rowEnd : V → Nat → End)
    (v : V) : List (Row × End) := (List.range (rowCount v)).map fun y => (getRow v y, rowEnd v y)

@[expose]
def fitRows {V : Type} (colCount rowCount : V → Nat) (getRow : V → Nat → Row)
    (rowEnd : V → Nat → End) (scrollback : V → List Row) (historyEnds : V → List End)
    (stick : V → Sticky) (v : V) : List (Row × End) :=
  if (stick v).alt then altRelaid (screenOf rowCount getRow rowEnd v)
  else
    mainShown (min 2 (colCount v)) (ended (scrollback v) (historyEnds v))
      (screenOf rowCount getRow rowEnd v)

@[expose]
def region {V : Type} (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat) (v : V) : Nat × Nat :=
  ((cursorPos (feed v (Seq.bytes (.cup 1 1)))).2, (cursorPos (feed v (Seq.bytes (.cup 1000 1)))).2)

@[expose]
def fitPlace {V : Type} (feed : V → List UInt8 → V) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Row) (rowEnd : V → Nat → End) (cursorPos : V → Nat × Nat)
    (cursorHolds : V → Bool) (scrollback : V → List Row) (historyEnds : V → List End)
    (stick : V → Sticky) (getModes : V → Modes) (v : V) : (Nat × Nat) × Bool :=
  let x := (cursorPos v).1
  let y := (cursorPos v).2
  let r := region feed cursorPos v
  let a := clippedAt (getRow v y) x (cursorHolds v)
  let m :=
    fitCursor (colCount v) (ended (scrollback v) (historyEnds v))
      (screenOf rowCount getRow rowEnd v) x y (cursorHolds v)
  if
      cursorHolds v && x + 1 != colCount v || decide (colCount v ≤ x) ||
        (getModes v).origin && !(decide (r.1 ≤ y) && decide (y ≤ r.2)) then
    ((x, y), cursorHolds v)
  else
    if (stick v).alt then ((a.1, y), a.2)
    else
      if (getModes v).origin then ((m.2.1, min (max m.1 r.1) r.2), m.2.2) else ((m.2.1, m.1), m.2.2)

@[expose]
def FitShows {V : Type} (cap : Nat) (colCount rowCount : V → Nat) (getRow : V → Nat → Row)
    (rowEnd : V → Nat → End) (scrollback : V → List Row) (historyEnds : V → List End)
    (stick : V → Sticky) (u w : V) : Prop :=
  colCount u = colCount w ∧
    rowCount u = rowCount w ∧
    stick u = stick w ∧
    (∀ y < rowCount w,
      (getRow u y, rowEnd u y) =
        (fitRows colCount rowCount getRow rowEnd scrollback historyEnds stick w).getD y
          (#[], .hard)) ∧
    ((stick w).alt = false →
      ended (scrollback u) (historyEnds u) =
        mainKept cap (min 2 (colCount w)) (ended (scrollback w) (historyEnds w))
          (screenOf rowCount getRow rowEnd w))

@[expose]
def glyphLines (rows : List (Row × End)) : List (List Cell) :=
  ((lines rows).map fun l => trimBlanks (glyphsOf l)).filter (· ≠ [])

end Ref

@[expose]
def Relayed {V : Type} (cap : Nat) (feed : V → List UInt8 → V) (fit : V → V)
    (colCount rowCount : V → Nat) (getRow : V → Nat → Row) (rowEnd : V → Nat → End)
    (cursorPos : V → Nat × Nat) (cursorHolds cursorWaits : V → Bool) (scrollback : V → List Row)
    (historyEnds : V → List End) (stick : V → Sticky) (getModes : V → Modes) (atBoundary : V → Bool)
    (v : V) : Prop :=
  let screens := fun (on : Bool) => Ref.Seq.bytes (.set .altScreen on)
  let restore := fun (on : Bool) => Ref.Seq.bytes (.set .altScreen on) ++ Ref.Seq.bytes .decrc
  let tab := fun (x : Nat) => Ref.Seq.bytes (.cha (x + 1)) ++ Ref.Seq.bytes .ht
  let text := fun (u : V) =>
    Ref.glyphLines
      (Ref.loadedEnds
        (ended (scrollback u) (historyEnds u) ++ Ref.screenOf rowCount getRow rowEnd u))
  let place :=
    Ref.fitPlace feed colCount rowCount getRow rowEnd cursorPos cursorHolds scrollback historyEnds
      stick getModes v
  Ref.FitShows cap colCount rowCount getRow rowEnd scrollback historyEnds stick (fit v) v ∧
    ((stick v).alt = false →
      2 ≤ colCount v →
      ((scrollback (fit v)).length < cap → text (fit v) = text v) ∧
        (text (fit v)).tail <:+ text v) ∧
    (cursorHolds v = true →
      (cursorPos v).1 + 1 ≠ colCount v →
      cursorPos (fit v) = cursorPos v ∧
        cursorHolds (fit v) = true ∧ cursorWaits (fit v) = cursorWaits v) ∧
    (atBoundary v = true →
      ((∀ y < rowCount v, (getRow v y).size = colCount v) →
          cursorPos (fit v) = place.1 ∧
            cursorHolds (fit v) = place.2 ∧
            cursorWaits (fit v) = (place.2 && (cursorWaits v || !cursorHolds v))) ∧
        (∀ on : Bool,
          Ref.FitShows cap colCount rowCount getRow rowEnd scrollback historyEnds stick
            (feed (fit v) (screens on)) (feed v (screens on))) ∧
        (∀ on : Bool,
          (getModes (feed v (restore on))).origin = false →
            cursorPos (feed (fit v) (restore on)) = cursorPos (fit (feed v (restore on))) ∧
              cursorHolds (feed (fit v) (restore on)) = cursorHolds (fit (feed v (restore on))) ∧
              cursorWaits (feed (fit v) (restore on)) = cursorWaits (fit (feed v (restore on)))) ∧
        ∀ x : Nat, (cursorPos (feed (fit v) (tab x))).1 = (cursorPos (feed v (tab x))).1)

@[expose]
def EndsInPad (cols : Nat) (row : Row) : Prop :=
  2 ≤ cols ∧ ∃ p, row.getD (cols - 1) default = Ref.blank p

@[expose]
def PadsBefore (rows : List (Row × End)) : Prop :=
  ∀ i,
    i + 1 < rows.length →
      (rows.getD i default).2 = .padded →
      Ref.padsBefore (rows.getD i default).1 (rows.getD (i + 1) default).1 = true

@[expose]
def PadsKept {V : Type} (colCount rowCount : V → Nat) (getRow : V → Nat → Row)
    (rowEnd : V → Nat → End) (scrollback : V → List Row) (historyEnds : V → List End)
    (stick : V → Sticky) (v : V) : Prop :=
  (∀ y, y < rowCount v → rowEnd v y = .padded → EndsInPad (colCount v) (getRow v y)) ∧
    (∀ row e,
      (row, e) ∈ (scrollback v).zip (historyEnds v) → e = .padded → EndsInPad row.size row) ∧
    PadsBefore ((List.range (rowCount v)).map fun y => (getRow v y, rowEnd v y)) ∧
    PadsBefore
      (ended (scrollback v) (historyEnds v) ++
        if (stick v).alt then []
        else (List.range (rowCount v)).map fun y => (getRow v y, rowEnd v y))

@[expose]
def RowFits (row : Row) : Prop := Ref.laid row = true

@[expose]
def CellsFit {V : Type} (rowCount : V → Nat) (getRow : V → Nat → Row) (scrollback : V → List Row)
    (v : V) : Prop := (∀ y < rowCount v, RowFits (getRow v y)) ∧ ∀ row ∈ scrollback v, RowFits row

@[expose]
def takenEnd (cols : Nat) (row : Row) (e : End) : End :=
  if
      e = .padded ∧
        ¬(2 ≤ cols ∧ row.getD (cols - 1) default = Ref.blank (row.getD (cols - 1) default).pen) then
    .hard
  else e

@[expose]
def hardenNewest (always taken : Bool) (cols : Nat) : List (Row × End) → List (Row × End)
  | [] => []
  | [(row, e)] => [(row, if always || (taken && row.size != cols) then End.hard else e)]
  | r :: rest => r :: hardenNewest always taken cols rest

@[expose]
def resizedHistory (cap cols : Nat) (same taken : Bool) (kept added : List (Row × End)) :
    List (Row × End) := newest cap (hardenNewest (!same) taken cols (kept ++ added))

@[expose]
def ResizedEnds {S : Type} (cap : Nat) (colCount rowCount : S → Nat) (getRow : S → Nat → Row)
    (cursorPos : S → Nat × Nat) (rowEnd : S → Nat → End) (scrollback : S → List Row)
    (historyEnds : S → List End) (stick : S → Sticky) (v u : S) : Prop :=
  let same := colCount u == colCount v
  let y := (cursorPos v).2
  let H := ended (scrollback v) (historyEnds v)
  let k := y + 1 - rowCount u
  let p := if (stick v).alt then 0 else min (rowCount u - rowCount v) H.length
  (∀ i < rowCount u,
      rowEnd u i =
        if !same || decide (rowCount u ≤ i + 1) then End.hard
        else
          if i < p then
            takenEnd (colCount u) (getRow u i) (H.getD (H.length - p + i) (#[], .hard)).2
          else if i - p + k < rowCount v then rowEnd v (i - p + k) else .hard) ∧
    ((stick v).alt = false →
      ended (scrollback u) (historyEnds u) =
        resizedHistory cap (colCount u) same (decide (0 < p)) (H.take (H.length - p))
          ((List.range k).map fun i => (getRow v i, rowEnd v i))) ∧
    ((stick v).alt = true →
      ∃ added : List (Row × End),
        ended (scrollback u) (historyEnds u) =
          resizedHistory cap (colCount u) same (decide (0 < min (rowCount u - rowCount v) H.length))
            (H.take (H.length - min (rowCount u - rowCount v) H.length)) added)

@[expose]
def Recounted {S : Type} (cap : Nat) (colCount rowCount : S → Nat) (cursorPos : S → Nat × Nat)
    (scrollback : S → List Row) (stick : S → Sticky) (atBoundary : S → Bool)
    (repeats : S → Option Char) (feed : S → List UInt8 → S) (resize : S → Nat → Nat → S)
    (quiesce : S → S) (pushes takes erases : S → Nat) (v : S) : Prop :=
  (∀ bytes, takes (feed v bytes) = takes v) ∧
    (atBoundary v = true →
      (∀ bytes,
          mayErase bytes = false →
            erases (feed v bytes) = erases v ∧
              ∃ added : List Row,
                scrollback (feed v bytes) = newest cap (scrollback v ++ added) ∧
                  pushes (feed v bytes) = pushes v + added.length ∧
                  (repLed bytes = false ∨ repeats v = none →
                    scrollback (feed v (Ref.eraseSaved ++ bytes)) = newest cap added)) ∧
        (∀ (c : Char) (n : Nat),
          repeats v = some c →
            n ≤ 65535 →
            scrollback (feed v (Ref.Seq.bytes (.rep n))) =
                scrollback (feed v (Ref.prints c (min (Ref.count n) (colCount v * rowCount v)))) ∧
              pushes (feed v (Ref.Seq.bytes (.rep n))) =
                pushes (feed v (Ref.prints c (min (Ref.count n) (colCount v * rowCount v))))) ∧
        erases (feed v [0x1B, 0x63]) = erases v + 1 ∧
        pushes (feed v [0x1B, 0x63]) = pushes v ∧
        erases (feed v Ref.eraseSaved) = erases v + 1 ∧ pushes (feed v Ref.eraseSaved) = pushes v) ∧
    (∀ cols rows,
      atBoundary (resize v cols rows) = atBoundary v ∧
        erases (resize v cols rows) = erases v ∧
        ((stick v).alt = false →
          takes (resize v cols rows) =
              takes v + min (rowCount (resize v cols rows) - rowCount v) (scrollback v).length ∧
            pushes (resize v cols rows) =
              pushes v + ((cursorPos v).2 + 1 - rowCount (resize v cols rows))) ∧
        ((stick v).alt = true →
          takes (resize v cols rows) =
              takes v + min (rowCount (resize v cols rows) - rowCount v) (scrollback v).length ∧
            ∃ added : List Row,
              scrollback (resize v cols rows) =
                  newest cap
                    ((scrollback v).take
                        ((scrollback v).length -
                          min (rowCount (resize v cols rows) - rowCount v) (scrollback v).length) ++
                      added) ∧
                pushes (resize v cols rows) = pushes v + added.length)) ∧
    pushes (quiesce v) = pushes v ∧ takes (quiesce v) = takes v ∧ erases (quiesce v) = erases v

end Terminal.Vt

namespace Terminal.Render

abbrev Bytes := List UInt8

@[expose]
def syncBegin : Bytes := [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x32, 0x36, 0x68]

@[expose]
def syncEnd : Bytes := [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x32, 0x36, 0x6C]

@[expose]
def syncAsk : Bytes := [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x32, 0x36, 0x24, 0x70]

@[expose]
def syncReset : Bytes := [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x32, 0x36, 0x3B, 0x32, 0x24, 0x79]

@[expose]
def rowLine (row : Vt.Row) : List Char :=
  ((row.toList.flatMap fun c =>
          if c.width == 0 then [] else scrub c.base :: c.marks.map scrub).reverse.dropWhile
      (· == ' ')).reverse

inductive Write where
  | title (text : List Char)
  | csi (priv : Bool) (params : List Nat) (inter : List UInt8) (final : UInt8)
  | esc (inter : List UInt8) (final : UInt8)
  | control (byte : UInt8)
  | unlink
  | colourReset (code : Nat)
  | marked (marker : UInt8) (params : List Nat) (final : UInt8)

@[expose]
def Write.bytes : Write → Bytes
  | .title text => [0x1B, 0x5D, 0x32, 0x3B] ++ text.flatMap String.utf8EncodeChar ++ [0x07]
  | .csi priv params inter final =>
    [0x1B, 0x5B] ++ (if priv then [0x3F] else []) ++ Vt.Ref.params params ++ inter ++ [final]
  | .esc inter final => 0x1B :: inter ++ [final]
  | .control byte => [byte]
  | .unlink => [0x1B, 0x5D, 0x38, 0x3B, 0x3B, 0x1B, 0x5C]
  | .colourReset code => [0x1B, 0x5D] ++ Vt.Ref.dec code ++ [0x1B, 0x5C]
  | .marked marker params final => [0x1B, 0x5B, marker] ++ Vt.Ref.params params ++ [final]

end Terminal.Render

namespace Terminal.Keys

@[expose]
def reset : Render.Write := .marked 0x3E [4] 0x6D

@[expose]
def pop : Render.Write := .marked 0x3C [99] 0x75

@[expose]
def quiet : List Render.Write := [reset, pop]

end Terminal.Keys

namespace Terminal.Render

@[expose]
def lead : List Write :=
  [.esc [] 0x5C, .csi true [69] [] 0x6C, .csi true [1049] [] 0x6C, .unlink, Keys.reset, Keys.pop]

@[expose]
def historyHead (rows : Nat) : List Write :=
  [.csi false [4] [] 0x6C, .csi true [6] [] 0x6C, .csi true [7] [] 0x68,
    .csi false [1, rows] [] 0x72, .esc [0x28] 0x42, .esc [0x29] 0x42, .control 0x0F,
    .csi false [0] [] 0x6D, .csi false [9999, 9999] [] 0x48, .csi false [1] [] 0x4A,
    .csi false [] [] 0x48, .csi false [3] [] 0x4A, .csi false [0] [] 0x6D, .csi false [] [] 0x48]

@[expose]
def written (row : Vt.Row) (e : Vt.End) : Vt.Row :=
  if e = .hard then (row.toList.reverse.dropWhile (· == Vt.Ref.blank {})).reverse.toArray else row

@[expose]
def historyLines (paint : Vt.Row → Vt.Pen → Bytes × Vt.Pen) :
    List (Vt.Row × Vt.End) → Vt.Pen → Bytes
  | [], _ => []
  | (row, e) :: rest, pen =>
    (paint (written row e) pen).1 ++
      (if (paint (written row e) pen).2.bg = .default then [] else [0x1B, 0x5B, 0x30, 0x6D]) ++
      [0x0D, 0x0A] ++
      historyLines paint rest
        (if (paint (written row e) pen).2.bg = .default then (paint (written row e) pen).2 else {})

@[expose]
def tabStops (width : Nat) : List Write :=
  (if width = 0 then []
    else
      .csi false [3] [] 0x67 ::
        ((List.range width).filter fun i => i % 8 == 0 && i != 0).flatMap fun i =>
          [.csi false [i + 1] [] 0x47, .esc [] 0x48]) ++
    [.csi true [5] [] 0x57]

@[expose]
def handback (width : Nat) : List Write :=
  [.esc [] 0x5C, .csi true [69] [] 0x6C, .csi true [1049] [] 0x68, .csi true [5] [] 0x57, Keys.pop,
      .csi true [1049] [] 0x6C, .unlink, .colourReset 104, .colourReset 110, .colourReset 111,
      .colourReset 112] ++
    tabStops width ++
    [.csi false [4] [] 0x6C, .csi true [12] [] 0x6C, .csi false [0] [0x20] 0x71,
      .csi false [7] [0x20] 0x71, .csi true [25] [] 0x68, .csi true [2004] [] 0x6C,
      .csi true [9] [] 0x6C, .csi true [1000] [] 0x6C, .csi true [1001] [] 0x6C,
      .csi true [1002] [] 0x6C, .csi true [1003] [] 0x6C, .csi true [1005] [] 0x6C,
      .csi true [1006] [] 0x6C, .csi true [1015] [] 0x6C, .csi true [1016] [] 0x6C,
      .csi true [1004] [] 0x6C, .csi true [1] [] 0x6C, .esc [] 0x3E, Keys.reset, Keys.pop,
      .csi true [5] [] 0x6C, .csi true [6] [] 0x6C, .csi true [7] [] 0x68, .csi true [2026] [] 0x6C,
      .csi false [] [] 0x72, .esc [0x28] 0x42, .esc [0x29] 0x42, .control 0x0F,
      .csi false [999, 1] [] 0x48, .csi false [0] [] 0x6D, .title []]

@[expose]
def leaveWrites (atBoundary : Bool) (width : Nat) : List Write :=
  (if atBoundary then [] else [.control 0x18]) ++ handback width

@[expose]
def inputOff : List Write :=
  [.csi true [9] [] 0x6C, .csi true [1000] [] 0x6C, .csi true [1001] [] 0x6C,
    .csi true [1002] [] 0x6C, .csi true [1003] [] 0x6C, .csi true [1005] [] 0x6C,
    .csi true [1006] [] 0x6C, .csi true [1015] [] 0x6C, .csi true [1016] [] 0x6C,
    .csi true [1004] [] 0x6C, .esc [] 0x3E]

@[expose]
def inputQuiet : List Write := inputOff ++ Keys.quiet

end Terminal.Render

namespace Terminal.Title

@[expose]
def cap : Nat := 500

@[expose]
def shown (title : String) : List Char :=
  Vt.Ref.glyphsWithin (fun _ => 1) cap (title.toList.map Render.scrub)

end Terminal.Title

namespace Terminal.Replay

inductive Emits {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) :
    P → Render.Bytes → Prop where
  | done {p : P} (h : next budget p = none) : Emits next budget p []
  |
  step {p q : P} {chunk rest : Render.Bytes} (h : next budget p = some (chunk, q))
    (bounded : chunk.length ≤ budget) (more : Emits next budget q rest) :
    Emits next budget p (chunk ++ rest)

end Terminal.Replay

namespace Terminal.Mediation

open Terminal.Render

abbrev ESC : UInt8 := 0x1B

@[expose]
def csiCap : Nat := 192

@[expose]
def oscCap : Nat := 256

@[expose]
def dcsCap : Nat := 2048

@[expose]
def holdCap : Nat := 65535

inductive Held where
  | title
  | data
  | control
  deriving Repr, DecidableEq, Inhabited

inductive Scan where
  | ground
  | lead (rev : Bytes)
  | esc
  | escInter (first : UInt8)
  | escDrop
  | csi (rev : Bytes)
  | csiLong
  | osc (rev : Bytes) (escSeen : Bool)
  | oscHeld (kind : Held) (rev : Bytes) (count : Nat) (escSeen : Bool)
  | oscPass (escSeen : Bool)
  | oscDrop (escSeen : Bool)
  | dcsHead (rev : Bytes)
  | dcs (kind : UInt8) (payloadRev : Bytes) (escSeen : Bool)
  | apcIntro
  | strPass (escSeen : Bool) (rang : Bool)
  | strDrop (sos : Bool) (escSeen : Bool)
  | c1 (inner : Scan)
  deriving Repr, DecidableEq, Inhabited

@[expose]
def Scan.held : Scan → Bytes
  | .lead _ => [0xEF, 0xBF, 0xBD]
  | .esc => [ESC]
  | .escInter first => [ESC, first]
  | .csi rev => rev.reverse
  | .osc rev _ => rev.reverse
  | .oscPass escSeen => if escSeen then [ESC] else []
  | .dcsHead rev => rev.reverse
  | .dcs kind payloadRev escSeen =>
    [ESC, 0x50, kind, 0x71] ++ payloadRev.reverse ++ (if escSeen then [ESC] else [])
  | .apcIntro => [ESC, 0x5F]
  | .strPass escSeen _ => if escSeen then [ESC] else []
  | .c1 inner => inner.held
  | .ground | .escDrop | .csiLong | .oscHeld .. | .oscDrop _ | .strDrop _ _ => []

@[expose]
def Scan.owed : Scan → Bytes
  | .strPass _ rang => if rang then [0x07] else []
  | .c1 inner => inner.owed
  | _ => []

@[expose]
def Scan.inside : Scan → Bool
  | .ground | .lead _ | .escDrop | .csiLong | .oscHeld .. | .oscDrop _ | .strDrop _ _ => false
  | .c1 inner => inner.inside
  | _ => true

@[expose]
def Scan.Bounded : Scan → Prop
  | .lead rev => rev.length ≤ 3
  | .csi rev => rev.length ≤ csiCap
  | .osc rev _ => rev.length ≤ oscCap
  | .oscHeld _ rev count _ => count = rev.length ∧ rev.length ≤ holdCap
  | .dcsHead rev => rev.length ≤ csiCap
  | .dcs kind payloadRev escSeen =>
    ([ESC, 0x50, kind, 0x71] ++ payloadRev.reverse ++ (if escSeen then [ESC] else [])).length ≤
      dcsCap
  | .c1 inner => inner.Bounded
  | _ => True

@[expose]
def Scan.capped : Scan → Scan
  | .lead rev => .lead (rev.take 3)
  | .csi rev => .csi (rev.take csiCap)
  | .osc rev escSeen => .osc (rev.take oscCap) escSeen
  | .oscHeld kind rev _ escSeen =>
    .oscHeld kind (rev.take holdCap) (rev.take holdCap).length escSeen
  | .dcsHead rev => .dcsHead (rev.take csiCap)
  | .dcs kind payloadRev escSeen =>
    .dcs kind (payloadRev.take (dcsCap - 4 - if escSeen then 1 else 0)) escSeen
  | .c1 (.c1 _) => .ground
  | .c1 inner => .c1 inner.capped
  | s => s

structure Cmdline where
  bytes : Bytes := []
  whole : Bool := true
  deriving Repr, DecidableEq

-- \cite{conemu}
inductive Progress where
  | normal
  | error
  | indeterminate
  | paused
  deriving Repr, DecidableEq, Inhabited

@[expose]
def Progress.underway : Progress → Bool
  | .normal | .indeterminate => true
  | .error | .paused => false

@[expose]
def progressOf : List UInt8 → Option (Option Progress)
  | 0x39 :: 0x3B :: 0x34 :: 0x3B :: state :: rest =>
    if rest.head?.all (· == 0x3B) then
      if state == 0x30 then some none
      else
        if state == 0x31 then some (some .normal)
        else
          if state == 0x32 then some (some .error)
          else
            if state == 0x33 then some (some .indeterminate)
            else if state == 0x34 then some (some .paused) else none
    else none
  | _ => none

-- \cite{semantic-prompts}
inductive Mark where
  | prompt
  | input
  | runs (cmdline : Cmdline)
  | finished (status : Option Nat)
  | declares (progress : Option Progress)
  deriving Repr, DecidableEq

inductive Stop where
  | semicolon
  | payloadEnd
  | broken

@[expose]
def hexDigit (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b - 0x30).toNat
  else
    if 0x41 ≤ b && b ≤ 0x46 then some (b - 0x37).toNat
    else if 0x61 ≤ b && b ≤ 0x66 then some (b - 0x57).toNat else none

@[expose]
def urlValue : Bytes → Bytes × Stop
  | [] => ([], .payloadEnd)
  | 0x3B :: _ => ([], .semicolon)
  | 0x25 :: high :: low :: rest =>
    match hexDigit high, hexDigit low with
    | some h, some l => ((UInt8.ofNat (16 * h + l)) :: (urlValue rest).1, (urlValue rest).2)
    | _, _ => ([], .broken)
  | 0x25 :: _ => ([], .broken)
  | b :: rest => (b :: (urlValue rest).1, (urlValue rest).2)

inductive Quoting where
  | bare
  | single
  | ansi

@[expose]
def ansiLetter : UInt8 → Option UInt8
  | 0x61 => some 0x07
  | 0x62 => some 0x08
  | 0x65 => some 0x1B
  | 0x45 => some 0x1B
  | 0x66 => some 0x0C
  | 0x6E => some 0x0A
  | 0x72 => some 0x0D
  | 0x74 => some 0x09
  | 0x76 => some 0x0B
  | 0x5C => some 0x5C
  | 0x27 => some 0x27
  | 0x22 => some 0x22
  | 0x3F => some 0x3F
  | _ => none

@[expose]
def octal (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x37

@[expose]
def unquotable (b : UInt8) : Bool :=
  b < 0x20 || b == 0x7F || [0x20, 0x22, 0x24, 0x26, 0x28, 0x29, 0x3C, 0x3E, 0x60, 0x7C].contains b

@[expose]
def wordValue : Quoting → Bytes → Bytes × Stop
  | .bare, [] => ([], .payloadEnd)
  | .bare, 0x3B :: _ => ([], .semicolon)
  | .bare, 0x5C :: b :: rest => (b :: (wordValue .bare rest).1, (wordValue .bare rest).2)
  | .bare, 0x24 :: 0x27 :: rest => wordValue .ansi rest
  | .bare, 0x27 :: rest => wordValue .single rest
  | .bare, b :: rest =>
    if b == 0x5C || unquotable b then ([], .broken)
    else (b :: (wordValue .bare rest).1, (wordValue .bare rest).2)
  | .single, [] => ([], .broken)
  | .single, 0x27 :: rest => wordValue .bare rest
  | .single, b :: rest => (b :: (wordValue .single rest).1, (wordValue .single rest).2)
  | .ansi, [] => ([], .broken)
  | .ansi, 0x27 :: rest => wordValue .bare rest
  | .ansi, 0x5C :: e :: rest =>
    match ansiLetter e with
    | some b => (b :: (wordValue .ansi rest).1, (wordValue .ansi rest).2)
    | none =>
      match rest with
      | d :: o :: tail =>
        if octal e && octal d && octal o then
          (UInt8.ofNat (64 * (e - 0x30).toNat + 8 * (d - 0x30).toNat + (o - 0x30).toNat) ::
              (wordValue .ansi tail).1,
            (wordValue .ansi tail).2)
        else ([], .broken)
      | _ => ([], .broken)
  | .ansi, [0x5C] => ([], .broken)
  | .ansi, b :: rest => (b :: (wordValue .ansi rest).1, (wordValue .ansi rest).2)

@[expose]
def cmdlineOfValue (whole : Bool) (value : Bytes × Stop) : Cmdline :=
  { bytes := value.1,
    whole :=
      match value.2 with
      | .semicolon => true
      | .payloadEnd => whole
      | .broken => false }

@[expose]
def urlParam : Bytes := [0x63, 0x6D, 0x64, 0x6C, 0x69, 0x6E, 0x65, 0x5F, 0x75, 0x72, 0x6C, 0x3D]

@[expose]
def quotedParam : Bytes := [0x63, 0x6D, 0x64, 0x6C, 0x69, 0x6E, 0x65, 0x3D]

@[expose]
def cmdlineOf (whole : Bool) : Bytes → Cmdline
  | [] => {}
  | 0x3B :: rest =>
    if urlParam.isPrefixOf rest then cmdlineOfValue whole (urlValue (rest.drop urlParam.length))
    else
      if quotedParam.isPrefixOf rest then
        cmdlineOfValue whole (wordValue .bare (rest.drop quotedParam.length))
      else cmdlineOf whole rest
  | _ :: rest => cmdlineOf whole rest

@[expose]
def digit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

@[expose]
def decimal (digits : Bytes) : Nat := digits.foldl (fun n d => 10 * n + (d - 0x30).toNat) 0

@[expose]
def statusOf : Bytes → Option Nat
  | 0x3B :: rest =>
    let field := rest.takeWhile (· != 0x3B)
    if !field.isEmpty && field.all digit then some (decimal field) else none
  | _ => none

@[expose]
def markOf (payload : Bytes) (whole : Bool) : Option Mark :=
  match payload with
  | 0x31 :: 0x33 :: 0x33 :: 0x3B :: letter :: params =>
    if params.head?.all (· == 0x3B) then
      if letter == 0x41 then some .prompt
      else
        if letter == 0x42 then some .input
        else
          if letter == 0x43 then some (.runs (cmdlineOf whole params))
          else if letter == 0x44 then some (.finished (statusOf params)) else none
    else none
  | _ => if whole then (progressOf payload).map .declares else none

end Terminal.Mediation

namespace Terminal.Mediation

-- \cite{conemu}
@[expose]
def subcommand (text : List UInt8) : Bool :=
  !(text.takeWhile fun b => 0x30 ≤ b && b ≤ 0x39).isEmpty &&
    (text.dropWhile fun b => 0x30 ≤ b && b ≤ 0x39).head? == some 0x3B

-- \cite{iterm2}
@[expose]
def noticeOf : List UInt8 → Option (List UInt8)
  | 0x39 :: 0x3B :: text => if subcommand text then none else some text
  | 0x37 :: 0x37 :: 0x37 :: 0x3B :: 0x6E :: 0x6F :: 0x74 :: 0x69 :: 0x66 :: 0x79 :: 0x3B :: rest =>
    let title := rest.takeWhile (· != 0x3B)
    let body := (rest.dropWhile (· != 0x3B)).drop 1
    some
      (if title.isEmpty then body
      else if body.isEmpty then title else title ++ [0x3A, 0x20] ++ body)
  | _ => none

structure Clip where
  selection : String
  data : String
  deriving DecidableEq, Repr

@[expose]
def formatEffector (b : UInt8) : Bool := 0x08 ≤ b && b ≤ 0x0D

@[expose]
def clipParts (rest : List UInt8) : List UInt8 × List UInt8 :=
  ((rest.filter (!formatEffector ·)).takeWhile (· != 0x3B),
    ((rest.filter (!formatEffector ·)).dropWhile (· != 0x3B)).drop 1)

@[expose]
def clipSets (p : List UInt8) : Bool :=
  match p with
  | 0x35 :: 0x32 :: 0x3B :: rest =>
    rest.contains 0x3B && rest.all fun b => 0x20 ≤ b && b < 0x7F && b != 0x3F || formatEffector b
  | _ => false

@[expose]
def clipBegins (p : List UInt8) : Bool :=
  match p with
  | 0x35 :: 0x32 :: 0x3B :: rest =>
    rest.all fun b => 0x20 ≤ b && b < 0x7F && b != 0x3F || formatEffector b
  | _ => false

@[expose]
def shownPayload (p : List UInt8) : List UInt8 :=
  if clipSets p then p.filter (!formatEffector ·) else p

@[expose]
def clipOf (p : List UInt8) (size : Nat) : Option (Option Clip) :=
  if size ≤ holdCap + 1 then
    if clipSets p then
      some
        (some
          { selection := String.ofList ((clipParts (p.drop 3)).1.map fun b => Char.ofNat b.toNat),
            data := String.ofList ((clipParts (p.drop 3)).2.map fun b => Char.ofNat b.toNat) })
    else none
  else if clipBegins (p.take (oscCap - 2)) then some none else none

structure Result (V : Type) where
  vt : V
  scan : Scan
  visible : Render.Bytes
  replies : Render.Bytes
  asks : Bool := false
  notice : Option Render.Bytes := none
  marks : List Mark := []
  progress : Option (Option Progress) := none
  lines : Bool := false
  clips : List (Option Clip) := []

@[expose]
def Result.append {V : Type} (first second : Result V) : Result V where
  vt := second.vt
  scan := second.scan
  visible := first.visible ++ second.visible
  replies := first.replies ++ second.replies
  asks := first.asks || second.asks
  notice := second.notice.or first.notice
  marks := first.marks ++ second.marks
  progress := second.progress.or first.progress
  lines := first.lines || second.lines
  clips := first.clips ++ second.clips

end Terminal.Mediation

namespace Terminal.Stream

inductive Token where
  | text (c : Char)
  | control (b : UInt8)
  | csi (marker : Option UInt8) (params : List Nat) (final : UInt8)
  | osc (payload : List UInt8) (st : Bool)
  | str (intro : UInt8) (data : List UInt8)
  | esc (final : UInt8)
  | raised (t : Token) (i : Nat)
  | seq (params inters : List UInt8) (final : UInt8)
  | escSeq (inters : List UInt8) (final : UInt8)
  | char (c : Char)
  | stray (b : UInt8)

@[expose]
def Token.bytes : Token → List UInt8
  | .text c => [UInt8.ofNat c.toNat]
  | .control b => [b]
  | .csi m ps f => [0x1B, 0x5B] ++ m.toList ++ Vt.Ref.params ps ++ [f]
  | .osc p st => [0x1B, 0x5D] ++ p ++ (if st then [0x1B, 0x5C] else [0x07])
  | .str i d => [0x1B, i] ++ d ++ [0x1B, 0x5C]
  | .esc f => [0x1B, f]
  | .raised t i => t.bytes.modify i (· + 0x80)
  | .seq ps is f => [0x1B, 0x5B] ++ ps ++ is ++ [f]
  | .escSeq is f => [0x1B] ++ is ++ [f]
  | .char c => String.utf8EncodeChar c
  | .stray b => [b]

@[expose]
def Token.Raisable : Token → Prop
  | .csi _ _ _ | .seq _ _ _ | .esc _ | .escSeq _ _ => True
  | _ => False

@[expose]
def Token.Ok : Token → Prop
  | .text c => 0x20 ≤ c.toNat ∧ c.toNat < 0x7F
  | .control b => b < 0x20 ∧ b ≠ 0x1B ∨ b = 0x7F
  | .csi m ps f =>
    (∀ b ∈ m, 0x3C ≤ b ∧ b ≤ 0x3F) ∧ ps.length ≤ 30 ∧ (∀ n ∈ ps, n ≤ 65535) ∧ 0x40 ≤ f ∧ f ≤ 0x7E
  | .osc p _ =>
    (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧ p.length + 3 ≤ Mediation.oscCap
  | .str i d =>
    (i = 0x50 ∨ i = 0x58 ∨ i = 0x5E ∨ i = 0x5F) ∧ ∀ b ∈ d, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A
  | .esc f => 0x30 ≤ f ∧ f ≤ 0x7E ∧ f ≠ 0x50 ∧ f ≠ 0x58 ∧ f ≠ 0x5B ∧ f ≠ 0x5D ∧ f ≠ 0x5E ∧ f ≠ 0x5F
  | .raised t i => t.Ok ∧ t.Raisable ∧ 1 ≤ i ∧ i < t.bytes.length
  | .seq ps is f =>
    (∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) ∧
      (∀ b ∈ is.take 1, 0x20 ≤ b ∧ b ≤ 0x2F) ∧ (∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x3F) ∧ 0x40 ≤ f ∧ f ≤ 0x7E
  | .escSeq is f => is ≠ [] ∧ (∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x2F) ∧ 0x30 ≤ f ∧ f ≤ 0x7E
  | .char c => 0x80 ≤ c.toNat
  | .stray b => 0x80 ≤ b ∧ b ≤ 0xC1 ∨ 0xF5 ≤ b

@[expose]
def Token.retitle (title : String) : Token → String
  | .osc [0x30] _ | .osc [0x32] _ => ""
  | .osc (0x30 :: 0x3B :: rest) _ | .osc (0x32 :: 0x3B :: rest) _ =>
    ((Vt.Ref.titleText rest).map fun cs => String.ofList (Vt.Ref.titleCut cs)).getD title
  | _ => title

@[expose]
def Token.clip : Token → Option (Option Mediation.Clip)
  | .osc p st => Mediation.clipOf p (p.length + if st then 4 else 3)
  | _ => none

@[expose]
def Token.notice : Token → Option (List UInt8)
  | .osc p _ => Mediation.noticeOf p
  | _ => none

@[expose]
def Token.asks : Token → Bool
  | .control b => b == 0x07
  | t => t.notice.isSome

@[expose]
def Token.progress : Token → Option (Option Mediation.Progress)
  | .osc p _ => Mediation.progressOf p
  | _ => none

@[expose]
def Token.reprogress (p : Option Mediation.Progress) (t : Token) : Option Mediation.Progress :=
  t.progress.getD p

@[expose]
def notice (ts : List Token) : Option (List UInt8) := ts.foldl (fun n t => t.notice.or n) none

structure Seen where
  cursor : Nat × Nat
  origin : Bool
  top : Nat
  cols : Nat
  rows : Nat
  modes : Vt.Modes
  alt : Bool

@[expose]
def seenOf {V : Type} (colCount rowCount : V → Nat) (cursorPos : V → Nat × Nat)
    (getModes : V → Vt.Modes) (stick : V → Vt.Sticky) (v : V) : Seen :=
  { cursor := cursorPos v, origin := (getModes v).origin, top := (stick v).top, cols := colCount v,
    rows := rowCount v, modes := getModes v, alt := (stick v).alt }

@[expose]
def Seen.reportRow (s : Seen) : Nat :=
  if s.origin then if s.cursor.2 < s.top then 1 else s.cursor.2 - s.top + 1 else s.cursor.2 + 1

@[expose]
def csiRequests : List (List UInt8) :=
  [[0x1B, 0x5B, 0x63], [0x1B, 0x5B, 0x30, 0x63], [0x1B, 0x5B, 0x3E, 0x63],
    [0x1B, 0x5B, 0x3E, 0x30, 0x63], [0x1B, 0x5B, 0x35, 0x6E], [0x1B, 0x5B, 0x3F, 0x35, 0x6E],
    [0x1B, 0x5B, 0x36, 0x6E], [0x1B, 0x5B, 0x3F, 0x36, 0x6E], [0x1B, 0x5B, 0x3E, 0x71],
    [0x1B, 0x5B, 0x3E, 0x30, 0x71], [0x1B, 0x5B, 0x31, 0x38, 0x74], [0x1B, 0x5B, 0x3F, 0x75],
    [0x1B, 0x5B, 0x32, 0x30, 0x74], [0x1B, 0x5B, 0x32, 0x31, 0x74]]

@[expose]
def csiReply (version : String) (s : Seen) (seq : List UInt8) : List UInt8 :=
  if seq = [0x1B, 0x5B, 0x63] ∨ seq = [0x1B, 0x5B, 0x30, 0x63] then
    [0x1B, 0x5B, 0x3F, 0x31, 0x3B, 0x32, 0x63]
  else
    if seq = [0x1B, 0x5B, 0x3E, 0x63] ∨ seq = [0x1B, 0x5B, 0x3E, 0x30, 0x63] then
      [0x1B, 0x5B, 0x3E, 0x30, 0x3B, 0x30, 0x3B, 0x30, 0x63]
    else
      if seq = [0x1B, 0x5B, 0x35, 0x6E] then [0x1B, 0x5B, 0x30, 0x6E]
      else
        if seq = [0x1B, 0x5B, 0x3F, 0x35, 0x6E] then [0x1B, 0x5B, 0x3F, 0x30, 0x6E]
        else
          if seq = [0x1B, 0x5B, 0x36, 0x6E] then
            [0x1B, 0x5B] ++ Vt.Ref.dec s.reportRow ++ [0x3B] ++ Vt.Ref.dec (s.cursor.1 + 1) ++
              [0x52]
          else
            if seq = [0x1B, 0x5B, 0x3F, 0x36, 0x6E] then
              [0x1B, 0x5B, 0x3F] ++ Vt.Ref.dec s.reportRow ++ [0x3B] ++
                Vt.Ref.dec (s.cursor.1 + 1) ++
                [0x52]
            else
              if seq = [0x1B, 0x5B, 0x3E, 0x71] ∨ seq = [0x1B, 0x5B, 0x3E, 0x30, 0x71] then
                [0x1B, 0x50, 0x3E, 0x7C] ++
                  ("linger " ++ version).toList.flatMap String.utf8EncodeChar ++
                  [0x1B, 0x5C]
              else
                if seq = [0x1B, 0x5B, 0x31, 0x38, 0x74] then
                  [0x1B, 0x5B, 0x38, 0x3B] ++ Vt.Ref.dec s.rows ++ [0x3B] ++ Vt.Ref.dec s.cols ++
                    [0x74]
                else []

@[expose]
def selectionAsked : List UInt8 → Bool
  | [] => false
  | b :: rest => if b == 0x3B then rest == [0x3F] else selectionAsked rest

@[expose]
def digitsAsked : List UInt8 → Bool
  | [] => false
  | b :: rest => if b == 0x3B then rest == [0x3F] else 0x30 ≤ b && b ≤ 0x39 && digitsAsked rest

@[expose]
def indexAsked : List UInt8 → Bool
  | [] => false
  | b :: rest => 0x30 ≤ b && b ≤ 0x39 && digitsAsked rest

@[expose]
def oscQuery : List UInt8 → Bool
  | 0x35 :: 0x32 :: 0x3B :: rest => selectionAsked rest
  | 0x34 :: 0x3B :: rest => indexAsked rest
  | 0x35 :: 0x3B :: rest => indexAsked rest
  | [0x31, d, 0x3B, 0x3F] => 0x30 ≤ d && d ≤ 0x39
  | _ => false

@[expose]
def colourReply (selector hex : UInt8) : List UInt8 :=
  [0x1B, 0x5D, 0x31, selector, 0x3B, 0x72, 0x67, 0x62, 0x3A] ++ List.replicate 4 hex ++ [0x2F] ++
    List.replicate 4 hex ++
    [0x2F] ++
    List.replicate 4 hex ++
    [0x1B, 0x5C]

@[expose]
def oscReply (payload : List UInt8) : List UInt8 :=
  if payload = [0x31, 0x30, 0x3B, 0x3F] then colourReply 0x30 0x66
  else
    if payload = [0x31, 0x31, 0x3B, 0x3F] then colourReply 0x31 0x30
    else if payload = [0x31, 0x32, 0x3B, 0x3F] then colourReply 0x32 0x66 else []

@[expose]
def capByte (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x46) || (0x61 ≤ b && b ≤ 0x66) || b == 0x3B

@[expose]
def dcsReply (kind : UInt8) (payload : List UInt8) : List UInt8 :=
  if kind = 0x2B then [0x1B, 0x50, 0x30, 0x2B, 0x72] ++ payload.filter capByte ++ [0x1B, 0x5C]
  else [0x1B, 0x50, 0x30, 0x24, 0x72, 0x1B, 0x5C]

structure Csi.Collect where
  marker : Option UInt8 := none
  params : List (Nat × Bool) := []
  cur : Nat := 0
  curSub : Bool := false
  haveCur : Bool := false
  inters : List UInt8 := []
  ignored : Bool := false

@[expose]
def Csi.Collect.push (c : Csi.Collect) (sub : Bool) : Csi.Collect :=
  if 30 ≤ c.params.length then
    { c with
      ignored := true, cur := 0, haveCur := false }
  else
    { c with
      params := c.params ++ [(min c.cur 65535, c.curSub)], cur := 0, curSub := sub,
      haveCur := false }

@[expose]
def Csi.Collect.step (c : Csi.Collect) (b : UInt8) : Csi.Collect :=
  let late := c.ignored || !c.inters.isEmpty
  if 0x30 ≤ b ∧ b ≤ 0x39 then
    { c with
      cur := min (c.cur * 10 + (b.toNat - 0x30)) 65535, haveCur := true, ignored := late }
  else
    if b = 0x3B then { c.push false with ignored := late || (c.push false).ignored }
    else
      if b = 0x3A then { c.push true with ignored := late || (c.push true).ignored }
      else
        if 0x3C ≤ b ∧ b ≤ 0x3F then
          if c.marker = none ∧ c.params = [] ∧ c.haveCur = false ∧ c.inters = [] then
            { c with marker := some b }
          else { c with ignored := true }
        else if 0x20 ≤ b ∧ b ≤ 0x2F then { c with inters := c.inters ++ [b] } else c

@[expose]
def Csi.Collect.close (c : Csi.Collect) : Csi.Collect :=
  if c.haveCur then
    if 30 ≤ c.params.length then { c with ignored := true }
    else { c with params := c.params ++ [(min c.cur 65535, c.curSub)] }
  else if c.params = [] then c else c.push false

structure Csi where
  marker : Option UInt8
  params : List (Nat × Bool)
  inters : List UInt8
  ignored : Bool

@[expose]
def Csi.read (body : List UInt8) : Csi :=
  let c := (body.foldl Csi.Collect.step {}).close
  { marker := c.marker, params := c.params, inters := c.inters, ignored := c.ignored }

@[expose]
def Csi.values (c : Csi) : List Nat := c.params.map (·.1)

@[expose]
def Csi.value (c : Csi) (i : Nat) : Nat := c.values.getD i 0

@[expose]
def Csi.asks (c : Csi) (final : UInt8) : Bool :=
  !c.ignored &&
    match c.marker, c.inters, final with
    | some 0x3D, [], 0x63 => c.values == [] || c.values == [0]
    | some 0x3F, [], 0x6E => true
    | some 0x3F, [], 0x6D => true
    | some 0x3E, [], 0x67 => true
    | none, [], 0x74 => [11, 13, 15, 18, 19, 20, 21].contains (c.value 0)
    | none, [], 0x78 => true
    | none, [0x24], 0x77 => true
    | none, [0x24], 0x75 => true
    | none, [0x26], 0x75 => true
    | none, [0x27], 0x7C => true
    | none, [0x2A], 0x79 => true
    | none, [0x23], 0x7C => true
    | none, [0x23], 0x52 => true
    | none, [0x23], 0x53 => true
    | _, _, _ => false

@[expose]
def Csi.modeAsked (c : Csi) (final : UInt8) : Bool :=
  !c.ignored && final == 0x70 && c.inters == [0x24] && (c.marker == none || c.marker == some 0x3F)

@[expose]
def modeState (s : Seen) (dec : Bool) (n : Nat) : Nat :=
  if dec then
    match n with
    | 1 => if s.modes.appCursor then 1 else 2
    | 5 => if s.modes.reverseVideo then 1 else 2
    | 6 => if s.modes.origin then 1 else 2
    | 7 => if s.modes.wrap then 1 else 2
    | 12 => if s.modes.cursorBlink then 1 else 2
    | 25 => if s.modes.cursorVisible then 1 else 2
    | 66 => if s.modes.appKeypad then 1 else 2
    | 1004 => if s.modes.focusEvents then 1 else 2
    | 1034 => 4
    | 2004 => if s.modes.bracketedPaste then 1 else 2
    | 2026 => if s.modes.synchronized then 1 else 2
    | 9 | 1000 | 1002 | 1003 => if s.modes.mouse = n then 1 else 2
    | 1005 | 1006 | 1015 | 1016 => if s.modes.mouseEncoding.mode = n then 1 else 2
    | 47 | 1047 | 1049 => if s.alt then 1 else 2
    | _ => 0
  else if n = 4 then if s.modes.insert then 1 else 2 else 0

@[expose]
def modeReply (s : Seen) (c : Csi) : List UInt8 :=
  [0x1B, 0x5B] ++ c.marker.toList ++ Vt.Ref.dec (c.value 0) ++ [0x3B] ++
    Vt.Ref.dec (modeState s (c.marker == some 0x3F) (c.value 0)) ++
    [0x24, 0x79]

@[expose]
def csiAnswer (version : String) (s : Seen) (body : List UInt8) (final : UInt8) : List UInt8 :=
  if (Csi.read body).modeAsked final then modeReply s (Csi.read body)
  else csiReply version s ([0x1B, 0x5B] ++ body ++ [final])

@[expose]
def csiOwned (body : List UInt8) (final : UInt8) : Bool :=
  csiRequests.contains ([0x1B, 0x5B] ++ body ++ [final]) || (Csi.read body).asks final ||
    (Csi.read body).modeAsked final

@[expose]
def oscNumber (payload : List UInt8) : Option Nat :=
  let ds := payload.takeWhile (· != 0x3B)
  if ds = [] ∨ (ds.length ≠ 1 ∧ ds.head? = some 0x30) ∨ ds.any (fun b => b < 0x30 || 0x39 < b) then
    none
  else some (ds.foldl (fun n b => n * 10 + (b.toNat - 0x30)) 0)

@[expose]
def oscAsks (payload : List UInt8) : Bool := [60, 61, 62].contains ((oscNumber payload).getD 0)

@[expose]
def Token.owned : Token → Bool
  | .csi m ps f => csiOwned (m.toList ++ Vt.Ref.params ps) f
  | .seq ps is f => csiOwned (ps ++ is) f
  | .osc p _ => oscQuery p || oscAsks p
  | .str 0x50 (k :: 0x71 :: payload) =>
    (k == 0x2B || k == 0x24) && decide (payload.length + 5 ≤ Mediation.dcsCap)
  | .str 0x50 (0x2B :: 0x51 :: _) => true
  | .esc 0x5A => true
  | .raised t _ => t.owned
  | _ => false

@[expose]
def Token.reply (version : String) (s : Seen) : Token → List UInt8
  | .csi m ps f => csiAnswer version s (m.toList ++ Vt.Ref.params ps) f
  | .seq ps is f =>
    if 2 + ps.length + is.length ≤ Mediation.csiCap then csiAnswer version s (ps ++ is) f
    else csiReply version s (Token.seq ps is f).bytes
  | .osc p _ => oscReply p
  | .str 0x50 (k :: 0x71 :: payload) =>
    if (k == 0x2B || k == 0x24) && decide (payload.length + 5 ≤ Mediation.dcsCap) then
      dcsReply k payload
    else []
  | .esc 0x5A => csiReply version s [0x1B, 0x5B, 0x63]
  | .raised t _ => t.reply version s
  | _ => []

@[expose]
def replies {V : Type} (feed : V → List UInt8 → V) (colCount rowCount : V → Nat)
    (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes) (stick : V → Vt.Sticky)
    (version : String) : V → List Token → List UInt8
  | _, [] => []
  | v, t :: ts =>
    t.reply version (seenOf colCount rowCount cursorPos getModes stick (feed v t.bytes)) ++
      replies feed colCount rowCount cursorPos getModes stick version (feed v t.bytes) ts

@[expose]
def Token.mark : Token → Option Mediation.Mark
  | .osc p _ => Mediation.markOf p true
  | _ => none

end Terminal.Stream
