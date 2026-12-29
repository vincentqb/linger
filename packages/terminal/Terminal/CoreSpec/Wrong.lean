module

public import Terminal.CoreSpec
public import Terminal.CoreSpec.Classes
public import Terminal.CoreSpec.Controls

public section

namespace Terminal.Vt

namespace Ref

@[expose]
def unescaped {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (bytes.filter (· != 0x1B))

inductive Unkept where
  | sixelMoves
  | linkUnderlines
  | dataRuns
  | linkTitles
  | endUnseen

@[expose]
def unkept {V : Type} (u : Unkept) (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  match u with
  | .sixelMoves =>
    if bytes.take 3 = [0x1B, 0x50, 0x71] then feed (feed v bytes) [0x0A] else feed v bytes
  | .linkUnderlines =>
    if bytes.take 4 = [0x1B, 0x5D, 0x38, 0x3B] then
      feed (feed v bytes) (Seq.bytes (.sgr [.underline]))
    else feed v bytes
  | .dataRuns =>
    if bytes.take 2 = [0x1B, 0x5F] then
      feed (feed v bytes) ((bytes.drop 2).filter fun b => b < 0x20 && b != 0x1B)
    else feed v bytes
  | .linkTitles =>
    feed v (if bytes.take 3 = [0x1B, 0x5D, 0x38] then [0x1B, 0x5D, 0x32] ++ bytes.drop 3 else bytes)
  | .endUnseen =>
    feed v (if bytes.drop (bytes.length - 2) = [0x1B, 0x5C] then bytes.dropLast else bytes)

@[expose]
def elWhole {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (if bytes = Seq.bytes (.el 0) then Seq.bytes (.el 2) else bytes)

@[expose]
def cupFromZero {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (if bytes = Seq.bytes (.cup 1 1) then Seq.bytes (.cup 2 2) else bytes)

@[expose]
def stbmBeyondIgnored {V : Type} (feed : V → List UInt8 → V) (rowCount : V → Nat) (v : V)
    (bytes : List UInt8) : V :=
  feed v (if bytes = Seq.bytes (.decstbm 1 (rowCount v + 1)) then [] else bytes)

@[expose]
def eagerWrap {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat)
    (cursorPos : V → Nat × Nat) (v : V) (bytes : List UInt8) : V :=
  if bytes.length = 1 ∧ (cursorPos v).1 + 1 = colCount v then feed (feed v bytes) [0x0D, 0x0A]
  else feed v bytes

@[expose]
def wrapPending {V : Type} (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat) (v : V) : Bool :=
  decide ((cursorPos (feed v (Seq.bytes (.set .wrap true) ++ [0x20]))).1 < (cursorPos v).1)

@[expose]
def bsHolds {V : Type} (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes .bs ∧ wrapPending feed cursorPos v = true then
    feed v (Seq.bytes (.cha ((cursorPos v).1 + 1)))
  else feed v bytes

@[expose]
def tabUnwraps {V : Type} (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes .ht then
    feed (feed v bytes) (Seq.bytes (.cha ((cursorPos (feed v bytes)).1 + 1)))
  else feed v bytes

@[expose]
def wrapKept {V : Type} (seq : Seq) (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat)
    (getPen : V → Pen) (v : V) (bytes : List UInt8) : V :=
  if bytes = Seq.bytes seq ∧ wrapPending feed cursorPos v = true ∧ getPen v = {} then
    feed v (bytes ++ [0x20, 0x7F])
  else feed v bytes

@[expose]
def wrapDropped {V : Type} (seq : Seq) (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat)
    (v : V) (bytes : List UInt8) : V :=
  if bytes = Seq.bytes seq then feed v (Seq.bytes (.cha ((cursorPos v).1 + 1)) ++ bytes)
  else feed v bytes

@[expose]
def unarmed {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat) (cursorPos : V → Nat × Nat)
    (getModes : V → Modes) (v : V) (bytes : List UInt8) : V :=
  if
      bytes = Seq.bytes (.set .wrap true) ∧
        (cursorPos v).1 + 1 = colCount v ∧ (getModes v).wrap = false then
    feed v (Seq.bytes (.cuf 1) ++ bytes)
  else feed v bytes

@[expose]
def unarmedPrint {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat)
    (getRow : V → Nat → Row) (cursorPos : V → Nat × Nat) (getModes : V → Modes)
    (repeats : V → Option Char) (v : V) (bytes : List UInt8) : V :=
  if
      (repeats (feed v bytes)).any (fun c => bytes == Seq.bytes (.print c) && width c == 1) = true ∧
        (getModes v).wrap = false ∧
        (cursorPos v).1 + 1 = colCount v ∧
        2 ≤ colCount v ∧
        (getRow (feed v bytes) (cursorPos v).2).getD (colCount v - 2) default =
          (getRow (feed v bytes) (cursorPos v).2).getD (colCount v - 1) default then
    feed (feed v bytes) (Seq.bytes .bs ++ bytes)
  else feed v bytes

@[expose]
def armsUnwrapped {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat)
    (cursorPos : V → Nat × Nat) (getModes : V → Modes) (repeats : V → Option Char) (v : V)
    (bytes : List UInt8) : V :=
  if
      (repeats (feed v bytes)).any (fun c => bytes == Seq.bytes (.print c) && width c == 1) = true ∧
        (getModes v).wrap = false ∧ (cursorPos v).1 + 1 = colCount v then
    feed (feed v bytes)
      (Seq.bytes (.cuf 1) ++ Seq.bytes (.set .wrap true) ++ bytes ++ Seq.bytes (.set .wrap false) ++
        bytes)
  else feed v bytes

@[expose]
def resetKeepsBold {V : Type} (feed : V → List UInt8 → V) (getPen : V → Pen) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes (.sgr [.reset]) ∧ (getPen v).bold = true then
    feed v (Seq.bytes (.sgr [.reset, .bold]))
  else feed v bytes

@[expose]
def ilKeepsColumn {V : Type} (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes (.il 1) then feed (feed v bytes) (Seq.bytes (.cha ((cursorPos v).1 + 1)))
  else feed v bytes

@[expose]
def ed3Ignored {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  if bytes = eraseSaved then v else feed v bytes

@[expose]
def ed3Blanks {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  if bytes = eraseSaved then feed v (Seq.bytes (.ed 2) ++ bytes) else feed v bytes

@[expose]
def tabless {V : Type} (feed : V → List UInt8 → V) (f : V → V) (v : V) : V :=
  feed (f v) (csi [3] 0x67)

@[expose]
def ed3Tabless {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  if bytes.take eraseSaved.length = eraseSaved then
    feed (tabless feed (feed · eraseSaved) v) (bytes.drop eraseSaved.length)
  else feed v bytes

@[expose]
def resaves {V : Type} (feed : V → List UInt8 → V) (f : V → V) (v : V) : V :=
  feed (f v) (Seq.bytes .decsc)

@[expose]
def markerless {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (bytes.filter fun b => b < 0x3C || 0x3F < b)

@[expose]
def readsAs {V : Type} (seq alt : List UInt8) (feed : V → List UInt8 → V) (v : V)
    (bytes : List UInt8) : V := if bytes = seq then feed v alt else feed v bytes

@[expose]
def resave (sl : Slots) : List Seq :=
  [.set .keys sl.appCursor, .save [1], .set .keys false, .set .reverse sl.reverseVideo, .save [5],
      .set .reverse false, .set .origin sl.origin, .save [6], .set .origin false,
      .set .wrap sl.wrap, .save [7], .set .wrap true, .set .blink sl.cursorBlink, .save [12],
      .set .blink false, .set .cursor sl.cursorVisible, .save [25], .set .cursor true,
      .keypad sl.appKeypad, .save [66], .keypad false, .set .focus sl.focusEvents, .save [1004],
      .set .focus false, .set .paste sl.bracketedPaste, .save [2004], .set .paste false] ++
    ((if sl.x10 = 0 then [] else [.set (.mouse sl.x10) true]) ++ [.save [9]] ++ mouseOff) ++
    ((if sl.mouse = 0 then [] else [.set (.mouse sl.mouse) true]) ++ [.save [1000]] ++ mouseOff) ++
    (encodingTo sl.mouseEncoding ++ [.save [1006]] ++ encodingOff)

@[expose]
def slotsKept {V : Type} (feed : V → List UInt8 → V) (getSlots : V → Slots) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes .ris then feed v (bytes ++ (resave (getSlots v)).flatMap Seq.bytes)
  else feed v bytes

@[expose]
def whileHeld {V : Type} (seq alt : List UInt8) (feed : V → List UInt8 → V)
    (repeats : V → Option Char) (v : V) (bytes : List UInt8) : V :=
  if (repeats v).isSome ∧ bytes = seq then feed v alt else feed v bytes

@[expose]
def decstrKeepsFaint {V : Type} (feed : V → List UInt8 → V) (getPen : V → Pen) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes .decstr ∧ (getPen v).dim = true then
    feed v (Seq.bytes .decstr ++ Seq.bytes (.sgr [.faint]))
  else feed v bytes

@[expose]
def charsets (k : Sticky) : List UInt8 :=
  Seq.bytes (.designate false k.g0) ++ Seq.bytes (.designate true k.g1) ++ Seq.bytes (.shift k.so)

@[expose]
def keepsCharsets {V : Type} (seq : List UInt8) (feed : V → List UInt8 → V) (stick : V → Sticky)
    (v : V) (bytes : List UInt8) : V :=
  if bytes = seq then feed v (seq ++ charsets (stick v)) else feed v bytes

@[expose]
def confined {V : Type} (seq : List UInt8) (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat)
    (getModes : V → Modes) (stick : V → Sticky) (v : V) (bytes : List UInt8) : V :=
  if bytes = seq ∧ (getModes (feed v seq)).origin = true then
    feed (feed v seq)
      (Seq.bytes
        (.cup ((cursorPos (feed v seq)).2 - (stick (feed v seq)).top + 1)
          ((cursorPos (feed v seq)).1 + 1)))
  else feed v bytes

@[expose]
def altIdle {V : Type} (feed : V → List UInt8 → V) (stick : V → Sticky) (v : V)
    (bytes : List UInt8) : V :=
  if
      (bytes = Seq.bytes (.set .alt true) ∧ (stick v).alt = true) ∨
        (bytes = Seq.bytes (.set .alt false) ∧ (stick v).alt = false) then
    v
  else feed v bytes

@[expose]
def slotShared {V : Type} (feed : V → List UInt8 → V) (stick : V → Sticky)
    (cursorPos : V → Nat × Nat) (v : V) (bytes : List UInt8) : V :=
  if bytes = Seq.bytes .decrc ∧ (stick v).alt = true then
    feed (feed v bytes)
      (Seq.bytes
        (.cup ((cursorPos (feed v (Seq.bytes (.set .alt false)))).2 + 1)
          ((cursorPos (feed v (Seq.bytes (.set .alt false)))).1 + 1)))
  else feed v bytes

@[expose]
def alt47Fresh {V : Type} (feed : V → List UInt8 → V) (stick : V → Sticky) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes (.set .altScreen true) ∧ (stick v).alt = false then
    feed (feed v bytes) (Seq.bytes (.cup 1 1) ++ Seq.bytes (.ed 2))
  else feed v bytes

@[expose]
def repeatless {V : Type} (feed : V → List UInt8 → V) (f : V → V) (v : V) : V := feed (f v) [0x7F]

@[expose]
def resets {V : Type} (feed : V → List UInt8 → V) (v : V) : V := feed v (Seq.bytes .ris)

@[expose]
def asciiRep {V : Type} (feed : V → List UInt8 → V) (repeats : V → Option Char) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes (.rep 1) ∧ (repeats v).any (fun c => decide (0x80 ≤ c.toNat)) = true then
    feed v [0x7F]
  else feed v bytes

@[expose]
def oscNewest {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  if bytes.take 2 = [0x1B, 0x5D] ∧ oscKept + 2 < bytes.length then
    feed v ([0x1B, 0x5D] ++ newest oscKept (bytes.drop 2))
  else feed v bytes

@[expose]
def hardHistory {V : Type} (scrollback : V → List Row) (v : V) : List End :=
  (scrollback v).map fun _ => .hard

@[expose]
def droppedNewest {V : Type} (scrollback : V → List Row) (v : V) : List Row :=
  (scrollback v).dropLast

@[expose]
def newestSoft {V : Type} (getRow : V → Nat → Row) (historyEnds : V → List End) (v : V) :
    List End :=
  if (getRow v 0).all (fun c => decide (c = {})) then
    (historyEnds v).dropLast ++ ((historyEnds v).getLast?.map fun _ => End.soft).toList
  else historyEnds v

@[expose]
def unfitted {V : Type} (v : V) : V := v

@[expose]
def unpends {V : Type} (feed : V → List UInt8 → V) (fit : V → V) (colCount : V → Nat)
    (cursorPos : V → Nat × Nat) (repeats : V → Option Char) (atBoundary : V → Bool) (v : V) : V :=
  if atBoundary v && (repeats v).isNone && (cursorPos (fit v)).1 + 1 == colCount (fit v) then
    feed (fit v) (Seq.bytes (.cuf 1))
  else fit v

@[expose]
def keepsPending {V : Type} (feed : V → List UInt8 → V) (fit : V → V) (cursorWaits : V → Bool)
    (repeats : V → Option Char) (atBoundary : V → Bool) (v : V) : V :=
  if atBoundary v && (repeats v).isNone && cursorWaits v && !cursorWaits (fit v) then
    fit (feed v (Seq.bytes (.cuf 1)))
  else fit v

@[expose]
def untabs {V : Type} (feed : V → List UInt8 → V) (fit : V → V) (repeats : V → Option Char)
    (atBoundary : V → Bool) (v : V) : V :=
  if atBoundary v && (repeats v).isNone then feed (fit v) (csi [3] 0x67) else fit v

@[expose]
def cramped {V : Type} (resize : V → Nat → Nat → V) (fit : V → V) (colCount rowCount : V → Nat)
    (v : V) : V := resize (fit (resize v (2 * colCount v) (rowCount v))) (colCount v) (rowCount v)

@[expose]
def altKept {V : Type} (fit : V → V) (stick : V → Sticky) (v : V) : V :=
  if (stick v).alt then v else fit v

@[expose]
def neverWaits {V : Type} (_ : V) : Bool := false

@[expose]
def alwaysWaits {V : Type} (_ : V) : Bool := true

@[expose]
def neverStashed {V : Type} (_ : V) : Option Saved := none

@[expose]
def newestKept {V : Type} (colCount : V → Nat) (scrollback : V → List Row)
    (historyEnds : V → List End) (v : V) : List End :=
  if ((scrollback v).getLast?.map (·.size)) = some (colCount v) then historyEnds v
  else (historyEnds v).dropLast ++ ((historyEnds v).getLast?.map fun _ => End.soft).toList

@[expose]
def hardenedAtWidth {V : Type} (colCount : V → Nat) (scrollback : V → List Row)
    (historyEnds : V → List End) (v : V) : List End :=
  if ((scrollback v).getLast?.map (·.size)) = some (colCount v) then historyEnds v
  else (historyEnds v).map fun _ => End.hard

@[expose]
def endsAs {V : Type} (a b : End) (historyEnds : V → List End) (v : V) : List End :=
  (historyEnds v).map fun e => if e = a then b else e

@[expose]
def softHard {V : Type} (rowEnd : V → Nat → End) (v : V) (y : Nat) : End :=
  if rowEnd v y = .soft then .hard else rowEnd v y

@[expose]
def historySoftHard {V : Type} (historyEnds : V → List End) (v : V) : List End :=
  (historyEnds v).map fun e => if e = .soft then .hard else e

@[expose]
def oscless {P : Type} (feed : P → List UInt8 → P) (p : P) (bytes : List UInt8) : P :=
  feed p (bytes.map fun b => if b == 0x5D then 0x50 else b)

@[expose]
def undecoded {P : Type} (feed : P → List UInt8 → P) (p : P) (bytes : List UInt8) : P :=
  feed p (bytes.filter (· < 0x80))

@[expose]
def uncancelled {P : Type} (feed : P → List UInt8 → P) (p : P) (bytes : List UInt8) : P :=
  feed p (bytes.filter fun b => b != 0x18 && b != 0x1A)

@[expose]
def c1Dropped {P : Type} (feed : P → List UInt8 → P) (p : P) (bytes : List UInt8) : P :=
  feed p (bytes.filter fun b => b < 0x80 || 0xA0 ≤ b)

@[expose]
def risUntitles {P : Type} (feed : P → List UInt8 → P) (p : P) (bytes : List UInt8) : P :=
  readsAs (Seq.bytes .ris) (Seq.bytes .ris ++ [0x1B, 0x5D, 0x32, 0x07]) feed p bytes

@[expose]
def fresh {P : Type} (start : P) (feed : P → List UInt8 → P) (_ : P) (bytes : List UInt8) : P :=
  feed start bytes

end Ref

@[expose]
def resizeErases {V : Type} (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V) (v : V)
    (cols rows : Nat) : V := feed (resize v cols rows) (Render.Write.csi false [3] [] 0x4A).bytes

@[expose]
def resizeHolds {V : Type} (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (getModes : V → Modes) (v : V) (cols rows : Nat) : V :=
  if (getModes v).synchronized then feed (resize v cols rows) Render.syncBegin
  else resize v cols rows

@[expose]
def bottomKept {V : Type} (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (rowCount : V → Nat) (cursorPos : V → Nat × Nat) (v : V) (cols rows : Nat) : V :=
  feed (resize (feed v (Ref.Seq.bytes (.cup (rowCount v) ((cursorPos v).1 + 1)))) cols rows)
    (Ref.Seq.bytes (.cup ((cursorPos v).2 + 1) ((cursorPos v).1 + 1)))

@[expose]
def padded {V : Type} (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V) (rowCount : V → Nat)
    (cursorPos : V → Nat × Nat) (scrollback : V → List Row) (v : V) (cols rows : Nat) : V :=
  if min (clampDim rows - rowCount v) (scrollback v).length = 0 then resize v cols rows
  else
    feed
      (feed (resize v cols rows)
        (Ref.csi [min (clampDim rows - rowCount v) (scrollback v).length] 0x53))
      (Ref.Seq.bytes (.cup ((cursorPos v).2 + 1) ((cursorPos v).1 + 1)))

@[expose]
def wrapDropped {V : Type} (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (cursorPos : V → Nat × Nat) (v : V) (cols rows : Nat) : V :=
  feed (resize v cols rows)
    (Ref.Seq.bytes (.cup ((cursorPos (resize v cols rows)).2 + 1) ((cursorPos v).1 + 1)))

@[expose]
def resetsParser {V : Type} (resize : V → Nat → Nat → V) (quiesce : V → V) (v : V)
    (cols rows : Nat) : V := quiesce (resize v cols rows)

@[expose]
def onePast {V : Type} (count : V → Nat) (v : V) : Nat := count v + 1

inductive Axis where
  | column
  | row

@[expose]
def fromOne {V : Type} (axis : Axis) (cursorPos : V → Nat × Nat) (v : V) : Nat × Nat :=
  match axis with
  | .column => ((cursorPos v).1 + 1, (cursorPos v).2)
  | .row => ((cursorPos v).1, (cursorPos v).2 + 1)

@[expose]
def historyless : Nat := 0

end Terminal.Vt

namespace Terminal.Render

@[expose]
def escape {V : Type} (_ : V) : Bytes := [0x1B]

@[expose]
def earlier (_ : Nat) : Bytes :=
  ([.esc [] 0x5C, .csi true [1049] [] 0x6C, .csi false [4] [] 0x6C, .csi true [25] [] 0x68,
          .csi false [0] [0x20] 0x71, .csi true [2004] [] 0x6C, .csi true [1000] [] 0x6C,
          .csi true [1002] [] 0x6C, .csi true [1003] [] 0x6C, .csi true [1006] [] 0x6C,
          .csi true [1004] [] 0x6C, .csi true [1] [] 0x6C, .esc [] 0x3E, .csi true [6] [] 0x6C,
          .csi true [7] [] 0x68, .csi false [] [] 0x72, .esc [0x28] 0x42, .esc [0x29] 0x42,
          .control 0x0F, .csi false [999, 1] [] 0x48, .csi false [0] [] 0x6D, .title []] :
        List Write).flatMap
    Write.bytes

@[expose]
def softReset (handback : Nat → Bytes) (width : Nat) : Bytes :=
  handback width ++ (Write.csi false [] [0x21] 0x70).bytes

inductive Reset where
  | paste
  | mainScreen
  | pen
  | title
  | stringEnd
  | margins
  | link
  | palette
  | foreground
  | background
  | cursorColour
  | steady
  | shape
  | ownShape
  | stops
  | alternateScreen
  | keysReset
  | keysPop

@[expose]
def Reset.write : Reset → Write
  | .paste => .csi true [2004] [] 0x6C
  | .mainScreen => .csi true [1049] [] 0x6C
  | .pen => .csi false [0] [] 0x6D
  | .title => .title []
  | .stringEnd => .esc [] 0x5C
  | .margins => .csi true [69] [] 0x6C
  | .link => .unlink
  | .palette => .colourReset 104
  | .foreground => .colourReset 110
  | .background => .colourReset 111
  | .cursorColour => .colourReset 112
  | .steady => .csi true [12] [] 0x6C
  | .shape => .csi false [0] [0x20] 0x71
  | .ownShape => .csi false [7] [0x20] 0x71
  | .stops => .csi true [5] [] 0x57
  | .alternateScreen => .csi true [1049] [] 0x68
  | .keysReset => Keys.reset
  | .keysPop => Keys.pop

@[expose]
def Reset.without (r : Reset) (ws : List Write) : List Write :=
  ws.filter fun w => w.bytes != r.write.bytes

@[expose]
def Reset.withoutFirst (r : Reset) (ws : List Write) : List Write :=
  ws.eraseP fun w => w.bytes == r.write.bytes

@[expose]
def Reset.withoutLast (r : Reset) (ws : List Write) : List Write :=
  (ws.reverse.eraseP fun w => w.bytes == r.write.bytes).reverse

@[expose]
def Reset.before (a b : Reset) (ws : List Write) : List Write :=
  ws.flatMap fun w =>
    if w.bytes = a.write.bytes then [] else if w.bytes = b.write.bytes then [a.write, w] else [w]

@[expose]
def leaveWithout (r : Reset) (width : Nat) : Bytes :=
  (r.without (handback width)).flatMap Write.bytes

@[expose]
def leaveMoved (a b : Reset) (width : Nat) : Bytes :=
  (Reset.before a b (handback width)).flatMap Write.bytes

@[expose]
def stopsLate (width : Nat) : Bytes :=
  (Reset.stops.withoutFirst (handback width)).flatMap Write.bytes

@[expose]
def altFlagsKept (width : Nat) : Bytes :=
  (Reset.keysPop.withoutFirst (handback width)).flatMap Write.bytes

@[expose]
def mainFlagsKept (width : Nat) : Bytes :=
  (Reset.keysPop.withoutLast (handback width)).flatMap Write.bytes

@[expose]
def widthless (_ : Nat) : Bytes := (handback 0).flatMap Write.bytes

@[expose]
def leadWithout (r : Reset) : List Write := r.without lead

@[expose]
def leadMoved (a b : Reset) : List Write := Reset.before a b lead

@[expose]
def relead (wrong : List Write) (chunk : Bytes) : Bytes :=
  if (lead.flatMap Write.bytes).isPrefixOf chunk then
    wrong.flatMap Write.bytes ++ chunk.drop (lead.flatMap Write.bytes).length
  else chunk

@[expose]
def switchPop : Bytes := (Write.csi true [1049] [] 0x68).bytes ++ Keys.pop.bytes

@[expose]
def unpoppedFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => unpoppedFrom skip rest
  | 0, b :: rest =>
    if switchPop.isPrefixOf (b :: rest) then
      (Write.csi true [1049] [] 0x68).bytes ++ unpoppedFrom (switchPop.length - 1) rest
    else b :: unpoppedFrom 0 rest

@[expose]
def unpopped (bytes : Bytes) : Bytes := unpoppedFrom 0 bytes

@[expose]
def slate : Bytes := Vt.Ref.csi [9999, 9999] 0x48 ++ Vt.Ref.csi [1] 0x4A ++ Vt.Ref.csi [] 0x48

@[expose]
def wholeFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => wholeFrom skip rest
  | 0, b :: rest =>
    if slate.isPrefixOf (b :: rest) then Vt.Ref.csi [2] 0x4A ++ wholeFrom (slate.length - 1) rest
    else b :: wholeFrom 0 rest

@[expose]
def wholeErased (bytes : Bytes) : Bytes := wholeFrom 0 bytes

@[expose]
def historyEnd : Bytes := [0x0D, 0x0A] ++ Vt.Ref.csi [4] 0x6C

@[expose]
def clearedFrom : Bool → Bytes → Bytes
  | _, [] => []
  | cr, b :: rest =>
    if cr = true ∧ b = 0x0A ∧ (Vt.Ref.csi [4] 0x6C).isPrefixOf rest = true then
      b :: (Vt.Ref.csi [2] 0x4A ++ clearedFrom false rest)
    else b :: clearedFrom (b == 0x0D) rest

@[expose]
def historyCleared (bytes : Bytes) : Bytes := clearedFrom false bytes

@[expose]
def historyErase : Bytes := Vt.Ref.csi [3] 0x4A

@[expose]
def altFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => altFrom skip rest
  | 0, b :: rest =>
    if historyErase.isPrefixOf (b :: rest) then
      (Write.csi true [1049] [] 0x68).bytes ++ historyErase ++
        (Write.csi true [1049] [] 0x6C).bytes ++
        altFrom (historyErase.length - 1) rest
    else b :: altFrom 0 rest

@[expose]
def altErased (bytes : Bytes) : Bytes := altFrom 0 bytes

@[expose]
def twiceFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => twiceFrom skip rest
  | 0, b :: rest =>
    if historyErase.isPrefixOf (b :: rest) then
      historyErase ++ historyErase ++ twiceFrom (historyErase.length - 1) rest
    else b :: twiceFrom 0 rest

@[expose]
def erasedTwice (bytes : Bytes) : Bytes := twiceFrom 0 bytes

@[expose]
def unerasedFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => unerasedFrom skip rest
  | 0, b :: rest =>
    if historyErase.isPrefixOf (b :: rest) then unerasedFrom (historyErase.length - 1) rest
    else b :: unerasedFrom 0 rest

@[expose]
def unerased (bytes : Bytes) : Bytes := unerasedFrom 0 bytes

@[expose]
def historyBody : Bytes → Bytes
  | [] => []
  | b :: rest => if historyEnd.isPrefixOf (b :: rest) then [0x0D, 0x0A] else b :: historyBody rest

@[expose]
def doubledFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => doubledFrom skip rest
  | 0, b :: rest =>
    if historyErase.isPrefixOf (b :: rest) then
      historyErase ++ historyBody (rest.drop (historyErase.length - 1)) ++
        doubledFrom (historyErase.length - 1) rest
    else b :: doubledFrom 0 rest

@[expose]
def historyDoubled (bytes : Bytes) : Bytes := doubledFrom 0 bytes

@[expose]
def rewrittenFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => rewrittenFrom skip rest
  | 0, b :: rest =>
    if historyErase.isPrefixOf (b :: rest) then
      historyErase ++ historyBody (rest.drop (historyErase.length - 1)) ++ historyErase ++
        rewrittenFrom (historyErase.length - 1) rest
    else b :: rewrittenFrom 0 rest

@[expose]
def historyRewritten (bytes : Bytes) : Bytes := rewrittenFrom 0 bytes

@[expose]
def scrolledFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => scrolledFrom skip rest
  | 0, b :: rest =>
    if historyErase.isPrefixOf (b :: rest) then
      [0x0A] ++ historyErase ++ scrolledFrom (historyErase.length - 1) rest
    else b :: scrolledFrom 0 rest

@[expose]
def scrolledFirst (bytes : Bytes) : Bytes := scrolledFrom 0 bytes

@[expose]
def stFirst : Bool → Nat → Bytes := fun _ width => (handback width).flatMap Write.bytes

@[expose]
def leaveCleared : Bool → Nat → Bytes := fun atBoundary width =>
  (if atBoundary then [] else [0x18]) ++ Vt.Ref.csi [2] 0x4A ++ (handback width).flatMap Write.bytes

@[expose]
def cha (n : Nat) : List Char := (Vt.Ref.csi [n] 0x47).map fun b => Char.ofNat b.toNat

@[expose]
def chaMarks : Reading → Nat → Option Nat → Bool → List Char → List Char
  | _, _, some x, true, [] => cha (x + 3)
  | _, _, _, _, [] => []
  | .text j, col, wide, inMarks, c :: cs =>
    if Vt.Ref.width c = 0 ∧ Printable c then
      match wide with
      | some x =>
        (if inMarks then [c] else cha (x + 2) ++ [c]) ++ chaMarks (.text j) col wide true cs
      | none => c :: chaMarks (.text j) col none false cs
    else
      (match wide with
        | some x => if inMarks then cha (x + 3) else []
        | none => []) ++
        c ::
          chaMarks (((Reading.text j).read c).getD (.text false))
            (if c.toNat = 0x0D then 0 else col + if Printable c then Vt.Ref.width c else 0)
            (if Printable c ∧ Vt.Ref.width c = 2 then some col else none) false cs
  | r, col, _, _, c :: cs => c :: chaMarks ((r.read c).getD (.text false)) col none false cs

@[expose]
def chaRespell (bytes : Bytes) : Bytes :=
  (chaMarks (.text false) 0 none false (Vt.Ref.decode bytes)).flatMap String.utf8EncodeChar

@[expose]
def chaPair (paint : Vt.Row → Vt.Pen → Bytes × Vt.Pen) (row : Vt.Row) (pen : Vt.Pen) :
    Bytes × Vt.Pen := (chaRespell (paint row pen).1, (paint row pen).2)

end Terminal.Render

namespace Terminal.Title

@[expose]
def passesEscape (title : String) : Render.Bytes :=
  (Render.Write.title
      ((title.toList.take cap).map fun c => if c = '\x1b' then c else Render.scrub c)).bytes

@[expose]
def passesBell (title : String) : Render.Bytes :=
  (Render.Write.title
      ((title.toList.take cap).map fun c => if c = '\x07' then c else Render.scrub c)).bytes

@[expose]
def passesC1 (title : String) : Render.Bytes :=
  (Render.Write.title
      ((title.toList.take cap).map fun c =>
        if 0x80 ≤ c.toNat ∧ c.toNat < 0xA0 then c else Render.scrub c)).bytes

@[expose]
def splits (title : String) : Render.Bytes :=
  (Render.Write.title ((title.toList.take cap).map Render.scrub)).bytes

@[expose]
def eager {V : Type} (_ : V) (title : String) : Render.Bytes :=
  (Render.Write.title (shown title)).bytes

end Terminal.Title

namespace Terminal.Replay

@[expose]
def overrun {P : Type} (_ : Nat) (p : P) : Option (Render.Bytes × P) := some ([0], p)

@[expose]
def trailed {P : Type} (extra : Render.Bytes) (next : Nat → P → Option (Render.Bytes × P))
    (budget : Nat) (p : P) : Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (next budget r.2).isNone = true ∧ r.1.length + extra.length ≤ budget then r.1 ++ extra
      else r.1,
      r.2)

@[expose]
def unbracketed {V P : Type} (start : V → P) (next : Nat → P → Option (Render.Bytes × P)) (v : V) :
    P := match next Render.syncBegin.length (start v) with
  | some (_, q) => q
  | none => start v

@[expose]
def chaPaired {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.chaRespell r.1).length ≤ budget then Render.chaRespell r.1 else r.1, r.2)

@[expose]
def releading {P : Type} (wrong : List Render.Write) (next : Nat → P → Option (Render.Bytes × P))
    (budget : Nat) (p : P) : Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.relead wrong r.1).length ≤ budget then Render.relead wrong r.1 else r.1, r.2)

@[expose]
def unpopping {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.unpopped r.1).length ≤ budget then Render.unpopped r.1 else r.1, r.2)

@[expose]
def erasingWhole {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.wholeErased r.1).length ≤ budget then Render.wholeErased r.1 else r.1, r.2)

@[expose]
def clearingHistory {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.historyCleared r.1).length ≤ budget then Render.historyCleared r.1 else r.1, r.2)

@[expose]
def erasingOnAlt {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.altErased r.1).length ≤ budget then Render.altErased r.1 else r.1, r.2)

@[expose]
def erasingTwice {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.erasedTwice r.1).length ≤ budget then Render.erasedTwice r.1 else r.1, r.2)

@[expose]
def unerasing {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.unerased r.1).length ≤ budget then Render.unerased r.1 else r.1, r.2)

@[expose]
def doublingHistory {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.historyDoubled r.1).length ≤ budget then Render.historyDoubled r.1 else r.1, r.2)

@[expose]
def rewritingHistory {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat)
    (p : P) : Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.historyRewritten r.1).length ≤ budget then Render.historyRewritten r.1 else r.1,
      r.2)

@[expose]
def scrollingFirst {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.scrolledFirst r.1).length ≤ budget then Render.scrolledFirst r.1 else r.1, r.2)

end Terminal.Replay

namespace Terminal.Stream

@[expose]
def iconAsTitle {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (if bytes.take 3 = [0x1B, 0x5D, 0x31] then [0x1B, 0x5D, 0x32] ++ bytes.drop 3 else bytes)

@[expose]
def endingRings {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with asks := (feed v s bytes).asks || bytes.contains 0x07 }

@[expose]
def progressAsks {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    asks := (feed v s bytes).asks || bytes.take 5 == [0x1B, 0x5D, 0x39, 0x3B, 0x34] }

@[expose]
def unfed {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with vt := v }

@[expose]
def noticeless {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with notice := none }

@[expose]
def silent {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := [] }

@[expose]
def mute {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with replies := [] }

@[expose]
def unmarked {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with marks := [] }

@[expose]
def undeclared {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    marks :=
      (feed v s bytes).marks.filter fun
        | .declares _ => false
        | _ => true }

@[expose]
def clipless {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with clips := [] }

@[expose]
def unheldUntold {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with clips := (feed v s bytes).clips.filter (·.isSome) }

@[expose]
def unscanned {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with scan := s }

@[expose]
def lineless {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with lines := false }

@[expose]
def counted {V : Type} (scrollback : V → List Vt.Row)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    lines := decide ((scrollback v).length < (scrollback (feed v s bytes).vt).length) }

@[expose]
def titleProgress {V : Type} (title : V → String)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    progress :=
      if title (feed v s bytes).vt = title v then (feed v s bytes).progress
      else some (some .indeterminate) }

@[expose]
def unrepeated {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible := if bytes.getLast? = some 0x62 then bytes else (feed v s bytes).visible }

@[expose]
def showsAs {V : Type} (seq out : Render.Bytes)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := if bytes = seq then out else (feed v s bytes).visible }

@[expose]
def readsAs {V : Type} (seq alt : Render.Bytes)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  if bytes = seq then feed v s alt else feed v s bytes

@[expose]
def answersAs {V : Type} (ask reply : Render.Bytes)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with replies := if bytes = ask then reply else (feed v s bytes).replies }

@[expose]
def asWritten {V : Type} (pre : Render.Bytes) (final : UInt8)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible :=
      if bytes.take pre.length = pre ∧ bytes.getLast? = some final then bytes
      else (feed v s bytes).visible }

@[expose]
def cancelsAlone {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := if bytes = [0x18] then [0x18] else (feed v s bytes).visible }

@[expose]
def subPassed {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := if bytes = [0x1A] then [0x1A] else (feed v s bytes).visible }

@[expose]
def escapeUncancelled {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V)
    (v : V) (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := (feed v s bytes).visible.filter (· != 0x18) }

@[expose]
def heldCancelled {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  match s with
  | .oscHeld _ _ _ true => { feed v s bytes with visible := 0x18 :: (feed v s bytes).visible }
  | _ => feed v s bytes

@[expose]
def withheldCancelled {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V)
    (v : V) (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  match s with
  | .strDrop _ true | .oscDrop true =>
    { feed v s bytes with visible := 0x18 :: (feed v s bytes).visible }
  | _ => feed v s bytes

@[expose]
def streamsLong {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible :=
      if bytes.take 2 = [0x1B, 0x5D] ∧ Mediation.oscCap < bytes.length then bytes
      else (feed v s bytes).visible }

@[expose]
def unfolded {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible :=
      if bytes.any (fun b => 0xA0 ≤ b && b < 0xFF) then bytes else (feed v s bytes).visible }

@[expose]
def transparent {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := bytes }

@[expose]
def capped {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible :=
      if bytes.take 2 = [0x1B, 0x5B] ∧ Mediation.csiCap + 1 < bytes.length then []
      else (feed v s bytes).visible }

@[expose]
def respelled {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible :=
      if bytes.take 2 = [0x1B, 0x5B] ∧ Mediation.csiCap + 1 < bytes.length then
        [0x1B, 0x5B] ++ (Csi.read (bytes.drop 2).dropLast).spelling ++ bytes.getLast?.toList
      else (feed v s bytes).visible }

@[expose]
def withholds {V : Type} (pre : Render.Bytes)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible := if bytes.take pre.length = pre then [] else (feed v s bytes).visible }

@[expose]
def releases {V : Type} (seq : Render.Bytes)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := if bytes = seq then bytes else (feed v s bytes).visible }

@[expose]
def hoarding {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    scan :=
      if bytes.take 2 = [0x1B, 0x5D] ∧ Mediation.oscCap < bytes.length then .osc bytes.reverse false
      else (feed v s bytes).scan }

@[expose]
def nested {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    scan :=
      match (feed v s bytes).scan with
      | .c1 inner => .c1 (.c1 inner)
      | t => t }

end Terminal.Stream
