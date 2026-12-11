module

public import Terminal.CoreSpec

public section

/-! # The VT toolkit's wrong parts

The wrong emulators, rendering, handback, titles, repaint steps and mediators the kills put in
place of the toolkit's, over `Terminal.CoreSpec`. `Challenge.lean` imports this module for its
kills. Bodies are exposed: each definition here is its own specification. -/

namespace Terminal.Vt

namespace Ref

/-- A wrong emulator that does not skip strings: it drops every ESC, so a string's data prints. -/
@[expose]
def unescaped {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (bytes.filter (· != 0x1B))

/-! ### Wrong emulators the reference refutes -/

/-- An emulator whose EL 0 erases the whole line. -/
@[expose]
def elWhole {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (if bytes = Seq.bytes (.el 0) then Seq.bytes (.el 2) else bytes)

/-- An emulator that reads CUP's row and column from 0: `CSI 1 ; 1 H` goes to the second row
and column. -/
@[expose]
def cupFromZero {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (if bytes = Seq.bytes (.cup 1 1) then Seq.bytes (.cup 2 2) else bytes)

/-- An emulator without the deferred wrap: a print into the last column wraps at once. -/
@[expose]
def eagerWrap {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat)
    (cursorPos : V → Nat × Nat) (v : V) (bytes : List UInt8) : V :=
  if bytes.length = 1 ∧ (cursorPos v).1 + 1 = colCount v then feed (feed v bytes) [0x0D, 0x0A]
  else feed v bytes

/-- An emulator whose SGR 0 keeps bold. -/
@[expose]
def resetKeepsBold {V : Type} (feed : V → List UInt8 → V) (getPen : V → Pen) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes (.sgr [.reset]) ∧ (getPen v).bold = true then
    feed v (Seq.bytes (.sgr [.reset, .bold]))
  else feed v bytes

/-- An emulator whose IL keeps the cursor's column. -/
@[expose]
def ilKeepsColumn {V : Type} (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes (.il 1) then feed (feed v bytes) (Seq.bytes (.cha ((cursorPos v).1 + 1)))
  else feed v bytes

end Ref

end Terminal.Vt

namespace Terminal.Render

/-- A wrong rendering: ESC, whatever the terminal holds. The headlines that the screen's and the
history's text are plain text are shown to reject it. -/
@[expose]
def escape {V : Type} (_ : V) : Bytes := [0x1B]

/-- A wrong handback: `handback`, then DECSTR (`CSI ! p`), a soft reset it does not state, whose
resets vary by terminal. -/
@[expose]
def softReset (handback : Bytes) : Bytes := handback ++ (Write.csi false [] [0x21] 0x70).bytes

end Terminal.Render

namespace Terminal.Title

/-- A wrong title: ESC passes, so that `ESC \` ends the title and what follows is a sequence of its
own. -/
@[expose]
def passesEscape (title : String) : Render.Bytes :=
  (Render.Write.title
      ((title.toList.take cap).map fun c => if c = '\x1b' then c else Render.scrub c)).bytes

/-- A wrong title: BEL passes, so that it ends the title and what follows shows as text. -/
@[expose]
def passesBell (title : String) : Render.Bytes :=
  (Render.Write.title
      ((title.toList.take cap).map fun c => if c = '\x07' then c else Render.scrub c)).bytes

/-- A wrong title: the C1 controls pass, which a terminal may execute, so that U+009C, ST, ends the
title and U+009B, CSI, or U+009D, OSC, begins a sequence of its own. -/
@[expose]
def passesC1 (title : String) : Render.Bytes :=
  (Render.Write.title
      ((title.toList.take cap).map fun c =>
        if 0x80 ≤ c.toNat ∧ c.toNat < 0xA0 then c else Render.scrub c)).bytes

/-- A wrong title update: the title whatever the output before it, so that it may land inside a
sequence the terminal has begun. -/
@[expose]
def eager {V : Type} (_ : V) (title : String) : Render.Bytes :=
  (Render.Write.title (shown title)).bytes

end Terminal.Title

namespace Terminal.Replay

/-- A wrong step: a byte, whatever the budget, and the same plan again. The headline that each
step of a repaint fits its budget is shown to reject it. -/
@[expose]
def overrun {P : Type} (_ : Nat) (p : P) : Option (Render.Bytes × P) := some ([0], p)

/-- A wrong start: the plan `start` makes, past its first step of `Render.syncBegin`'s width, which
for a plan that sends the opening bracket first is the repaint without it. The headline that a
repaint is one synchronized update is shown to reject it. -/
@[expose]
def unbracketed {V P : Type} (start : V → P) (next : Nat → P → Option (Render.Bytes × P)) (v : V) :
    P := match next Render.syncBegin.length (start v) with
  | some (_, q) => q
  | none => start v

end Terminal.Replay

namespace Terminal.Stream

/-- A wrong emulator that takes OSC 1, the icon name, for the title. -/
@[expose]
def iconAsTitle {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (if bytes.take 3 = [0x1B, 0x5D, 0x31] then [0x1B, 0x5D, 0x32] ++ bytes.drop 3 else bytes)

/-- A wrong mediator that hears a BEL ending a string as a bell. -/
@[expose]
def endingRings {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with asks := (feed v s bytes).asks || bytes.contains 0x07 }

/-- A wrong mediator that hears ConEmu's progress report, OSC `9;4`, as a notification. -/
@[expose]
def progressAsks {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    asks := (feed v s bytes).asks || bytes.take 5 == [0x1B, 0x5D, 0x39, 0x3B, 0x34] }

/-- A wrong mediator that hears a change of the window title as a declaration of work, as a
spinner a program draws in its title would be read. -/
@[expose]
def titleProgress {V : Type} (title : V → String)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    progress :=
      if title (feed v s bytes).vt = title v then (feed v s bytes).progress
      else some (some .indeterminate) }

end Terminal.Stream
