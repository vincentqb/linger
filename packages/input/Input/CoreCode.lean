module

public import Input.CoreSpec

public section

/-! Incremental terminal input, independent of application bindings.

There is no growing control-sequence buffer. CSI parameters have a finite
recognizer, a mouse report counts its values without keeping them, and UTF-8
prefixes retain at most three bytes. Completed scalars use
Lean's UTF-8 validator on at most four bytes. Paste suppression belongs to the
outer state so a malformed sequence cannot turn it off, and a timeout changes nothing inside a
paste, so only its end marker ends it. -/

namespace Input

/-- The idle state outside paste. -/
def init : State := {}

/-- Whether a timeout would end what the decoder holds: a sequence begun outside a paste. A paste
needs none, since waiting never implies its end marker and a flush inside one changes nothing. -/
def pending (state : State) : Bool := !state.paste && !state.mode matches .idle

private def stored (mode : Mode) : Array UInt8 :=
  match mode with
  | .utf2 a | .utf3 a | .utf4 a => #[a]
  | .utf3Last a b | .utf4Next a b => #[a, b]
  | .utf4Last a b c => #[a, b, c]
  | _ => #[]

private def advance (parameter : Parameter) (byte : UInt8) : Parameter :=
  match parameter, byte with
  | .empty, 0x31 => .one
  | .empty, 0x32 => .two
  | .empty, 0x34 => .four
  | .empty, 0x37 => .seven
  | .empty, 0x38 => .eight
  | .two, 0x30 => .twenty
  | .twenty, 0x30 => .pasteStart
  | .twenty, 0x31 => .pasteEnd
  | _, _ => .other

private def cursor (byte : UInt8) : Option Key :=
  match byte with
  | 0x41 => some .up
  | 0x42 => some .down
  | 0x48 => some .home
  | 0x46 => some .end
  | _ => none

private def decode (bytes : Array UInt8) : Option Char :=
  match String.fromUTF8? (ByteArray.mk bytes) with
  | some text =>
    match text.toList with
    | [char] => some char
    | _ => none
  | none => none

private def idle (paste : Bool) (byte : UInt8) : State × Option Key :=
  if byte == 0x1b then ({ paste, mode := .escape }, none)
  else
    if byte < 0x80 then
      ({ paste },
        match byte with
        | 8 | 127 => some .backspace
        | 9 => some .tab
        | 13 | 10 => some .enter
        | _ => if byte ≥ 32 then some (.text (Char.ofUInt8 byte)) else some (.control byte))
    else
      if 0xc2 ≤ byte && byte ≤ 0xdf then ({ paste, mode := .utf2 byte }, none)
      else
        if 0xe0 ≤ byte && byte ≤ 0xef then ({ paste, mode := .utf3 byte }, none)
        else
          if 0xf0 ≤ byte && byte ≤ 0xf4 then ({ paste, mode := .utf4 byte }, none)
          else ({ paste }, none)

private def utf8Step (state : State) (byte : UInt8) : State × Option Key :=
  if 0x80 ≤ byte && byte ≤ 0xbf then
    match state.mode with
    | .utf3 a => ({ state with mode := .utf3Last a byte }, none)
    | .utf4 a => ({ state with mode := .utf4Next a byte }, none)
    | .utf4Next a b => ({ state with mode := .utf4Last a b byte }, none)
    | _ => ({ paste := state.paste }, (decode ((stored state.mode).push byte)).map .text)
  else idle state.paste byte

/-- The state once a value of a mouse report has come, `left` more after it. -/
private def valued (paste : Bool) (left : Fin 3) : State :=
  match left with
  | ⟨0, _⟩ => { paste }
  | ⟨k + 1, h⟩ => { paste, mode := .mouse ⟨k, by omega⟩ }

/-- A byte of a mouse report, `left` more values after the one it begins: ESC abandons the report
and begins a sequence, a byte that leads a two-byte UTF-8 scalar may begin a value of two bytes
(private mode 1005), and any other byte is a value. -/
private def mouseStep (paste : Bool) (left : Fin 3) (byte : UInt8) : State :=
  if byte == 0x1b then { paste, mode := .escape }
  else if 0xc2 ≤ byte && byte ≤ 0xdf then { paste, mode := .mouseLead left } else valued paste left

/-- A byte after the lead of a two-byte scalar in a mouse report, `left` more values after it: a
continuation ends a value of two bytes (private mode 1005), and any other byte makes the lead a
value of its own, and is then the next value, or ESC, which abandons the report and begins a
sequence, as in `mouseStep`; once `left` is 0, the report is whole, and the byte is what follows
it. -/
private def leadStep (paste : Bool) (left : Fin 3) (byte : UInt8) : State × Option Key :=
  if 0x80 ≤ byte && byte ≤ 0xbf then (valued paste left, none)
  else
    match left with
    | ⟨0, _⟩ => idle paste byte
    | ⟨k + 1, h⟩ => (mouseStep paste ⟨k, by omega⟩ byte, none)

private def step (state : State) (byte : UInt8) : State × Option Key :=
  match state.mode with
  | .idle => idle state.paste byte
  | .escape =>
    match byte with
    | 0x1b => (state, none)
    | 0x5b => ({ state with mode := .csi .empty }, none)
    | 0x4f => ({ state with mode := .ss3 }, none)
    | _ => ({ paste := state.paste }, none)
  | .ss3 =>
    if byte == 0x1b then ({ state with mode := .escape }, none)
    else
      if 0x40 ≤ byte && byte ≤ 0x7e then ({ paste := state.paste }, cursor byte)
      else ({ state with mode := .csi .other }, none)
  | .csi parameter =>
    if byte == 0x1b then ({ state with mode := .escape }, none)
    else
      if 0x40 ≤ byte && byte ≤ 0x7e then
        match parameter, byte with
        | .pasteStart, 0x7e => ({ paste := true }, none)
        | .pasteEnd, 0x7e => (init, none)
        | .empty, 0x4d =>
          if state.paste then ({ paste := state.paste }, none)
          else ({ state with mode := .mouse 2 }, none)
        | .empty, _ => ({ paste := state.paste }, cursor byte)
        | .one, 0x7e | .seven, 0x7e => ({ paste := state.paste }, some .home)
        | .four, 0x7e | .eight, 0x7e => ({ paste := state.paste }, some .end)
        | _, _ => ({ paste := state.paste }, none)
      else ({ state with mode := .csi (advance parameter byte) }, none)
  | .mouse left => (mouseStep state.paste left byte, none)
  | .mouseLead left => leadStep state.paste left byte
  | _ => utf8Step state byte

/-- Text excludes C0, DEL and C1 controls. -/
def printable (char : Char) : Bool := 32 ≤ char.toNat && (char.toNat < 127 || 160 ≤ char.toNat)

/-- Delivered text is printable. Paste admits only text, even when a
decoder branch recognizes a navigation key or a control byte. -/
private def deliver (paste : Bool) (event : Option Key) : List Key :=
  (event.filter fun
      | .text char => printable char
      | _ => !paste).toList

/-- Consume one byte; return the next state and at most one delivered key. -/
def feed (state : State) (byte : UInt8) : State × List Key :=
  let (next, event) := step state byte
  (next, deliver state.paste event)

/-- The end of the wait for the rest of a sequence. Outside a paste, a lone escape emits its
physical key and any other incomplete sequence is discarded. Inside a paste it changes nothing:
only the end marker ends a paste, so the decoder keeps what it holds, an end marker begun among it,
and the keys a paste yields do not depend on where its bytes were split, as readline 8.3 reads a
paste to its end marker with no timeout (`_rl_bracketed_text`, kill.c 707-747). -/
def flush (state : State) : State × List Key :=
  if state.paste then (state, []) else ({}, if state.mode = .escape then [.escape] else [])

end Input
