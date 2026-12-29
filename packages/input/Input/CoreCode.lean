module

public import Input.CoreSpec

public section

namespace Input

def init : State := {}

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

private def valued (paste : Bool) (left : Fin 3) : State :=
  match left with
  | ⟨0, _⟩ => { paste }
  | ⟨k + 1, h⟩ => { paste, mode := .mouse ⟨k, by omega⟩ }

private def mouseStep (paste : Bool) (left : Fin 3) (byte : UInt8) : State :=
  if byte == 0x1b then { paste, mode := .escape }
  else if 0xc2 ≤ byte && byte ≤ 0xdf then { paste, mode := .mouseLead left } else valued paste left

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

def printable (char : Char) : Bool := 32 ≤ char.toNat && (char.toNat < 127 || 160 ≤ char.toNat)

private def deliver (paste : Bool) (event : Option Key) : List Key :=
  (event.filter fun
      | .text char => printable char
      | _ => !paste).toList

def feed (state : State) (byte : UInt8) : State × List Key :=
  let (next, event) := step state byte
  (next, deliver state.paste event)

def flush (state : State) : State × List Key :=
  if state.paste then (state, []) else ({}, if state.mode = .escape then [.escape] else [])

end Input
