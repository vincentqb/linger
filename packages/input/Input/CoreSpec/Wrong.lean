module

public import Input.CoreSpec

public section

/-! # The input package's wrong parts

The wrong decoders, the wrong flush and the wrong encoders the kills put in place of the package's,
over `Input.CoreSpec`. `Challenge.lean` imports this module for its kills. Bodies are exposed: each
definition here is its own specification. -/

namespace Input

/-- A wrong decoder that drops the `SS3` cursor keys. -/
@[expose]
def ss3Dropped (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  if state.mode = .ss3 then ({ paste := state.paste }, []) else feed state byte

/-- A wrong decoder that reads DEL as the delete-char key, Ctrl-D, instead of Backspace. -/
@[expose]
def delDeletes (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  if byte = 0x7F ∧ state.mode = .idle then (state, [.control 0x04]) else feed state byte

/-- A wrong decoder that ends a mouse report at its `CSI M`, as a cursor key's final byte, so that
the report's three values after it are typed. -/
@[expose]
def mouseTyped (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  match state.mode with
  | .csi .empty => if byte = 0x4D then ({ paste := state.paste }, []) else feed state byte
  | _ => feed state byte

/-- A wrong decoder that ends a control sequence at its private marker, as at a final byte, so that
what follows the marker, SGR's digits among it, is typed. -/
@[expose]
def privateEnds (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  match state.mode with
  | .csi .empty =>
    if 0x3C ≤ byte ∧ byte ≤ 0x3F then ({ paste := state.paste }, []) else feed state byte
  | _ => feed state byte

/-- A wrong decoder that begins a mouse report at the `M` of any control sequence, not only at
`CSI M`, so that a report in urxvt's encoding (private mode 1015) holds it awaiting three values
more. -/
@[expose]
def reportAnyM (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  match state.mode with
  | .csi _ =>
    if byte = 0x4D ∧ state.paste = false then ({ state with mode := .mouse 2 }, [])
    else feed state byte
  | _ => feed state byte

/-- A wrong decoder that reads `CSI I`, ECMA-48's cursor forward tabulation, as Tab, and so a focus
report (private mode 1004) as a key. -/
@[expose]
def focusTab (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  match state.mode with
  | .csi .empty => if byte = 0x49 then ({ paste := state.paste }, [.tab]) else feed state byte
  | _ => feed state byte

/-- A wrong flush that drops what the decoder holds inside a paste as it does outside one, as the
decoder's did, so that an end marker split by the wait for the rest of a sequence no longer ends
the paste: its bytes after the split are pasted, and the keys after them with them. -/
@[expose]
def heldDropped (state : State) : State × List Key :=
  ({ paste := state.paste }, if state.mode = .escape ∧ state.paste = false then [.escape] else [])

/-- A wrong encoder that sends the cursor keys as `CSI` whatever DECCKM says. -/
@[expose]
def csiAlways (m : Modes) (e : Event) : List UInt8 := Event.bytes { m with appCursor := false } e

/-- A wrong encoder that wraps a paste in the bracketed paste markers whatever private mode 2004
says. -/
@[expose]
def alwaysBracketed (m : Modes) (e : Event) : List UInt8 :=
  Event.bytes { m with bracketedPaste := true } e

/-- A wrong encoder that sends a paste's text as it is, every ESC and other control among it. -/
@[expose]
def pasteRaw (m : Modes) : Event → List UInt8
  | .paste text =>
    if m.bracketedPaste then Seq.bytes .pasteStart ++ text.toUTF8.toList ++ Seq.bytes .pasteEnd
    else text.toUTF8.toList
  | e => Event.bytes m e

/-- A wrong encoder that writes every mouse report in X10's bytes, whatever coding a program
chose. -/
@[expose]
def x10Always (m : Modes) (e : Event) : List UInt8 := Event.bytes { m with coding := .x10 } e

/-- A wrong encoder that reports mouse events as any-event tracking does whenever a program asked
for any tracking. -/
@[expose]
def anyMotion (m : Modes) (e : Event) : List UInt8 :=
  if m.tracking = .off then Event.bytes m e else Event.bytes { m with tracking := .any } e

/-- A wrong decoder that reads each byte of a mouse report as a value of its own, as X10's
encoding sends them, and never a byte that leads a two-byte UTF-8 scalar as the start of a value of
two bytes, as UTF-8's (private mode 1005) does. -/
@[expose]
def mouseNarrow (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  match state.mode with
  | .mouse _ => if 0xC2 ≤ byte ∧ byte ≤ 0xDF then feed state 0x20 else feed state byte
  | _ => feed state byte

end Input
