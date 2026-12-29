module

public import Input.CoreSpec

public section

namespace Input

@[expose]
def ss3Dropped (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  if state.mode = .ss3 then ({ paste := state.paste }, []) else feed state byte

@[expose]
def delDeletes (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  if byte = 0x7F ∧ state.mode = .idle then (state, [.control 0x04]) else feed state byte

@[expose]
def mouseTyped (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  match state.mode with
  | .csi .empty => if byte = 0x4D then ({ paste := state.paste }, []) else feed state byte
  | _ => feed state byte

@[expose]
def privateEnds (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  match state.mode with
  | .csi .empty =>
    if 0x3C ≤ byte ∧ byte ≤ 0x3F then ({ paste := state.paste }, []) else feed state byte
  | _ => feed state byte

@[expose]
def reportAnyM (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  match state.mode with
  | .csi _ =>
    if byte = 0x4D ∧ state.paste = false then ({ state with mode := .mouse 2 }, [])
    else feed state byte
  | _ => feed state byte

@[expose]
def focusTab (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  match state.mode with
  | .csi .empty => if byte = 0x49 then ({ paste := state.paste }, [.tab]) else feed state byte
  | _ => feed state byte

@[expose]
def heldDropped (state : State) : State × List Key :=
  ({ paste := state.paste }, if state.mode = .escape ∧ state.paste = false then [.escape] else [])

@[expose]
def csiAlways (m : Modes) (e : Event) : List UInt8 := Event.bytes { m with appCursor := false } e

@[expose]
def alwaysBracketed (m : Modes) (e : Event) : List UInt8 :=
  Event.bytes { m with bracketedPaste := true } e

@[expose]
def pasteRaw (m : Modes) : Event → List UInt8
  | .paste text =>
    if m.bracketedPaste then Seq.bytes .pasteStart ++ text.toUTF8.toList ++ Seq.bytes .pasteEnd
    else text.toUTF8.toList
  | e => Event.bytes m e

@[expose]
def x10Always (m : Modes) (e : Event) : List UInt8 := Event.bytes { m with coding := .x10 } e

@[expose]
def anyMotion (m : Modes) (e : Event) : List UInt8 :=
  if m.tracking = .off then Event.bytes m e else Event.bytes { m with tracking := .any } e

@[expose]
def mouseNarrow (feed : State → UInt8 → State × List Key) (state : State) (byte : UInt8) :
    State × List Key :=
  match state.mode with
  | .mouse _ => if 0xC2 ≤ byte ∧ byte ≤ 0xDF then feed state 0x20 else feed state byte
  | _ => feed state byte

end Input
