module

public import Input.CoreSpec

public section

/-! # The input decoder's wrong parts

The wrong decoders the kills put in place of the decoder, over `Input.CoreSpec`.
`Challenge.lean` imports this module for its kills. Bodies are exposed: each definition here is
its own specification. -/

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

end Input
