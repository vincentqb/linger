module

public import Terminal.CoreSpec

public section

/-! # The modes a key event is read under

Those of a terminal's modes that decide the bytes a program reads of a key event, in which
`Challenge.lean` states what the parser alone knows of a terminal's modes. The body is exposed: the
definition is its own specification. -/

namespace Terminal.Vt

/-- The modes of `m` that decide the bytes a program reads of a key event: the cursor keys'
(DECCKM), bracketed paste, and the mouse protocol and its encoding. Every other is as a terminal
starts with it. -/
@[expose]
def Modes.ofKeys (m : Modes) : Modes where
  appCursor := m.appCursor
  bracketedPaste := m.bracketedPaste
  mouse := m.mouse
  mouseEncoding := m.mouseEncoding

end Terminal.Vt
