module

public import Terminal.CoreSpec

public section

namespace Terminal.Vt

@[expose]
def Modes.ofKeys (m : Modes) : Modes where
  appCursor := m.appCursor
  bracketedPaste := m.bracketedPaste
  mouse := m.mouse
  mouseEncoding := m.mouseEncoding

end Terminal.Vt
