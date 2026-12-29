module

public import Terminal.CoreSpec

public section

namespace Terminal

structure Ops (V : Type) where
  init : Nat → Nat → V
  feed : V → List UInt8 → V
  resize : V → Nat → Nat → V
  quiesce : V → V
  Decodable : V → Prop
  colCount : V → Nat
  rowCount : V → Nat
  getRow : V → Nat → Vt.Row
  cursorPos : V → Nat × Nat
  getModes : V → Vt.Modes
  stick : V → Vt.Sticky
  windowTitle : V → String
  atBoundary : V → Bool
  scrollback : V → List Vt.Row
  pushes : V → Nat
  takes : V → Nat
  erases : V → Nat
  screenText : V → List UInt8
  textChar : Char → Char
  rowText : Vt.Row → List UInt8
  utf8s : List Char → List UInt8
  trim : List Char → List Char

end Terminal
