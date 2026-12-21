module

public import Terminal.CoreSpec

public section

/-! # An emulator's operations, as one bundle

The operations of an emulator and its renderer that a headline over a terminal takes as
parameters, gathered so that the headline names them once: a fresh screen, feeding output,
resizing, forgetting partial parser state and the decoder's door, which give the live states
(`Vt.Live`); the screen's size, rows, cursor, modes, `Sticky` fields and title, and whether a
state sits between control sequences and characters; the history and its counts of rows pushed,
of rows taken back and of erasures; and how a screen and a row print as text, how a title's
character and a run of characters print and how a row's trailing blanks drop. The toolkit's are
`Terminal.ops` (`Terminal.CoreCode.Ops`). -/

namespace Terminal

/-- An emulator's operations, of its states `V`, and its renderer's. -/
structure Ops (V : Type) where
  /-- A fresh screen of a number of columns and rows. -/
  init : Nat → Nat → V
  /-- A state after output. -/
  feed : V → List UInt8 → V
  /-- A state resized to a number of columns and rows. -/
  resize : V → Nat → Nat → V
  /-- A state with its partial parser state forgotten. -/
  quiesce : V → V
  /-- The states the decoder's door admits. -/
  Decodable : V → Prop
  /-- The screen's width. -/
  colCount : V → Nat
  /-- The screen's height. -/
  rowCount : V → Nat
  /-- A row of the screen, from the top. -/
  getRow : V → Nat → Vt.Row
  /-- The cursor's column and row, in that order. -/
  cursorPos : V → Nat × Nat
  /-- The modes in effect. -/
  getModes : V → Vt.Modes
  /-- A state's `Sticky` fields. -/
  stick : V → Vt.Sticky
  /-- The window title. -/
  windowTitle : V → String
  /-- Whether a state sits between control sequences and characters. -/
  atBoundary : V → Bool
  /-- The history, the rows that left the top of the main screen, oldest first. -/
  scrollback : V → List Vt.Row
  /-- How many rows were pushed onto the history. -/
  pushes : V → Nat
  /-- How many of the history's newest rows were taken back onto the screen. -/
  takes : V → Nat
  /-- How many times the history was erased whole. -/
  erases : V → Nat
  /-- The screen as text: each row's, then a line feed. -/
  screenText : V → List UInt8
  /-- A title's character as text shows it. -/
  textChar : Char → Char
  /-- A row as text. -/
  rowText : Vt.Row → List UInt8
  /-- Characters as text, in UTF-8. -/
  utf8s : List Char → List UInt8
  /-- Characters without their trailing blanks. -/
  trim : List Char → List Char

end Terminal
