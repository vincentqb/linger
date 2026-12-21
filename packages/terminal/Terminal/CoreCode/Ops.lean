module

public import Terminal.CoreSpec.Ops
public import Terminal.CoreCode.Render

public section

/-! # The toolkit's operations, as one bundle

`Terminal.ops` gathers the emulator's operations and the renderer's (`Terminal.Ops`), so that a
headline over them names one term; each field is the toolkit's part it names, and the bundle
unfolds to them. -/

namespace Terminal

/-- The toolkit's emulator and renderer operations (`Terminal.Ops`): `Vt.Vt`'s, `Vt.stick` and
`Render`'s, whose `trim` is `Render.dropTrailingBlanks`. -/
@[expose, reducible]
def ops : Ops Vt.Vt where
  init := Vt.Vt.init
  feed := Vt.Vt.feed
  resize := Vt.Vt.resize
  quiesce := Vt.Vt.quiesce
  Decodable := Vt.Vt.Decodable
  colCount := Vt.Vt.colCount
  rowCount := Vt.Vt.rowCount
  getRow := Vt.Vt.getRow
  cursorPos := Vt.Vt.cursorPos
  getModes := Vt.Vt.getModes
  stick := Vt.stick
  windowTitle := Vt.Vt.windowTitle
  atBoundary := Vt.Vt.atBoundary
  scrollback := Vt.Vt.scrollback
  pushes := Vt.Vt.pushes
  takes := Vt.Vt.takes
  erases := Vt.Vt.erases
  screenText := Render.screenText
  textChar := Render.textChar
  rowText := Render.rowText
  utf8s := Render.utf8s
  trim := Render.dropTrailingBlanks

end Terminal
