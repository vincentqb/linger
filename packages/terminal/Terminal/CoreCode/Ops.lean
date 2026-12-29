module

public import Terminal.CoreSpec.Ops
public import Terminal.CoreCode.Render

public section

namespace Terminal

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
