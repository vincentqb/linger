module

public import Linger.App.CoreSpec.Serve
public import Terminal.CoreCode.Vt
import Linger.App.CoreCode.Serve

public section

/-! # Linger.App.Serve.screen — what `serve` shows of a screen, one bundle

What `serve` shows of a terminal and of what a request says, as the headlines state it: the screen
it renders (`Screen.render`) and the line it gives of each row (`Line.of`), the updates it sends of
a screen (`Screen.changes`), the log it keeps (`Log.push`), the frames of a screen an attach shows
(`paint`), and a table's runs (`Table.row`), grids (`Table.render`), frames (`Table.changes`),
history edits (`Table.Edit.of`) and clipboard writes (`Table.clipLog`). -/

namespace Linger.App.Serve

/-- What `serve` shows of a screen, the bundle `subscriptions_exact` states: each field is the
function of its name, which the pure code calls by that name and the `WorldCode` modules through
the bundle. -/
def screen : Screener Terminal.Vt.Vt where
  render := Screen.render
  line := Line.of
  changes := Screen.changes
  push := Log.push
  paint := Serve.paint
  runs := Table.row
  grid := Table.render
  frames := Table.changes
  history :=
    Table.Edit.of Table.row Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.pushes Terminal.Vt.Vt.takes
      Terminal.Vt.Vt.erases
  clips := Table.clipLog

end Linger.App.Serve
