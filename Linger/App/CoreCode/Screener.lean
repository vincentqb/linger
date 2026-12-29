module

public import Linger.App.CoreSpec.Serve
public import Terminal.CoreCode.Vt
import Linger.App.CoreCode.Serve

public section

namespace Linger.App.Serve

def screen : Screener Terminal.Vt.Vt where
  render := Screen.render
  line := Line.of
  changes := Screen.changes
  push := Log.push
  runs := Table.row
  grid := Table.render
  frames := Table.changes
  history :=
    Table.Edit.of Table.row Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.pushes Terminal.Vt.Vt.takes
      Terminal.Vt.Vt.erases
  clips := Table.clipLog
  resumed := Log.resumed Terminal.Vt.Vt.feed Terminal.Vt.Vt.scrollback Line.of (Log.push historyCap)

end Linger.App.Serve
