module

import all Linger.App.CoreCode.Screener
import Linger.App.CoreCode.Serve

/-! # What `serve` shows of a screen

Each field of what `serve` shows of a screen, `Linger.App.Serve.screen`, is the function of its
name, by which simp and the proofs of the headlines that state it read the bundle.
-/

namespace Linger.App.Serve

/-- `serve` renders a terminal's screen as `Screen.render` renders it. -/
@[simp]
theorem screen_render : screen.render = Screen.render := rfl

/-- `serve` gives of a row the line `Line.of` gives. -/
@[simp]
theorem screen_line : screen.line = Line.of := rfl

/-- `serve` sends of a screen the updates `Screen.changes` gives. -/
@[simp]
theorem screen_changes : screen.changes = Screen.changes := rfl

/-- `serve` keeps a log as `Log.push` keeps it. -/
@[simp]
theorem screen_push {α : Type} (cap : Nat) (log : Log α) (entry : α) :
    screen.push cap log entry = Log.push cap log entry := rfl

/-- `serve` frames a screen an attach shows as `paint` frames it. -/
@[simp]
theorem screen_paint : screen.paint = paint := rfl

/-- `serve` draws a table's row as the runs `Table.row` gives. -/
@[simp]
theorem screen_runs : screen.runs = Table.row := rfl

/-- `serve` gives of a terminal the grid `Table.render` gives. -/
@[simp]
theorem screen_grid : screen.grid = Table.render := rfl

/-- `serve` sends of a table the frames `Table.changes` gives. -/
@[simp]
theorem screen_frames : screen.frames = Table.changes := rfl

/-- `serve` keeps of what a table's mediator told the clipboard writes `Table.clipLog` keeps. -/
@[simp]
theorem screen_clips : screen.clips = Table.clipLog := rfl

end Linger.App.Serve
