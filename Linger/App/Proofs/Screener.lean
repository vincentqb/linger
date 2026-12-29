module

import all Linger.App.CoreCode.Screener
import Linger.App.CoreCode.Serve
import Linger.App.CoreSpec.Ops
import Terminal.CoreCode.Ops

namespace Linger.App.Serve

@[simp]
theorem screen_render : screen.render = Screen.render := rfl

@[simp]
theorem screen_line : screen.line = Line.of := rfl

@[simp]
theorem screen_changes : screen.changes = Screen.changes := rfl

@[simp]
theorem screen_push {α : Type} (cap : Nat) (log : Log α) (entry : α) :
    screen.push cap log entry = Log.push cap log entry := rfl

@[simp]
theorem screen_runs : screen.runs = Table.row := rfl

@[simp]
theorem screen_grid : screen.grid = Table.render := rfl

@[simp]
theorem screen_frames : screen.frames = Table.changes := rfl

@[simp]
theorem screen_clips : screen.clips = Table.clipLog := rfl

@[simp]
theorem screen_resumed :
    screen.resumed =
      Log.resumed Terminal.Vt.Vt.feed Terminal.Vt.Vt.scrollback Line.of (Log.push historyCap) := rfl

theorem history_resumes_holds : Resumes.of Terminal.ops screen := fun _ _ _ _ _ => rfl

end Linger.App.Serve
