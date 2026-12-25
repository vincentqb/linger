module

public import Linger.Session.CoreSpec

public section

/-! # Linger.Session.Disk — what a daemon puts back, and what bars an upgrade

A daemon waits at a fence (`Linger.Session.Disk.Fence`) until none of the writes the fence waits for
is in flight, and goes on as the last of them says (`Disk.decides`, `last_write_decides`). Where it
refused what the fence guards, it puts back what that step's own writes left on disk (`putsBack`,
`refused_leaves_nothing`); and while an upgrade's handoff, or its removal, is in flight, it refuses
every other upgrade at once (`bars`). -/

namespace Linger.Session.Disk

/-- Whether a daemon puts back a write of kind `k` that landed at fence `f`, of whether what the
fence guards went ahead: only where it did not, and only a write that is that step's own (`undoes`).
-/
def putsBack (f : Fence) (ahead : Bool) (k : Kind) : Bool := !ahead && undoes f k

/-- Whether a daemon refuses an upgrade at once, of how the last write of each kind stands: while an
upgrade's handoff, or its removal, is in flight. -/
def bars (w : Kind → Stands) : Bool := w .handoff == .running

end Linger.Session.Disk
