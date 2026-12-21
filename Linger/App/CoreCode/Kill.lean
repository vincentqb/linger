module

public import Linger.App.CoreSpec.Commands
import Linger.App.CoreCode.Wait

public section

/-! # Linger.App.Kill — what `kill` answers from what it hears

Once the daemon `kill` asked to end a session has taken the request, `kill` looks at the name
until it can answer (`decide`): that it ended the session, once no process holds the name, a newer
session does, which can take it only after the session gave it up, or the daemon it asked says
that its session ended, holding the name only for its last writes; that the session has not
ended, once the daemon it asked still answers as itself; or that it could not find out, once a
process it cannot tell from that daemon holds the name. The last two only once `wait`'s patience
for an ending, `Wait.heldNameMs`, has passed since the daemon took the request, which covers a
daemon's ending: its program's stop, the fences that wait for its last writes and its drain. -/

namespace Linger.App.Kill

/-- What `kill` does after a look that heard `heard` at `now` on the monotonic clock, the daemon
it asked having taken the request at `taken` on the same clock: the session ended when no process
holds the name, a newer session does or the daemon it asked says that its session ended; while
the daemon it asked answers as itself, or a process it cannot tell from it holds the name, it
looks again until `Wait.heldNameMs` has passed since `taken`, and then answers that the session
has not ended, or that it could not find out. -/
def decide (taken now : Nat) : Heard → Next
  | .free | .newer | .ended => .answer .done
  | .asked => if taken + Wait.heldNameMs ≤ now then .answer .refused else .again
  | .held => if taken + Wait.heldNameMs ≤ now then .answer .unknown else .again

/-- What `kill` discards of a name no daemon answers for, given what it keeps: the newest of it, a
save, the screen of a session whose program ended, seen or not, how a program ended when that is
all the name keeps, or a pane; and nothing of a name that keeps nothing. -/
def discard : Kept → Discard
  | .save _ => .save
  | .unseen _ | .screen _ => .screen
  | .ending _ => .ending
  | .pane => .pane
  | .nothing _ => .nothing

end Linger.App.Kill
