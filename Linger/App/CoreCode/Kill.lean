module

public import Linger.App.CoreSpec.Commands

public section

/-! # Linger.App.Kill — what `kill` answers from what it hears

Once the daemon `kill` asked to end a session has taken the request, `kill` looks at the name
until it can answer (`decide`): that it ended the session, once no process holds the name, a newer
session does, which can take it only after the session gave it up, or the daemon it asked says
that its program ended, holding the name only for its last writes (`hears`). While the daemon it
asked answers as itself, as while its session's program saves its work or outlives a session that a
signal to the daemon ended, or a process `kill` cannot tell from that daemon holds the name, it
looks again, and no clock ends that: a person who waits is told why (`says`), and may leave it or
kill again, which ends the program by force. -/

namespace Linger.App.Kill

/-- What `kill` does after a look that heard `heard`, once the daemon it asked has taken the
request: the session ended when no process holds the name, a newer session does or the daemon it
asked says that its program ended; while the daemon it asked answers as itself, or a process it
cannot tell from it holds the name, it looks again. -/
def decide : Heard → Next
  | .free | .newer | .ended => .answer .done
  | .asked | .held => .again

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
