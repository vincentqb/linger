module

import Linger.App.CoreSpec.Patience

public section

/-! # Linger.App.Wait — what `wait` answers from what it hears

`wait` looks at a name until it can answer (`decide`): how the session ended, from its daemon or,
with no daemon to answer, from the name's end record, which is its program's ending or, for a
session a signal to its daemon saved, `interrupted`; that no session took the name; that its time
limit passed; or that it could not find out. The last only when the name stays held, with no daemon
answering, for `heldNameMs` from the look that first found it so: a daemon answers every request
until its name is free, however long its program takes to end, one of an earlier build answers
nobody as it ends for less than that, and that is never shorter than the hang bound. A daemon of
another runtime directory that shares the state directory holds the name for as long as its session
runs there, and answers there only: `wait` looks at the name again until that session ends and its
end record says how, never giving up on it. -/

namespace Linger.App.Wait

/-- How long `wait` keeps looking at a name another process holds while no daemon answers on it,
from the look that first found it so, and every other command at a name it reads holding it:
`Patience.heldNameMs`, forty-five seconds, longer than an earlier build's daemon answers nobody as
its session ends (`disk_waits_bounded`), and more than the hang bound, since an offline reader holds
the name while it reads, which a loaded host slows and never changes. -/
def heldNameMs : Nat := Patience.heldNameMs

end Linger.App.Wait
