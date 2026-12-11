module

public import Linger.App.CoreSpec.Commands
import Linger.Session.CoreCode

public section

/-! # Linger.App.Wait — what `wait` answers from what it hears

`wait` looks at a name until it can answer (`decide`): how the session ended, from its daemon or,
with no daemon to answer, from the name's end record, which is its program's ending or, for a
session a signal to its daemon saved, `interrupted`; that no session took the name; that its time
limit passed; or that it could not find out. The last only when the name stays
held, with no daemon answering, for `heldNameMs` from the look that first found it so, which
covers a daemon's ending, its drain and its program's stop, and is never shorter than the hang
bound. A daemon of another runtime directory that shares the state directory holds the name for
as long as its session runs there, and answers there only: `wait` looks at the name again until
that session ends and its end record says how, never giving up on it. -/

namespace Linger.App.Wait

/-- How long `wait` keeps looking at a name another process holds while no daemon answers on
it, from the look that first found it so, and every other command at a name it reads holding it:
an ending daemon's drain (`Session.drainTimeoutMs`) and its program's stop, the wait after each
signal of `Session.ending`, thirty seconds, which is more than the hang bound (`patient`), since an
offline reader holds the name while it reads, which a loaded host slows and never changes. -/
def heldNameMs : Nat := Linger.Session.drainTimeoutMs + (Linger.Session.ending.map (·.wait)).sum

/-- What `wait` does after a look that heard `heard` at `now` on the monotonic clock, with an
optional `deadline` on the same clock and `heldSince`, when the looks before this one first found
the name held with no daemon answering. An ending, from the daemon or the end record, is what it
found; so are a refusal and a name no session took. A held name is looked at again until it has
been held for `heldNameMs`, and then `wait` could not find out; silence, and a name a daemon of
another runtime directory holds, are looked at again; each of the three is late once the deadline
has passed. -/
def decide (deadline heldSince : Option Nat) (now : Nat) : Heard → Next
  | .ended ending => .answer (.ended ending)
  | .status status => .answer (.status status)
  | .refused => .answer .refused
  | .recorded none => .answer .missing
  | .recorded (some ending) => .answer (.ended ending)
  | .silent | .elsewhere => if deadline.any (· ≤ now) then .answer .late else .again none
  | .held =>
    let since := heldSince.getD now
    if since + heldNameMs ≤ now then .answer .unknown
    else if deadline.any (· ≤ now) then .answer .late else .again (some since)

end Linger.App.Wait
