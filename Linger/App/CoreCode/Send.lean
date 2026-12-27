module

public import Linger.App.CoreSpec.Commands

public section

/-! # Linger.App.Send — what `send` answers from what it heard

`send` types what it sends on a line of the session's keyboard, and the session's holder says, as it
closes the line, how many of those bytes the program was given; `send` answers from that
(`decide`). -/

namespace Linger.App.Send

/-- What `send` answers, of the `total` bytes it was to send, once it heard `heard`: done when the
program was given them all; that no session has the name, `missing`, when none has or the program
ended before it was given any; not done when it ended before it was given them all, or `send` typed
nothing; and that it could not find out when the line ended before the holder said how many. -/
def decide (total : Nat) : Heard → Api.Found
  | .typed count => if total ≤ count then .done else if count = 0 then .missing else .refused
  | .cut => .unknown
  | .refused _ => .refused
  | .gone => .missing

end Linger.App.Send
