module

import Linger.Session.CoreSpec
import all Terminal.CoreCode.Render

/-! # Outbox fixtures — the daemon's limits, held to what they name

`Linger/Session/Proofs/Outbox.lean` proves what an outbox does under any limits. This holds the one
of the daemon's limits that a repaint sets to the repaint, whose code no module of claims imports.
-/

namespace Linger.Session.Outbox.Tests

/-- What a client may be owed however old is the history its repaint would write it, so that one
drawn anew was owed more than that. -/
example : Outbox.limits.redraw = Terminal.Render.sbReplayBytes := rfl

end Linger.Session.Outbox.Tests
