module

import Linger.App.CoreSpec.Wrong
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Kill

/-! # What `kill` answers

Once the daemon `kill` asked has taken the request, `kill` answers that it ended the session
exactly when a look finds no process holding the name, a newer session holding it, or the
daemon it asked saying that its session ended; and otherwise it looks again, whatever the time. -/

namespace Linger.App.Kill

/-- **`kill` answers what happened to the session it asked to end**: that it ended when the name
is free, a newer session holds it, or the daemon it asked says that its session ended, holding the
name only for its last writes; and nothing before that, when it looks again. -/
theorem kill_answers (heard : Heard) :
    decide heard =
      if heard = .free ∨ heard = .newer ∨ heard = .ended then .answer .done else .again := by
  cases heard <;> simp [decide]

/-- The rule before this one reads a name a newer session took as the session not ended, and looks
again. -/
theorem byLock_newer : byLock .newer = .again := rfl

end Linger.App.Kill
