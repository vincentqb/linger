module

import Linger.App.CoreSpec.Wrong
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Kill

namespace Linger.App.Kill

theorem kill_answers (heard : Heard) :
    decide heard =
      if heard = .free ∨ heard = .newer ∨ heard = .ended then .answer .done else .again := by
  cases heard <;> simp [decide]

theorem byLock_newer : byLock .newer = .again := rfl

end Linger.App.Kill
