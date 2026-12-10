module

import all Linger.App.CoreCode.Send

/-! # What `send` answers

`send` answers that it delivered what it wrote exactly when its daemon confirmed it, by the `done`
that answers the `info` request written after its frames, and that it did not otherwise. -/

namespace Linger.App.Send

/-- **`send` answers done exactly when its daemon confirmed what it wrote**, and not done
otherwise, as when nothing came within its reply budget. -/
theorem decide_answers (heard : Heard) :
    decide heard = if heard = .confirmed then .done else .refused := by cases heard <;> rfl

end Linger.App.Send
