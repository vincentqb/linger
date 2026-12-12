module

import all Linger.App.CoreCode.Send

/-! # What `send` answers

`send` answers that it delivered what it wrote exactly when its daemon confirmed it, by the `done`
that answers each `info` request written after its frames, and told it that it dropped none of it;
that it was late when the daemon answered nothing in time, so that it sent nothing; that it could
not find out when it wrote what the daemon did not confirm, with no drop told; and that it did not
otherwise. -/

namespace Linger.App.Send

/-- **`send` answers done exactly when its daemon confirmed all it wrote and dropped none of it**,
late when the daemon answered nothing in time, so that it sent nothing, that it could not find out
when it wrote what the daemon did not confirm, with no drop told, and not done otherwise. -/
theorem decide_answers :
    (∀ dropped, decide (.confirmed dropped) = if dropped = 0 then .done else .refused) ∧
      decide .unanswered = .late ∧
      (∀ dropped why, decide (.cut dropped why) = .refused) ∧
      ∀ dropped why,
        decide (.unconfirmed dropped why) = if dropped = 0 then .unknown else .refused :=
  ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Linger.App.Send
