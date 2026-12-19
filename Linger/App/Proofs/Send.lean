module

import all Linger.App.CoreCode.Send

/-! # What `send` answers

`send` answers that it delivered what it wrote exactly when its daemon confirmed it, by the `done`
that answers each `info` request written after its frames, and told it that it dropped none of it;
that it was late when the daemon answered nothing in time, so that it sent nothing; that it could
not find out when it wrote what the daemon did not confirm, with no drop told; that no session has
the name, `missing`, when no daemon answers for it or its daemon says that its session ended, for
both alike; and that it did not otherwise. -/

namespace Linger.App.Send

/-- **`send` answers done exactly when its daemon confirmed all it wrote and dropped none of it**,
late when the daemon answered nothing in time, so that it sent nothing, that it could not find out
when it wrote what the daemon did not confirm, with no drop told, that no session has the name when
no daemon answers for it, and the same when its daemon says that its session ended, and not done
otherwise. -/
theorem decide_answers :
    (∀ dropped, decide (.confirmed dropped) = if dropped = 0 then .done else .refused) ∧
      decide .unanswered = .late ∧
      (∀ dropped why, decide (.cut dropped why) = .refused) ∧
      (∀ dropped why,
        decide (.unconfirmed dropped why) = if dropped = 0 then .unknown else .refused) ∧
      decide .gone = .missing ∧
      decide .ended = decide .gone := ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

end Linger.App.Send
