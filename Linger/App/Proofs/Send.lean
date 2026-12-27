module

import all Linger.App.CoreCode.Send

/-! # What `send` answers

`send` answers that it is done exactly when the session's holder said that the program was given
every byte it was to send; that no session has the name when none has or the program ended before it
was given any; that it could not find out only when the line ended before the holder said how many;
and that it is not done otherwise. -/

namespace Linger.App.Send

/-- **`send` answers done exactly when the program was given all it was to send**, that no session
has the name when none has or the program ended before it was given any, not done when it ended
before it was given them all, or `send` typed nothing, and that it could not find out of a line that
ended before the holder said how many. -/
theorem decide_answers :
    (∀ total count,
        decide total (.typed count) =
          if total ≤ count then .done else if count = 0 then .missing else .refused) ∧
      (∀ total, decide total .cut = .unknown) ∧
      (∀ total why, decide total (.refused why) = .refused) ∧
      ∀ total, decide total .gone = .missing :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

end Linger.App.Send
