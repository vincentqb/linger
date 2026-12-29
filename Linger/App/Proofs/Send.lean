module

import all Linger.App.CoreCode.Send

namespace Linger.App.Send

theorem decide_answers :
    (∀ total count,
        decide total (.typed count) =
          if total ≤ count then .done else if count = 0 then .missing else .refused) ∧
      (∀ total, decide total .cut = .unknown) ∧
      (∀ total why, decide total (.refused why) = .refused) ∧
      ∀ total, decide total .gone = .missing :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

end Linger.App.Send
