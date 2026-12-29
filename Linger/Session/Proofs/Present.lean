module

import all Linger.Session.CoreCode

namespace Linger.Session

theorem step_observed (s : State) (o : Observation) :
    (step s (.observed o)).1 = { s with observed := some o } := rfl

theorem infoFields_foreground (s : State) (o : Observation) {fg : Foreground}
    (h : o.foreground = some fg) :
    ("fg", String.intercalate " " fg.argv) ∈ infoFields (step s (.observed o)).1 ∧
      ("fgpid", toString fg.pid) ∈ infoFields (step s (.observed o)).1 ∧
      ("fgdir", fg.dir) ∈ infoFields (step s (.observed o)).1 := by
  rw [step_observed]
  simp [infoFields, presentFields, State.owned, h]

theorem infoFields_echo (s : State) (o : Observation) {on : Bool} (h : o.echo = some on) :
    ("echo", toString on) ∈ infoFields (step s (.observed o)).1 := by
  rw [step_observed]
  simp [infoFields, presentFields, State.owned, h]

end Linger.Session
