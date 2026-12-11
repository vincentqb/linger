module

public import Os.CoreSpec
import all Os.CoreCode.Tool

/-! # A tool linger runs is given the hang bound -/

namespace Os.Tool

/-- **A tool is given as long as any peer**: its patience is the hang bound. -/
theorem patient : Os.hangMs ≤ patienceMs := Nat.le_refl _

end Os.Tool
