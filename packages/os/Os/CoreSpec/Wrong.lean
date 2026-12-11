module

public import Os.CoreSpec

public section

/-! # The OS boundary's wrong parts

The wrong decision a kill puts in place of a full write's, over `Os.CoreSpec`. `Challenge.lean`
imports this module for its kills. Bodies are exposed: each definition here is its own
specification. -/

namespace Os.Write

/-- A wrong decision: it takes a full descriptor for a reader that is gone, which stops the write,
and otherwise decides as a full write must. The headline about full writes is shown to reject
it. -/
@[expose]
def fullGone (size off : Nat) : Result → Next
  | .wrote n => if size ≤ off + n then .done else if n = 0 then .gone else .write (off + n)
  | .full | .gone => .gone

end Os.Write
