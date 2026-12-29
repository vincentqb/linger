module

public section

namespace Os.Wait

def next (deadline step now : Nat) : Option Nat :=
  if deadline ≤ now then none else some (min (max step 1) (deadline - now))

end Os.Wait
