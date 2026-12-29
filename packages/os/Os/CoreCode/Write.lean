module

public import Os.CoreSpec

public section

namespace Os.Write

def next (size off : Nat) : Result → Next
  | .wrote n => if size ≤ off + n then .done else if n = 0 then .await else .write (off + n)
  | .full => .await
  | .gone => .gone

end Os.Write
