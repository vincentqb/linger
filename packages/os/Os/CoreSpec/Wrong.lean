module

public import Os.CoreSpec

public section

namespace Os.Wait

inductive Nap where
  | floorless
  | toDeadline
  | pastDeadline

@[expose]
def Nap.ms : Nap → (deadline step now : Nat) → Nat
  | .floorless, deadline, step, now => min step (deadline - now)
  | .toDeadline, deadline, _, now => deadline - now
  | .pastDeadline, _, step, _ => max step 1

@[expose]
def naps (nap : Nap) (next : (deadline step now : Nat) → Option Nat) (deadline step now : Nat) :
    Option Nat := (next deadline step now).map fun _ => nap.ms deadline step now

end Os.Wait

namespace Os.Write

@[expose]
def fullGone (size off : Nat) : Result → Next
  | .wrote n => if size ≤ off + n then .done else if n = 0 then .gone else .write (off + n)
  | .full | .gone => .gone

@[expose]
def zeroDone (size off : Nat) : Result → Next
  | .wrote n => if size ≤ off + n ∨ n = 0 then .done else .write (off + n)
  | .full => .await
  | .gone => .gone

@[expose]
def fromCount (size off : Nat) : Result → Next
  | .wrote n => if size ≤ off + n then .done else if n = 0 then .await else .write n
  | .full => .await
  | .gone => .gone

end Os.Write

namespace Os.Lock

@[expose]
def retriesForever (_attempt : Nat) (named : Bool) : Next := if named then .hold else .again

@[expose]
def neverAgain (_attempt : Nat) (named : Bool) : Next := if named then .hold else .busy

end Os.Lock
