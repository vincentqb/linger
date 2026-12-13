module

public import Os.CoreSpec

public section

/-! # The OS boundary's wrong parts

The wrong decisions the kills put in place of a wait's, a full write's and a lock's, over
`Os.CoreSpec`. `Challenge.lean` imports this module for its kills. Bodies are exposed: each
definition here is its own specification. -/

namespace Os.Wait

/-- How a wrong wait's naps go wrong, each against one bound `wait_ends` states of a nap. -/
inductive Nap where
  /-- It naps as long as the step, never past the deadline, with no floor of 1 ms: a wait whose
  step is 0 naps 0 ms and looks again at once. -/
  | floorless
  /-- It naps until the deadline, whatever the step. -/
  | toDeadline
  /-- It naps as long as the step, at least 1 ms, even past the deadline. -/
  | pastDeadline

/-- How long a wait with `deadline` on the monotonic clock and step `step` naps, asked at `now`,
as the pick says. -/
@[expose]
def Nap.ms : Nap → (deadline step now : Nat) → Nat
  | .floorless, deadline, step, now => min step (deadline - now)
  | .toDeadline, deadline, _, now => deadline - now
  | .pastDeadline, _, step, _ => max step 1

/-- A wrong wait: one that gives up when `next` does and otherwise naps as `nap` picks
(`Nap.ms`). The headline about waits rejects each pick at the bound on naps it breaks: no floor at
a step of 0, napping to the deadline at a step of 1 with 3 ms left, and napping the step at a step
of 2 with 1 ms left. -/
@[expose]
def naps (nap : Nap) (next : (deadline step now : Nat) → Option Nat) (deadline step now : Nat) :
    Option Nat := (next deadline step now).map fun _ => nap.ms deadline step now

end Os.Wait

namespace Os.Write

/-- A wrong decision: it takes a full descriptor for a reader that is gone, which stops the write,
and otherwise decides as a full write must. The headline about full writes is shown to reject
it. -/
@[expose]
def fullGone (size off : Nat) : Result → Next
  | .wrote n => if size ≤ off + n then .done else if n = 0 then .gone else .write (off + n)
  | .full | .gone => .gone

/-- A wrong decision: it takes an attempt that wrote nothing for the end of the write, which stops
the write with bytes left to write, and otherwise decides as a full write must. The headline about
full writes rejects it at an attempt that wrote nothing of one byte, after which a full write
waits. -/
@[expose]
def zeroDone (size off : Nat) : Result → Next
  | .wrote n => if size ≤ off + n ∨ n = 0 then .done else .write (off + n)
  | .full => .await
  | .gone => .gone

/-- A wrong decision: it writes on from the count an attempt wrote, which is where the attempt
stopped only when it began at offset 0, and otherwise decides as a full write must. The headline
about full writes rejects it at an attempt from offset 1 that wrote 2 of 10 bytes, after which a
full write goes on from offset 3 and it from offset 2. -/
@[expose]
def fromCount (size off : Nat) : Result → Next
  | .wrote n => if size ≤ off + n then .done else if n = 0 then .await else .write n
  | .full => .await
  | .gone => .gone

end Os.Write

namespace Os.Lock

/-- A wrong decision: it keeps the lock when the path names the file it holds, and otherwise
always lets it go and locks the path's file again, never answering that another process holds
the lock. The headline about locks rejects it at the last attempt, after which no attempt is
left. -/
@[expose]
def retriesForever (_attempt : Nat) (named : Bool) : Next := if named then .hold else .again

/-- A wrong decision: it keeps the lock when the path names the file it holds, and otherwise
answers at once that another process holds the lock, never locking the path's file again, so that
a take whose lock file its holder deleted meanwhile reports the lock held. The headline about
locks rejects it at the first attempt, which the specification's decision locks again. -/
@[expose]
def neverAgain (_attempt : Nat) (named : Bool) : Next := if named then .hold else .busy

end Os.Lock
