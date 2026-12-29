module

public section

namespace Os

@[expose]
def hangMs : Nat := 10000

inductive Found (α : Type) where
  | missing
  | found (a : α)
  | failed (why : String)
  deriving Repr, DecidableEq

@[expose]
def Found.ofOption {α : Type} : Option α → Found α
  | none => .missing
  | some a => .found a

end Os

namespace Os.Place

structure Flushes where
  bytes : Bool
  directory : Bool
  deriving Repr, DecidableEq

end Os.Place

namespace Os.Wait

inductive Ends (next : Nat → Option Nat) (after : Nat → Nat → Nat) : Nat → Nat → Prop where
  | missed {now : Nat} (h : next now = none) : Ends next after now 1
  |
  slept {now ms looks : Nat} (h : next now = some ms)
    (rest : Ends next after (after now ms) looks) : Ends next after now (looks + 1)

end Os.Wait

namespace Os.Write

inductive Result where
  | wrote (n : Nat)
  | full
  | gone
  deriving Repr, DecidableEq

inductive Next where
  | write (off : Nat)
  | await
  | done
  | gone
  deriving Repr, DecidableEq

end Os.Write

namespace Os.Connect

inductive Failure where
  | busy
  | refused
  | missing
  | failed
  deriving Repr, DecidableEq

end Os.Connect

namespace Os.Lock

inductive Next where
  | hold
  | again
  | busy
  deriving Repr, DecidableEq

@[expose]
def Next.of (attempts attempt : Nat) (named : Bool) : Next :=
  if named then .hold else if attempt + 1 < attempts then .again else .busy

end Os.Lock

namespace Os.Listen

inductive Endpoint where
  | unix (path : String) (stream : Bool)
  | tcp (port : Nat)
  | udp (port : Nat)
  deriving Repr, DecidableEq

@[expose]
def Endpoint.port : Endpoint → Option Nat
  | .unix .. => none
  | .tcp port | .udp port => some port

end Os.Listen

namespace Os.Exec

@[expose]
def argCap : Nat := 6 * 1024 * 1024

end Os.Exec

namespace Os.Signal

@[expose]
def kinds : List UInt8 := [0, 1, 2, 3, 15]

end Os.Signal
