module

public section

namespace Linger.App.Serve.Relay

@[expose]
def waitingCap : Nat := 256

inductive Event where
  | typed (bytes : List UInt8)
  | admitted
  | wrote
  | left
  | stopped
  deriving DecidableEq, Repr

@[expose]
def Event.bytes : Event → List UInt8
  | .typed bytes => bytes
  | .admitted => []
  | .wrote => []
  | .left => []
  | .stopped => []

@[expose]
def typed (events : List Event) : List UInt8 := events.flatMap Event.bytes

structure Ledger where
  waits : List (List UInt8) := []
  admitted : Bool := false
  left : Bool := false
  stopped : Bool := false
  unsent : Nat := 0

@[expose]
def Ledger.holds (l : Ledger) : Nat := (l.waits.map List.length).sum

@[expose]
def Ledger.next (l : Ledger) : Option (List UInt8) :=
  if l.admitted && !l.stopped then l.waits.head? else none

@[expose]
def Ledger.reads (l : Ledger) : Bool :=
  !l.left && !l.stopped && if l.admitted then l.waits.isEmpty else l.waits.length < waitingCap

@[expose]
def Ledger.after (l : Ledger) : Event → Ledger
  | .typed bytes =>
    if l.left || l.stopped then { l with unsent := l.unsent + bytes.length }
    else { l with waits := l.waits ++ [bytes] }
  | .admitted => { l with admitted := true }
  | .wrote => if l.next.isSome then { l with waits := l.waits.tail } else l
  | .left => { l with left := true }
  | .stopped =>
    { l with
      stopped := true, unsent := l.unsent + l.holds, waits := [] }

@[expose]
def Ledger.of (events : List Event) : Ledger := events.foldl Ledger.after {}

structure Machine where
  S : Type
  start : S
  step : S → Event → S
  next : S → Option (List UInt8)
  reads : S → Bool
  holds : S → Nat
  unsent : S → Nat

@[expose]
def Machine.after (R : Machine) (events : List Event) : R.S := events.foldl R.step R.start

@[expose]
def Machine.wrote (R : Machine) (s : R.S) : List Event → List UInt8
  | [] => []
  | event :: events =>
    (if event = .wrote then (R.next s).getD [] else []) ++ R.wrote (R.step s event) events

@[expose, reducible]
def Told (R : Machine) : Prop :=
  (∀ events : List Event,
      R.next (R.after events) = (Ledger.of events).next ∧
        R.reads (R.after events) = (Ledger.of events).reads ∧
        R.holds (R.after events) = (Ledger.of events).holds ∧
        R.unsent (R.after events) = (Ledger.of events).unsent) ∧
    (∀ events : List Event, R.wrote R.start events <+: typed events) ∧
    (∀ events : List Event,
      (typed events).length =
        (R.wrote R.start events).length + R.holds (R.after events) + R.unsent (R.after events)) ∧
    ∀ events : List Event, R.holds (R.after (events ++ [.stopped])) = 0

namespace Machine

@[expose]
def untold (R : Machine) : Machine := { R with unsent := fun _ => 0 }

@[expose]
def eager (R : Machine) : Machine := { R with next := fun s => R.next (R.step s .admitted) }

@[expose]
def greedy (R : Machine) : Machine := { R with reads := fun _ => true }

@[expose]
def idle (R : Machine) : Machine := { R with next := fun _ => none }

@[expose]
def hasty (R : Machine) : Machine :=
  { R with step := fun s event => R.step s (if event = .left then .stopped else event) }

@[expose]
def skipping (R : Machine) : Machine :=
  { R with
    step := fun s event =>
      if event = .wrote then R.step (R.step s .wrote) .wrote else R.step s event }

end Machine

end Linger.App.Serve.Relay
