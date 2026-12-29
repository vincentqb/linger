module

public section

/-! # What a remote attach does with what its person types

An attach on `name@host` types on a line whose other end its relay holds. The relay writes the
host's `serve` each read of that line, in order, once the host let the attach in, since a host
refuses what names an attach it has yet to answer. This module states what becomes of every byte
typed there (`Told`): it is written the host, in the order typed, or it is counted in what the
attach says once it left, as `remote_typed_told` states of linger's relay. -/

namespace Linger.App.Serve.Relay

/-- How many reads of its client's line wait at most for a host to let their attach in. -/
@[expose]
def waitingCap : Nat := 256

/-- What a remote attach's relay hears of what its person types, in order. -/
inductive Event where
  /-- A read of the line its client types on. -/
  | typed (bytes : List UInt8)
  /-- The host let the attach in. -/
  | admitted
  /-- The read that went next (`Ledger.next`) was written the host whole. -/
  | wrote
  /-- The client let its line go. -/
  | left
  /-- The host's transport takes nothing more: it stopped, or the relay ended. -/
  | stopped
  deriving DecidableEq, Repr

/-- What an event types: a read's bytes, and nothing of any other. -/
@[expose]
def Event.bytes : Event → List UInt8
  | .typed bytes => bytes
  | .admitted => []
  | .wrote => []
  | .left => []
  | .stopped => []

/-- All that was typed in a history, in order. -/
@[expose]
def typed (events : List Event) : List UInt8 := events.flatMap Event.bytes

/-- **What a relay did with what was typed**, after a history. -/
structure Ledger where
  /-- The reads it has yet to write the host, oldest first. -/
  waits : List (List UInt8) := []
  /-- Whether the host let the attach in. -/
  admitted : Bool := false
  /-- Whether its client let the line go. -/
  left : Bool := false
  /-- Whether the host's transport takes nothing more. -/
  stopped : Bool := false
  /-- How many bytes typed it will never write the host. -/
  unsent : Nat := 0

/-- How many bytes typed a relay has yet to write the host. -/
@[expose]
def Ledger.holds (l : Ledger) : Nat := (l.waits.map List.length).sum

/-- The read a relay writes the host next: the oldest that waits, once the host let the attach in,
since it refuses what names an attach it has yet to answer, and while its transport takes any. -/
@[expose]
def Ledger.next (l : Ledger) : Option (List UInt8) :=
  if l.admitted && !l.stopped then l.waits.head? else none

/-- Whether a relay reads its client's line: while the client holds it and the transport takes,
and then, until the host let the attach in, while fewer than `waitingCap` reads wait, and from then
on while none does, so that a host that takes nothing holds the client back, which holds its
person's terminal back, and nothing typed is dropped. -/
@[expose]
def Ledger.reads (l : Ledger) : Bool :=
  !l.left && !l.stopped && if l.admitted then l.waits.isEmpty else l.waits.length < waitingCap

/-- The ledger after an event: a read waits behind those that do, or is counted once the client let
the line go or the transport stopped; the read that went next waits no more once it was written; a
client that leaves changes nothing of what waits, which is still written once the host lets the
attach in; and once the transport stopped all that waits is counted, since none of it will be
written. -/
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

/-- The ledger of a history. -/
@[expose]
def Ledger.of (events : List Event) : Ledger := events.foldl Ledger.after {}

/-- **A remote attach's relay, as far as what is typed goes**: its state, how an event changes it,
the read it writes the host next, whether it reads its client's line, how many bytes typed it has
yet to write and how many it will never write. -/
structure Machine where
  /-- Its state. -/
  S : Type
  /-- Its state as the attach begins. -/
  start : S
  /-- Its state after an event. -/
  step : S → Event → S
  /-- The read it writes the host next, if any. -/
  next : S → Option (List UInt8)
  /-- Whether it reads its client's line. -/
  reads : S → Bool
  /-- How many bytes typed it has yet to write the host. -/
  holds : S → Nat
  /-- How many bytes typed it will never write the host: what the attach says once it left. -/
  unsent : S → Nat

/-- A relay's state after a history. -/
@[expose]
def Machine.after (R : Machine) (events : List Event) : R.S := events.foldl R.step R.start

/-- What a relay wrote the host whole in a history from the state `s`, in order: at each `wrote`,
the read that went next then. -/
@[expose]
def Machine.wrote (R : Machine) (s : R.S) : List Event → List UInt8
  | [] => []
  | event :: events =>
    (if event = .wrote then (R.next s).getD [] else []) ++ R.wrote (R.step s event) events

/-- **What is typed at a remote attach is written its host, in order, or told**
(`remote_typed_told`), of a relay `R`, after every history: the read it writes next, whether it
reads its client's line, what it has yet to write and what it will never write are the ledger's
(`Ledger.of`); what it wrote the host is the beginning of what was typed, in order and nothing of
it skipped; every other byte typed waits with it or is counted; and once the transport takes
nothing more nothing waits, so that every byte typed was written the host or is in the count the
attach says. -/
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

/-- A wrong relay: `R`, which counts nothing of what it will never write, as a relay that lets go
of what waits when its client leaves and says nothing of it would. -/
@[expose]
def untold (R : Machine) : Machine := { R with unsent := fun _ => 0 }

/-- A wrong relay: `R`, which writes the host what was typed before it let the attach in, which
the host refuses, so that what a person typed first is lost. -/
@[expose]
def eager (R : Machine) : Machine := { R with next := fun s => R.next (R.step s .admitted) }

/-- A wrong relay: `R`, which reads its client's line however much waits, so that what it holds
has no bound. -/
@[expose]
def greedy (R : Machine) : Machine := { R with reads := fun _ => true }

/-- A wrong relay: `R`, which writes the host nothing, and counts all that was typed at its end. -/
@[expose]
def idle (R : Machine) : Machine := { R with next := fun _ => none }

/-- A wrong relay: `R`, which gives up what waits as its client leaves, where the host may yet let
the attach in. -/
@[expose]
def hasty (R : Machine) : Machine :=
  { R with step := fun s event => R.step s (if event = .left then .stopped else event) }

/-- A wrong relay: `R`, which forgets the read behind each one it wrote, so that what the host
hears skips what was typed. -/
@[expose]
def skipping (R : Machine) : Machine :=
  { R with
    step := fun s event =>
      if event = .wrote then R.step (R.step s .wrote) .wrote else R.step s event }

end Machine

end Linger.App.Serve.Relay
