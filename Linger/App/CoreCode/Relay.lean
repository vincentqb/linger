module

public import Linger.App.CoreSpec.Relay

public section

/-! # Linger.App.Serve.relay — what a remote attach's relay does with what is typed, one bundle

What the relay of an attach on `name@host` holds of what its person types (`Relay.Held`): the reads
of its client's line it has yet to write the host, in order, and how many bytes they are; whether
the host let the attach in, the client let its line go and the host's transport stopped; and how
many bytes typed it will never write the host. An event changes it as the spec's ledger says
(`Held.step`, `Relay.Ledger.after`), which `remote_typed_told` states of the bundle, `relay`: the
relay's loop reads its client's line, writes the host and counts what it says once the attach left
as the bundle says, and decides nothing beside it. -/

namespace Linger.App.Serve.Relay

/-- What a relay holds of what its person typed. -/
structure Held where
  /-- The reads it has yet to write the host, oldest first. -/
  waits : List (List UInt8) := []
  /-- How many bytes those reads are. -/
  bytes : Nat := 0
  /-- Whether the host let the attach in. -/
  admitted : Bool := false
  /-- Whether its client let the line go. -/
  left : Bool := false
  /-- Whether the host's transport takes nothing more. -/
  stopped : Bool := false
  /-- How many bytes typed it will never write the host. -/
  unsent : Nat := 0

/-- The read a relay writes the host next: the oldest that waits, once the host let the attach in
and while its transport takes any. -/
def Held.next (h : Held) : Option (List UInt8) :=
  if h.admitted && !h.stopped then h.waits.head? else none

/-- Whether a relay reads its client's line: while the client holds it and the transport takes, and
then, until the host let the attach in, while fewer than `waitingCap` reads wait, and from then on
while none does. -/
def Held.reads (h : Held) : Bool :=
  !h.left && !h.stopped && if h.admitted then h.waits.isEmpty else h.waits.length < waitingCap

/-- What a relay holds after an event: a read waits behind those that do, or is counted once the
client let the line go or the transport stopped; the read that went next waits no more once it was
written; and once the transport stopped all that waits is counted. -/
def Held.step (h : Held) : Event → Held
  | .typed read =>
    if h.left || h.stopped then { h with unsent := h.unsent + read.length }
    else
      { h with
        waits := h.waits ++ [read], bytes := h.bytes + read.length }
  | .admitted => { h with admitted := true }
  | .wrote =>
    match h.next with
    | some read =>
      { h with
        waits := h.waits.tail, bytes := h.bytes - read.length }
    | none => h
  | .left => { h with left := true }
  | .stopped =>
    { h with
      stopped := true, unsent := h.unsent + h.bytes, waits := [], bytes := 0 }

end Linger.App.Serve.Relay

namespace Linger.App.Serve

/-- A remote attach's relay, as far as what is typed goes, the bundle `remote_typed_told` states:
its states are `Relay.Held`, as an attach begins one that holds nothing, and each other field is the
function of its name, which the `WorldCode` modules call through the bundle. -/
def relay : Relay.Machine where
  S := Relay.Held
  start := {}
  step := Relay.Held.step
  next := Relay.Held.next
  reads := Relay.Held.reads
  holds := Relay.Held.bytes
  unsent := Relay.Held.unsent

end Linger.App.Serve
