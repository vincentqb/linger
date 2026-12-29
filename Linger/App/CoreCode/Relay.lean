module

public import Linger.App.CoreSpec.Relay

public section

namespace Linger.App.Serve.Relay

structure Held where
  waits : List (List UInt8) := []
  bytes : Nat := 0
  admitted : Bool := false
  left : Bool := false
  stopped : Bool := false
  unsent : Nat := 0

def Held.next (h : Held) : Option (List UInt8) :=
  if h.admitted && !h.stopped then h.waits.head? else none

def Held.reads (h : Held) : Bool :=
  !h.left && !h.stopped && if h.admitted then h.waits.isEmpty else h.waits.length < waitingCap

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

def relay : Relay.Machine where
  S := Relay.Held
  start := {}
  step := Relay.Held.step
  next := Relay.Held.next
  reads := Relay.Held.reads
  holds := Relay.Held.bytes
  unsent := Relay.Held.unsent

end Linger.App.Serve
