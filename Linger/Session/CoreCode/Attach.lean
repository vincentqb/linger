module

public import Linger.Session.CoreCode.Wire
public import Linger.Session.CoreSpec.Attach
public import Terminal.CoreCode.Parser

public section

namespace Linger.Session.Attach

open Linger.Session.Wire (Msg)

structure Connection (D : Type) where
  decoder : D
  whole : Bool := false

structure Client (D P : Type) where
  mode : Mode
  size : UInt32 × UInt32
  typed : Bool := false
  asks : Nat := 0
  connection : Option (Connection D) := none
  waits : List Msg := []
  letIn : Bool := false
  futile : Nat := 0
  seen : P
  over : Bool := false
  held : Nat := 0
  keyless : Bool := false
  owed : Nat := 0
  spent : Bool := false

namespace Client

variable {D P : Type}

def start (blank : P) (mode : Mode) (cols rows : UInt32) : Client D P :=
  { mode, size := (cols, rows), seen := blank }

def says (c : Client D P) (message : Msg) : Client D P :=
  if c.connection.isSome then { c with waits := queued c.waits message } else c

def types (c : Client D P) (bytes : List UInt8) : Client D P × List Effect :=
  if c.mode == .readOnly || bytes.isEmpty then (c, [])
  else
    ({ c with
            typed := true
            held := if c.keyless then 0 else c.held + bytes.length }.says
        .typed,
      [.type bytes])

def tells (see : P → List UInt8 → P) (c : Client D P) (messages : List Msg) :
    Client D P × List Effect :=
  ({ c with
      seen := see c.seen (Wire.shown messages)
      owed := c.owed + (Wire.shown messages).length },
    messages.map .tell)

def ends (c : Client D P) (why : End) : Client D P × List Effect :=
  ({ mode := c.mode, size := c.size, seen := c.seen, over := true, held := c.held,
     keyless := c.keyless, owed := if why.shows then c.owed else 0, spent := c.spent },
    [.over why])

def hears (W : Wire.Codec) (see : P → List UInt8 → P) (c : Client W.D P)
    (connection : Connection W.D) (bytes : List UInt8) : Client W.D P × List Effect :=
  let (decoder, said) := W.feed connection.decoder bytes
  let news := said.takeWhile fun m => (End.of m).isNone
  let told :=
    news.filter fun
      | .offer _ => false
      | _ => true
  let line :=
    news.flatMap fun
      | .offer line => Offer.typed c.typed line
      | _ => []
  let flagged :=
    said.any fun
      | .saving .. => true
      | _ => false
  let (c, telling) := c.tells see told
  let (c, typing) := c.types line
  let (c, next) :=
    match (said.findSome? End.of).or (if W.failed decoder then some .lost else none) with
    | some why => c.ends why
    | none =>
      ({ c with
          asks := c.asks - told.count .done
          connection := some { decoder, whole := connection.whole || flagged }
          letIn := c.letIn || !said.isEmpty },
        [])
  (c, telling ++ typing ++ next)

def parts (see : P → List UInt8 → P) (edge : P → Bool) (c : Client D P)
    (connection : Connection D) : Client D P × List Effect :=
  let futile := if connection.whole then 0 else c.futile + 1
  let (c, telling) := c.tells see (if edge c.seen then [] else [.output [0x18]])
  let (c, next) :=
    if !c.letIn then c.ends .unanswered
    else
      if futileCap ≤ futile then c.ends .lost
      else
        ({ c with
            connection := none
            waits := []
            futile },
          [.connect])
  (c, telling ++ next)

def step (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool) (c : Client W.D P)
    (e : Event) : Client W.D P × List Effect :=
  match e with
  | .keyed count => ({ c with held := c.held - count }, [])
  | .unkeyed =>
    ({ c with
        held := 0, keyless := true },
      [])
  | .showed count => ({ c with owed := c.owed - count }, [])
  | .late => (if c.over then { c with spent := true } else c, [])
  | e =>
    if c.over then (c, [])
    else
      match e, c.connection with
      | .typed bytes, _ => c.types bytes
      | .sized cols rows, _ =>
        let news := c.mode == .writable && (cols, rows) != c.size
        let c := { c with size := (cols, rows) }
        (if news then c.says (.resize cols rows) else c, [])
      | .asked, _ => ({ c with asks := c.asks + 1 }.says .info, [])
      | .left, _ => c.ends .left
      | .joined, none =>
        ({ c with
            connection := some { decoder := W.start }
            waits := .attach c.mode c.size.1 c.size.2 :: List.replicate c.asks .info },
          [])
      | .gone, none => c.ends (if c.letIn then .lost else .unanswered)
      | .took, some _ => ({ c with waits := c.waits.tail }, [])
      | .heard bytes, some connection => c.hears W see connection bytes
      | .parted, some connection => c.parts see edge connection
      | _, _ => (c, [])

def wants (c : Client D P) : Wants where
  keys := if c.over then 0 else room c.held
  hears := c.connection.isSome && decide (c.owed < showCap)
  stays := !c.over || (!c.spent && (c.held != 0 || c.owed != 0))

end Client

end Linger.Session.Attach

namespace Linger.Session

@[expose]
def attach : Attach.Machine Terminal.Vt.Parser where
  S := Attach.Client wire.D Terminal.Vt.Parser
  start := Attach.Client.start (Terminal.Vt.Parser.of (Terminal.Vt.Vt.init 1 1))
  step := Attach.Client.step wire Terminal.Vt.Parser.feed Terminal.Vt.Parser.atBoundary
  waits := Attach.Client.waits
  wants := Attach.Client.wants
  patience := Attach.leaveMs
  seen := Attach.Client.seen

end Linger.Session
