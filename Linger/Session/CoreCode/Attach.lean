module

public import Linger.Session.CoreCode.Wire
public import Linger.Session.CoreSpec.Attach
public import Terminal.CoreCode.Parser

public section

/-! # Linger.Session.Attach — a session's client

The machine of whoever attaches to a session, the bundle `Linger.Session.attach` of the spec's
`Attach.Machine`. Its executor tells it what becomes of the attach, does what it answers, writes
what it has yet to say on its connection, and waits for what it says it waits for (`Client.wants`).
It keeps what the spec's ledger holds (`Attach.Ledger`), but of its connection's reads only what the
decoder makes of them, and of what it told only what its terminal's parser came to, so that what it
keeps does not grow with what the session says. `Linger/Session/Proofs/Attach.lean` shows that it
does what the ledger says after every history, on any wire. -/

namespace Linger.Session.Attach

open Linger.Session.Wire (Msg)

/-- What a client keeps of its connection, `D` what its wire's decoder is. -/
structure Connection (D : Type) where
  /-- What the decoder made of its reads. -/
  decoder : D
  /-- Whether the session's repaint on it was whole. -/
  whole : Bool := false

/-- What a client keeps, `D` what its wire's decoder is and `P` what its terminal's parser is. -/
structure Client (D P : Type) where
  /-- Whether it attached to type or to look. -/
  mode : Mode
  /-- Its terminal's size. -/
  size : UInt32 × UInt32
  /-- Whether anything was typed. -/
  typed : Bool := false
  /-- How often its person asked and was not told yet. -/
  asks : Nat := 0
  /-- Its connection, while it has one. -/
  connection : Option (Connection D) := none
  /-- What it has yet to say on its connection, in order. -/
  waits : List Msg := []
  /-- Whether the session ever said anything. -/
  letIn : Bool := false
  /-- How many connections in a row ended before the session's repaint on them was whole. -/
  futile : Nat := 0
  /-- What its terminal's parser came to of what it told. -/
  seen : P
  /-- Whether it is over. -/
  over : Bool := false
  /-- How many bytes it typed that the session's keyboard has yet to take. -/
  held : Nat := 0
  /-- Whether the session's keyboard takes no more. -/
  keyless : Bool := false
  /-- How many bytes it showed its person that they have yet to take. -/
  owed : Nat := 0
  /-- Whether its leaving took as long as it gives it. -/
  spent : Bool := false

namespace Client

variable {D P : Type}

/-- A client that attaches from a terminal of this many columns and rows, whose parser is `blank`
before it is told anything. -/
def start (blank : P) (mode : Mode) (cols rows : UInt32) : Client D P :=
  { mode, size := (cols, rows), seen := blank }

/-- A client that says one more message, which waits for its connection, when it has one. -/
def says (c : Client D P) (message : Msg) : Client D P :=
  if c.connection.isSome then { c with waits := queued c.waits message } else c

/-- A client that types these bytes and says that it did, unless there are none or it attached to
look: the session's keyboard has yet to take them, unless it takes no more. -/
def types (c : Client D P) (bytes : List UInt8) : Client D P × List Effect :=
  if c.mode == .readOnly || bytes.isEmpty then (c, [])
  else
    ({ c with
            typed := true
            held := if c.keyless then 0 else c.held + bytes.length }.says
        .typed,
      [.type bytes])

/-- A client that tells its person these messages, which its terminal's parser sees and which its
person has yet to take. -/
def tells (see : P → List UInt8 → P) (c : Client D P) (messages : List Msg) :
    Client D P × List Effect :=
  ({ c with
      seen := see c.seen (Wire.shown messages)
      owed := c.owed + (Wire.shown messages).length },
    messages.map .tell)

/-- A client that ends, for this reason, and keeps no more than what it told and what it holds for
the session's keyboard and, where the session ended, for its person (`End.shows`): at any other end
it drops what its person has yet to take. -/
def ends (c : Client D P) (why : End) : Client D P × List Effect :=
  ({ mode := c.mode, size := c.size, seen := c.seen, over := true, held := c.held,
     keyless := c.keyless, owed := if why.shows then c.owed else 0, spent := c.spent },
    [.over why])

/-- A client whose connection brought these bytes: it tells its person what they say before what
ends the attach, but for the line a resume offers, which it types unless anything was typed
before. -/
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

/-- A client whose connection ended: it ends what that left its terminal inside of, and connects
again, unless the session never said anything, or `futileCap` connections in a row ended before the
session's repaint on them was whole. -/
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

/-- **What a client does at an event**, on the wire `W` and with a parser that `see`s bytes and
tells whether it stands between two sequences and characters (`edge`), and the client after it:
nothing at an event that cannot become of it (`Ledger.can`). What the session's keyboard and its
person take of what it holds for them, it counts whether it is over or not. -/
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

/-- **What a client waits for** (`Ledger.wants`): what its person types, a whole read while the
session's keyboard has yet to take less than `holdCap` of what it typed; its connection, while its
person has yet to take less than `showCap` of what it showed them; and, once it is over, what it
holds for either to be taken, which is nothing for its person unless the session ended (`ends`),
until its leaving took as long as it gives it. -/
def wants (c : Client D P) : Wants where
  keys := if c.over then 0 else room c.held
  hears := c.connection.isSome && decide (c.owed < showCap)
  stays := !c.over || (!c.spent && (c.held != 0 || c.owed != 0))

end Client

end Linger.Session.Attach

namespace Linger.Session

/-- **linger's client**, on linger's wire and with the emulator's parser: what it types, tells its
person and says to its session, when it connects again, why it ends, what it waits for and how long
it gives its leaving. -/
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
