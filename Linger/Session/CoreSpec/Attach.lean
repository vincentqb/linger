module

public import Linger.Session.CoreSpec.Events
public import Linger.Session.CoreSpec.Offer
public import Linger.Session.CoreSpec.Values

public section

/-! # A session's client

Whoever attaches to a session is one client, the terminal `attach` runs on, an attach, a table or a
watch of `serve`'s, and does as `Attach.GoesOn` states. Two things lead from it to the session. What
its person types goes on the session's keyboard, which the session's holder reads, the moment it is
typed: nothing the session's worker does or fails to do holds it up, loses it or puts it out of
order. All the rest goes over a connection to the worker, which may end at any instant and costs the
client nothing: it connects again, says its size again, and shows the repaint the next worker sends.
It ends when its person leaves, when the session tells it why, or when no worker of the session's
holds. What it waits for is its machine's to say (`Wants`): it reads what its person types whatever
they have yet to take of what it showed them, and its leaving takes `leaveMs` at most. -/

namespace Linger.Session.Attach

open Linger.Session.Wire (Msg)

/-! ## What it reads of its terminal -/

/-- How many bytes of its terminal an attach client reads at once: one read, 64 KiB, the most a
read of the os package takes. -/
@[expose]
def readCap : Nat := 65536

/-- How many typed bytes an attach client holds that the session's keyboard has not taken before it
reads its terminal no further: 1 MiB, so that it hears the detach key through all but the longest
paste into a program that reads nothing. -/
@[expose]
def holdCap : Nat := 1048576

/-- **How many bytes an attach client reads next of its terminal**, holding `held` typed bytes the
session's keyboard has not yet taken: a whole read, `readCap` bytes, while it holds less than
`holdCap`, so that no read of its own splits a key the terminal wrote at once, the detach key among
them, and none once it holds as much. A program that reads nothing fills what its session keeps for
it and then the client's hold, and then holds the terminal back, where what a person types waits, as
it waits for any program that reads slowly: the client drops none of it. -/
@[expose]
def room (held : Nat) : Nat := if held < holdCap then readCap else 0

/-- How many bytes an attach client shows its person that they have yet to take before it reads its
connection no further: a read's worth, 64 KiB, so that what a person is slow to take waits in the
session's worker, which repaints for a client that falls behind, and never fills the client. -/
@[expose]
def showCap : Nat := 65536

/-- How long a client that is over gives the session's keyboard to take what it typed and its person
to take what it showed, in milliseconds, before it ends holding them: the hang bound, 10 s. -/
@[expose]
def leaveMs : Nat := Os.hangMs

/-! ## What becomes of it and what it does -/

/-- What becomes of an attach: what its person does, then what its connection does. -/
inductive Event where
  /-- Its person typed these bytes. -/
  | typed (bytes : List UInt8)
  /-- Its person's terminal is this size, 0 in either for a terminal with none. -/
  | sized (cols rows : UInt32)
  /-- Its person asks to be told, by a `done`, once the session read all the client said before. -/
  | asked
  /-- Its person left. -/
  | left
  /-- A connection to the session opened. -/
  | joined
  /-- The connection began to take the first message that waits for it. -/
  | took
  /-- A read of the connection brought these bytes. -/
  | heard (bytes : List UInt8)
  /-- The connection ended. -/
  | parted
  /-- Nothing takes a connection to the session any more. -/
  | gone
  /-- The session's keyboard took this many more of the bytes typed on it. -/
  | keyed (count : Nat)
  /-- The session's keyboard takes no more, its holder having closed the line, as it does once the
  program ended. -/
  | unkeyed
  /-- Its person took this many more of the bytes it showed them. -/
  | showed (count : Nat)
  /-- Its leaving took as long as it gives it (`leaveMs`). -/
  | late
  deriving Repr, DecidableEq

/-- Why an attach is over. -/
inductive End where
  /-- Its person left. -/
  | left
  /-- A command detached it. -/
  | detached
  /-- The session ended this way. -/
  | ended (ending : Ending)
  /-- The session's program ended with this status, which is all an older linger's host tells. -/
  | status (status : UInt32)
  /-- The session refused it, and said why. -/
  | refused (why : List UInt8)
  /-- The session closed its first connection before it said anything, as one that ends does. -/
  | unanswered
  /-- No worker of the session holds, or what it says cannot be read. -/
  | lost
  deriving Repr, DecidableEq

/-- What a client does. -/
inductive Effect where
  /-- Type these bytes on the session's keyboard. -/
  | type (bytes : List UInt8)
  /-- Tell its person this message of the session's. -/
  | tell (message : Msg)
  /-- Connect to the session again. -/
  | connect
  /-- End, for this reason. -/
  | over (why : End)
  deriving Repr, DecidableEq

/-- Why a message of the session's ends an attach, when it does. -/
@[expose]
def End.of : Msg → Option End
  | .ended outcome => some (.ended (.program outcome))
  | .saved signal => some (.ended (.saved signal))
  | .exited code => some (.status code)
  | .err why => some (.refused why)
  | .detached => some .detached
  | _ => none

/-- Whether an attach that ends for this reason still shows its person what they have yet to take:
as the session ends, the last of what it showed. One that ends for any other drops that, so that a
person who leaves waits for nothing they are no longer there to see. -/
@[expose]
def End.shows : End → Bool
  | .ended _ | .status _ => true
  | _ => false

/-! ## What waits for its connection -/

/-- What waits for a connection once the client says one more message: a size takes the place of one
that waits, and that the client typed last waits once, or not at all where a size does, which says
as much; so that a worker that reads nothing costs the client no more than what it asks. -/
@[expose]
def queued (waits : List Msg) (message : Msg) : List Msg :=
  let size : Msg → Bool := fun
    | .attach .. | .resize .. => true
    | _ => false
  match message with
  | .resize cols rows =>
    if waits.any size then
      waits.map fun
        | .attach mode _ _ => .attach mode cols rows
        | .resize _ _ => .resize cols rows
        | m => m
    else waits ++ [message]
  | .typed => if waits.any fun m => size m || m == .typed then waits else waits ++ [message]
  | _ => waits ++ [message]

/-! ## What it came to -/

/-- **What an attach came to**, of all that became of it. -/
structure Ledger where
  /-- Its terminal's size. -/
  size : UInt32 × UInt32
  /-- Whether anything was typed. -/
  typed : Bool := false
  /-- How often its person asked and was not told yet. -/
  asks : Nat := 0
  /-- What its connection brought, read by read; none while it has no connection. -/
  reads : Option (List (List UInt8)) := none
  /-- What it has yet to say on its connection, in order. -/
  waits : List Msg := []
  /-- Whether the session ever said anything. -/
  letIn : Bool := false
  /-- How many connections in a row ended before the session's repaint on them was whole. -/
  futile : Nat := 0
  /-- What it told its person, in order. -/
  told : List Msg := []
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

/-- How many connections in a row may end before the session's repaint on them was whole and get
another: a client whose repaint ends every worker of its session would else end one after another
for good, and every other client's connection with each. -/
@[expose]
def futileCap : Nat := 3

/-- What a read of a connection says, of the reads before it. -/
@[expose]
def said (W : Wire.Codec) (reads : List (List UInt8)) (bytes : List UInt8) : List Msg :=
  (W.feed (Wire.feedAll W.feed W.start reads).1 bytes).2

/-- What a read of a connection says before what ends the attach (`End.of`), which nothing
follows. -/
@[expose]
def news (W : Wire.Codec) (reads : List (List UInt8)) (bytes : List UInt8) : List Msg :=
  (said W reads bytes).takeWhile fun m => (End.of m).isNone

/-- Whether the session's repaint on a connection was whole, by all its reads: whether its saves'
flags came, which follow it. -/
@[expose]
def whole (W : Wire.Codec) (reads : List (List UInt8)) : Bool :=
  (Wire.feedAll W.feed W.start reads).2.any fun
    | .saving .. => true
    | _ => false

/-- **What an attach types at an event**, unless it attached to look: what its person types, as it
is and at once, whatever its connection does; and the line a resume offers it, unless anything was
typed before (`Offer.typed`). -/
@[expose]
def Ledger.types (W : Wire.Codec) (mode : Mode) (l : Ledger) (e : Event) : List UInt8 :=
  if mode == .readOnly then []
  else
    match e with
    | .typed bytes => bytes
    | .heard bytes =>
      (news W (l.reads.getD []) bytes).flatMap fun
        | .offer line => Offer.typed l.typed line
        | _ => []
    | _ => []

/-- **What an attach tells its person at an event**: what a read of its connection says, up to what
ends the attach, but for the line it types; and, of a connection that ended inside a sequence or a
character of what it told (`edge`), CAN, which ends it, so that the next repaint begins between
two. -/
@[expose]
def Ledger.tells {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (l : Ledger) : Event → List Msg
  | .heard bytes =>
    (news W (l.reads.getD []) bytes).filter fun
      | .offer _ => false
      | _ => true
  | .parted => if edge (see blank (Wire.shown l.told)) then [] else [.output [0x18]]
  | _ => []

/-- How many connections in a row ended before the session's repaint on them was whole, once this
one ends. -/
@[expose]
def Ledger.vain (W : Wire.Codec) (l : Ledger) : Nat :=
  if whole W (l.reads.getD []) then 0 else l.futile + 1

/-- **Why an attach ends at an event**, when it does: its person left; the session said why; no
worker of the session takes a connection, or holds one long enough to repaint it, `futileCap` times
in a row, or says what can be read; or its first connection ended before the session said
anything. -/
@[expose]
def Ledger.ends (W : Wire.Codec) (l : Ledger) : Event → Option End
  | .left => some .left
  | .gone => some (if l.letIn then .lost else .unanswered)
  | .heard bytes =>
    ((said W (l.reads.getD []) bytes).findSome? End.of).or
      (if W.failed (Wire.feedAll W.feed W.start (l.reads.getD [] ++ [bytes])).1 then some .lost
      else none)
  | .parted =>
    if !l.letIn then some .unanswered else if futileCap ≤ l.vain W then some .lost else none
  | _ => none

/-- Whether an event can become of an attach: not of one that is over, but what the session's
keyboard and its person take of it and how long its leaving takes, which comes only of one that is;
nor one of a connection it does not have, nor another connection while it has one. -/
@[expose]
def Ledger.can (l : Ledger) : Event → Bool
  | .joined | .gone => !l.over && l.reads.isNone
  | .took | .heard _ | .parted => !l.over && l.reads.isSome
  | .keyed _ | .unkeyed | .showed _ => true
  | .late => l.over
  | _ => !l.over

/-- **What a client does at an event**: tells its person (`Ledger.tells`), types (`Ledger.types`),
and then ends (`Ledger.ends`), or, its connection ended, connects again. -/
@[expose]
def Ledger.does {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool) (blank : P)
    (mode : Mode) (l : Ledger) (e : Event) : List Effect :=
  if l.can e then
    (l.tells W see edge blank e).map .tell ++
      (if (l.types W mode e).isEmpty then [] else [.type (l.types W mode e)]) ++
      match l.ends W e with
      | some why => [.over why]
      | none => if e = .parted then [.connect] else []
  else []

/-- What an attach has yet to say on its connection after an event: on a new one, that it attaches,
at its terminal's size, and what it asked and was not told; then its size as it changes, that it
typed last as it types, and what it asks (`queued`). -/
@[expose]
def Ledger.says (W : Wire.Codec) (mode : Mode) (l : Ledger) : Event → List Msg
  | .joined => .attach mode l.size.1 l.size.2 :: List.replicate l.asks .info
  | .took => l.waits.tail
  | .parted => []
  | .sized cols rows =>
    if l.reads.isSome && mode == .writable && (cols, rows) != l.size then
      queued l.waits (.resize cols rows)
    else l.waits
  | .asked => if l.reads.isSome then queued l.waits .info else l.waits
  | e => if l.reads.isSome && !(l.types W mode e).isEmpty then queued l.waits .typed else l.waits

/-- How many bytes typed the session's keyboard has yet to take once the attach types what an event
has it type: none on a keyboard that takes no more. -/
@[expose]
def Ledger.holds (W : Wire.Codec) (mode : Mode) (l : Ledger) (e : Event) : Nat :=
  if l.keyless then 0 else l.held + (l.types W mode e).length

/-- How many bytes shown its person has yet to take once the attach tells them what an event has it
tell. -/
@[expose]
def Ledger.owes {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (l : Ledger) (e : Event) : Nat :=
  l.owed + (Wire.shown (l.tells W see edge blank e)).length

/-- What an attach came to after one more event. -/
@[expose]
def Ledger.after {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (mode : Mode) (l : Ledger) (e : Event) : Ledger :=
  if !l.can e then l
  else
    match e with
    | .keyed count => { l with held := l.held - count }
    | .unkeyed => { l with held := 0, keyless := true }
    | .showed count => { l with owed := l.owed - count }
    | .late => { l with spent := true }
    | e =>
      if (l.ends W e).isSome then
        { l with
          told := l.told ++ l.tells W see edge blank e, reads := none, waits := [], over := true,
          held := l.holds W mode e,
          owed := if (l.ends W e).any End.shows then l.owes W see edge blank e else 0 }
      else
        { l with
          size :=
            match e with
            | .sized cols rows => (cols, rows)
            | _ => l.size
          typed := l.typed || !(l.types W mode e).isEmpty
          asks :=
            match e with
            | .asked => l.asks + 1
            | _ => l.asks - (l.tells W see edge blank e).count .done
          reads :=
            match e with
            | .joined => some []
            | .heard bytes => l.reads.map (· ++ [bytes])
            | .parted => none
            | _ => l.reads
          waits := l.says W mode e
          letIn :=
            match e with
            | .heard bytes => l.letIn || !(said W (l.reads.getD []) bytes).isEmpty
            | _ => l.letIn
          futile := if e = .parted then l.vain W else l.futile
          told := l.told ++ l.tells W see edge blank e
          held := l.holds W mode e
          owed := l.owes W see edge blank e }

/-- What an attach at a terminal of a size came to, of all that became of it, in order. -/
@[expose]
def Ledger.of {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool) (blank : P)
    (mode : Mode) (cols rows : UInt32) (events : List Event) : Ledger :=
  events.foldl (Ledger.after W see edge blank mode) { size := (cols, rows) }

/-! ## What it waits for -/

/-- **What a client waits for**: what it reads next, and whether it goes on. -/
structure Wants where
  /-- How many bytes it reads next of what its person types: none while it reads nothing of it. -/
  keys : Nat
  /-- Whether it reads its connection. -/
  hears : Bool
  /-- Whether it goes on: one that does not has ended. -/
  stays : Bool
  deriving Repr, DecidableEq

/-- **What an attach waits for**, of what it came to: what its person types, a whole read while the
session's keyboard has yet to take less than `holdCap` of what it typed (`room`), whatever its
person has yet to take of what it showed them and whatever its connection does; its connection,
while its person has yet to take less than `showCap`; and, once it is over, the keyboard, to take
what it holds for it, and, where the session ended, its person (`End.shows`), until its leaving took
`leaveMs`. -/
@[expose]
def Ledger.wants (l : Ledger) : Wants where
  keys := if l.over then 0 else room l.held
  hears := l.reads.isSome && decide (l.owed < showCap)
  stays := !l.over || (!l.spent && (l.held != 0 || l.owed != 0))

/-! ## linger's part -/

/-- **A client**: its state (`S`), from its start at a terminal of a size, what it does at an event,
what it has yet to say on its connection, what it waits for, how long it gives its leaving, and what
its terminal's parser came to of what it told (`P`). -/
structure Machine (P : Type) where
  /-- What a client keeps. -/
  S : Type
  /-- A client that attaches, writable or read-only, from a terminal of this many columns and
  rows. -/
  start : Mode → UInt32 → UInt32 → S
  /-- What a client does at an event. -/
  step : S → Event → S × List Effect
  /-- What a client has yet to say on its connection, in order. -/
  waits : S → List Msg
  /-- What a client waits for. -/
  wants : S → Wants
  /-- How long a client that is over waits for what it holds to be taken, in milliseconds, before
  its loop tells it that its leaving is `late`. -/
  patience : Nat
  /-- What its terminal's parser came to. -/
  seen : S → P

/-- What a client keeps after events, in order, from a state. -/
@[expose]
def Machine.after {P : Type} (M : Machine P) (s : M.S) (events : List Event) : M.S :=
  events.foldl (fun s e => (M.step s e).1) s

/-- **A client goes on whatever becomes of its session's worker** (`attach_goes_on`), of linger's
part `M`, the wire `W` and a terminal's parser, which `see`s bytes from `blank` and tells whether it
stands between two sequences and characters (`edge`): it gives its leaving `leaveMs`, and after
every history, it does at every event what `Ledger.does` says, has yet to say what the ledger says
waits, waits for what the ledger says it does (`Ledger.wants`), and has seen what it told. -/
@[expose, reducible]
def GoesOn {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool) (blank : P)
    (M : Machine P) : Prop :=
  M.patience = leaveMs ∧
    ∀ (mode : Mode) (cols rows : UInt32) (events : List Event) (e : Event),
      (M.step (M.after (M.start mode cols rows) events) e).2 =
          (Ledger.of W see edge blank mode cols rows events).does W see edge blank mode e ∧
        M.waits (M.after (M.start mode cols rows) events) =
          (Ledger.of W see edge blank mode cols rows events).waits ∧
        M.wants (M.after (M.start mode cols rows) events) =
          (Ledger.of W see edge blank mode cols rows events).wants ∧
        M.seen (M.after (M.start mode cols rows) events) =
          see blank (Wire.shown (Ledger.of W see edge blank mode cols rows events).told)

/-! ## Wrong parts -/

namespace Machine

/-- A client that does otherwise: `M`, each step's effects as `change` leaves them, of the event. -/
@[expose]
def doing {P : Type} (M : Machine P) (change : Event → List Effect → List Effect) : Machine P :=
  { M with step := fun s e => ((M.step s e).1, change e (M.step s e).2) }

/-- A client that hears otherwise: `M`, told each event as `change` leaves it, or not at all. -/
@[expose]
def hearing {P : Type} (M : Machine P) (change : Event → Option Event) : Machine P :=
  { M with step := fun s e => (change e).elim (s, []) (M.step s) }

/-- A wrong client: `M`, which types nothing of what comes while its connection holds more than it
takes, as one that types over its session's worker. -/
@[expose]
def typesOverWorker {P : Type} (M : Machine P) : Machine P :=
  { M with
    step := fun s e =>
      match e with
      | .typed _ => ((M.step s e).1, if (M.waits s).isEmpty then (M.step s e).2 else [])
      | _ => M.step s e }

/-- A wrong client: `M`, which is lost with its session's worker. -/
@[expose]
def diesWithWorker {P : Type} (M : Machine P) : Machine P :=
  M.doing fun _ effects =>
    effects.map fun
      | .connect => .over .lost
      | effect => effect

/-- A wrong client: `M`, which comes back however often its repaint ends its session's worker. -/
@[expose]
def comesBackForever {P : Type} (M : Machine P) : Machine P :=
  M.doing fun e effects =>
    effects.map fun
      | .over .lost => if e = .parted then .connect else .over .lost
      | effect => effect

/-- A wrong client: `M`, whose next repaint goes on inside what the last connection left. -/
@[expose]
def leavesCut {P : Type} (M : Machine P) : Machine P :=
  M.doing fun _ effects => effects.filter (· != .tell (.output [0x18]))

/-- A wrong client: `M`, which types the line a resume offers though its person typed before. -/
@[expose]
def overtypes {P : Type} (M : Machine P) : Machine P :=
  { M with
    step := fun s e =>
      match e with
      | .typed _ => (s, (M.step s e).2)
      | _ => M.step s e }

/-- A wrong client: `M`, though it attached to look, which types. -/
@[expose]
def typesLooking {P : Type} (M : Machine P) : Machine P :=
  { M with start := fun _ => M.start .writable }

/-- A wrong client: `M`, which never says its terminal's new size. -/
@[expose]
def keepsSize {P : Type} (M : Machine P) : Machine P :=
  M.hearing fun
    | .sized .. => none
    | e => some e

/-- A wrong client: `M`, which never says that it typed. -/
@[expose]
def typesUnsaid {P : Type} (M : Machine P) : Machine P :=
  { M with waits := fun s => (M.waits s).filter (· != .typed) }

/-- A wrong client: `M`, which says every size it had, so that a worker that reads nothing fills
it. -/
@[expose]
def saysEverySize {P : Type} (M : Machine P) : Machine P :=
  { S := M.S × List Msg
    start := fun mode cols rows => (M.start mode cols rows, [])
    step := fun s e =>
      (((M.step s.1 e).1,
          match e with
          | .sized cols rows => s.2 ++ [.resize cols rows]
          | _ => s.2),
        (M.step s.1 e).2)
    waits := fun s => M.waits s.1 ++ s.2
    wants := fun s => M.wants s.1
    patience := M.patience
    seen := fun s => M.seen s.1 }

/-- A wrong client: `M`, which forgets with its connection what its person asked. -/
@[expose]
def forgetsAsks {P : Type} (M : Machine P) : Machine P :=
  { M with
    waits := fun s =>
      match M.waits s with
      | .attach mode cols rows :: _ => [.attach mode cols rows]
      | waits => waits }

/-- A wrong client: `M`, which tells its person nothing of why the session refused it. -/
@[expose]
def losesWhy {P : Type} (M : Machine P) : Machine P :=
  M.doing fun _ effects =>
    effects.map fun
      | .over (.refused _) => .over .lost
      | effect => effect

/-- A wrong client: `M`, which reads what its person types only while it reads its connection, as
one whose loop waits for its session's worker or for its person's terminal. -/
@[expose]
def typesOnlyHearing {P : Type} (M : Machine P) : Machine P :=
  { M with
    wants := fun s =>
      { M.wants s with keys := if (M.wants s).hears then (M.wants s).keys else 0 } }

/-- A wrong client: `M`, which reads a whole read of what its person types whatever it holds, so
that a program that reads nothing leaves it holding all a person types, without bound. -/
@[expose]
def readsAhead {P : Type} (M : Machine P) : Machine P :=
  { M with wants := fun s => { M.wants s with keys := readCap } }

/-- A wrong client: `M`, which reads its connection however much its person has yet to take, so that
a terminal that takes nothing leaves it holding all the session says, without bound. -/
@[expose]
def holdsAllShown {P : Type} (M : Machine P) : Machine P :=
  { M with wants := fun s => { M.wants s with hears := true } }

/-- A wrong client: `M`, which ends as it is over, holding what it typed that the session's keyboard
has yet to take. -/
@[expose]
def leavesHolding {P : Type} (M : Machine P) : Machine P :=
  { M with
    wants := fun s => { M.wants s with stays := (M.wants s).stays && (M.wants s).keys != 0 } }

/-- A wrong client: `M`, which goes on for as long as the session's keyboard or its person takes
nothing of what it holds. -/
@[expose]
def staysForGood {P : Type} (M : Machine P) : Machine P :=
  M.hearing fun
    | .late => none
    | e => some e

/-- A wrong client: `M`, which, its person gone, stays until they took what it showed them. -/
@[expose]
def showsLeaver {P : Type} (M : Machine P) : Machine P :=
  let shown : List Effect → Nat := fun effects =>
    (Wire.shown
        (effects.filterMap fun
          | .tell message => some message
          | _ => none)).length
  { S := M.S × Nat × Bool
    start := fun mode cols rows => (M.start mode cols rows, 0, false)
    step := fun s e =>
      (((M.step s.1 e).1,
          match e with
          | .showed count => s.2.1 - count
          | _ => s.2.1 + shown (M.step s.1 e).2,
          s.2.2 || e == .late),
        (M.step s.1 e).2)
    waits := fun s => M.waits s.1
    wants := fun s =>
      { M.wants s.1 with stays := (M.wants s.1).stays || (!s.2.2 && s.2.1 != 0) }
    patience := M.patience
    seen := fun s => M.seen s.1 }

/-- A wrong client: `M`, which gives its leaving a minute. -/
@[expose]
def leavesSlowly {P : Type} (M : Machine P) : Machine P := { M with patience := 60000 }

/-- A wrong client: `M`, whose terminal's parser saw nothing of what it told. -/
@[expose]
def unseeing {P : Type} (blank : P) (M : Machine P) : Machine P := { M with seen := fun _ => blank }

end Machine

end Linger.Session.Attach
