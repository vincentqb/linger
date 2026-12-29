module

public import Linger.Session.CoreSpec.Events
public import Linger.Session.CoreSpec.Offer
public import Linger.Session.CoreSpec.Values

public section

namespace Linger.Session.Attach

open Linger.Session.Wire (Msg)

@[expose]
def readCap : Nat := 65536

@[expose]
def holdCap : Nat := 1048576

@[expose]
def room (held : Nat) : Nat := if held < holdCap then readCap else 0

@[expose]
def showCap : Nat := 65536

@[expose]
def leaveMs : Nat := Os.hangMs

inductive Event where
  | typed (bytes : List UInt8)
  | sized (cols rows : UInt32)
  | asked
  | left
  | joined
  | took
  | heard (bytes : List UInt8)
  | parted
  | gone
  | keyed (count : Nat)
  | unkeyed
  | showed (count : Nat)
  | late
  deriving Repr, DecidableEq

inductive End where
  | left
  | detached
  | ended (ending : Ending)
  | refused (why : List UInt8)
  | unanswered
  | lost
  deriving Repr, DecidableEq

inductive Effect where
  | type (bytes : List UInt8)
  | tell (message : Msg)
  | connect
  | over (why : End)
  deriving Repr, DecidableEq

@[expose]
def End.of : Msg → Option End
  | .ended outcome => some (.ended (.program outcome))
  | .saved signal => some (.ended (.saved signal))
  | .err why => some (.refused why)
  | .detached => some .detached
  | _ => none

@[expose]
def End.shows : End → Bool
  | .ended _ => true
  | _ => false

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

structure Ledger where
  size : UInt32 × UInt32
  typed : Bool := false
  asks : Nat := 0
  reads : Option (List (List UInt8)) := none
  waits : List Msg := []
  letIn : Bool := false
  futile : Nat := 0
  told : List Msg := []
  over : Bool := false
  held : Nat := 0
  keyless : Bool := false
  owed : Nat := 0
  spent : Bool := false

@[expose]
def futileCap : Nat := 3

@[expose]
def said (W : Wire.Codec) (reads : List (List UInt8)) (bytes : List UInt8) : List Msg :=
  (W.feed (Wire.feedAll W.feed W.start reads).1 bytes).2

@[expose]
def news (W : Wire.Codec) (reads : List (List UInt8)) (bytes : List UInt8) : List Msg :=
  (said W reads bytes).takeWhile fun m => (End.of m).isNone

@[expose]
def whole (W : Wire.Codec) (reads : List (List UInt8)) : Bool :=
  (Wire.feedAll W.feed W.start reads).2.any fun
    | .saving .. => true
    | _ => false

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

@[expose]
def Ledger.tells {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (l : Ledger) : Event → List Msg
  | .heard bytes =>
    (news W (l.reads.getD []) bytes).filter fun
      | .offer _ => false
      | _ => true
  | .parted => if edge (see blank (Wire.shown l.told)) then [] else [.output [0x18]]
  | _ => []

@[expose]
def Ledger.vain (W : Wire.Codec) (l : Ledger) : Nat :=
  if whole W (l.reads.getD []) then 0 else l.futile + 1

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

@[expose]
def Ledger.can (l : Ledger) : Event → Bool
  | .joined | .gone => !l.over && l.reads.isNone
  | .took | .heard _ | .parted => !l.over && l.reads.isSome
  | .keyed _ | .unkeyed | .showed _ => true
  | .late => l.over
  | _ => !l.over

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

@[expose]
def Ledger.holds (W : Wire.Codec) (mode : Mode) (l : Ledger) (e : Event) : Nat :=
  if l.keyless then 0 else l.held + (l.types W mode e).length

@[expose]
def Ledger.owes {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (l : Ledger) (e : Event) : Nat :=
  l.owed + (Wire.shown (l.tells W see edge blank e)).length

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

@[expose]
def Ledger.of {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool) (blank : P)
    (mode : Mode) (cols rows : UInt32) (events : List Event) : Ledger :=
  events.foldl (Ledger.after W see edge blank mode) { size := (cols, rows) }

structure Wants where
  keys : Nat
  hears : Bool
  stays : Bool
  deriving Repr, DecidableEq

@[expose]
def Ledger.wants (l : Ledger) : Wants where
  keys := if l.over then 0 else room l.held
  hears := l.reads.isSome && decide (l.owed < showCap)
  stays := !l.over || (!l.spent && (l.held != 0 || l.owed != 0))

structure Machine (P : Type) where
  S : Type
  start : Mode → UInt32 → UInt32 → S
  step : S → Event → S × List Effect
  waits : S → List Msg
  wants : S → Wants
  patience : Nat
  seen : S → P

@[expose]
def Machine.after {P : Type} (M : Machine P) (s : M.S) (events : List Event) : M.S :=
  events.foldl (fun s e => (M.step s e).1) s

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

namespace Machine

@[expose]
def doing {P : Type} (M : Machine P) (change : Event → List Effect → List Effect) : Machine P :=
  { M with step := fun s e => ((M.step s e).1, change e (M.step s e).2) }

@[expose]
def hearing {P : Type} (M : Machine P) (change : Event → Option Event) : Machine P :=
  { M with step := fun s e => (change e).elim (s, []) (M.step s) }

@[expose]
def typesOverWorker {P : Type} (M : Machine P) : Machine P :=
  { M with
    step := fun s e =>
      match e with
      | .typed _ => ((M.step s e).1, if (M.waits s).isEmpty then (M.step s e).2 else [])
      | _ => M.step s e }

@[expose]
def diesWithWorker {P : Type} (M : Machine P) : Machine P :=
  M.doing fun _ effects =>
    effects.map fun
      | .connect => .over .lost
      | effect => effect

@[expose]
def comesBackForever {P : Type} (M : Machine P) : Machine P :=
  M.doing fun e effects =>
    effects.map fun
      | .over .lost => if e = .parted then .connect else .over .lost
      | effect => effect

@[expose]
def leavesCut {P : Type} (M : Machine P) : Machine P :=
  M.doing fun _ effects => effects.filter (· != .tell (.output [0x18]))

@[expose]
def overtypes {P : Type} (M : Machine P) : Machine P :=
  { M with
    step := fun s e =>
      match e with
      | .typed _ => (s, (M.step s e).2)
      | _ => M.step s e }

@[expose]
def typesLooking {P : Type} (M : Machine P) : Machine P :=
  { M with start := fun _ => M.start .writable }

@[expose]
def keepsSize {P : Type} (M : Machine P) : Machine P :=
  M.hearing fun
    | .sized .. => none
    | e => some e

@[expose]
def typesUnsaid {P : Type} (M : Machine P) : Machine P :=
  { M with waits := fun s => (M.waits s).filter (· != .typed) }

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

@[expose]
def forgetsAsks {P : Type} (M : Machine P) : Machine P :=
  { M with
    waits := fun s =>
      match M.waits s with
      | .attach mode cols rows :: _ => [.attach mode cols rows]
      | waits => waits }

@[expose]
def losesWhy {P : Type} (M : Machine P) : Machine P :=
  M.doing fun _ effects =>
    effects.map fun
      | .over (.refused _) => .over .lost
      | effect => effect

@[expose]
def typesOnlyHearing {P : Type} (M : Machine P) : Machine P :=
  { M with
    wants := fun s =>
      { M.wants s with keys := if (M.wants s).hears then (M.wants s).keys else 0 } }

@[expose]
def readsAhead {P : Type} (M : Machine P) : Machine P :=
  { M with wants := fun s => { M.wants s with keys := readCap } }

@[expose]
def holdsAllShown {P : Type} (M : Machine P) : Machine P :=
  { M with wants := fun s => { M.wants s with hears := true } }

@[expose]
def leavesHolding {P : Type} (M : Machine P) : Machine P :=
  { M with
    wants := fun s => { M.wants s with stays := (M.wants s).stays && (M.wants s).keys != 0 } }

@[expose]
def staysForGood {P : Type} (M : Machine P) : Machine P :=
  M.hearing fun
    | .late => none
    | e => some e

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

@[expose]
def leavesSlowly {P : Type} (M : Machine P) : Machine P := { M with patience := 60000 }

@[expose]
def unseeing {P : Type} (blank : P) (M : Machine P) : Machine P := { M with seen := fun _ => blank }

end Machine

end Linger.Session.Attach
