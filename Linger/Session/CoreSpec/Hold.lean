module

public import Linger.Session.CoreSpec

public section

namespace Linger.Session.Hold

inductive Ask where
  | stop
  | hangUp
  deriving DecidableEq, Repr

structure Round where
  took : Nat := 0
  asks : List Ask := []
  input : ByteArray := .empty
  discards : Bool := false
  note : ByteArray := .empty
  deriving DecidableEq

structure Start where
  deaths : Nat
  own : Bool
  ended : Bool
  discarded : Bool
  owed : Nat
  waiting : Nat
  base : ByteArray
  notes : List ByteArray
  deriving DecidableEq

inductive Told where
  | start (s : Start)
  | item (note : ByteArray)
  | took (bytes : Nat)
  | mark
  deriving DecidableEq

inductive Said where
  | here (exe : String)
  | alone
  | round (r : Round)
  | base (after : Nat) (packed : ByteArray)
  | pause
  | over
  deriving DecidableEq

structure Talk where
  within : Option (String × String) → List String
  begins : String → Nat → Bool → List String
  begun : List String → Option (String × Nat × Bool)
  tell : Told → List ByteArray
  say : Said → List ByteArray
  told : ByteArray → Option (List Told × ByteArray)
  said : ByteArray → Option (List Said × ByteArray)
  answer : Nat → ByteArray
  answered : ByteArray → Option Nat

structure Notes where
  note : List Session.Event → ByteArray
  events : ByteArray → Option (List Session.Event)

@[expose]
def losable : Session.Event → Bool
  | .ptyOut _ | .notified _ => true
  | _ => false

@[expose]
def isEnd : Session.Event → Bool
  | .childExited _ | .stopped _ => true
  | _ => false

@[expose]
def readAhead : Nat := 65536

@[expose]
def heldMs : Nat := 1000

@[expose]
def lateAhead : Nat := 4194304

@[expose]
def leastItem : Nat := 256

@[expose]
def gapLine : List UInt8 :=
  [0x18, 0x0D, 0x0A] ++ "[linger skipped some output here]".toUTF8.data.toList ++ [0x0D, 0x0A]

@[expose]
def gapOf : Session.Event → List Session.Event
  | .ptyOut _ => [.ptyOut gapLine]
  | _ => []

@[expose]
def isGap : Session.Event → Bool
  | .ptyOut bytes => bytes == gapLine
  | _ => false

@[expose]
def typeAhead : Nat := 4194304

@[expose]
def lostAfter : Nat := 3

@[expose]
def stallMs : Nat := Os.hangMs

@[expose]
def stallDoublings : Nat := 4

@[expose]
def nudge : Told := .took 0

structure Wait where
  nth : Nat
  ms : Nat
  deriving DecidableEq

structure Silence where
  wait : Option Wait := none
  ms : Nat := 0
  seen : Nat := 0
  deriving DecidableEq

@[expose]
def Silence.next (s : Silence) (now : Nat) (runs : Bool) (wait : Option Wait) : Silence :=
  { wait, seen := now,
    ms :=
      if wait.isNone || wait != s.wait then 0
      else if runs then s.ms + min (now - s.seen) heldMs else s.ms }

@[expose]
def Silence.over (s : Silence) : Bool := s.wait.any (·.ms ≤ s.ms)

inductive Event where
  | read (item : Session.Event)
  | said (word : Said)
  | took (bytes : Nat)
  | died (soon : Bool)
  | opened (line : Nat)
  | typed (line : Nat) (input : ByteArray)
  | left (line : Nat)
  | late
  | silent

inductive Effect where
  | tell (word : Told)
  | give (input : ByteArray)
  | ask (a : Ask)
  | run (exe : Option String) (failed : Nat)
  | over
  | answer (line : Nat) (typed : Nat)
  | bury
  deriving DecidableEq

structure Holder where
  State : Type
  begin : String → Bool → ByteArray → State
  step : State → Event → State × List Effect
  reads : State → Bool
  patience : Nat
  hears : State → List Nat
  awaits : State → Option Wait
  counts : Silence → Nat → Bool → Option Wait → Silence × Bool

structure Resumed (S Plan : Type) where
  st : S
  world : Handoff.World
  ending : List (Session.Effect Plan)

structure Worker where
  resume : {V Plan : Type} → (M : Machine V Plan) → Start → Option (Resumed M.State Plan)
  takes : Nat → Nat → List Nat → Nat
  steps : Nat → Nat → Session.Event → List Session.Event

structure Ledger where
  noted : List ByteArray := []
  base : ByteArray
  since : Nat := 0
  waiting : List Session.Event := []
  told : Nat := 0
  own : Bool
  ended : Bool := false
  discarded : Bool := false
  queue : List Bool := []
  lines : List (Nat × Nat) := []
  talking : Bool := false
  served : Bool := false
  alone : Bool := false
  deaths : Nat := 0
  late : Bool := false
  failed : Nat := 0
  here : Option String := none
  exe : String
  over : Bool := false
  asked : Bool := false
  stalls : Nat := 0
  waits : Nat := 0

namespace Ledger

@[expose]
def begin (exe : String) (own : Bool) (base : ByteArray) : Ledger := { base, own, exe }

@[expose]
def held (N : Notes) (l : Ledger) : Nat := (l.waiting.map fun e => (N.note [e]).size).sum

@[expose]
def full (N : Notes) (l : Ledger) : Bool := decide (readAhead ≤ l.held N)

@[expose]
def untold (l : Ledger) : List Session.Event := l.waiting.drop l.told

@[expose]
def weighs (N : Notes) (e : Session.Event) : Nat := max leastItem (N.note [e]).size

@[expose]
def sheds (N : Notes) : List Session.Event → List Session.Event
  | [] => []
  | e :: rest =>
    if lateAhead ≤ ((e :: rest).map (weighs N)).sum then
      if losable e then e :: sheds N rest else sheds N rest
    else []

@[expose]
def spares (N : Notes) : List Session.Event → List Session.Event
  | [] => []
  | e :: rest =>
    if lateAhead ≤ ((e :: rest).map (weighs N)).sum then
      if losable e then spares N rest else e :: spares N rest
    else e :: rest

@[expose]
def keeps (N : Notes) (l : Ledger) (e : Session.Event) : List Session.Event :=
  if l.late then ((sheds N l.untold).flatMap gapOf).take 1 ++ spares N l.untold ++ [e]
  else l.untold ++ [e]

@[expose]
def takes (l : Ledger) (r : Round) : Nat := min r.took l.told

@[expose]
def stays (N : Notes) (l : Ledger) (r : Round) : Bool :=
  l.late && { l with waiting := l.waiting.drop (l.takes r) }.full N

@[expose]
def flushes (N : Notes) (l : Ledger) (r : Round) : Bool :=
  l.talking && (decide (l.told ≤ r.took) || !l.stays N r)

@[expose]
def advances (l : Ledger) (r : Round) : Bool := r.took != 0 || l.waiting.isEmpty

@[expose]
def next (l : Ledger) : Option String :=
  if l.failed < 2 || l.failed % 2 = 1 then some l.exe else none

@[expose]
def owed (l : Ledger) : Nat := l.queue.count false

@[expose]
def hears (l : Ledger) : List Nat :=
  if typeAhead ≤ l.queue.count true then [] else l.lines.map (·.1)

@[expose]
def awaits (l : Ledger) : Bool := !l.talking || l.asked || !l.waiting.isEmpty

@[expose]
def nudges (l : Ledger) : Event → Bool
  | .opened _ => !l.awaits && !l.over
  | _ => false

@[expose]
def hear (N : Notes) (l : Ledger) : Event → Ledger
  | .read e =>
    { l with
      waiting := l.waiting.take l.told ++ l.keeps N e,
      told := if l.talking && !l.late then l.told + 1 else l.told, ended := l.ended || isEnd e,
      lines := if isEnd e then [] else l.lines, waits := if l.awaits then l.waits else l.waits + 1 }
  | .said (.here exe) =>
    { l with
      talking := true, served := false, alone := false, here := some exe, waits := l.waits + 1,
      told := l.waiting.length }
  | .said .alone => { l with alone := true }
  | .said (.round r) =>
    { l with
      noted := if r.note.isEmpty then l.noted else l.noted ++ [r.note],
      since := if r.note.isEmpty then l.since else l.since + 1,
      waiting := l.waiting.drop (l.takes r),
      told := if l.flushes N r then (l.waiting.drop (l.takes r)).length else l.told - l.takes r,
      own := true, discarded := l.discarded || r.discards,
      queue := l.queue ++ List.replicate r.input.size false, served := true, alone := false,
      deaths := if l.advances r then 0 else l.deaths, late := l.stays N r, exe := l.here.getD l.exe,
      asked := l.asked && !l.advances r,
      stalls := if l.talking && l.advances r then 0 else l.stalls,
      waits := if l.talking && l.advances r then l.waits + 1 else l.waits }
  | .said (.base after packed) =>
    { l with
      base := packed, since := min after l.since }
  | .said .pause =>
    { l with
      talking := false, asked := false, waits := l.waits + 1, told := 0 }
  | .said .over => { l with over := true }
  | .took bytes => { l with queue := l.queue.drop bytes }
  | .died soon =>
    { l with
      talking := false, served := false, alone := false, here := none,
      deaths := if l.alone then l.deaths + 1 else l.deaths,
      failed := if soon || !l.served then l.failed + 1 else 0, asked := false, waits := l.waits + 1,
      told := 0 }
  | .opened line =>
    { l with
      lines := if l.ended then l.lines else l.lines ++ [(line, 0)],
      asked := l.asked || l.nudges (.opened line),
      waits := if l.awaits then l.waits else l.waits + 1 }
  | .typed line input =>
    { l with
      queue := l.queue ++ List.replicate input.size true,
      lines :=
        l.lines.filter (·.1 != line) ++
          (l.lines.filter (·.1 == line)).map fun typed => (line, typed.2 + input.size) }
  | .left line => { l with lines := l.lines.filter (·.1 != line) }
  | .late => { l with late := l.late || l.full N }
  | .silent =>
    { l with
      stalls := if l.awaits && !l.over then l.stalls + 1 else l.stalls, waits := l.waits + 1 }

@[expose]
def after (N : Notes) (exe : String) (own : Bool) (base : ByteArray) (heard : List Event) :
    Ledger := heard.foldl (Ledger.hear N) (begin exe own base)

@[expose]
def start (l : Ledger) : Start :=
  { deaths := l.deaths, own := l.own, ended := l.ended, discarded := l.discarded, owed := l.owed,
    waiting := l.waiting.length, base := l.base, notes := l.noted.drop (l.noted.length - l.since) }

@[expose]
def tells (N : Notes) (l : Ledger) : Event → List Told
  | .said (.here _) => .start l.start :: l.waiting.map fun e => .item (N.note [e])
  | .read e => if l.talking && !l.late then [.item (N.note [e])] else []
  | .said (.round r) => if l.flushes N r then l.untold.map fun e => .item (N.note [e]) else []
  | .took bytes =>
    if l.talking && (l.queue.take bytes).contains false then
      [.took ((l.queue.take bytes).count false)]
    else []
  | .said .pause => [.mark]
  | .opened line => if l.nudges (.opened line) then [nudge] else []
  | _ => []

@[expose]
def answers (l : Ledger) : Event → List (Nat × Nat)
  | .read e => if isEnd e then l.lines else []
  | .opened line => if l.ended then [(line, 0)] else []
  | .left line => l.lines.filter (·.1 == line)
  | _ => []

@[expose]
def staffs (N : Notes) (l : Ledger) : Event → List Effect
  | .died soon =>
    if l.over then [] else [.run (l.hear N (.died soon)).next (l.hear N (.died soon)).failed]
  | .said .over => [.over]
  | .silent => if l.awaits && !l.over then [.bury] else []
  | _ => []

@[expose]
def wait (l : Ledger) : Option Wait :=
  if l.awaits && !l.over then
    some { nth := l.waits, ms := stallMs * 2 ^ min l.stalls stallDoublings }
  else none

@[expose]
def reads (N : Notes) (l : Ledger) : Bool := !l.full N || l.late

@[expose]
def gives : Event → List Effect
  | .said (.round r) => r.asks.map .ask ++ if r.input.isEmpty then [] else [.give r.input]
  | .typed _ input => if input.isEmpty then [] else [.give input]
  | _ => []

@[expose]
def does (N : Notes) (l : Ledger) (e : Event) : List Effect :=
  (l.tells N e).map .tell ++ gives e ++ (l.answers e).map (fun a => .answer a.1 a.2) ++ l.staffs N e

@[expose]
def before (N : Notes) (l : Ledger) (n : Nat) : List Session.Event :=
  (l.noted.take (l.noted.length - n)).flatMap fun note => (N.events note).getD []

end Ledger

@[expose]
def endingOf {V Plan : Type} (M : Machine V Plan) (s : M.State) :
    List Session.Event → List (Session.Effect Plan)
  | [] => []
  | e :: rest =>
    if (endingOf M (M.step s e).1 rest).isEmpty then
      if (M.step s e).2.any (·.exits) then (M.step s e).2 else []
    else endingOf M (M.step s e).1 rest

@[expose]
def discard {Plan : Type} : List (Session.Effect Plan) := [.dropCheckpoint, .dropFinalScreen]

@[expose]
def Ledger.Honest {V Plan : Type} (M : Machine V Plan) (N : Notes) (s₀ : M.State) (l : Ledger) :
    Event → Prop
  | .said (.round r) => (N.events r.note).isSome = true
  | .said (.base after packed) =>
    after ≤ l.since ∧
      (M.unpack packed).map Prod.fst = some (trace M.step s₀ (l.before N after)).1 ∧
      endingOf M s₀ (l.before N after) = []
  | _ => True

@[expose]
def AllHonest {V Plan : Type} (M : Machine V Plan) (N : Notes) (s₀ : M.State) :
    Ledger → List Event → Prop
  | _, [] => True
  | l, e :: rest => l.Honest M N s₀ e ∧ AllHonest M N s₀ (l.hear N e) rest

@[expose]
def flag (b : Bool) : List UInt8 := [if b then 1 else 0]

@[expose]
def counted (bytes : List UInt8) : List UInt8 := Handoff.count bytes.length ++ bytes

@[expose]
def textBytes (s : String) : List UInt8 :=
  Handoff.count s.toList.length ++ s.toList.flatMap fun c => Handoff.count c.toNat

@[expose]
def optionBytes {α : Type} (bytes : α → List UInt8) : Option α → List UInt8
  | none => [0]
  | some a => 1 :: bytes a

@[expose]
def framed (kind : UInt8) (held : List UInt8) : List UInt8 := kind :: counted held

@[expose]
def Told.bytes : Told → List UInt8
  | .start s =>
    framed 0
      (Handoff.count 1 ++ Handoff.count s.deaths ++ flag s.own ++ flag s.ended ++
        flag s.discarded ++
        Handoff.count s.owed ++
        Handoff.count s.waiting ++
        Handoff.count s.notes.length ++
        counted s.base.data.toList ++
        s.notes.flatMap fun n => counted n.data.toList)
  | .item note => framed 1 note.data.toList
  | .took bytes => framed 2 (Handoff.count bytes)
  | .mark => framed 3 []

@[expose]
def Ask.byte : Ask → UInt8
  | .stop => 0
  | .hangUp => 1

@[expose]
def Said.bytes : Said → List UInt8
  | .here exe => framed 0 exe.toUTF8.data.toList
  | .alone => framed 1 []
  | .round r =>
    framed 2
      (Handoff.count r.took ++ counted (r.asks.map Ask.byte) ++ counted r.input.data.toList ++
        flag r.discards ++
        r.note.data.toList)
  | .base after packed => framed 3 (Handoff.count after ++ packed.data.toList)
  | .pause => framed 4 []
  | .over => framed 5 []

@[expose]
def outcomeBytes : Outcome → List UInt8
  | .exited code => [0, code]
  | .signaled signal => [1, signal]
  | .unknown => [2]

@[expose]
def observationBytes (o : Observation) : List UInt8 :=
  Handoff.count o.nowMs ++ Handoff.count o.wallS ++ flag o.login ++
    optionBytes
      (fun f =>
        Handoff.count f.pid ++ (Handoff.count f.argv.length ++ f.argv.flatMap textBytes) ++
          textBytes f.dir)
      o.foreground ++
    optionBytes flag o.echo

@[expose]
def eventBytes (C : Wire.Codec) : Session.Event → List UInt8
  | .connected id => framed 0 (Handoff.count id)
  | .msg id m => framed 1 (Handoff.count id ++ C.encode m)
  | .malformed id => framed 2 (Handoff.count id)
  | .closed id => framed 3 (Handoff.count id)
  | .ptyOut chunk => framed 4 chunk
  | .childExited outcome => framed 5 (outcomeBytes outcome)
  | .stopped outcome => framed 6 (outcomeBytes outcome)
  | .signal signal => framed 7 [signal]
  | .tick nowMs => framed 8 (Handoff.count nowMs)
  | .observed observation => framed 9 (observationBytes observation)
  | .checkpointFailed => framed 10 []
  | .checkpointSaved wallS => framed 11 (Handoff.count wallS)
  | .checkpointLate => framed 12 []
  | .notified datagram => framed 13 datagram

@[expose]
def droppedBytes (id bytes : Nat) : List UInt8 :=
  framed 14 (Handoff.count id ++ Handoff.count bytes)

@[expose]
def asked1 : List Session.Event :=
  [.msg 9 (.unknown 0 [0x6C, 0x73, 0x0D]), .msg 9 (.resize 132 43),
    .msg 9 (.attach .writable 80 24), .msg 9 (.attach .readOnly 300 70000), .msg 9 .detachAll,
    .msg 9 .kill, .msg 9 .info, .msg 9 .history, .msg 9 .wait, .msg 9 .screen,
    .msg 9 (.upgrade [0x2F, 0x62, 0x69, 0x6E, 0x2F, 0x6C]),
    .msg 9
      (.unknown 23
        [0, 0, 233, 1, 2, 0, 1, 1, 0, 5, 4, 3, 3, 97, 10, 98, 1, 1, 99, 2, 0, 0, 0, 172, 2, 2, 0, 2,
          2, 3, 0, 0, 0, 1, 5, 232, 7])]

@[expose, reducible]
def Holder.after (H : Holder) (exe : String) (own : Bool) (base : ByteArray) (heard : List Event) :
    H.State := (trace H.step (H.begin exe own base) heard).1

@[expose]
def bytesOf {α : Type} (say : α → List ByteArray) (words : List α) : List UInt8 :=
  words.flatMap fun w => (say w).flatMap (·.data.toList)

@[expose, reducible]
def HeardWhole {α : Type} (say : α → List ByteArray) (read : List UInt8 → List UInt8)
    (hear : ByteArray → Option (List α × ByteArray)) : Prop :=
  ∀ (words : List α) (next : α) (n : Nat),
    n < (bytesOf say [next]).length →
      hear (read (bytesOf say words ++ (bytesOf say [next]).take n)).toByteArray =
        some (words, ((bytesOf say [next]).take n).toByteArray)

@[expose, reducible]
def TalkExact (T : Talk) (N : Notes) (C : Wire.Codec) (read : List UInt8 → List UInt8) : Prop :=
  HeardWhole T.tell read T.told ∧
    HeardWhole T.say read T.said ∧
    (∀ (typed : Nat),
      T.answered (read (T.answer typed).data.toList).toByteArray = some typed ∧
        ∀ n < (T.answer typed).size,
          T.answered (read ((T.answer typed).data.toList.take n)).toByteArray = none) ∧
    (∀ (id : String) (chan : Nat) (held : Bool),
      T.begun (T.begins id chan held) = some (id, chan, held)) ∧
    ∀ (events : List Session.Event),
      (∀ id m, .msg id m ∈ events → ∃ d chunk, m ∈ (C.feed d chunk).2) →
        N.events (N.note events) = some events

@[expose, reducible]
def TalkFrozen (T : Talk) (N : Notes) (C : Wire.Codec) : Prop :=
  T.within none = [] ∧
    (∀ (sockets state : String), T.within (some (sockets, state)) = ["__dirs", sockets, state]) ∧
    (∀ (id : String) (chan : Nat) (held : Bool),
      T.begins id chan held = ["__work", id, toString chan] ++ if held then ["held"] else []) ∧
    (∀ (word : Told), bytesOf T.tell [word] = word.bytes) ∧
    (∀ (word : Said), bytesOf T.say [word] = word.bytes) ∧
    (∀ (typed : Nat), (T.answer typed).data.toList = Handoff.count typed) ∧
    (∀ (events : List Session.Event), (N.note events).data.toList = events.flatMap (eventBytes C)) ∧
    N.events Frozen.note1.toByteArray = some asked1 ∧
    ∀ (id bytes : Nat) (rest : List UInt8),
      N.events (droppedBytes id bytes ++ rest).toByteArray = N.events rest.toByteArray

@[expose, reducible]
def TalkRefuses (T : Talk) (N : Notes) (W : Worker) : Prop :=
  (∀ (kind : UInt8) (held : List UInt8), 3 < kind → T.told (framed kind held).toByteArray = none) ∧
    (∀ (version : Nat) (rest : List UInt8),
      version ≠ 1 → T.told (framed 0 (Handoff.count version ++ rest)).toByteArray = none) ∧
    (∀ (kind : UInt8) (held : List UInt8),
      5 < kind → T.said (framed kind held).toByteArray = none) ∧
    (∀ (kind : UInt8) (held : List UInt8),
      14 < kind → N.events (framed kind held).toByteArray = none) ∧
    ∀ {V Plan : Type} (M : Machine V Plan) (s : Start),
      (∃ n ∈ s.notes, N.events n = none) → W.resume M s = none

@[expose, reducible]
def HolderExact (N : Notes) (H : Holder) : Prop :=
  H.patience = heldMs ∧
    (∀ (s : Silence) (now : Nat) (runs : Bool) (wait : Option Wait),
      H.counts s now runs wait = (s.next now runs wait, runs && (s.next now runs wait).over)) ∧
    ∀ (exe : String) (own : Bool) (base : ByteArray) (heard : List Event),
      H.hears (H.after exe own base heard) = (Ledger.after N exe own base heard).hears ∧
        H.reads (H.after exe own base heard) = (Ledger.after N exe own base heard).reads N ∧
        H.awaits (H.after exe own base heard) = (Ledger.after N exe own base heard).wait ∧
        ∀ e : Event,
          (H.step (H.after exe own base heard) e).2 = (Ledger.after N exe own base heard).does N e

@[expose, reducible]
def WorkersCostNothing (N : Notes) (W : Worker) {V Plan : Type} (M : Machine V Plan) (exe : String)
    (own : Bool) (base : ByteArray) (s₀ : M.State) (heard : List Event) : Prop :=
  W.resume M (Ledger.after N exe own base heard).start =
    (M.unpack (Ledger.after N exe own base heard).base).map fun r =>
      { st := (trace M.step s₀ ((Ledger.after N exe own base heard).before N 0)).1, world := r.2,
        ending :=
          endingOf M s₀ ((Ledger.after N exe own base heard).before N 0) ++
            if (Ledger.after N exe own base heard).discarded then discard else [] }

@[expose, reducible]
def NoItemSticks (W : Worker) : Prop :=
  (∀ (waited taken : Nat) (sizes : List Nat),
      W.takes waited taken sizes ≤ sizes.length ∧
        (sizes ≠ [] → 1 ≤ W.takes waited taken sizes) ∧
        (taken < waited → W.takes waited taken sizes ≤ 1) ∧
        (sizes.take (W.takes waited taken sizes - 1)).sum < readAhead) ∧
    ∀ (deaths taken : Nat) (e : Session.Event),
      W.steps deaths taken e =
        if losable e && taken == 0 && decide (lostAfter ≤ deaths) then gapOf e else [e]

end Linger.Session.Hold
