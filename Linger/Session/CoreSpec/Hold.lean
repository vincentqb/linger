module

public import Linger.Session.CoreSpec

public section

/-! # Linger.Session.CoreSpec.Hold — a session's holder and its worker

Two processes serve a session. Its **holder** is the one that started the session's program: it
keeps what nothing brings back, the program and its terminal, reads what the program writes and
writes what the program is given, and does nothing else, so that it has next to nothing to fail at
and its image never changes while the program runs. What people type comes straight to it, on the
session's keyboard, a socket on which each client has a line of its own, so that no worker stands
between them and the program: a line carries what its client types as it is, its end says that the
client types no more, and the holder then answers how much it gave the program. Its **worker**, the
holder's child, does all the rest: it runs the session machine, serves the clients, and saves. It
may end at any instant, killed, crashed or replaced by a newer image, and costs the session nothing:
the holder keeps what the worker's last round left, and starts another worker from it.

The two talk over a pair of sockets, in words. The holder tells a worker where to start (`Start`),
then each item it reads, an event of the session's, as it reads it. Each round, the worker steps the
items it took, with what its clients sent, and says all the round did in one word (`Round`), before
anyone outside sees any of it: how many items it took, what the program is given, and its note, the
events the session stepped. A word cut short by the worker's end is no word, so that a round either
happened, whole, or did not, and then its items are told again, to the next worker. From time to
time the worker says a new base, the session as its rounds so far left it, in place of the notes
that lead there. -/

namespace Linger.Session.Hold

/-- What a worker asks the holder to do to the session's program. -/
inductive Ask where
  /-- What a kill asks: to end, as the session's process says of the next kill (`Process.stop`). -/
  | stop
  /-- What a stop signal to linger asks: to hear that its terminal hung up. -/
  | hangUp
  deriving DecidableEq, Repr

/-- What one round of a worker did, which it says in one word. -/
structure Round where
  /-- How many of the items the holder told it the session has now stepped, the oldest first. -/
  took : Nat := 0
  /-- What it asks of the program, in order. -/
  asks : List Ask := []
  /-- What the program is given to read, after what it was given before. -/
  input : ByteArray := .empty
  /-- Whether the session, which had ended, asked that nothing it left be kept, as a kill of it does
  (`discard`). -/
  discards : Bool := false
  /-- The events the session stepped, in order, as the notes hold them (`Notes.note`); once it
  ended, none. -/
  note : ByteArray := .empty
  deriving DecidableEq

/-- Where a worker starts: the session as the last round that any worker said left it, and how the
holder stands. -/
structure Start where
  /-- How many workers in a row, before this one, ended as each stepped the first item that waits
  alone (`Said.alone`). -/
  deaths : Nat
  /-- Whether the checkpoint at the session's path is the session's own: it was resumed from it, or
  a worker before this one said a round, after which it may have saved it. -/
  own : Bool
  /-- Whether the session's program has ended. -/
  ended : Bool
  /-- Whether what the session left as it ended was discarded since (`Round.discards`). -/
  discarded : Bool
  /-- How many bytes that rounds gave the program it has yet to read. -/
  owed : Nat
  /-- How many items wait, which no round took: they follow this word. -/
  waiting : Nat
  /-- The session as it stood before the notes, as a worker packed it (`Machine.pack`). -/
  base : ByteArray
  /-- What each round since then stepped, the oldest first. -/
  notes : List ByteArray
  deriving DecidableEq

/-- What a holder tells its worker. -/
inductive Told where
  /-- Where it starts. The items that wait follow (`Start.waiting`), and then each item as the
  holder reads it. -/
  | start (s : Start)
  /-- An item the holder read: one event of the session's, as a note holds it. -/
  | item (note : ByteArray)
  /-- The program read this many more bytes of what rounds gave it. -/
  | took (bytes : Nat)
  /-- Nothing more, until the worker says that it is here. -/
  | mark
  deriving DecidableEq

/-- What a worker says to its holder. -/
inductive Said where
  /-- It is here, running the binary at this path, and hears where it starts. -/
  | here (exe : String)
  /-- It steps the first item that waits, and nothing else, in the round it says next. -/
  | alone
  /-- What its round did. -/
  | round (r : Round)
  /-- The session as every round but the last `after` left it, packed: the base from now on, with
  those rounds' notes after it. -/
  | base (after : Nat) (packed : ByteArray)
  /-- It hears nothing after a mark: its image is about to be replaced. -/
  | pause
  /-- The session is over, and with it the holder's task. -/
  | over
  deriving DecidableEq

/-- **How a holder and its worker talk**: the command line that begins a worker; the bytes of each
word, in chunks one after another, so that neither end copies a base to send it; and the words that
bytes hold, whole, with the bytes of the one they began; none for bytes that are no word's. -/
structure Talk where
  /-- The words that come first in a command line linger writes for itself, a worker's among them,
  of the sockets' directory and the state's its caller named, none when the environment names them.
  -/
  within : Option (String × String) → List String
  /-- The words that follow in the command line of a worker of the session with this ID, of the
  number of its end of the channel and of whether it holds the connections the session was packed
  with, which otherwise ended with the worker before it. -/
  begins : String → Nat → Bool → List String
  /-- What those words say, none of any others. -/
  begun : List String → Option (String × Nat × Bool)
  /-- The bytes of a word the holder tells. -/
  tell : Told → List ByteArray
  /-- The bytes of a word the worker says. -/
  say : Said → List ByteArray
  /-- The words of the holder's that bytes hold, and what follows them. -/
  told : ByteArray → Option (List Told × ByteArray)
  /-- The words of the worker's that bytes hold, and what follows them. -/
  said : ByteArray → Option (List Said × ByteArray)
  /-- The bytes the holder says on a line as it closes it, of how many bytes were typed on it. -/
  answer : Nat → ByteArray
  /-- How many bytes were typed on a line, as its client reads it of what the holder said on it,
  none of an answer that is not whole. -/
  answered : ByteArray → Option Nat

/-- **How a note holds a session's events**, a round's, or an item's one: the bytes of the events,
and the events of the bytes, none for bytes that are no note. -/
structure Notes where
  /-- The bytes of the events, in order. -/
  note : List Session.Event → ByteArray
  /-- The events the bytes hold, in order. -/
  events : ByteArray → Option (List Session.Event)

/-! ## What a session can lose, and how far its holder reads ahead -/

/-- Whether a session can lose this event of its program: its output or a notification, and never
the program's end or a stop. -/
@[expose]
def losable : Session.Event → Bool
  | .ptyOut _ | .notified _ => true
  | _ => false

/-- Whether an event tells the program's end. -/
@[expose]
def isEnd : Session.Event → Bool
  | .childExited _ | .stopped _ => true
  | _ => false

/-- How many bytes a holder reads ahead of its worker: once what no round has taken comes to as
much, it leaves the program's output in its terminal, as any slow reader of one does, for `heldMs`
at most. 64 KiB, a round's worth. -/
@[expose]
def readAhead : Nat := 65536

/-- How long a holder leaves the program's output in its terminal at once, in milliseconds: a worker
that has not taken enough of what was read by then is late (`Event.late`), and the program waits for
it no longer. -/
@[expose]
def heldMs : Nat := 1000

/-- How many bytes a holder keeps for a worker that is late: what more the program writes is lost,
and the session shows where (`gapOf`). 4 MiB. -/
@[expose]
def lateAhead : Nat := 4194304

/-- What a session shows in place of output it lost: CAN, which ends whatever sequence the output
before it began, and a line of its own that says so. -/
@[expose]
def gapLine : List UInt8 :=
  [0x18, 0x0D, 0x0A] ++ "[linger skipped some output here]".toUTF8.data.toList ++ [0x0D, 0x0A]

/-- What a session steps in place of an event of its program that it lost: of output, the line that
says so, and of a notification, nothing. -/
@[expose]
def gapOf : Session.Event → List Session.Event
  | .ptyOut _ => [.ptyOut gapLine]
  | _ => []

/-- Whether an event is the line that a session shows in place of output it lost. -/
@[expose]
def isGap : Session.Event → Bool
  | .ptyOut bytes => bytes == gapLine
  | _ => false

/-- How many bytes typed a holder keeps for a program that has yet to read them: once as many wait,
it leaves what more is typed on the lines it was typed on, whose clients then wait, and drops none
of it. 4 MiB. -/
@[expose]
def typeAhead : Nat := 4194304

/-- How many workers may end in a row as each steps the first item that waits alone before the next
passes it over, when the session can lose it (`losable`). -/
@[expose]
def lostAfter : Nat := 3

/-! ## The holder -/

/-- What a holder hears. -/
inductive Event where
  /-- It read this of the program or of the system: output, a notification, a stop signal, or the
  program's end. -/
  | read (item : Session.Event)
  /-- Its worker said this. -/
  | said (word : Said)
  /-- The program read this many bytes of what it was given. -/
  | took (bytes : Nat)
  /-- Its worker ended, or could not start, and `soon`, when it did so soon after its start
  (`Failures.soon`). -/
  | died (soon : Bool)
  /-- A client opened this line, a connection of its own to the session's keyboard, by number. -/
  | opened (line : Nat)
  /-- A client typed this on this line. -/
  | typed (line : Nat) (input : ByteArray)
  /-- The client of this line types no more on it. -/
  | left (line : Nat)
  /-- It has left the program's output in its terminal for as long as it does at once
  (`Holder.patience`). -/
  | late

/-- What a holder does about it. -/
inductive Effect where
  /-- It tells its worker this. -/
  | tell (word : Told)
  /-- It gives the program this to read, after what it gave it before. -/
  | give (input : ByteArray)
  /-- It does this to the program. -/
  | ask (a : Ask)
  /-- It starts a worker, of the binary at this path, or, with `none`, of its own image, after
  `failed` workers in a row that failed: at once after one at most, and else after a nap. -/
  | run (exe : Option String) (failed : Nat)
  /-- It ends. -/
  | over
  /-- It says on this line how many bytes were typed on it, all of which the program was given, and
  closes it. -/
  | answer (line : Nat) (typed : Nat)
  deriving DecidableEq

/-- **A holder's machine**, which keeps a session for its workers. -/
structure Holder where
  /-- What it keeps. -/
  State : Type
  /-- What it keeps as it begins, before any worker, of the path of its binary, of whether the
  checkpoint at the session's path is the session's own and of the session packed. -/
  begin : String → Bool → ByteArray → State
  /-- What it does about what it hears, in order, and what it then keeps. -/
  step : State → Event → State × List Effect
  /-- Whether it reads the program's output now: not while its worker has yet to take much of what
  it read before, unless that worker is late. -/
  reads : State → Bool
  /-- How long it leaves the program's output unread at once, in milliseconds, before it hears that
  its worker is late. -/
  patience : Nat
  /-- The lines it reads what is typed on now, in the order it reads them. -/
  hears : State → List Nat

/-! ## A worker's start -/

/-- A session as a worker takes it up. -/
structure Resumed (S Plan : Type) where
  /-- The session, as the last round that any worker said left it. -/
  st : S
  /-- What its daemon keeps for it: its descriptors, and, of a base said just before an exec, its
  connections. -/
  world : Handoff.World
  /-- What the session asked as it ended, when it had (`endingOf`), and since (`discard`), nothing
  before: a worker that ended since may not have made the writes among it. -/
  ending : List (Session.Effect Plan)

/-- **How a worker takes a session up**, and how it takes what its holder tells it. -/
structure Worker where
  /-- The session a start tells of, of a session machine; none for a start this image does not read.
  -/
  resume : {V Plan : Type} → (M : Machine V Plan) → Start → Option (Resumed M.State Plan)
  /-- How many of the items it was told a worker takes in a round, of how many waited as it began
  (`Start.waiting`), of how many it has taken since, and of the sizes of those it has yet to take,
  in order. -/
  takes : Nat → Nat → List Nat → Nat
  /-- What a worker steps for an item, of how many workers ended as each stepped the first item that
  waited alone (`Start.deaths`), and of how many it has taken since it began: the item, or, of one
  it passes over, what stands in its place. -/
  steps : Nat → Nat → Session.Event → List Session.Event

/-! ## What a holder's history comes to -/

/-- **What a holder's history comes to**, the reference its machine is held to: what it heard,
summed up, what it read in the session's events, where the holder keeps their notes. -/
structure Ledger where
  /-- The note of each round that stepped an event, the oldest first: together, all the session
  went through since the holder began, up to its ending. -/
  noted : List ByteArray := []
  /-- The session packed, as a worker last said it, or as the holder began. -/
  base : ByteArray
  /-- How many of the last notes the base does not hold. -/
  since : Nat := 0
  /-- What the holder read that no round has taken, the oldest first. -/
  waiting : List Session.Event := []
  /-- Whether the checkpoint at the session's path is the session's own. -/
  own : Bool
  /-- Whether the program has ended. -/
  ended : Bool := false
  /-- Whether what the session left as it ended was discarded since. -/
  discarded : Bool := false
  /-- The bytes the program was given and has yet to read, in the order it reads them: of each,
  whether it was typed, and not given by a round. -/
  queue : List Bool := []
  /-- The open lines, in the order of their turns, each with how many bytes were typed on it. -/
  lines : List (Nat × Nat) := []
  /-- Whether a worker hears each thing as the holder does: from when it says that it is here until
  its pause or its end. -/
  talking : Bool := false
  /-- Whether the worker that is here has said a round. -/
  served : Bool := false
  /-- Whether the worker that is here steps the first item that waits alone. -/
  alone : Bool := false
  /-- How many workers ended, each as it stepped the first item that waits alone, since a round last
  got somewhere (`advances`). -/
  deaths : Nat := 0
  /-- Whether its workers are late: from when the program was held up for `heldMs` at once until a
  round leaves less than `readAhead` to take. -/
  late : Bool := false
  /-- How many workers in a row failed: each ended soon after its start, or said no round. -/
  failed : Nat := 0
  /-- The binary the worker that is here runs. -/
  here : Option String := none
  /-- The binary the last worker that said a round ran, the holder's own before any did. -/
  exe : String
  /-- Whether the session is over. -/
  over : Bool := false

namespace Ledger

/-- What it comes to as the holder begins (`Holder.begin`), when it has heard nothing. -/
@[expose]
def begin (exe : String) (own : Bool) (base : ByteArray) : Ledger := { base, own, exe }

/-- How many bytes the notes of what no round has taken come to. -/
@[expose]
def held (N : Notes) (l : Ledger) : Nat := (l.waiting.map fun e => (N.note [e]).size).sum

/-- Whether the holder has read as far ahead of its worker as it does (`readAhead`). -/
@[expose]
def full (N : Notes) (l : Ledger) : Bool := decide (readAhead ≤ l.held N)

/-- Whether the holder loses this event as it reads it: one the session can lose, once it keeps as
much as it does for a worker that is late (`lateAhead`). -/
@[expose]
def loses (N : Notes) (l : Ledger) (e : Session.Event) : Bool :=
  losable e && l.late && decide (lateAhead ≤ l.held N)

/-- What the holder keeps of an event it reads: the event, or, of one it loses, what stands in its
place, once for all it loses in a row. -/
@[expose]
def keeps (N : Notes) (l : Ledger) (e : Session.Event) : List Session.Event :=
  if l.loses N e then if l.waiting.getLast?.any isGap then [] else gapOf e else [e]

/-- Whether a round got somewhere: it took an item, or none waited. -/
@[expose]
def advances (l : Ledger) (r : Round) : Bool := r.took != 0 || l.waiting.isEmpty

/-- The binary the next worker runs: the one that ran the last worker to say a round, and, once two
workers in a row failed, the holder's own image, `none`, and that one in turn, so that neither a
binary that is gone nor one that fails, however long it takes to, keeps the session from a worker,
and one kill does not take a session back from the binary it was upgraded to. -/
@[expose]
def next (l : Ledger) : Option String :=
  if l.failed < 2 || l.failed % 2 = 1 then some l.exe else none

/-- How many bytes that rounds gave the program it has yet to read. -/
@[expose]
def owed (l : Ledger) : Nat := l.queue.count false

/-- The lines the holder reads now, in the order of their turns: every open one, and none while the
program has yet to read as much of what was typed as the holder keeps for it (`typeAhead`). -/
@[expose]
def hears (l : Ledger) : List Nat :=
  if typeAhead ≤ l.queue.count true then [] else l.lines.map (·.1)

/-- What the history comes to once the holder heard this too: the program's end closes every line,
and a line that something was typed on comes last in turn. -/
@[expose]
def hear (N : Notes) (l : Ledger) : Event → Ledger
  | .read e =>
    { l with
      waiting := l.waiting ++ l.keeps N e, ended := l.ended || isEnd e,
      lines := if isEnd e then [] else l.lines }
  | .said (.here exe) =>
    { l with
      talking := true, served := false, alone := false, here := some exe }
  | .said .alone => { l with alone := true }
  | .said (.round r) =>
    { l with
      noted := if r.note.isEmpty then l.noted else l.noted ++ [r.note],
      since := if r.note.isEmpty then l.since else l.since + 1, waiting := l.waiting.drop r.took,
      own := true, discarded := l.discarded || r.discards,
      queue := l.queue ++ List.replicate r.input.size false, served := true, alone := false,
      deaths := if l.advances r then 0 else l.deaths,
      late := l.late && { l with waiting := l.waiting.drop r.took }.full N,
      exe := l.here.getD l.exe }
  | .said (.base after packed) =>
    { l with
      base := packed, since := min after l.since }
  | .said .pause => { l with talking := false }
  | .said .over => { l with over := true }
  | .took bytes => { l with queue := l.queue.drop bytes }
  | .died soon =>
    { l with
      talking := false, served := false, alone := false, here := none,
      deaths := if l.alone then l.deaths + 1 else l.deaths,
      failed := if soon || !l.served then l.failed + 1 else 0 }
  | .opened line => if l.ended then l else { l with lines := l.lines ++ [(line, 0)] }
  | .typed line input =>
    { l with
      queue := l.queue ++ List.replicate input.size true,
      lines :=
        l.lines.filter (·.1 != line) ++
          (l.lines.filter (·.1 == line)).map fun typed => (line, typed.2 + input.size) }
  | .left line => { l with lines := l.lines.filter (·.1 != line) }
  | .late => { l with late := l.full N }

/-- What all a holder heard comes to, from how it began. -/
@[expose]
def after (N : Notes) (exe : String) (own : Bool) (base : ByteArray) (heard : List Event) :
    Ledger := heard.foldl (Ledger.hear N) (begin exe own base)

/-- Where a worker that comes now starts. -/
@[expose]
def start (l : Ledger) : Start :=
  { deaths := l.deaths, own := l.own, ended := l.ended, discarded := l.discarded, owed := l.owed,
    waiting := l.waiting.length, base := l.base, notes := l.noted.drop (l.noted.length - l.since) }

/-- What the holder tells its worker as it hears this: where it starts and each item that waits, as
it says that it is here; each item it keeps (`keeps`) and how much the program read of what rounds
gave it, as they come, while the worker hears them; and the mark it asked for. Of what is typed it
tells nothing. -/
@[expose]
def tells (N : Notes) (l : Ledger) : Event → List Told
  | .said (.here _) => .start l.start :: l.waiting.map fun e => .item (N.note [e])
  | .read e => if l.talking then (l.keeps N e).map fun e => .item (N.note [e]) else []
  | .took bytes =>
    if l.talking && (l.queue.take bytes).contains false then
      [.took ((l.queue.take bytes).count false)]
    else []
  | .said .pause => [.mark]
  | _ => []

/-- What the holder says on its lines as it hears this, on each how many bytes were typed on it, as
it closes them: on one whose client types no more, on every one once the program ended, and at once
on one that is opened after that. -/
@[expose]
def answers (l : Ledger) : Event → List (Nat × Nat)
  | .read e => if isEnd e then l.lines else []
  | .opened line => if l.ended then [(line, 0)] else []
  | .left line => l.lines.filter (·.1 == line)
  | _ => []

/-- What the holder does about its worker as it hears this: once one ended, it starts another, but
of a session that is over, and it ends once a worker says that the session is over. -/
@[expose]
def staffs (N : Notes) (l : Ledger) : Event → List Effect
  | .died soon =>
    if l.over then [] else [.run (l.hear N (.died soon)).next (l.hear N (.died soon)).failed]
  | .said .over => [.over]
  | _ => []

/-- All the session went through but the last `n` rounds that stepped an event, a note that is none
as no event. -/
@[expose]
def before (N : Notes) (l : Ledger) (n : Nat) : List Session.Event :=
  (l.noted.take (l.noted.length - n)).flatMap fun note => (N.events note).getD []

end Ledger

/-- What a session asked as it ended, of a session machine, over these events: the effects of the
last event that asked its daemon to exit, none before one did. -/
@[expose]
def endingOf {V Plan : Type} (M : Machine V Plan) (s : M.State) :
    List Session.Event → List (Session.Effect Plan)
  | [] => []
  | e :: rest =>
    if (endingOf M (M.step s e).1 rest).isEmpty then
      if (M.step s e).2.any (·.exits) then (M.step s e).2 else []
    else endingOf M (M.step s e).1 rest

/-- What a kill of a session that ended asks of the disk (`EndedAnswers`): that it keep nothing the
session left. -/
@[expose]
def discard {Plan : Type} : List (Session.Effect Plan) := [.dropCheckpoint, .dropFinalScreen]

/-- Whether what a worker says is true of the session its holder keeps, which began at the state
`s₀` of the machine `M`: a round's note is one, and a base holds the session as every round but the
last it names left it, running. That the note holds each event the session stepped, the items the
round took among them, is the worker's word, since what a session steps shows to no one before its
round is said. -/
@[expose]
def Ledger.Honest {V Plan : Type} (M : Machine V Plan) (N : Notes) (s₀ : M.State) (l : Ledger) :
    Event → Prop
  | .said (.round r) => (N.events r.note).isSome = true
  | .said (.base after packed) =>
    after ≤ l.since ∧
      (M.unpack packed).map Prod.fst = some (trace M.step s₀ (l.before N after)).1 ∧
      endingOf M s₀ (l.before N after) = []
  | _ => True

/-- Whether all that a holder's workers said is true of the session (`Ledger.Honest`), after a
history that comes to `l`. -/
@[expose]
def AllHonest {V Plan : Type} (M : Machine V Plan) (N : Notes) (s₀ : M.State) :
    Ledger → List Event → Prop
  | _, [] => True
  | l, e :: rest => l.Honest M N s₀ e ∧ AllHonest M N s₀ (l.hear N e) rest

/-! ## The bytes of the talk

What a holder and its worker say to each other never changes while the holder lives, which is as
long as its program runs, whatever linger its workers become; so these are the bytes of the talk's
first version, as linger build 607 first wrote them, and a later linger's worker reads and says
them. -/

/-- A flag. -/
@[expose]
def flag (b : Bool) : List UInt8 := [if b then 1 else 0]

/-- Bytes, after how many they are. -/
@[expose]
def counted (bytes : List UInt8) : List UInt8 := Handoff.count bytes.length ++ bytes

/-- A text: how many characters it has, and the number of each. -/
@[expose]
def textBytes (s : String) : List UInt8 :=
  Handoff.count s.toList.length ++ s.toList.flatMap fun c => Handoff.count c.toNat

/-- What may be there, after whether it is. -/
@[expose]
def optionBytes {α : Type} (bytes : α → List UInt8) : Option α → List UInt8
  | none => [0]
  | some a => 1 :: bytes a

/-- A frame: the kind of a word or an event, and what it holds, after how many bytes that is. -/
@[expose]
def framed (kind : UInt8) (held : List UInt8) : List UInt8 := kind :: counted held

/-- The bytes of a word a holder tells: of a start, first the version of the talk. -/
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

/-- The byte of an ask. -/
@[expose]
def Ask.byte : Ask → UInt8
  | .stop => 0
  | .hangUp => 1

/-- The bytes of a word a worker says. -/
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

/-- The bytes of how a program ended. -/
@[expose]
def outcomeBytes : Outcome → List UInt8
  | .exited code => [0, code]
  | .signaled signal => [1, signal]
  | .unknown => [2]

/-- The bytes of what the daemon read of the world. -/
@[expose]
def observationBytes (o : Observation) : List UInt8 :=
  Handoff.count o.nowMs ++ Handoff.count o.wallS ++ flag o.login ++
    optionBytes
      (fun f =>
        Handoff.count f.pid ++ (Handoff.count f.argv.length ++ f.argv.flatMap textBytes) ++
          textBytes f.dir)
      o.foreground ++
    optionBytes flag o.echo

/-- The bytes of an event in a note, a message as the wire's codec (`C`) writes it. -/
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
  | .dropped id bytes => framed 14 (Handoff.count id ++ Handoff.count bytes)

/-- The messages a client of linger build 607 sends, one of each kind and each kind of key, as the
events of the note of `Frozen.note1`. -/
@[expose]
def asked1 : List Session.Event :=
  [.msg 9 (.input [0x6C, 0x73, 0x0D]), .msg 9 (.resize 132 43), .msg 9 (.attach .writable 80 24),
    .msg 9 (.attach .readOnly 300 70000), .msg 9 .detachAll, .msg 9 .kill, .msg 9 .info,
    .msg 9 .history, .msg 9 .wait, .msg 9 .screen,
    .msg 9 (.upgrade [0x2F, 0x62, 0x69, 0x6E, 0x2F, 0x6C]),
    .msg 9
      (.keys
        [.event (.key (.char 'é') { alt := true }), .event (.key .enter { shift := true }),
          .event (.key .up { ctrl := true }), .piece "a\nb", .event (.paste "c"),
          .event (.mouse { action := .press, button := .left, column := 300, row := 2 }),
          .event
            (.mouse
              { action := .motion, button := .none, column := 0, row := 0,
                pixels := some (5, 1000) })])]

/-! ## What the two owe the session -/

/-- What a holder keeps once it heard all this, from how it begins. -/
@[expose, reducible]
def Holder.after (H : Holder) (exe : String) (own : Bool) (base : ByteArray) (heard : List Event) :
    H.State := (trace H.step (H.begin exe own base) heard).1

/-- The bytes that say these words, one after another. -/
@[expose]
def bytesOf {α : Type} (say : α → List ByteArray) (words : List α) : List UInt8 :=
  words.flatMap fun w => (say w).flatMap (·.data.toList)

/-- **A word is heard whole or not at all**, of how one end says a word (`say`), of what the other
end's reads of the channel give of the bytes that went into it (`read`) and of the words that end
hears in them (`hear`): whole words, and as much of one more as came before its end, are heard as
those words, in order, and leave that much. -/
@[expose, reducible]
def HeardWhole {α : Type} (say : α → List ByteArray) (read : List UInt8 → List UInt8)
    (hear : ByteArray → Option (List α × ByteArray)) : Prop :=
  ∀ (words : List α) (next : α) (n : Nat),
    n < (bytesOf say [next]).length →
      hear (read (bytesOf say words ++ (bytesOf say [next]).take n)).toByteArray =
        some (words, ((bytesOf say [next]).take n).toByteArray)

/-- **A holder and its worker hear each other exactly** (`talk_exact`), in linger's words (`T`) and
notes (`N`), of the wire's codec (`C`) and of what the reads of a channel give of the bytes that
went into it (`read`): each word one says the other hears whole or not at all, so that a round its
worker's end cut short did not happen, and one it said whole did, however soon after it the worker
ended; what the holder says on a line as it closes it, its client reads whole or not at all; a
worker's command line says which session it serves, on which end of the channel, and whether it
holds the session's connections; and a note gives back every event it was written of, each message
one that a connection's bytes brought. -/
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

/-- **The talk of a holder and its worker never changes** (`talk_frozen`), of linger's words (`T`)
and notes (`N`) and the wire's codec (`C`): the command line a holder begins a worker with, each
word either end says, the count a holder says on a line and each event of a note are, byte for byte,
those of the talk's first version (`Told.bytes`, `Said.bytes`, `eventBytes`), which a holder speaks
for as long as its program runs, whatever linger its workers and its clients become; and a note of
the messages that build 607's clients send reads as those messages (`asked1`), whatever the wire has
become since. -/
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
    N.events Frozen.note1.toByteArray = some asked1

/-- **What an end of the talk does not know it refuses** (`talk_refuses`), of linger's words (`T`)
and notes (`N`) and how a worker takes a session up (`W`): bytes that hold a word or an event of a
kind the talk's first version does not have, or a start of another version, hold no words and no
events, so that neither end acts on what it would have to guess; and a worker takes up no start with
a note it cannot read, so that the holder starts another image, as its own, rather than have a
session served with a round of it missing. -/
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

/-- What a round does to the session's program, in order: each thing it asks of it, and then each
byte the program is given. -/
@[expose]
def Round.deeds (r : Round) : List (Ask ⊕ UInt8) :=
  r.asks.map Sum.inl ++ r.input.data.toList.map Sum.inr

/-- What an effect of a holder's does to the session's program, in order. -/
@[expose]
def Effect.deeds : Effect → List (Ask ⊕ UInt8)
  | .ask a => [.inl a]
  | .give input => input.data.toList.map Sum.inr
  | _ => []

/-- What a holder that hears this is asked to do to the session's program, in order: what a round
does to it, and to give it what is typed. -/
@[expose]
def Event.deeds : Event → List (Ask ⊕ UInt8)
  | .said (.round r) => r.deeds
  | .typed _ input => input.data.toList.map Sum.inr
  | _ => []

/-- **What is asked of the program is done once, in order, whatever becomes of the workers**
(`asked_done_once`), of a holder's machine (`H`): over everything a holder hears, workers that end
anywhere among it, what it asks of the program and each byte it gives it are, each as the holder
hears of it, those of the rounds it heard and those typed on its lines, in order, none lost, none
repeated and none of its own. -/
@[expose, reducible]
def AskedDoneOnce (H : Holder) : Prop :=
  ∀ (exe : String) (own : Bool) (base : ByteArray) (heard : List Event),
    (trace H.step (H.begin exe own base) heard).2.flatMap Effect.deeds = heard.flatMap Event.deeds

/-- **Typing waits for the program alone** (`typing_waits_for_program`), of a holder's machine (`H`)
and of linger's notes (`N`): whatever becomes of its workers and of what the program writes, a
holder reads what is typed on every open line, each in its turn, so that no line keeps another
waiting for more than one read, unless the program has yet to read `typeAhead` bytes typed before;
what is typed then stays on its line, and none of it is dropped. -/
@[expose, reducible]
def TypingWaitsForProgram (N : Notes) (H : Holder) : Prop :=
  ∀ (exe : String) (own : Bool) (base : ByteArray) (heard : List Event),
    H.hears (H.after exe own base heard) = (Ledger.after N exe own base heard).hears

/-- What an effect of a holder's says on a line, if anything. -/
@[expose]
def Effect.answer? : Effect → Option (Nat × Nat)
  | .answer line typed => some (line, typed)
  | _ => none

/-- **Each line is told how much of what was typed on it the program was given** (`lines_answered`),
of a holder's machine (`H`) and of linger's notes (`N`): over everything a holder hears, workers
that end anywhere among it, a line is answered once, as its client types no more on it or as the
program ends, with how many bytes were typed on it, all of which the program was given
(`asked_done_once`); one opened once the program ended is answered none; and no line is answered
otherwise (`Ledger.answers`). -/
@[expose, reducible]
def LinesAnswered (N : Notes) (H : Holder) : Prop :=
  ∀ (exe : String) (own : Bool) (base : ByteArray) (heard : List Event) (e : Event),
    (H.step (H.after exe own base heard) e).2.filterMap Effect.answer? =
      (Ledger.after N exe own base heard).answers e

/-- What an effect of a holder's tells its worker, if anything. -/
@[expose]
def Effect.told? : Effect → Option Told
  | .tell word => some word
  | _ => none

/-- **A holder keeps for its next worker all that none before it finished** (`holder_tells`), of
linger's notes (`N`) and a holder's machine (`H`): over everything a holder hears, workers that end
anywhere among it, a worker that says that it is here is told where to start (`Ledger.start`), the
last base any worker said and the note of each round since, whether the checkpoint is the session's
own, whether the program ended, whether what the session left was discarded and what the program has
yet to read of what rounds gave it; then every item that no round took, in order, each once; and
then each as the holder reads it, until its pause, which a mark answers, or its end
(`Ledger.tells`). -/
@[expose, reducible]
def HolderTells (N : Notes) (H : Holder) : Prop :=
  ∀ (exe : String) (own : Bool) (base : ByteArray) (heard : List Event) (e : Event),
    (H.step (H.after exe own base heard) e).2.filterMap Effect.told? =
      (Ledger.after N exe own base heard).tells N e

/-- **The end of a worker costs the session nothing** (`workers_cost_nothing`), of linger's notes
(`N`) and how a worker takes a session up (`W`), of any session machine (`M`) and everything a
holder that began with a session in the state `s₀` heard, as long as its workers said the truth of
it (`AllHonest`): a worker that takes up what its holder then tells it (`Ledger.start`), after
however many ended and wherever they did, is the very session that all the rounds any of them said
led to, and asks again what the session asked as it ended, when it had, and since. What a worker
stepped and had yet to say is lost with it, which nobody saw. -/
@[expose, reducible]
def WorkersCostNothing (N : Notes) (W : Worker) {V Plan : Type} (M : Machine V Plan) (exe : String)
    (own : Bool) (base : ByteArray) (s₀ : M.State) (heard : List Event) : Prop :=
  W.resume M (Ledger.after N exe own base heard).start =
    (M.unpack (Ledger.after N exe own base heard).base).map fun r =>
      { st := (trace M.step s₀ ((Ledger.after N exe own base heard).before N 0)).1, world := r.2,
        ending :=
          endingOf M s₀ ((Ledger.after N exe own base heard).before N 0) ++
            if (Ledger.after N exe own base heard).discarded then discard else [] }

/-- Whether an effect starts a worker or ends the holder. -/
@[expose]
def Effect.staffs : Effect → Bool
  | .run .. | .over => true
  | _ => false

/-- **A session is never without a worker for good** (`worker_follows`), of a holder's machine
(`H`), of linger's notes (`N`): when a worker ends, however it ended and however many did before it,
its holder starts another, of the binary that ran the last worker to say a round, and, once two in a
row failed, each ending soon after its start or saying no round, of the holder's own image and of
that one in turn (`Ledger.next`), and says how many failed, which it naps for; it starts none at any
other time, so that a session never has two; and it ends once a worker says that the session is
over, and never before. -/
@[expose, reducible]
def WorkerFollows (N : Notes) (H : Holder) : Prop :=
  ∀ (exe : String) (own : Bool) (base : ByteArray) (heard : List Event) (e : Event),
    (H.step (H.after exe own base heard) e).2.filter Effect.staffs =
      (Ledger.after N exe own base heard).staffs N e

/-- **No worker holds the program up** (`program_never_held`), of linger's notes (`N`) and a holder's
machine (`H`): the holder reads the program's output unless it has read as far ahead of its worker
as it does (`readAhead`), which slows a program that writes faster than linger takes it, as any
terminal does; and once it has left the output unread for `heldMs` at once, whatever became of its
workers, stopped, slow or ended one after another, it reads all the program writes, until a round
catches up. -/
@[expose, reducible]
def ProgramNeverHeld (N : Notes) (H : Holder) : Prop :=
  H.patience = heldMs ∧
    ∀ (exe : String) (own : Bool) (base : ByteArray) (heard : List Event),
      H.reads (H.after exe own base heard) =
          (!(Ledger.after N exe own base heard).full N ||
            (Ledger.after N exe own base heard).late) ∧
        H.reads (H.after exe own base (heard ++ [.late])) = true

/-- **No item keeps a session from its worker for good** (`no_item_sticks`), of how a worker takes
what it is told (`W`): a worker takes an item each round that one waits, no more than a round's
worth and one more, and each item that waited as it began alone, so that an item that ends the
worker that steps it ends one among others at most, and each after that alone; and it steps each as
it is, but the item it starts with, one the session can lose, once `lostAfter` workers in a row
ended as each stepped it alone: that one it passes over, and steps what stands in its place
(`gapOf`). -/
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
