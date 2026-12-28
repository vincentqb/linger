module

public import Linger.Session.CoreSpec.Hold
public import Linger.Session.CoreCode.Checkpoint
-- The bytes of a frame, a word and an event are the checkpoint's and the handoff's.
import Linger.Session.CoreCode.Handoff
import Linger.Session.CoreCode.Wire

public section

/-! # Linger.Session.Hold — what a session's holder keeps, and how its worker talks to it

The pure code of `Linger/Session/CoreSpec/Hold.lean`: frames, the words the two processes say in
them (`talk`), a note's events, one frame each (`eventNotes`), the holder's machine (`holder`), and
how a worker takes a session up (`resume`). -/

namespace Linger.Session.Hold

open Linger.Session.Checkpoint

/-! ## Frames -/

/-- What begins a frame of `size` bytes: its tag, then the count. -/
def head (tag : UInt8) (size : Nat) : ByteArray := natB (ByteArray.empty.push tag) size

/-- A frame: a tag, how many bytes follow, and those bytes. -/
def frame (tag : UInt8) (payload : ByteArray) : ByteArray := head tag payload.size ++ payload

/-- The whole frames `b` holds from `i` on, after `acc`, and where the bytes after them begin. -/
def framesFrom (b : ByteArray) (i : Nat) (acc : Array (UInt8 × ByteArray)) :
    Array (UInt8 × ByteArray) × Nat :=
  if h : i < b.size then
    match rNatB b (i + 1) with
    | some (n, j) =>
      if fits : i < j ∧ j + n ≤ b.size then
        framesFrom b (j + n) (acc.push (b[i], b.extract j (j + n)))
      else (acc, i)
    | none => (acc, i)
  else (acc, i)
termination_by b.size - i

/-- The whole frames `b` holds, each its tag and its bytes, in order, and the bytes after them. -/
def frames (b : ByteArray) : List (UInt8 × ByteArray) × ByteArray :=
  let (whole, i) := framesFrom b 0 #[]
  (whole.toList, if i = 0 then b else b.extract i b.size)

/-- Bytes as their count, then each, into an accumulator. -/
def bytesB (acc bytes : ByteArray) : ByteArray := natB acc bytes.size ++ bytes

/-- Inverse of `bytesB`, at a position. -/
def rBytesB : RB ByteArray := fun b i => do
  let (n, i) ← rNatB b i
  if i + n ≤ b.size then
    some (b.extract i (i + n), i + n)
  else
    none

/-! ## The notes -/

/-- An event as a frame's tag and bytes. Tag 14, how many bytes of a connection's input a daemon
dropped while what a person types went over the wire, is no event's any more (`eventsOf`). -/
def eventParts : Session.Event → UInt8 × ByteArray
  | .connected id => (0, natB .empty id)
  | .msg id m => (1, natB .empty id ++ (Wire.encode m).toByteArray)
  | .malformed id => (2, natB .empty id)
  | .closed id => (3, natB .empty id)
  | .ptyOut chunk => (4, chunk.toByteArray)
  | .childExited outcome => (5, (Handoff.wOutcome outcome).toByteArray)
  | .stopped outcome => (6, (Handoff.wOutcome outcome).toByteArray)
  | .signal signal => (7, ByteArray.empty.push signal)
  | .tick nowMs => (8, natB .empty nowMs)
  | .observed observation => (9, (Handoff.wObservation observation).toByteArray)
  | .checkpointFailed => (10, .empty)
  | .checkpointSaved wallS => (11, natB .empty wallS)
  | .checkpointLate => (12, .empty)
  | .notified datagram => (13, datagram.toByteArray)

/-- The number bytes hold, and nothing after it. -/
def natOf (b : ByteArray) : Option Nat :=
  match rNatB b 0 with
  | some (n, i) => if i = b.size then some n else none
  | none => none

/-- What bytes hold, read as a list, and nothing after it. -/
def wholeOf {α : Type} (r : R α) (b : ByteArray) : Option α :=
  match r b.data.toList with
  | some (a, []) => some a
  | _ => none

/-- The message bytes hold, one frame of the wire's, and nothing after it. -/
def messageOf (l : List UInt8) : Option Wire.Msg :=
  match Wire.Decoder.feed {} l with
  | (d, [m]) => if d.buf.isEmpty && !d.errored then some m else none
  | _ => none

/-- Inverse of `eventParts`. -/
def eventOf (tag : UInt8) (b : ByteArray) : Option Session.Event :=
  match tag with
  | 0 => (natOf b).map .connected
  | 1 => do
    let (id, i) ← rNatB b 0
    let m ← messageOf (b.extract i b.size).data.toList
    some (.msg id m)
  | 2 => (natOf b).map .malformed
  | 3 => (natOf b).map .closed
  | 4 => some (.ptyOut b.data.toList)
  | 5 => (wholeOf Handoff.rOutcome b).map .childExited
  | 6 => (wholeOf Handoff.rOutcome b).map .stopped
  | 7 => if h : b.size = 1 then some (.signal b[0]) else none
  | 8 => (natOf b).map .tick
  | 9 => (wholeOf (Handoff.rObservation Handoff.version) b).map .observed
  | 10 => some .checkpointFailed
  | 11 => (natOf b).map .checkpointSaved
  | 12 => some .checkpointLate
  | 13 => some (.notified b.data.toList)
  | _ => none

/-- The events' frames, one after another. -/
def note (events : List Session.Event) : ByteArray :=
  events.foldl (fun acc e => acc ++ frame (eventParts e).1 (eventParts e).2) .empty

/-- The events a note's frames hold: none of a frame of tag 14, whose events are gone. -/
def eventsOf (b : ByteArray) : Option (List Session.Event) :=
  match frames b with
  | (whole, rest) =>
    if rest.isEmpty then (whole.filter (·.1 != 14)).mapM fun f => eventOf f.1 f.2 else none

/-! ## The words -/

/-- The directories a command line linger writes for itself names, when the environment does not. -/
def within : Option (String × String) → List String
  | none => []
  | some (sockets, state) => ["__dirs", sockets, state]

/-- A worker's command line. -/
def begins (id : String) (chan : Nat) (held : Bool) : List String :=
  ["__work", id, toString chan] ++ if held then ["held"] else []

/-- Inverse of `begins`. -/
def begun : List String → Option (String × Nat × Bool)
  | ["__work", id, chan] => chan.toNat?.map ((id, ·, false))
  | ["__work", id, chan, "held"] => chan.toNat?.map ((id, ·, true))
  | _ => none

/-- The version of the words and of the notes' events, which a holder tells its worker first: a
worker of any later version of linger's speaks it with a holder that began before it. -/
def talkVersion : Nat := 1

/-- An ask as one byte. -/
def askByte : Ask → UInt8
  | .stop => 0
  | .hangUp => 1

/-- Inverse of `askByte`. -/
def askOf (b : UInt8) :
    Option Ask := match b with
  | 0 => some .stop
  | 1 => some .hangUp
  | _ => none

/-- What a start tells before its base and its notes: the version, how the holder stands, how many
items wait and how many notes there are. -/
def startB (s : Start) : ByteArray :=
  let acc := natB (natB .empty talkVersion) s.deaths
  let acc := boolB (boolB (boolB acc s.own) s.ended) s.discarded
  natB (natB (natB acc s.owed) s.waiting) s.notes.length

/-- A word the holder tells: its frame, the base and the notes of a start as they are. -/
def tell : Told → List ByteArray
  | .start s =>
    let fields := bytesHead (startB s) s.base.size
    let notes := s.notes.map fun n => [natB .empty n.size, n]
    let after := notes.flatten
    let size := (after.map (·.size)).sum
    head 0 (fields.size + s.base.size + size) :: fields :: s.base :: after
  | .item note => [head 1 note.size, note]
  | .took bytes => [frame 2 (natB .empty bytes)]
  | .mark => [frame 3 .empty]
where
  /-- `acc`, and then the count of the bytes that follow. -/
  bytesHead (acc : ByteArray) (size : Nat) : ByteArray := natB acc size

/-- The notes of a start, `n` of them, at a position. -/
def rNotes : Nat → RB (List ByteArray)
  | 0 => fun _ i => some ([], i)
  | n + 1 => fun b i => do
    let (first, i) ← rBytesB b i
    let (rest, i) ← rNotes n b i
    some (first :: rest, i)

/-- The start a frame's bytes hold. -/
def startOf (b : ByteArray) : Option Start := do
  let (version, i) ← rNatB b 0
  guard (version = talkVersion)
  let (deaths, i) ← rNatB b i
  let (own, i) ← rBoolB b i
  let (ended, i) ← rBoolB b i
  let (discarded, i) ← rBoolB b i
  let (owed, i) ← rNatB b i
  let (waiting, i) ← rNatB b i
  let (count, i) ← rNatB b i
  let (base, i) ← rBytesB b i
  let (notes, i) ← rNotes count b i
  guard (i = b.size)
  some { deaths, own, ended, discarded, owed, waiting, base, notes }

/-- The word of the holder's a frame holds. -/
def toldOf (tag : UInt8) (b : ByteArray) : Option Told :=
  match tag with
  | 0 => (startOf b).map .start
  | 1 => some (.item b)
  | 2 => (natOf b).map .took
  | 3 => some .mark
  | _ => none

/-- What a round says before its note. -/
def roundB (r : Round) : ByteArray :=
  let asks := (r.asks.map askByte).toByteArray
  boolB (bytesB (bytesB (natB .empty r.took) asks) r.input) r.discards

/-- A word the worker says: its frame, a round's note and a packed base as they are. -/
def say : Said → List ByteArray
  | .here exe => [frame 0 exe.toUTF8]
  | .alone => [frame 1 .empty]
  | .round r =>
    let fields := roundB r
    [head 2 (fields.size + r.note.size), fields, r.note]
  | .base after packed =>
    let count := natB .empty after
    [head 3 (count.size + packed.size), count, packed]
  | .pause => [frame 4 .empty]
  | .over => [frame 5 .empty]

/-- The round a frame's bytes hold. -/
def roundOf (b : ByteArray) : Option Round := do
  let (took, i) ← rNatB b 0
  let (asks, i) ← rBytesB b i
  let asks ← asks.data.toList.mapM askOf
  let (input, i) ← rBytesB b i
  let (discards, i) ← rBoolB b i
  some { took, asks, input, discards, note := b.extract i b.size }

/-- The word of the worker's a frame holds. -/
def saidOf (tag : UInt8) (b : ByteArray) : Option Said :=
  match tag with
  | 0 => (String.fromUTF8? b).map .here
  | 1 => some .alone
  | 2 => (roundOf b).map .round
  | 3 => (rNatB b 0).map fun (after, i) => .base after (b.extract i b.size)
  | 4 => some .pause
  | 5 => some .over
  | _ => none

/-- The words the bytes' frames hold, each read by `r`, and the bytes after them. -/
def words {α : Type} (r : UInt8 → ByteArray → Option α) (b : ByteArray) :
    Option (List α × ByteArray) :=
  let (whole, rest) := frames b
  (whole.mapM fun f => r f.1 f.2).map fun words => (words, rest)

/-- What the holder says on a line as it closes it. -/
def answer (typed : Nat) : ByteArray := natB .empty typed

/-- Inverse of `answer`, of what a line's client read. -/
def answered (b : ByteArray) : Option Nat := (rNatB b 0).map (·.1)

/-! ## What waits -/

/-- Items in the order they came, each as a note, of which the first is taken first. Those taken
stay in the array until they are half of it, so that taking one costs the same however many wait. -/
structure Waiting where
  /-- The items that wait, after those taken. -/
  all : Array ByteArray
  /-- How many of them are taken. -/
  gone : Nat
  /-- No more are taken than there are. -/
  within : gone ≤ all.size

/-- No item. -/
def Waiting.none : Waiting := { all := #[], gone := 0, within := Nat.zero_le _ }

/-- How many wait. -/
def Waiting.size (w : Waiting) : Nat := w.all.size - w.gone

/-- The first `n` that wait, or all, when fewer do. -/
def Waiting.first (w : Waiting) (n : Nat) : List ByteArray :=
  (w.all.extract w.gone (w.gone + n)).toList

/-- All that wait. -/
def Waiting.toList (w : Waiting) : List ByteArray := w.first w.size

/-- The last that waits, none when none does. -/
def Waiting.last? (w : Waiting) : Option ByteArray :=
  if w.all.size ≤ w.gone then .none else w.all.back?

/-- What waits once `item` came too. -/
def Waiting.push (w : Waiting) (item : ByteArray) : Waiting :=
  { all := w.all.push item, gone := w.gone,
    within := by
      have := w.within; simp only [Array.size_push]; omega }

/-- What waits once the first `n` are taken. -/
def Waiting.drop (w : Waiting) (n : Nat) : Waiting :=
  if half : 2 * (w.gone + n) ≤ w.all.size then
    { all := w.all, gone := w.gone + n, within := by omega }
  else { all := w.all.extract (w.gone + n) w.all.size, gone := 0, within := Nat.zero_le _ }

/-! ## What the program has yet to read -/

/-- The runs `runs` once `n` more bytes follow them, which were typed or not: each run is how many
bytes of one kind follow one another, and whether they were typed. -/
def queued (typed : Bool) (n : Nat) : List (Bool × Nat) → List (Bool × Nat)
  | [] => if n = 0 then [] else [(typed, n)]
  | [(kind, m)] =>
    if kind = typed then [(kind, m + n)] else if n = 0 then [(kind, m)] else [(kind, m), (typed, n)]
  | run :: rest => run :: queued typed n rest

/-- The runs once the program read their first `n` bytes, and how many of those were not typed. -/
def readOf : Nat → List (Bool × Nat) → List (Bool × Nat) × Nat
  | _, [] => ([], 0)
  | n, (typed, m) :: rest =>
    if n < m then ((typed, m - n) :: rest, if typed then 0 else n)
    else
      let (left, others) := readOf (n - m) rest
      (left, (if typed then 0 else m) + others)

/-- How many bytes of the runs are typed, or are not. -/
def countOf (typed : Bool) (runs : List (Bool × Nat)) : Nat :=
  runs.foldl (fun n run => if run.1 = typed then n + run.2 else n) 0

/-! ## The holder -/

/-- What a holder keeps. -/
structure State where
  /-- The session packed, as a worker last said it, or as the holder began. -/
  base : ByteArray
  /-- The note of each round since, the oldest first. -/
  notes : Array ByteArray := #[]
  /-- What it read that no round has taken. -/
  items : Waiting := .none
  /-- How many bytes those are. -/
  held : Nat := 0
  /-- Whether the checkpoint at the session's path is the session's own. -/
  own : Bool
  /-- Whether the program has ended. -/
  ended : Bool := false
  /-- Whether what the session left as it ended was discarded since. -/
  discarded : Bool := false
  /-- What the program was given and has yet to read, in the order it reads it: runs of bytes that
  were typed, or that rounds gave it, and how many bytes each is. -/
  queue : List (Bool × Nat) := []
  /-- The open lines, in the order of their turns, each with how many bytes were typed on it. -/
  lines : List (Nat × Nat) := []
  /-- Whether the worker hears each thing as the holder does: from when it says that it is here
  until its pause or its end. -/
  talking : Bool := false
  /-- Whether the worker that is here has said a round. -/
  served : Bool := false
  /-- Whether the worker that is here steps the first item alone. -/
  alone : Bool := false
  /-- How many workers ended as each stepped the first item alone. -/
  deaths : Nat := 0
  /-- Whether its workers are late: the program was held up for as long as it is at once, and no
  round since left less to take than the holder reads ahead. -/
  late : Bool := false
  /-- How many workers in a row failed: each ended soon after its start, or said no round. -/
  failed : Nat := 0
  /-- The binary the worker that is here runs. -/
  here : Option String := none
  /-- The binary the last worker that said a round ran, the holder's own before any did. -/
  exe : String
  /-- Whether the session is over. -/
  over : Bool := false

/-- What a holder keeps as it begins. -/
def State.begin (exe : String) (own : Bool) (base : ByteArray) : State := { base, own, exe }

/-- Whether the holder has read as much ahead of its worker as it does. -/
def State.full (s : State) : Bool := decide (readAhead ≤ s.held)

/-- Whether it reads the program's output. -/
def State.reads (s : State) : Bool := !s.full || s.late

/-- The item that stands in place of output it lost. -/
def gapItem : ByteArray := note [.ptyOut gapLine]

/-- The items it keeps of an event it reads: the event's own, or, of one it loses, what stands in
its place, once for all it loses in a row. -/
def State.keeps (s : State) (e : Session.Event) : List ByteArray :=
  if losable e && s.late && decide (lateAhead ≤ s.held) then
    if s.items.last?.any (· == gapItem) then [] else (gapOf e).map fun e => note [e]
  else [note [e]]

/-- The lines it reads what is typed on. -/
def State.hears (s : State) : List Nat :=
  if typeAhead ≤ countOf true s.queue then [] else s.lines.map (·.1)

/-- Where a worker starts now. -/
def State.start (s : State) : Start :=
  { deaths := s.deaths, own := s.own, ended := s.ended, discarded := s.discarded,
    owed := countOf false s.queue, waiting := s.items.size, base := s.base,
    notes := s.notes.toList }

/-- The binary the next worker runs: the last one that said a round, and, once two workers in a row
failed, the holder's own image and that one, each in turn. -/
def State.next (s : State) : Option String :=
  if s.failed < 2 || s.failed % 2 = 1 then some s.exe else none

/-- What the holder keeps once a round of its worker's is done. -/
def State.round (s : State) (r : Round) : State :=
  let taken := (s.items.first r.took).foldl (fun n item => n + item.size) 0
  let held := s.held - taken
  let notes := if r.note.isEmpty then s.notes else s.notes.push r.note
  let advances := r.took != 0 || s.items.size == 0
  { s with
    items := s.items.drop r.took, held, notes, own := true, discarded := s.discarded || r.discards,
    queue := queued false r.input.size s.queue, served := true, alone := false,
    deaths := if advances then 0 else s.deaths, late := s.late && decide (readAhead ≤ held),
    exe := s.here.getD s.exe }

/-- What the holder keeps once its worker ended, `soon` after its start or not. -/
def State.died (s : State) (soon : Bool) : State :=
  { s with
    talking := false, served := false, alone := false, here := none,
    deaths := if s.alone then s.deaths + 1 else s.deaths,
    failed := if soon || !s.served then s.failed + 1 else 0 }

/-- What a holder does about what it hears. -/
def step (s : State) : Event → State × List Effect
  | .read e =>
    let kept := s.keeps e
    let ends := isEnd e
    let closed := if ends then s.lines else []
    ({ s with
        items := kept.foldl .push s.items, held := kept.foldl (fun n item => n + item.size) s.held,
        ended := s.ended || ends, lines := if ends then [] else s.lines },
      (if s.talking then kept.map fun item => .tell (.item item) else []) ++
        closed.map fun line => .answer line.1 line.2)
  | .said (.here exe) =>
    ({ s with
        talking := true, served := false, alone := false, here := some exe },
      .tell (.start s.start) :: s.items.toList.map fun item => .tell (.item item))
  | .said .alone => ({ s with alone := true }, [])
  | .said (.round r) =>
    (s.round r, r.asks.map .ask ++ if r.input.isEmpty then [] else [.give r.input])
  | .said (.base after packed) =>
    ({ s with
        base := packed, notes := s.notes.extract (s.notes.size - after) s.notes.size },
      [])
  | .said .pause => ({ s with talking := false }, [.tell .mark])
  | .said .over => ({ s with over := true }, [.over])
  | .took bytes =>
    let (queue, others) := readOf bytes s.queue
    ({ s with queue }, if s.talking && others != 0 then [.tell (.took others)] else [])
  | .died soon =>
    let s := s.died soon
    (s, if s.over then [] else [.run s.next s.failed])
  | .opened line =>
    if s.ended then (s, [.answer line 0]) else ({ s with lines := s.lines ++ [(line, 0)] }, [])
  | .typed line input =>
    ({ s with
        queue := queued true input.size s.queue,
        lines :=
          s.lines.filter (·.1 != line) ++
            (s.lines.filter (·.1 == line)).map fun typed => (line, typed.2 + input.size) },
      if input.isEmpty then [] else [.give input])
  | .left line =>
    ({ s with lines := s.lines.filter (·.1 != line) },
      (s.lines.filter (·.1 == line)).map fun typed => .answer typed.1 typed.2)
  | .late => ({ s with late := s.full }, [])

/-! ## A worker's start -/

/-- The session a start tells of: its base, unpacked, once it stepped the events of each note, with
what the last event that ended it asked, and what a kill of it asked since. -/
def resume {V Plan : Type} (M : Machine V Plan) (s : Start) : Option (Resumed M.State Plan) := do
  let (st, world) ← M.unpack s.base
  let events := (← s.notes.mapM eventsOf).flatten
  let (st, ending) :=
    events.foldl
      (fun (st, ending) e =>
        let (st, effects) := M.step st e
        (st, if effects.any (·.exits) then effects else ending))
      (st, [])
  some { st, world, ending := ending ++ if s.discarded then discard else [] }

/-- How many of the items it was told a worker takes this round, of how many waited as it began, of
how many it has taken since and of the sizes of the rest: each that waited alone, so that one that
ends the worker is known, and then as many as a round's worth holds, `readAhead`, and one at
least. -/
def takes (waited taken : Nat) (sizes : List Nat) : Nat :=
  if taken < waited then min 1 sizes.length else go readAhead sizes
where
  /-- How many of the first of `sizes` come to at most `room`, after one at least. -/
  go (room : Nat) : List Nat → Nat
    | [] => 0
    | n :: rest => if n < room then 1 + go (room - n) rest else 1

/-- What a worker steps for an item: the item, or what stands in its place (`gapOf`) for the one it
starts with, when it is one a session can lose, once `lostAfter` workers ended as each stepped it
alone. -/
def steps (deaths taken : Nat) (e : Session.Event) : List Session.Event :=
  if losable e && taken == 0 && decide (lostAfter ≤ deaths) then gapOf e else [e]

end Linger.Session.Hold

namespace Linger.Session

/-- **How linger's holder and its worker talk**, a frame a word. -/
@[expose]
def talk : Hold.Talk where
  within := Hold.within
  begins := Hold.begins
  begun := Hold.begun
  tell := Hold.tell
  say := Hold.say
  told := Hold.words Hold.toldOf
  said := Hold.words Hold.saidOf
  answer := Hold.answer
  answered := Hold.answered

/-- **linger's notes**, a frame an event. -/
@[expose]
def eventNotes : Hold.Notes where
  note := Hold.note
  events := Hold.eventsOf

/-- **linger's holder.** -/
@[expose]
def holder : Hold.Holder where
  State := Hold.State
  begin := Hold.State.begin
  step := Hold.step
  reads := Hold.State.reads
  patience := Hold.heldMs
  hears := Hold.State.hears

/-- **linger's worker**, as it takes a session up and what its holder tells it. -/
@[expose]
def worker : Hold.Worker where
  resume := Hold.resume
  takes := Hold.takes
  steps := Hold.steps

end Linger.Session
