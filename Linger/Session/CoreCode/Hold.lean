module

public import Linger.Session.CoreSpec.Hold
public import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Handoff
import Linger.Session.CoreCode.Wire

public section

namespace Linger.Session.Hold

open Linger.Session.Checkpoint

def head (tag : UInt8) (size : Nat) : ByteArray := natB (ByteArray.empty.push tag) size

def frame (tag : UInt8) (payload : ByteArray) : ByteArray := head tag payload.size ++ payload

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

def frames (b : ByteArray) : List (UInt8 × ByteArray) × ByteArray :=
  let (whole, i) := framesFrom b 0 #[]
  (whole.toList, if i = 0 then b else b.extract i b.size)

def bytesB (acc bytes : ByteArray) : ByteArray := natB acc bytes.size ++ bytes

def rBytesB : RB ByteArray := fun b i => do
  let (n, i) ← rNatB b i
  if i + n ≤ b.size then
    some (b.extract i (i + n), i + n)
  else
    none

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

def natOf (b : ByteArray) : Option Nat :=
  match rNatB b 0 with
  | some (n, i) => if i = b.size then some n else none
  | none => none

def wholeOf {α : Type} (r : R α) (b : ByteArray) : Option α :=
  match r b.data.toList with
  | some (a, []) => some a
  | _ => none

def messageOf (l : List UInt8) : Option Wire.Msg :=
  match Wire.Decoder.feed {} l with
  | (d, [m]) => if d.buf.isEmpty && !d.errored then some m else none
  | _ => none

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
  | 9 => (wholeOf Handoff.rObservation b).map .observed
  | 10 => some .checkpointFailed
  | 11 => (natOf b).map .checkpointSaved
  | 12 => some .checkpointLate
  | 13 => some (.notified b.data.toList)
  | _ => none

def note (events : List Session.Event) : ByteArray :=
  events.foldl (fun acc e => acc ++ frame (eventParts e).1 (eventParts e).2) .empty

def eventsOf (b : ByteArray) : Option (List Session.Event) :=
  match frames b with
  | (whole, rest) =>
    if rest.isEmpty then (whole.filter (·.1 != 14)).mapM fun f => eventOf f.1 f.2 else none

def within : Option (String × String) → List String
  | none => []
  | some (sockets, state) => ["__dirs", sockets, state]

def begins (id : String) (chan : Nat) (held : Bool) : List String :=
  ["__work", id, toString chan] ++ if held then ["held"] else []

def begun : List String → Option (String × Nat × Bool)
  | ["__work", id, chan] => chan.toNat?.map ((id, ·, false))
  | ["__work", id, chan, "held"] => chan.toNat?.map ((id, ·, true))
  | _ => none

def talkVersion : Nat := 1

def askByte : Ask → UInt8
  | .stop => 0
  | .hangUp => 1

def askOf (b : UInt8) :
    Option Ask := match b with
  | 0 => some .stop
  | 1 => some .hangUp
  | _ => none

def startB (s : Start) : ByteArray :=
  let acc := natB (natB .empty talkVersion) s.deaths
  let acc := boolB (boolB (boolB acc s.own) s.ended) s.discarded
  natB (natB (natB acc s.owed) s.waiting) s.notes.length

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
where bytesHead (acc : ByteArray) (size : Nat) : ByteArray := natB acc size

def rNotes : Nat → RB (List ByteArray)
  | 0 => fun _ i => some ([], i)
  | n + 1 => fun b i => do
    let (first, i) ← rBytesB b i
    let (rest, i) ← rNotes n b i
    some (first :: rest, i)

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

def toldOf (tag : UInt8) (b : ByteArray) : Option Told :=
  match tag with
  | 0 => (startOf b).map .start
  | 1 => some (.item b)
  | 2 => (natOf b).map .took
  | 3 => some .mark
  | _ => none

def roundB (r : Round) : ByteArray :=
  let asks := (r.asks.map askByte).toByteArray
  boolB (bytesB (bytesB (natB .empty r.took) asks) r.input) r.discards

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

def roundOf (b : ByteArray) : Option Round := do
  let (took, i) ← rNatB b 0
  let (asks, i) ← rBytesB b i
  let asks ← asks.data.toList.mapM askOf
  let (input, i) ← rBytesB b i
  let (discards, i) ← rBoolB b i
  some { took, asks, input, discards, note := b.extract i b.size }

def saidOf (tag : UInt8) (b : ByteArray) : Option Said :=
  match tag with
  | 0 => (String.fromUTF8? b).map .here
  | 1 => some .alone
  | 2 => (roundOf b).map .round
  | 3 => (rNatB b 0).map fun (after, i) => .base after (b.extract i b.size)
  | 4 => some .pause
  | 5 => some .over
  | _ => none

def words {α : Type} (r : UInt8 → ByteArray → Option α) (b : ByteArray) :
    Option (List α × ByteArray) :=
  let (whole, rest) := frames b
  (whole.mapM fun f => r f.1 f.2).map fun words => (words, rest)

def answer (typed : Nat) : ByteArray := natB .empty typed

def answered (b : ByteArray) : Option Nat := (rNatB b 0).map (·.1)

structure Waiting where
  all : Array ByteArray
  gone : Nat
  within : gone ≤ all.size

def Waiting.none : Waiting := { all := #[], gone := 0, within := Nat.zero_le _ }

def Waiting.size (w : Waiting) : Nat := w.all.size - w.gone

def Waiting.first (w : Waiting) (n : Nat) : List ByteArray :=
  (w.all.extract w.gone (w.gone + n)).toList

def Waiting.toList (w : Waiting) : List ByteArray := w.first w.size

def Waiting.push (w : Waiting) (item : ByteArray) : Waiting :=
  { all := w.all.push item, gone := w.gone,
    within := by
      have := w.within; simp only [Array.size_push]; omega }

def Waiting.drop (w : Waiting) (n : Nat) : Waiting :=
  if half : 2 * (w.gone + n) ≤ w.all.size then
    { all := w.all, gone := w.gone + n, within := by omega }
  else { all := w.all.extract (w.gone + n) w.all.size, gone := 0, within := Nat.zero_le _ }

def queued (typed : Bool) (n : Nat) : List (Bool × Nat) → List (Bool × Nat)
  | [] => if n = 0 then [] else [(typed, n)]
  | [(kind, m)] =>
    if kind = typed then [(kind, m + n)] else if n = 0 then [(kind, m)] else [(kind, m), (typed, n)]
  | run :: rest => run :: queued typed n rest

def readOf : Nat → List (Bool × Nat) → List (Bool × Nat) × Nat
  | _, [] => ([], 0)
  | n, (typed, m) :: rest =>
    if n < m then ((typed, m - n) :: rest, if typed then 0 else n)
    else
      let (left, others) := readOf (n - m) rest
      (left, (if typed then 0 else m) + others)

def countOf (typed : Bool) (runs : List (Bool × Nat)) : Nat :=
  runs.foldl (fun n run => if run.1 = typed then n + run.2 else n) 0

def lost (item : ByteArray) : Bool := item.data[0]? == some 4 || item.data[0]? == some 13

def gaps (item : ByteArray) : Bool := item.data[0]? == some 4

def gapItem : ByteArray := note [.ptyOut gapLine]

def weight (item : ByteArray) : Nat := max leastItem item.size

structure Untold where
  gapped : Bool := false
  stuck : Array ByteArray := #[]
  front : List ByteArray := []
  back : List ByteArray := []
  ahead : Nat := 0

def Untold.toList (u : Untold) : List ByteArray :=
  (if u.gapped then [gapItem] else []) ++ u.stuck.toList ++ u.front ++ u.back.reverse

def Untold.isEmpty (u : Untold) : Bool :=
  !u.gapped && u.stuck.isEmpty && u.front.isEmpty && u.back.isEmpty

def Untold.push (u : Untold) (item : ByteArray) : Untold :=
  { u with
    back := item :: u.back, ahead := u.ahead + weight item }

def Untold.shedOf (u : Untold) (held : Nat) : List ByteArray → Untold × Nat
  | [] => ({ u with front := [] }, held)
  | item :: rest =>
    if lateAhead ≤ u.ahead then
      if lost item then
        shedOf
          { u with
            gapped := u.gapped || gaps item, ahead := u.ahead - weight item }
          (held - item.size + if gaps item && !u.gapped then gapItem.size else 0) rest
      else
        shedOf
          { u with
            stuck := u.stuck.push item, ahead := u.ahead - weight item }
          held rest
    else ({ u with front := item :: rest }, held)

def Untold.shed (u : Untold) (held : Nat) : Untold × Nat :=
  let first := u.shedOf held u.front
  if first.1.front.isEmpty && decide (lateAhead ≤ first.1.ahead) then
    Untold.shedOf { first.1 with back := [] } first.2 first.1.back.reverse
  else first

def Untold.after (told : List ByteArray) (u : Untold) : Untold :=
  let first := told ++ (if u.gapped then [gapItem] else []) ++ u.stuck.toList
  { front := first ++ u.front, back := u.back,
    ahead := first.foldl (fun n item => n + weight item) u.ahead }

structure State where
  base : ByteArray
  notes : Array ByteArray := #[]
  told : Waiting := .none
  untold : Untold := {}
  held : Nat := 0
  own : Bool
  ended : Bool := false
  discarded : Bool := false
  queue : List (Bool × Nat) := []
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

def State.begin (exe : String) (own : Bool) (base : ByteArray) : State := { base, own, exe }

def State.full (s : State) : Bool := decide (readAhead ≤ s.held)

def State.reads (s : State) : Bool := !s.full || s.late

def State.idle (s : State) : Bool := s.told.size == 0 && s.untold.isEmpty

def State.awaits (s : State) : Bool := !s.talking || s.asked || !s.idle

def State.wait (s : State) : Option Wait :=
  if s.awaits && !s.over then
    some { nth := s.waits, ms := stallMs * 2 ^ min s.stalls stallDoublings }
  else none

def State.hears (s : State) : List Nat :=
  if typeAhead ≤ countOf true s.queue then [] else s.lines.map (·.1)

def State.items (s : State) : List ByteArray := s.told.toList ++ s.untold.toList

def State.all (s : State) : Waiting := s.untold.toList.foldl .push s.told

def State.start (s : State) : Start :=
  { deaths := s.deaths, own := s.own, ended := s.ended, discarded := s.discarded,
    owed := countOf false s.queue, waiting := s.items.length, base := s.base,
    notes := s.notes.toList }

def State.next (s : State) : Option String :=
  if s.failed < 2 || s.failed % 2 = 1 then some s.exe else none

def State.read (s : State) (item : ByteArray) : State :=
  if s.late then
    let shed := s.untold.shed s.held
    { s with
      untold := shed.1.push item, held := shed.2 + item.size }
  else
    if s.talking then
      { s with
        told := s.told.push item, held := s.held + item.size }
    else
      { s with
        untold := s.untold.push item, held := s.held + item.size }

def State.left (s : State) (r : Round) : Nat :=
  s.held - (s.told.first r.took).foldl (fun n item => n + item.size) 0

def State.stays (s : State) (r : Round) : Bool := s.late && decide (readAhead ≤ s.left r)

def State.flushes (s : State) (r : Round) : Bool :=
  s.talking && (decide (s.told.size ≤ r.took) || !s.stays r)

def State.round (s : State) (r : Round) : State :=
  let told := s.told.drop r.took
  let advances := r.took != 0 || s.idle
  let notes := s.notes
  let s :=
    { s with
      told := if s.flushes r then s.untold.toList.foldl .push told else told,
      untold := if s.flushes r then {} else s.untold, held := s.left r, notes := #[], own := true,
      discarded := s.discarded || r.discards, queue := queued false r.input.size s.queue,
      served := true, alone := false, deaths := if advances then 0 else s.deaths, late := s.stays r,
      exe := s.here.getD s.exe, asked := s.asked && !advances,
      stalls := if s.talking && advances then 0 else s.stalls,
      waits := if s.talking && advances then s.waits + 1 else s.waits }
  { s with notes := if r.note.isEmpty then notes else notes.push r.note }

def State.unheard (s : State) : State :=
  { s with
    told := .none, untold := .after s.told.toList s.untold, talking := false, asked := false,
    waits := s.waits + 1 }

def State.died (s : State) (soon : Bool) : State :=
  { s.unheard with
    served := false, alone := false, here := none,
    deaths := if s.alone then s.deaths + 1 else s.deaths,
    failed := if soon || !s.served then s.failed + 1 else 0 }

def step (s : State) : Event → State × List Effect
  | .read e =>
    let item := note [e]
    let ends := isEnd e
    let closed := if ends then s.lines else []
    ({ s.read item with
        ended := s.ended || ends, lines := if ends then [] else s.lines,
        waits := if s.awaits then s.waits else s.waits + 1 },
      (if s.talking && !s.late then [.tell (.item item)] else []) ++
        closed.map fun line => .answer line.1 line.2)
  | .said (.here exe) =>
    ({ s with
        told := s.all, untold := {}, talking := true, served := false, alone := false,
        here := some exe, waits := s.waits + 1 },
      .tell (.start s.start) :: s.items.map fun item => .tell (.item item))
  | .said .alone => ({ s with alone := true }, [])
  | .said (.round r) =>
    let does :=
      (if s.flushes r then s.untold.toList.map fun item => .tell (.item item) else []) ++
        r.asks.map .ask ++
        if r.input.isEmpty then [] else [.give r.input]
    (s.round r, does)
  | .said (.base after packed) =>
    ({ s with
        base := packed, notes := s.notes.extract (s.notes.size - after) s.notes.size },
      [])
  | .said .pause => (s.unheard, [.tell .mark])
  | .said .over => ({ s with over := true }, [.over])
  | .took bytes =>
    let (queue, others) := readOf bytes s.queue
    ({ s with queue }, if s.talking && others != 0 then [.tell (.took others)] else [])
  | .died soon =>
    let s := s.died soon
    (s, if s.over then [] else [.run s.next s.failed])
  | .opened line =>
    let nudges := !s.awaits && !s.over
    ({ s with
        lines := if s.ended then s.lines else s.lines ++ [(line, 0)], asked := s.asked || nudges,
        waits := if s.awaits then s.waits else s.waits + 1 },
      (if nudges then [.tell nudge] else []) ++ if s.ended then [.answer line 0] else [])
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
  | .late => ({ s with late := s.late || s.full }, [])
  | .silent =>
    let stalled := s.awaits && !s.over
    ({ s with
        stalls := if stalled then s.stalls + 1 else s.stalls, waits := s.waits + 1 },
      if stalled then [.bury] else [])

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

def takes (waited taken : Nat) (sizes : List Nat) : Nat :=
  if taken < waited then min 1 sizes.length else go readAhead sizes
where go (room : Nat) : List Nat → Nat
    | [] => 0
    | n :: rest => if n < room then 1 + go (room - n) rest else 1

def steps (deaths taken : Nat) (e : Session.Event) : List Session.Event :=
  if losable e && taken == 0 && decide (lostAfter ≤ deaths) then gapOf e else [e]

end Linger.Session.Hold

namespace Linger.Session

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

@[expose]
def eventNotes : Hold.Notes where
  note := Hold.note
  events := Hold.eventsOf

@[expose]
def holder : Hold.Holder where
  State := Hold.State
  begin := Hold.State.begin
  step := Hold.step
  reads := Hold.State.reads
  patience := Hold.heldMs
  hears := Hold.State.hears
  awaits := Hold.State.wait
  counts := fun s now runs wait => (s.next now runs wait, runs && (s.next now runs wait).over)

@[expose]
def worker : Hold.Worker where
  resume := Hold.resume
  takes := Hold.takes
  steps := Hold.steps

end Linger.Session
