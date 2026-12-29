module

public import Linger.Session.CoreSpec.Hold

public section

/-! # The wrong parts of a session's holder and its worker

Each is what the headlines about the two reject (`Challenge.lean`), as the kills name them: a talk,
a note, a holder's machine or a worker's start like the one it is given, but for one thing. -/

namespace Linger.Session.Wire.Codec

/-- The request that a renumbered wire carries in place of `m`: a detach of every client for a kill,
and the other way round. -/
@[expose]
def swapAsks : Msg → Msg
  | .kill => .detachAll
  | .detachAll => .kill
  | m => m

/-- A wrong codec: `W`, with two requests numbered anew, both ends alike, so that each hears the
other of its version, and reads a kill in the detach that a note of an older worker holds. The
headline that the talk of a holder and its worker never changes rejects it. -/
@[expose]
def renumbersAsks (W : Codec) : Codec :=
  { W with
    encode := fun m => W.encode (swapAsks m),
    feed := fun d chunk => ((W.feed d chunk).1, (W.feed d chunk).2.map swapAsks) }

end Linger.Session.Wire.Codec

namespace Linger.Session.Hold

namespace Talk

/-- A wrong talk: a command line linger writes for itself names no directory, so that a session kept
in directories its caller named has a worker that looks for it where the environment says. The
headline that the talk of a holder and its worker never changes rejects it. -/
@[expose]
def forgetsDirs (T : Talk) : Talk := { T with within := fun _ => T.within none }

/-- A wrong talk: a worker that an upgrade starts is told of no connection it holds, so that every
client leaves with the image it replaced. The headline that the two hear each other exactly rejects
it. -/
@[expose]
def forgetsHeld (T : Talk) : Talk := { T with begins := fun id chan _ => T.begins id chan false }

/-- A wrong talk: a worker's command line begins with another word, both ends alike, so that each
begins the other of this version and a worker of this version knows none that a holder of the first
begins. The headline that the talk of the two never changes rejects it. -/
@[expose]
def renames (T : Talk) : Talk :=
  { T with
    begins := fun id chan held => "" :: T.begins id chan held,
    begun := fun words => T.begun words.tail }

/-- A wrong talk: a worker forgets the part of a word that came before the rest, and reads the rest
as though it began one. The headline that the two hear each other exactly rejects it. -/
@[expose]
def losesTold (T : Talk) : Talk := { T with told := fun b => (T.told b).map fun r => (r.1, .empty) }

/-- A wrong talk: a holder forgets the part of a word that came before the rest, so that a round
whose word came in two reads is lost. The headline that the two hear each other exactly rejects it.
-/
@[expose]
def losesSaid (T : Talk) : Talk := { T with said := fun b => (T.said b).map fun r => (r.1, .empty) }

/-- The word a renumbered talk tells in place of `word`: a mark for a read of no bytes, and the
other way round. -/
@[expose]
def swapTold : Told → Told
  | .mark => .took 0
  | .took 0 => .mark
  | word => word

/-- A wrong talk: what a holder tells is numbered anew, both ends alike, so that each hears the
other of this version and a worker of this version hears a mark in what a holder of the first tells
as a read. The headline that the talk of the two never changes rejects it. -/
@[expose]
def renumbersTold (T : Talk) : Talk :=
  { T with
    tell := fun word => T.tell (swapTold word),
    told := fun b => (T.told b).map fun r => (r.1.map swapTold, r.2) }

/-- The word a renumbered talk says in place of `word`: a pause for the session's end, and the other
way round. -/
@[expose]
def swapSaid : Said → Said
  | .pause => .over
  | .over => .pause
  | word => word

/-- A wrong talk: what a worker says is numbered anew, both ends alike, so that each hears the other
of this version and a holder of the first version hears an upgrade's pause as the session's end. The
headline that the talk of the two never changes rejects it. -/
@[expose]
def renumbersSaid (T : Talk) : Talk :=
  { T with
    say := fun word => T.say (swapSaid word),
    said := fun b => (T.said b).map fun r => (r.1.map swapSaid, r.2) }

/-- A wrong talk: a worker hears a mark in bytes that hold no word it knows, and acts on what a
later holder told it otherwise. The headline that an end of the talk refuses what it does not know
rejects it. -/
@[expose]
def guesses (T : Talk) : Talk :=
  { T with told := fun b => some ((T.told b).getD ([.mark], .empty)) }

/-- A wrong talk: a holder hears nothing in bytes that hold no word it knows, and goes on without
what a later worker did. The headline that an end of the talk refuses what it does not know rejects
it. -/
@[expose]
def guessesSaid (T : Talk) : Talk := { T with said := fun b => some ((T.said b).getD ([], .empty)) }

/-- A wrong talk: a client reads an answer cut short as one that says that nothing was typed, so
that it tells whoever typed that all of it was lost. The headline that the two ends hear each other
exactly rejects it. -/
@[expose]
def readsCut (T : Talk) : Talk := { T with answered := fun b => some ((T.answered b).getD 0) }

/-- A wrong talk: the count on a line is one more than what was typed, both ends alike, so that each
reads the other of this version and a later client reads one byte too few of a holder of the first.
The headline that the talk of the two never changes rejects it. -/
@[expose]
def recounts (T : Talk) : Talk :=
  { T with
    answer := fun typed => T.answer (typed + 1), answered := fun b => (T.answered b).map (· - 1) }

end Talk

namespace Notes

/-- A wrong reading of notes: the last event of each is lost, so that the next worker takes up a
session one event short. The headline that the two hear each other exactly rejects it. -/
@[expose]
def losesLast (N : Notes) : Notes := { N with events := fun b => (N.events b).map List.dropLast }

/-- The event renumbered notes hold in place of `e`: a save that failed for one that is late, and
the other way round. -/
@[expose]
def swap : Session.Event → Session.Event
  | .checkpointFailed => .checkpointLate
  | .checkpointLate => .checkpointFailed
  | e => e

/-- Wrong notes: their events are numbered anew, in writing and reading alike, so that what a holder
of the first version keeps reads as other events. The headline that the talk of the two never
changes rejects them. -/
@[expose]
def renumbered (N : Notes) : Notes where
  note events := N.note (events.map swap)
  events b := (N.events b).map (·.map swap)

/-- The event that the notes of a renumbered wire hold in place of `e` (`Wire.Codec.swapAsks`). -/
@[expose]
def swapAsks : Session.Event → Session.Event
  | .msg id m => .msg id (Wire.Codec.swapAsks m)
  | e => e

/-- Wrong notes: those of a wire whose requests are numbered anew (`Wire.Codec.renumbersAsks`), so
that a kill noted by an older worker reads as a detach. The headline that the talk of the two never
changes rejects them. -/
@[expose]
def renumbersAsks (N : Notes) : Notes where
  note events := N.note (events.map swapAsks)
  events b := (N.events b).map (·.map swapAsks)

/-- Wrong notes: bytes that are no note read as no event, so that a worker takes a session up with a
round of it missing. The headline that an end of the talk refuses what it does not know rejects
them. -/
@[expose]
def guesses (N : Notes) : Notes := { N with events := fun b => some ((N.events b).getD []) }

end Notes

namespace Holder

/-- A wrong holder: it does everything twice, so that the program is given each key twice and hung
up twice for a kill. The headline that a holder does what its ledger says rejects it. -/
@[expose]
def repeats (H : Holder) : Holder :=
  { H with step := fun s e => ((H.step s e).1, (H.step s e).2 ++ (H.step s e).2) }

/-- A wrong holder: it hangs the program up once its worker ends, as the end of its daemon did when
one process served a session. The headline that a holder does what its ledger says rejects it. -/
@[expose]
def hangsUp (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .died _ => ((H.step s e).1, .ask .hangUp :: (H.step s e).2)
      | _ => H.step s e }

/-- A wrong holder: it never asks of the program what a round asks, so that a kill whose worker
ended right after it never ends the program. The headline that a holder does what its ledger says
rejects it. -/
@[expose]
def asksNothing (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .ask _ => false
          | _ => true) }

/-- A wrong holder: it gives the program nothing at all, so that what a program's questions are
answered is lost, and all that people type. The headline that a holder does what its ledger says
rejects it. -/
@[expose]
def givesNothing (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .give _ => false
          | _ => true) }

/-- A wrong holder: it gives the program nothing of what is typed on its lines. The headline that a
holder does what its ledger says rejects it. -/
@[expose]
def typesNothing (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .typed .. => ((H.step s e).1, [])
      | _ => H.step s e }

/-- A wrong holder: it reads its lines only while a worker is here, and gives the program nothing of
what is typed meanwhile, so that what people type is lost, or waits, once a worker ends or cannot
start. The headline that a holder does what its ledger says rejects it. -/
@[expose]
def typesThroughWorkers (H : Holder) : Holder where
  State := Bool × H.State
  begin exe own base := (false, H.begin exe own base)
  step s e :=
    match e with
    | .said (.here _) => ((true, (H.step s.2 e).1), (H.step s.2 e).2)
    | .died _ => ((false, (H.step s.2 e).1), (H.step s.2 e).2)
    | .typed .. => ((s.1, (H.step s.2 e).1), if s.1 then (H.step s.2 e).2 else [])
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := if s.1 then H.hears s.2 else []
  awaits s := H.awaits s.2
  counts := H.counts

/-- A wrong holder: a line that something is typed on keeps its turn, so that one on which much is
typed keeps every other one waiting. The headline that a holder does what its ledger says rejects
it. -/
@[expose]
def keepsTurns (H : Holder) : Holder where
  State := List Nat × H.State
  begin exe own base := ([], H.begin exe own base)
  step s e :=
    match e with
    | .opened line => ((s.1 ++ [line], (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := s.1.filter (H.hears s.2).contains
  awaits s := H.awaits s.2
  counts := H.counts

/-- A wrong holder: it reads all that is typed, however much of it the program has yet to read, so
that what is typed for a program that reads nothing fills its memory. The headline that a holder
does what its ledger says rejects it. -/
@[expose]
def hearsAlways (H : Holder) : Holder where
  State := List Nat × H.State
  begin exe own base := ([], H.begin exe own base)
  step s e :=
    match e with
    | .opened line => ((s.1 ++ [line], (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := s.1
  awaits s := H.awaits s.2
  counts := H.counts

/-- A wrong holder: it answers no line, so that a client that has typed all it had waits for good to
hear that the program was given it. The headline that a holder does what its ledger says rejects it.
-/
@[expose]
def answersNone (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .answer .. => false
          | _ => true) }

/-- What an effect of a holder's says on a line with the count left out. -/
@[expose]
def uncounted : Effect → Effect
  | .answer line _ => .answer line 0
  | eff => eff

/-- A wrong holder: it says on every line that nothing was typed on it, so that a client takes all
it typed for lost. The headline that a holder does what its ledger says rejects it. -/
@[expose]
def countsNothing (H : Holder) : Holder :=
  { H with step := fun s e => ((H.step s e).1, (H.step s e).2.map uncounted) }

/-- A wrong holder: it leaves its lines open once the program ended, so that a client that types for
a program that is gone waits for good. The headline that a holder does what its ledger says rejects
it. -/
@[expose]
def leavesOpen (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .read _ =>
        ((H.step s e).1,
          (H.step s e).2.filter fun
            | .answer .. => false
            | _ => true)
      | _ => H.step s e }

/-- What an effect of a holder's tells with a start's notes left out. -/
@[expose]
def unnoted : Effect → Effect
  | .tell (.start s) => .tell (.start { s with notes := [] })
  | eff => eff

/-- A wrong holder: it starts a worker from the last base alone, so that every round since then is
undone by its worker's end, though the program and the clients saw it. The headline that a holder
does what its ledger says rejects it. -/
@[expose]
def forgetsNotes (H : Holder) : Holder :=
  { H with step := fun s e => ((H.step s e).1, (H.step s e).2.map unnoted) }

/-- A wrong holder: it tells a worker that comes where to start and no item before it, so that the
output its worker had yet to step is lost with it, and the program's end with that. The headline
that a holder does what its ledger says rejects it. -/
@[expose]
def forgetsItems (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .said (.here _) => ((H.step s e).1, (H.step s e).2.take 1)
      | _ => H.step s e }

/-- A wrong holder: it counts no item as taken, so that a worker that comes steps again what the
session stepped. The headline that a holder does what its ledger says rejects it. -/
@[expose]
def tellsTaken (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .said (.round r) => H.step s (.said (.round { r with took := 0 }))
      | _ => H.step s e }

/-- A wrong holder: it tells its worker what it reads after its pause too, so that what it tells
while the worker's image is replaced is heard as though it came before the start. The headline that
a holder does what its ledger says rejects it. -/
@[expose]
def talksOn (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .said .pause => (s, (H.step s e).2)
      | _ => H.step s e }

/-- A wrong holder: it tells its worker what the program read of what was typed too, as though
rounds had given it, so that the worker takes what they gave for read and gives more than it may.
The headline that a holder does what its ledger says rejects it. -/
@[expose]
def tellsTyped (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .typed _ input => H.step s (.said (.round { input }))
      | _ => H.step s e }

/-- What an effect of a holder's tells with a start's count of the workers before it left out. -/
@[expose]
def undied : Effect → Effect
  | .tell (.start s) => .tell (.start { s with deaths := 0 })
  | eff => eff

/-- A wrong holder: it tells no worker how many ended at the item that waits first, so that output
that ends a worker is passed over by none and ends every one. The headline that a holder does what
its ledger says rejects it. -/
@[expose]
def forgetsDeaths (H : Holder) : Holder :=
  { H with step := fun s e => ((H.step s e).1, (H.step s e).2.map undied) }

/-- A wrong holder: it takes every worker that ended for one that the item that waits first ended,
so that output is passed over because workers were killed, whatever they did as they were. The
headline that a holder does what its ledger says rejects it. -/
@[expose]
def blamesItems (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .died _ => H.step (H.step s (.said .alone)).1 e
      | _ => H.step s e }

/-- A wrong holder: it says nothing to its worker of output that it lost, so that the session shows
what came before it and what came after it as though nothing were missing. The headline that a
holder does what its ledger says rejects it. -/
@[expose]
def losesUntold (N : Notes) (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .tell (.item item) => item != N.note [.ptyOut gapLine]
          | _ => true) }

/-- A wrong holder: it counts what it keeps for a late worker by its bytes alone, so that a program
that writes a byte at a time while none takes it leaves the next one more than a million items, each
a round of its own, before it answers anyone. The headline that a holder does what its ledger says
rejects it. -/
@[expose]
def countsBytes (N : Notes) (H : Holder) : Holder where
  State := List ByteArray × H.State
  begin exe own base := ([], H.begin exe own base)
  step s e :=
    match e with
    | .read item => ((s.1 ++ [N.note [item]], (H.step s.2 e).1), (H.step s.2 e).2)
    | .said (.round _) => (([], (H.step s.2 e).1), (H.step s.2 e).2)
    | .said (.here _) =>
      ((s.1, (H.step s.2 e).1),
        if (s.1.map (·.size)).sum < lateAhead then
          (H.step s.2 e).2.take 1 ++ s.1.map fun item => .tell (.item item)
        else (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := H.awaits s.2
  counts := H.counts

/-- What an effect of a holder's tells with a start's word of what was discarded left out. -/
@[expose]
def undiscarded : Effect → Effect
  | .tell (.start s) => .tell (.start { s with discarded := false })
  | eff => eff

/-- A wrong holder: it tells no worker that what the session left was discarded, so that a session
killed after its end is on the disk again once its worker ended. The headline that a holder does
what its ledger says rejects it. -/
@[expose]
def forgetsDiscard (H : Holder) : Holder :=
  { H with step := fun s e => ((H.step s e).1, (H.step s e).2.map undiscarded) }

/-- A wrong holder: it starts no worker once one ended, so that a session whose worker crashed is
served no more. The headline that a holder does what its ledger says rejects it. -/
@[expose]
def startsNone (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .run .. => false
          | _ => true) }

/-- A wrong holder: it starts each worker of the same binary, whatever became of the ones before it,
so that a binary that is gone, or that fails, keeps the session from a worker. The headline that a
holder does what its ledger says rejects it. -/
@[expose]
def startsSame (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .died _ => H.step (H.step s (.said (.round {}))).1 (.died false)
      | _ => H.step s e }

/-- A wrong holder: it takes a worker for one that failed only when it ended soon after its start,
so that a binary whose workers each end before they say a round, however long they take to, keeps
the session from a worker. The headline that a holder does what its ledger says rejects it. -/
@[expose]
def trusts (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .died soon => H.step (H.step s (.said (.round {}))).1 (.died soon)
      | _ => H.step s e }

/-- What an effect of a holder's does with how many workers failed left out. -/
@[expose]
def unnapped : Effect → Effect
  | .run exe _ => .run exe 0
  | eff => eff

/-- A wrong holder: it starts each worker at once, however many failed in a row, so that a binary
that fails as it starts keeps a processor busy. The headline that a holder does what its ledger says
rejects it. -/
@[expose]
def napsNever (H : Holder) : Holder :=
  { H with step := fun s e => ((H.step s e).1, (H.step s e).2.map unnapped) }

/-- A wrong holder: it ends with its worker, and the session with it. The headline that a holder
does what its ledger says rejects it. -/
@[expose]
def endsToo (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .died _ => ((H.step s e).1, [.over])
      | _ => H.step s e }

/-- A wrong holder: it reads nothing the program writes, so that a program that writes more than its
terminal holds stops there. The headline that a holder does what its ledger says rejects it. -/
@[expose]
def readsNever (H : Holder) : Holder := { H with reads := fun _ => false }

/-- A wrong holder: it reads all that the program writes, however far behind its worker is, so that
of what a program writes faster than its worker steps it, much is lost. The headline that a holder
does what its ledger says rejects it. -/
@[expose]
def readsAlways (H : Holder) : Holder := { H with reads := fun _ => true }

/-- A wrong holder: it waits for its worker however late that is, so that a worker that stopped
stops the program with it. The headline that a holder does what its ledger says rejects it. -/
@[expose]
def waitsForGood (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .late => (s, [])
      | _ => H.step s e }

/-- A wrong holder: it holds the program up for a minute at once before it takes its worker for
late. The headline that a holder does what its ledger says rejects it. -/
@[expose]
def waitsLong (H : Holder) : Holder := { H with patience := 60000 }

/-- A wrong holder: it takes a worker that was late once for late from then on, so that it slows the
program no more, and loses what a worker that caught up would have shown. The headline that a holder
does what its ledger says rejects it. -/
@[expose]
def lateForGood (H : Holder) : Holder where
  State := Bool × H.State
  begin exe own base := (false, H.begin exe own base)
  step s e :=
    match e with
    | .late => ((true, (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := s.1 || H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := H.awaits s.2
  counts := H.counts

/-- A wrong holder: it tells a worker that comes all that waits but the last thing it read, so that
after a stall a session shows what its program wrote first and not what it wrote last. The headlines
that a holder does what its ledger says and that what a program wrote last is never lost reject
it. -/
@[expose]
def forgetsNewest (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .said (.here _) =>
        ((H.step s e).1,
          if 1 < (H.step s e).2.length then (H.step s e).2.dropLast else (H.step s e).2)
      | _ => H.step s e }

/-- A wrong holder: it tells its worker no item as the worker says a round, so that what it read
while its workers were late waits for the next worker. The headlines that a holder does what its
ledger says and that what a program wrote last is never lost reject it. -/
@[expose]
def flushesNever (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .said (.round _) =>
        ((H.step s e).1,
          (H.step s e).2.filter fun
            | .tell (.item _) => false
            | _ => true)
      | _ => H.step s e }

/-- A wrong holder: it tells its worker no item as it reads it, so that a session shows nothing of
what its program writes before its worker's next start. The headlines that a holder does what its
ledger says and that what a program wrote last is never lost reject it. -/
@[expose]
def tellsNoRead (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .read _ =>
        ((H.step s e).1,
          (H.step s e).2.filter fun
            | .tell (.item _) => false
            | _ => true)
      | _ => H.step s e }

/-- A wrong holder: it ends no worker, so that one that hangs keeps the session's screen from
everyone, for good. The headlines that a holder does what its ledger says and that no worker keeps
a session reject it. -/
@[expose]
def buriesNone (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .bury => false
          | _ => true) }

/-- A wrong holder: it awaits nothing of its workers, so that it never finds one that hangs. The
headlines that a holder does what its ledger says and that no worker keeps a session reject it. -/
@[expose]
def awaitsNone (H : Holder) : Holder := { H with awaits := fun _ => none }

/-- A wrong holder: it waits ten minutes for a worker, so that one that hangs keeps the session's
screen that long. The headlines that a holder does what its ledger says and that no worker keeps a
session reject it. -/
@[expose]
def waitsWorkersLong (H : Holder) : Holder :=
  { H with awaits := fun s => (H.awaits s).map fun w => { w with ms := 600000 } }

/-- A wrong holder: it waits a tenth of a second for a worker, so that a busy host's workers are
ended one after another. The headlines that a holder does what its ledger says and that no worker
keeps a session reject it. -/
@[expose]
def waitsWorkersBriefly (H : Holder) : Holder :=
  { H with awaits := fun s => (H.awaits s).map fun w => { w with ms := 100 } }

/-- A wrong holder: it waits as long for each worker, however many in a row got nowhere, so that a
host too busy for any worker to get somewhere in time ends them all. The headlines that a holder
does what its ledger says and that no worker keeps a session reject it. -/
@[expose]
def forgetsStalls (H : Holder) : Holder :=
  { H with awaits := fun s => (H.awaits s).map fun w => { w with ms := stallMs } }

/-- A wrong holder: it asks no worker for a round as a client comes, so that a worker that hangs
with nothing to take keeps everyone who comes waiting. The headlines that a holder does what its
ledger says and that no worker keeps a session reject it. -/
@[expose]
def nudgesNone (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .tell (.took 0) => false
          | _ => true) }

/-- A wrong holder: it asks its worker for a round each time a client comes, whatever it awaits of
it already, so that a worker it awaits is told what it has no use for. The headlines that a holder
does what its ledger says and that no worker keeps a session reject it. -/
@[expose]
def nudgesAgain (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .opened _ => ((H.step s e).1, .tell nudge :: (H.step s e).2)
      | _ => H.step s e }

/-- A wrong holder: it awaits its worker at all times, and ends one that says nothing through a
wait, which a worker with nothing to do does. The headlines that a holder does what its ledger says
and that no worker keeps a session reject it. -/
@[expose]
def buriesIdle (H : Holder) : Holder :=
  { H with
    awaits := fun s => some ((H.awaits s).getD { nth := 0, ms := stallMs })
    step := fun s e =>
      match e with
      | .silent => ((H.step s e).1, [.bury])
      | _ => H.step s e }

/-- A wrong holder: it ends its worker as a client comes, without a wait, so that each attach costs
the session a worker. The headlines that a holder does what its ledger says and that no worker
keeps a session reject it. -/
@[expose]
def buriesComing (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .opened _ => ((H.step s e).1, (H.step s e).2 ++ [.bury])
      | _ => H.step s e }

/-- A wrong holder: it begins to await its worker as something is typed, of which a worker hears
nothing, so that it awaits a word that no worker owes it. The headlines that a holder does what its
ledger says and that no worker keeps a session reject it. -/
@[expose]
def awaitsTyped (H : Holder) : Holder where
  State := Bool × H.State
  begin exe own base := (false, H.begin exe own base)
  step s e :=
    match e with
    | .typed .. => ((true, (H.step s.2 e).1), (H.step s.2 e).2)
    | .said _ => ((false, (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := if s.1 then some ((H.awaits s.2).getD { nth := 0, ms := stallMs }) else H.awaits s.2
  counts := H.counts

/-- A wrong holder: it awaits its worker no more once it read something of the program, so that a
worker that hangs while the program writes is never ended. The headlines that a holder does what
its ledger says and that no worker keeps a session reject it. -/
@[expose]
def awaitsUntilRead (H : Holder) : Holder where
  State := Bool × H.State
  begin exe own base := (false, H.begin exe own base)
  step s e :=
    match e with
    | .read _ => ((true, (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := if s.1 then none else H.awaits s.2
  counts := H.counts

/-- A wrong holder: it awaits its worker on once it read something of the program, whatever the
worker took of it, so that it ends a worker that took all there was. The headlines that a holder
does what its ledger says and that no worker keeps a session reject it. -/
@[expose]
def awaitsTaken (H : Holder) : Holder where
  State := Bool × H.State
  begin exe own base := (false, H.begin exe own base)
  step s e :=
    match e with
    | .read _ => ((true, (H.step s.2 e).1), (H.step s.2 e).2)
    | .died _ => ((false, (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := if s.1 then some ((H.awaits s.2).getD { nth := 0, ms := stallMs }) else H.awaits s.2
  counts := H.counts

/-- A wrong holder: it awaits its worker on once a client came, whatever round the worker said
since, so that it ends a worker that answered it. The headlines that a holder does what its ledger
says and that no worker keeps a session reject it. -/
@[expose]
def awaitsAnswered (H : Holder) : Holder where
  State := Bool × H.State
  begin exe own base := (false, H.begin exe own base)
  step s e :=
    match e with
    | .opened _ => ((true, (H.step s.2 e).1), (H.step s.2 e).2)
    | .died _ => ((false, (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := if s.1 then some ((H.awaits s.2).getD { nth := 0, ms := stallMs }) else H.awaits s.2
  counts := H.counts

/-- A wrong holder: each word of its worker's begins its wait anew, so that a worker that says words
and takes nothing is never ended. The headlines that a holder does what its ledger says and that no
worker keeps a session reject it. -/
@[expose]
def waitsAnewForWords (H : Holder) : Holder where
  State := Nat × H.State
  begin exe own base := (0, H.begin exe own base)
  step s e :=
    match e with
    | .said _ => ((s.1 + 1, (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := (H.awaits s.2).map fun w => { w with nth := w.nth + s.1 }
  counts := H.counts

/-- A wrong holder: it counts a wait on from what it had counted of the one before, so that it ends
a worker that takes item after item of a program that writes for longer than a wait lasts. The
headline that a holder does what its ledger says rejects it. -/
@[expose]
def countsOn (H : Holder) : Holder :=
  { H with counts := fun s now runs wait => H.counts { s with wait } now runs wait }

/-- A wrong holder: it counts all the time the clock says passed, so that a host that froze, or a
signal that stopped the holder, ends a worker that had no time to do anything. The headline that a
holder does what its ledger says rejects it. -/
@[expose]
def countsFrozen (H : Holder) : Holder :=
  { H with
    counts := fun s now runs wait =>
      if runs && wait.isSome && wait == s.wait then
        ({ wait, ms := s.ms + (now - s.seen), seen := now },
          wait.any (·.ms ≤ s.ms + (now - s.seen)))
      else H.counts s now runs wait }

/-- A wrong holder: it counts the time in which no worker's process runs, so that a host slow to
start one has it ended as it comes. The headline that a holder does what its ledger says rejects
it. -/
@[expose]
def countsStarts (H : Holder) : Holder :=
  { H with counts := fun s now _ wait => H.counts s now true wait }

/-- A wrong holder: its wait never begins anew, so that it ends a worker that takes item after item
of a program that writes for longer than a wait lasts. The headlines that a holder does what its
ledger says and that no worker keeps a session reject it. -/
@[expose]
def waitsOnce (H : Holder) : Holder :=
  { H with awaits := fun s => (H.awaits s).map fun w => { w with nth := 0 } }

end Holder

namespace Worker

/-- A wrong worker: it takes the session up from the last base alone, as though no round had
followed. The headline that the end of a worker costs nothing rejects it. -/
@[expose]
def skipsNotes (W : Worker) : Worker :=
  { W with resume := fun M s => W.resume M { s with notes := [] } }

/-- A wrong worker: it takes a session that ended up as though the ending had asked nothing, so that
a record or a checkpoint that its predecessor had yet to write is never written. The headline that
the end of a worker costs nothing rejects it. -/
@[expose]
def endsUntold (W : Worker) : Worker :=
  { W with resume := fun M s => (W.resume M s).map fun r => { r with ending := [] } }

/-- A wrong worker: it starts a session whose files were discarded as though its ending were all it
asked, so that a session killed after its end is on the disk again. The headline that the end of a
worker costs nothing rejects it. -/
@[expose]
def keepsDiscarded (W : Worker) : Worker :=
  { W with resume := fun M s => W.resume M { s with discarded := false } }

/-- A wrong worker: it takes a session up though it cannot read a note of it, and leaves out the
round. The headline that an end of the talk refuses what it does not know rejects it. -/
@[expose]
def skipsUnread (N : Notes) (W : Worker) : Worker :=
  { W with
    resume := fun M s =>
      W.resume M { s with notes := s.notes.filter fun n => (N.events n).isSome } }

/-- A wrong worker: it takes all it was told each round, so that an item that ends a worker ends the
next with all that waits, and none is known for it. The headline that no item sticks rejects it. -/
@[expose]
def takesAll (W : Worker) : Worker := { W with takes := fun _ _ sizes => sizes.length }

/-- A wrong worker: it takes one item alone and then all that wait, so that the second one that
waits ends a worker with others, and is never known for it. The headline that no item sticks rejects
it. -/
@[expose]
def takesAllSoon (W : Worker) : Worker :=
  { W with takes := fun waited taken sizes => W.takes (min 1 waited) taken sizes }

/-- A wrong worker: it takes none of the items that waited as it began, so that the session steps
nothing its program does. The headline that no item sticks rejects it. -/
@[expose]
def takesNone (W : Worker) : Worker :=
  { W with
    takes := fun waited taken sizes => if taken < waited then 0 else W.takes waited taken sizes }

/-- A wrong worker: it passes nothing over, so that output that ends a worker ends every one after
it. The headline that no item sticks rejects it. -/
@[expose]
def passesNothing (W : Worker) : Worker := { W with steps := fun _ _ e => [e] }

/-- A wrong worker: once three ended at the item it starts with it passes that over whatever it is,
the program's end among them, so that the session never ends. The headline that no item sticks
rejects it. -/
@[expose]
def passesEnds (W : Worker) : Worker :=
  { W with
    steps := fun deaths taken e =>
      if taken == 0 && decide (lostAfter ≤ deaths) then gapOf e else W.steps deaths taken e }

/-- A wrong worker: once three ended at the item it starts with it passes over every item it is
told, so that the session loses all its program writes from then on. The headline that no item
sticks rejects it. -/
@[expose]
def passesOn (W : Worker) : Worker := { W with steps := fun deaths _ e => W.steps deaths 0 e }

/-- A wrong worker: it passes output over and says nothing of it, so that the session shows what
came before it and what came after it as though nothing were missing. The headline that no item
sticks rejects it. -/
@[expose]
def passesUntold (W : Worker) : Worker :=
  { W with steps := fun deaths taken e => (W.steps deaths taken e).filter (!isGap ·) }

end Worker

end Linger.Session.Hold
