module

public import Os.WorldCode
public import Linger.Session.WorldCode.Daemon.Loop
public import Linger.Session.CoreCode.Machine
public import Linger.Session.CoreCode.Hold

public section

/-! # Linger.Session.Suites.Worker — a session's worker driven by hand

A check that drives a worker's loop round by round (`pollRound`, `pump`, `settle`) plays its holder:
it holds the other end of the worker's channel, whose words a thread reads, and tells the worker
what a holder reads of a program, its output and its end, as items. -/

namespace Linger.Session.Suites.Worker

open Linger.Session.Shell.Daemon

/-- A worker's channel, whose other end a check holds in a holder's place. -/
structure Channel where
  /-- The worker's end. -/
  chan : UInt32
  /-- The words the worker said, in order, as far as the thread that reads them did. -/
  said : IO.Ref (Array Hold.Said)

/-- What the program was given in the rounds the worker said, in order. -/
def Channel.given (c : Channel) : IO ByteArray := do
  let mut given := ByteArray.empty
  for word in ← c.said.get do
    if let .round r := word then
      given := given ++ r.input
  return given

/-- What the worker asked of the program in the rounds it said, in order. -/
def Channel.asked (c : Channel) : IO (List Hold.Ask) := do
  let mut asked := []
  for word in ← c.said.get do
    if let .round r := word then
      asked := asked ++ r.asks
  return asked

/-- Run `f` with a worker's channel, whose other end a thread reads, as a holder does, so that the
worker never waits for room to say a word. Both ends close once `f` is done, the worker's first, and
the thread has then read all the worker said. -/
def withChannel {α : Type} (f : Channel → IO α) : IO α := do
  let (ours, theirs) ← Os.Shell.socketPair
  let said ← IO.mkRef #[]
  let read : IO Unit := do
    let mut part := ByteArray.empty
    while true do
      let some bytes ← Os.Shell.read ours 65536 | return
      let some (words, rest) :=
        Session.talk.said (part ++ bytes) | throw (IO.userError "the worker said what is no word")
      part := rest
      said.modify (· ++ words.toArray)
  let reader ← IO.asTask read Task.Priority.dedicated
  try
    f { chan := theirs, said }
  finally
    Os.Shell.close theirs
    let ended ← IO.wait reader
    Os.Shell.close ours
    IO.ofExcept ended

/-- A worker of a session in the state `st` that listens at `listenFd` and serves the open
transports `conns`, on the channel `c`: it saves nothing, and `ptyFd` stands for its terminal, whose
size alone it would set. -/
def runtime (c : Channel) (st : Session.State) (listenFd ptyFd : UInt32) (conns : List Conn := []) :
    IO (Rt Session.impl) := do
  return { st, listenFd, ptyFd, chan := c.chan, conns, owned := ← IO.mkRef (conns.map (·.fd)),
           world :=
             { listenFd := listenFd.toNat, ptyFd := ptyFd.toNat, childPid := 0, signals := (0, 0),
               locks := [], conns := [], ptyIn := [], login := false, asker := 0 },
           saveCkpt := fun _ _ => pure (), dropCkpt := pure () }

/-- A worker of a session in the state `st` with no connection, no holder and no terminal, for a
check that steps it (`pump`) and ends no round. -/
def still (st : Session.State) : IO (Rt Session.impl) := do
  runtime { chan := 0, said := ← IO.mkRef #[] } st 0 0

/-- The worker once its holder told it `events`, each an item. -/
def told (rt : Rt Session.impl) (events : List Event) : Rt Session.impl :=
  events.foldl (fun rt e => rt.hears (.item (Session.eventNotes.note [e]))) rt

/-- Step `events` and end the round: the worker says it to its holder and then writes what its
clients are owed (`settle`). -/
def turn (rt : Rt Session.impl) (events : List Event) : IO (Rt Session.impl) := do
  settle (← pump rt events)

/-- One round of the worker's loop, its poll sleeping `limitMs` at most. -/
def oneRound (rt : Rt Session.impl) (limitMs : Nat := 100) : IO (Rt Session.impl) := do
  let (rt, events) ← pollRound rt (some limitMs)
  turn rt events

end Linger.Session.Suites.Worker
