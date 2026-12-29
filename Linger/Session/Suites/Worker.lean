module

public import Os.WorldCode
public import Linger.Session.WorldCode.Daemon.Loop
public import Linger.Session.CoreCode.Machine
public import Linger.Session.CoreCode.Hold

public section

namespace Linger.Session.Suites.Worker

open Linger.Session.Shell.Daemon

structure Channel where
  chan : UInt32
  said : IO.Ref (Array Hold.Said)

def Channel.given (c : Channel) : IO ByteArray := do
  let mut given := ByteArray.empty
  for word in ← c.said.get do
    if let .round r := word then
      given := given ++ r.input
  return given

def Channel.asked (c : Channel) : IO (List Hold.Ask) := do
  let mut asked := []
  for word in ← c.said.get do
    if let .round r := word then
      asked := asked ++ r.asks
  return asked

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

def runtime (c : Channel) (st : Session.State) (listenFd ptyFd : UInt32) (conns : List Conn := []) :
    IO (Rt Session.impl) := do
  return { st, listenFd, ptyFd, chan := c.chan, conns, owned := ← IO.mkRef (conns.map (·.fd)),
           world :=
             { listenFd := listenFd.toNat, ptyFd := ptyFd.toNat, childPid := 0, signals := (0, 0),
               locks := [], conns := [], ptyIn := [], login := false, asker := 0 },
           saveCkpt := fun _ _ => pure (), dropCkpt := pure () }

def still (st : Session.State) : IO (Rt Session.impl) := do
  runtime { chan := 0, said := ← IO.mkRef #[] } st 0 0

def told (rt : Rt Session.impl) (events : List Event) : Rt Session.impl :=
  events.foldl (fun rt e => rt.hears (.item (Session.eventNotes.note [e]))) rt

def turn (rt : Rt Session.impl) (events : List Event) : IO (Rt Session.impl) := do
  settle (← pump rt events)

def oneRound (rt : Rt Session.impl) (limitMs : Nat := 100) : IO (Rt Session.impl) := do
  let (rt, events) ← pollRound rt (some limitMs)
  turn rt events

end Linger.Session.Suites.Worker
