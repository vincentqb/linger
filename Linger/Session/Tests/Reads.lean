module

public import Linger.Session.CoreCode

public section

/-! # Reads as the daemon makes them, for the fixtures

The session steps the messages a connection's framer releases (`.msg`) and the bytes it cannot
read (`.malformed`), never a read's bytes. A fixture reads bytes as the daemon does: the
connection's framer takes each read (`Framer.take`) and gives one release a round
(`Framer.release`), whose events the session steps in order, until the framer holds nothing or the
session closes the connection or asks the daemon to exit, which drops what the framer holds.
Effects are not performed, so no reply feeds an event back. -/

namespace Linger.Session.Tests.Reads

open Terminal.Replay (Plan)

/-- One input of a fixture: a read of a connection's bytes, which its framer decodes, or an event
the session steps as it comes. -/
inductive Input where
  /-- A read of `chunk` from the connection `id`. -/
  | bytes (id : Nat) (chunk : List UInt8)
  /-- An event the session steps as it comes. -/
  | event (ev : Event)

/-- A connection was accepted (`Event.connected`). -/
def Input.connected (id : Nat) : Input := .event (.connected id)

/-- A connection's framer released this message (`Event.msg`). -/
def Input.msg (id : Nat) (m : Wire.Msg) : Input := .event (.msg id m)

/-- A connection sent bytes its framer cannot read (`Event.malformed`). -/
def Input.malformed (id : Nat) : Input := .event (.malformed id)

/-- A connection ended, or the runtime retired it (`Event.closed`). -/
def Input.closed (id : Nat) : Input := .event (.closed id)

/-- The child wrote output to the pty (`Event.ptyOut`). -/
def Input.ptyOut (chunk : List UInt8) : Input := .event (.ptyOut chunk)

/-- The session's program ended this way (`Event.childExited`). -/
def Input.childExited (outcome : Outcome) : Input := .event (.childExited outcome)

/-- The session's program ended this way once the daemon stopped it (`Event.stopped`). -/
def Input.stopped (outcome : Outcome) : Input := .event (.stopped outcome)

/-- The daemon heard this terminating signal (`Event.signal`). -/
def Input.signal (signal : UInt8) : Input := .event (.signal signal)

/-- A poll round ended at `nowMs` (`Event.tick`). -/
def Input.tick (nowMs : Nat) : Input := .event (.tick nowMs)

/-- The daemon read the world (`Event.observed`). -/
def Input.observed (observation : Observation) : Input := .event (.observed observation)

/-- The last checkpoint failed to save (`Event.checkpointFailed`). -/
def Input.checkpointFailed : Input := .event .checkpointFailed

/-- The program sent the session this notification (`Event.notified`). -/
def Input.notified (datagram : List UInt8) : Input := .event (.notified datagram)

/-- The session's steps of `evs` from `s`, in order, with the effects they ask for, in order, as
`Linger.Session.run` gives them, folded in a loop rather than by recursion, for a read of thousands
of messages. -/
def steps (s : State) (evs : List Event) : State × List (Effect Plan) :=
  let r :=
    evs.foldl
      (fun (acc : State × List (Effect Plan)) ev =>
        let next := step acc.1 ev
        (next.1, next.2.reverseAux acc.2))
      (s, [])
  (r.1, r.2.reverse)

/-- A read of `chunk` from the connection `id` whose framer is `f`, stepped from `s`: the framer
takes the bytes, then gives one release a round, whose events the session steps in order, until it
holds nothing, or a release's effects close the connection or ask the daemon to exit, which drops
what it holds; the state, the effects in order, and the framer after. A release takes at least one
of the messages the framer holds, or its failure, so they and one round more bound the rounds. -/
def read (s : State) (f : Framer) (id : Nat) (chunk : List UInt8) :
    State × List (Effect Plan) × Framer :=
  let f := f.take chunk
  let r :=
    (List.range (f.held.length + 1)).foldl
      (fun (acc : State × List (List (Effect Plan)) × Framer) _ =>
        if acc.2.2.holds then
          let (rest, evs) := acc.2.2.release id
          let (s, effs) := steps acc.1 evs
          (s, effs :: acc.2.1,
            if effs.contains (.close id) || effs.contains .exit then {} else rest)
        else acc)
      (s, [], f)
  (r.1, r.2.1.reverse.flatten, r.2.2)

/-- The framers of the connections a fixture has read from, by identifier. -/
abbrev Framers := List (Nat × Framer)

/-- The framers but those of the connections whose close `effs` ask for: the daemon drops what a
connection's framer holds when it closes the connection. -/
def Framers.closing (fs : Framers) (effs : List (Effect Plan)) : Framers :=
  fs.filter fun f => !effs.contains (.close f.1)

/-- One input stepped after `acc`, the state, the effects so far and the framers: a read through
its connection's framer, a fresh one for a connection with none, and any other event as it comes;
a connection that ends, or whose close the effects ask for, drops its framer, as the daemon drops
its transport's. -/
def input (acc : State × List (Effect Plan) × Framers) :
    Input → State × List (Effect Plan) × Framers
  | .bytes id chunk =>
    let (s, effs, f) := read acc.1 ((acc.2.2.lookup id).getD {}) id chunk
    (s, acc.2.1 ++ effs, Framers.closing ((id, f) :: acc.2.2.filter (·.1 != id)) effs)
  | .event ev =>
    let (s, effs) := step acc.1 ev
    let kept :=
      match ev with
      | .closed id => acc.2.2.filter (·.1 != id)
      | _ => acc.2.2
    (s, acc.2.1 ++ effs, Framers.closing kept effs)

/-- A fixture's inputs stepped from `s`, in order, with the effects they ask for, in order, each
connection's reads through its own framer. -/
def run (s : State) (ins : List Input) : State × List (Effect Plan) :=
  let r := ins.foldl input (s, [], [])
  (r.1, r.2.1)

end Linger.Session.Tests.Reads
