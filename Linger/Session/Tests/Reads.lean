module

public import Linger.Session.CoreCode

public section

namespace Linger.Session.Tests.Reads

open Terminal.Replay (Plan)

inductive Input where
  | bytes (id : Nat) (chunk : List UInt8)
  | event (ev : Event)

def Input.connected (id : Nat) : Input := .event (.connected id)

def Input.msg (id : Nat) (m : Wire.Msg) : Input := .event (.msg id m)

def Input.malformed (id : Nat) : Input := .event (.malformed id)

def Input.closed (id : Nat) : Input := .event (.closed id)

def Input.ptyOut (chunk : List UInt8) : Input := .event (.ptyOut chunk)

def Input.childExited (outcome : Outcome) : Input := .event (.childExited outcome)

def Input.stopped (outcome : Outcome) : Input := .event (.stopped outcome)

def Input.signal (signal : UInt8) : Input := .event (.signal signal)

def Input.tick (nowMs : Nat) : Input := .event (.tick nowMs)

def Input.observed (observation : Observation) : Input := .event (.observed observation)

def Input.checkpointFailed : Input := .event .checkpointFailed

def Input.notified (datagram : List UInt8) : Input := .event (.notified datagram)

def steps (s : State) (evs : List Event) : State × List (Effect Plan) :=
  let r :=
    evs.foldl
      (fun (acc : State × List (Effect Plan)) ev =>
        let next := step acc.1 ev
        (next.1, next.2.reverseAux acc.2))
      (s, [])
  (r.1, r.2.reverse)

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

abbrev Framers := List (Nat × Framer)

def Framers.closing (fs : Framers) (effs : List (Effect Plan)) : Framers :=
  fs.filter fun f => !effs.contains (.close f.1)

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

def run (s : State) (ins : List Input) : State × List (Effect Plan) :=
  let r := ins.foldl input (s, [], [])
  (r.1, r.2.1)

end Linger.Session.Tests.Reads
