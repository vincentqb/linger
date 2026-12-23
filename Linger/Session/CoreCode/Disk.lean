module

public import Linger.Session.CoreSpec

public section

/-! # Linger.Session.Disk — how a daemon waits at a fence for its off-loop writes

A fence (`Linger.Session.Disk.Fence`) opens a gate with the writes in flight it waits on and its
deadline, `Disk.waitMs` after it began (`gateOf`). The gate holds what the fence heard, each write
landing or failing and the clock, and with each op it asks, in order, the decision it reached with
it, the undo of each write it now owes, and the name's release, once it owes it (`hear`): each as
the spec's `decision`, `undoes` and `releases` say, and each once (`late_disk_told`,
`late_writes_undone`). While it decided late and a write of it is in flight, it bars every upgrade
(`bars`). -/

namespace Linger.Session.Disk

/-- What a daemon holds of a fence it waits at: which fence, the writes in flight it waits on, its
deadline and what it heard, in order. -/
structure Gate where
  /-- The fence. -/
  fence : Fence
  /-- The kinds of the writes in flight the fence waits on. -/
  waits : List Kind
  /-- When the fence decides without its writes, on the monotonic clock. -/
  deadline : Nat
  /-- What the fence heard, in order. -/
  heard : List Op := []

/-- The gate a fence `f` opens with, of the writes in flight it waits on and when it began:
it decides without them `waitMs` later, and has heard nothing. -/
def gateOf (f : Fence) (waits : List Kind) (since : Nat) : Gate :=
  { fence := f, waits, deadline := since + waitMs }

/-- What a gate's fence decided of what it heard, if it decided (`decision`). -/
def Gate.decided (g : Gate) : Option Bool := decision g.waits g.deadline g.heard

/-- Whether a gate's fence owes the undo of the write of kind `k`, of what it heard: it decided
late, it undoes that kind (`undoes`), and the write, one it waits on, landed. -/
def Gate.undoing (g : Gate) (k : Kind) : Bool :=
  g.decided == some false && undoes g.fence k && g.waits.contains k && g.heard.contains (.lands k)

/-- Whether a gate's fence owes the name's release, of what it heard: its decision gives the name
up (`releases`), and every write it waits on is over. -/
def Gate.releasing (g : Gate) : Bool :=
  (g.decided.map fun b => releases g.fence (nextOf g.fence b)) == some true &&
    allDone g.waits g.heard

/-- Every kind of a daemon's disk writes, each once. -/
def kinds : List Kind := [.checkpoint, .record, .final, .handoff, .log]

/-- What a fence does with `op`: it holds it, and asks, in order, the decision it reached with it,
the undo of each write it owes with it and owed before it not, and the name's release, once it
owes it with it and owed it before it not. -/
def hear (g : Gate) (op : Op) : Gate × List Act :=
  ({ g with heard := g.heard ++ [op] },
    (if g.decided.isNone then
        (({ g with heard := g.heard ++ [op] } : Gate).decided.map fun b =>
            Act.next (nextOf g.fence b)).toList
      else []) ++
      (kinds.filter fun k =>
            ({ g with heard := g.heard ++ [op] } : Gate).undoing k && !g.undoing k).map
        Act.undo ++
      if ({ g with heard := g.heard ++ [op] } : Gate).releasing && !g.releasing then [Act.release]
      else [])

/-- Whether a fence bars every upgrade while it holds `g`: it decided late, and a write it waits
on is in flight. -/
def bars (g : Gate) : Bool := g.decided == some false && !allDone g.waits g.heard

end Linger.Session.Disk
