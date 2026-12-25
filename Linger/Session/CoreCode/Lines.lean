module

public import Linger.Session.CoreSpec

public section

/-! # Linger.Session.Loop — the lines a daemon holds for its log, and how its loop waits

How a daemon's loop offers its log a line (`offer`), which the lines it holds keep while their
bytes stay within `logCap`, and drop otherwise, counting what they dropped; what the log's writer
takes of them next (`take`): the first line held, after a note of the lines dropped just before
it, or, with none held, a note of the lines dropped since the last; and how the loop waits for
each call it hands off, of how long an upgrade's probe may take (`waits`); and how long after a try
to start one of its threads that failed it tries again (`restartAfter`). -/

namespace Linger.Session.Loop

/-- A note that `n` lines were dropped there, none when `n` is 0. -/
@[expose]
def note {L : Type} (n : Nat) : List (Entry L) := if n = 0 then [] else [.dropped n]

/-- The lines `q` once the loop offers `l`, whose bytes `size` measures: kept, after the lines
dropped since the line kept before it, while the bytes held stay within `logCap`; dropped, and
counted, otherwise. -/
@[expose]
def offer {L : Type} (size : L → Nat) (q : Lines L) (l : L) : Lines L :=
  if q.bytes size + size l ≤ logCap then { queue := q.queue ++ [(q.dropped, l)], dropped := 0 }
  else { q with dropped := q.dropped + 1 }

/-- What the log's writer writes next of the lines `q`, and the lines it leaves: the first line
held, after a note of the lines dropped just before it; with none held, a note of the lines
dropped since; `none` when nothing is held or dropped. -/
@[expose]
def take {L : Type} (q : Lines L) : Option (List (Entry L) × Lines L) :=
  match q.queue with
  | (n, l) :: rest => some (note n ++ [.line l], { q with queue := rest })
  | [] => if q.dropped = 0 then none else some ([.dropped q.dropped], { q with dropped := 0 })

/-- How a daemon's loop waits for each call it hands off, of how long an upgrade's probe may take,
`probeMs`: a write and a placement only at a fence, a refresh and a read of a name never, a look at
its program's foreground `lookMs` at most, and a probe as long as the probe may take, `probeMs`,
and its kill and reap after it, `probeMs` more. -/
@[expose]
def waits (probeMs : Nat) : Call → Await
  | .write _ => .fence
  | .place => .fence
  | .refresh => .never
  | .name => .never
  | .look => .upTo lookMs
  | .probe => .upTo (probeMs + probeMs)

/-- The call a save of the final screen that fence `f` waits for is: a write of the disk's where
the fence flushes it (`Disk.flushes`), and else a placement, which goes to a thread no save runs
on (`Call.writer`), so that the telling of an ending waits behind no flush (`placement_apart`). -/
@[expose]
def finalCall (f : Disk.Fence) : Call := if Disk.flushes f .final then .write .final else .place

/-- How long after a try to start one of a daemon's threads that failed its loop tries again, of
how long it let pass before that try, `none` when that was its first: `Failures.napMs`, then
twice the wait before, up to `Failures.napCapMs`, as it naps after failed rounds. -/
@[expose]
def restartAfter : Option Nat → Nat
  | none => Failures.napMs
  | some before => min Failures.napCapMs (2 * before)

end Linger.Session.Loop
