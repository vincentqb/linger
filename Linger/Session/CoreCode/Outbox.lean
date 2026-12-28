module

public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Replay
public import Terminal.CoreCode.Vt
import Linger.Session.CoreCode.Wire
import Terminal.CoreCode.Render

public section

/-! # Linger.Session.Outbox — what the daemon owes a client, as a value

The daemon keeps what it owes each client in one outbox, linger's (`Linger.Session.outbox`), which
`outbox_exact` (`Challenge.lean`) states: the bytes it committed to write, then the messages,
repaints, restarts and marks it holds, in order. A client that falls behind is never cut: at the
end of the events at hand, an outbox that owes more than the cap, or more than its client takes to
be drawn anew with some of it a second old, drops the output it holds after its first mark, and a
restart takes its place, which becomes a repaint of the session's terminal as it stands once the
outbox comes to write it. A client that follows the session's terminal at its size is restarted as
that size changes, after the output it was sent.

The outbox holds its items as a queue of two lists, the front oldest first and the back newest
first, so that a send and a fill each cost a constant, and it keeps what the daemon asks of it
every round, how many bytes it holds, how many of them are replies and notices, whether it holds a
restart and whether a mark ends it, beside the items, which `Linger/Session/Proofs/Outbox.lean`
shows equal what the items hold. How old what it owes is it reads off its front, into which it turns
the back once the front no longer says (`Box.aged`), so that a client that takes nothing costs each
round a constant too. Its fields are `private`, so no other module makes or changes one but through
these operations. -/

namespace Linger.Session.Outbox

open Terminal

/-- One item an outbox holds after what it committed. -/
abbrev Item : Type := Held Replay.Plan

/-- An outbox: the bytes it committed to write, the items it holds after them, the front oldest
first and the back newest first, how many bytes those items owe and how many of them are
replies and notices, whether one of them is a restart, whether a mark ends them, and whether its
client is shown output. -/
structure Box where
  private committed : ByteArray := .empty
  private front : List Item := []
  private back : List Item := []
  private weight : Nat := 0
  private kept : Nat := 0
  private restarting : Bool := false
  private marked : Bool := false
  private showing : Bool := false
  deriving Inhabited

namespace Box

/-- The bytes the outbox committed to write. -/
def pending (b : Box) : ByteArray := b.committed

/-- Whether the outbox's client is shown output. -/
def shows (b : Box) : Bool := b.showing

/-- What the outbox holds after what it committed, in order. -/
def held (b : Box) : List Item := b.front ++ b.back.reverse

/-- An outbox that committed `pending`, holds `held` after it and shows its client output when
`shows` says so, its counts those of `held`. -/
def ofHeld (pending : ByteArray) (held : List Item) (shows : Bool) : Box where
  committed := pending
  front := held
  weight := (held.map Held.weight).sum
  kept := (held.map Held.keptWeight).sum
  restarting := held.any Held.restarts
  marked := held.getLast?.any Held.marks
  showing := shows

/-- An outbox that owes `debt` whole and holds nothing after it, its client shown output when
`shows` says so. -/
def owing (debt : ByteArray) (shows : Bool) : Box := { committed := debt, showing := shows }

/-- The outbox once it takes the message `m`, as `Outbox.hold` says: output its client is shown
while it holds a restart is dropped, and any other message joins the end, encoded. -/
def send (b : Box) (m : Wire.Msg) : Box :=
  let shown := b.showing && Outbox.output m
  if shown && b.restarting then b
  else
    let frame := ByteArray.mk (Linger.Session.wire.encode m).toArray
    { b with
      back := .frame frame shown :: b.back
      weight := b.weight + frame.size
      kept := if shown then b.kept else b.kept + frame.size
      marked := false }

/-- The outbox once the repaint `plan` takes the place of what a restart drops
(`Held.place`), its client shown output. -/
def repaint (b : Box) (plan : Replay.Plan) : Box :=
  ofHeld b.committed (Held.place (.repaint plan false) b.held) true

/-- The counts of the terminal `v` a mark holds (`Outbox.count`). -/
def count (v : Vt.Vt) : Nat × Nat := Outbox.count Vt.Vt.pushes Vt.Vt.takes v

/-- Since when the outbox owes the oldest of what it owes (`Outbox.oldest`), and the outbox with the
mark that says so in its front: its back turned into its front when the front holds no such mark,
which leaves in the back only what comes after, so that each item is turned once however often the
daemon asks. -/
def aged (b : Box) : Option Nat × Box :=
  match Outbox.oldest (!b.committed.isEmpty) b.front with
  | some time => (some time, b)
  | none =>
    let front := b.front ++ b.back.reverse
    (Outbox.oldest (!b.committed.isEmpty) front,
      { b with
        front, back := [] })

/-- The outbox once the events at hand end at `now` with the session's terminal at `v`, under
`limits`, as `Outbox.marked` says: nothing changes while its client is shown no output or it holds
a restart; when it is behind (`Outbox.behind`), a restart takes the place of its first mark, or of
the mark of these events at the end, and of the output after it; and else the mark joins the end,
unless a mark ends what it holds already. It looks for how old what it owes is only once it owes
more than its client takes to be drawn anew. -/
def mark (limits : Limits) (now : Nat) (b : Box) (v : Vt.Vt) : Box :=
  if !b.showing || b.restarting then b
  else
    let owed := b.committed.size + b.weight
    let aged := if limits.redraw < owed then b.aged else (none, b)
    if Outbox.behind limits now owed aged.1 then
      ofHeld b.committed (Outbox.restartAt (b.held ++ [.mark (count v) now])) b.showing
    else
      if b.marked then aged.2
      else
        { aged.2 with
          back := .mark (count v) now :: aged.2.back, marked := true }

/-- The outbox once its client, which follows the session's terminal at its size, is restarted as
that size changes, from the counts `since` of the terminal as the output it was sent leaves it, as
`Outbox.restarted` says: nothing changes while its client is shown no output or it holds a
restart; and else the restart joins the end. -/
def restart (b : Box) (since : Nat × Nat) : Box :=
  if !b.showing || b.restarting then b
  else
    { b with
      back := .restart (some since) :: b.back, restarting := true, marked := false }

/-- The front and back of the outbox past the marks that lead what it holds. -/
def skipMarks (front back : List Item) : List Item × List Item :=
  match front.dropWhile Held.marks with
  | [] => (back.reverse.dropWhile Held.marks, [])
  | x :: rest => (x :: rest, back)

/-- The outbox once it committed the next frame, as `Outbox.commit` says, at `now`, with the
session's terminal at `at?`, none while the events at hand run, a repaint streamed as `step` streams
it; none while it has bytes committed, or when it commits nothing. Past the marks that lead what it
holds: the first message whole; the next chunk of a repaint, as one output message; and of a
restart, once the terminal stands at `v`, what its client missed of the history, the size of `v`
and the first chunk of the repaint of `v`, with the mark of `v`, as it stands at `now`, after it. -/
def fill (now : Nat) (at? : Option Vt.Vt) (step : Replay.Plan → Option (List UInt8 × Replay.Plan))
    (b : Box) : Option Box :=
  if !b.committed.isEmpty then none
  else
    match skipMarks b.front b.back with
    | ([], _) => none
    | (.mark _ _ :: _, _) => none
    | (.frame bytes shown :: rest, back) =>
      some
        { b with
          committed := bytes
          front := rest
          back
          weight := b.weight - bytes.size
          kept := if shown then b.kept else b.kept - bytes.size }
    | (.repaint plan _ :: rest, back) =>
      match step plan with
      | none =>
        some
          { b with
            committed := .empty, front := rest, back }
      | some (chunk, next) =>
        some
          { b with
            committed :=
              if chunk.isEmpty then .empty
              else ByteArray.mk (Linger.Session.wire.encode (.output chunk)).toArray
            front := .repaint next true :: rest
            back }
    | (.restart since :: rest, back) =>
      match at? with
      | none => none
      | some v =>
        let told :=
          Outbox.told Linger.Session.wire (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount)
            (Outbox.missed Vt.Vt.pushes Vt.Vt.takes Render.sbRows) since v
        let restarting := rest.any Held.restarts || back.any Held.restarts
        let marked := b.marked || rest.isEmpty && back.isEmpty
        match step (Replay.start v) with
        | none =>
          some
            { b with
              committed := ByteArray.mk told.toArray
              front := .mark (count v) now :: rest
              back
              restarting
              marked }
        | some (chunk, next) =>
          some
            { b with
              committed :=
                ByteArray.mk
                  (told ++
                      if chunk.isEmpty then []
                      else Linger.Session.wire.encode (.output chunk)).toArray
              front := .repaint next true :: .mark (count v) now :: rest
              back
              restarting
              marked }

/-- The outbox once the first `n` bytes it committed are written. -/
def advance (b : Box) (n : Nat) : Box :=
  { b with committed := b.committed.extract n b.committed.size }

/-- Whether the outbox owes anything: bytes committed, or an item that is not a mark. -/
def busy (b : Box) : Bool := !b.committed.isEmpty || b.front.any (!·.marks) || b.back.any (!·.marks)

/-- Whether a write gets the outbox somewhere, with the session's terminal at `at?`, none while the
events at hand run: it has bytes committed, or, past the marks that lead what it holds, a message or
a repaint comes first, or a restart while the terminal stands, of which a fill commits a frame
whatever step function streams a repaint. An outbox that owes only a restart that waits for the
events at hand to end is busy and not ready. -/
def ready (at? : Option Vt.Vt) (b : Box) : Bool :=
  !b.committed.isEmpty ||
    match (skipMarks b.front b.back).1 with
    | [] | .mark _ _ :: _ => false
    | .frame _ _ :: _ | .repaint _ _ :: _ => true
    | .restart _ :: _ => at?.isSome

/-- Whether the daemon reads the client's requests under the cap `cap`: while the replies and
notices the outbox holds come to at most the cap. -/
def reads (cap : Nat) (b : Box) : Bool := decide (b.kept ≤ cap)

end Box

end Linger.Session.Outbox

namespace Linger.Session

/-- **linger's outbox**, the one the daemon keeps what it owes each client in: this module's
`Outbox.Box`, which takes every message it is sent, and its operations, each the function of its
field's name. -/
@[expose]
def outbox : Outbox Terminal.Vt.Vt Terminal.Replay.Plan where
  O := Outbox.Box
  owing := Outbox.Box.owing
  send := fun _ b m => some (b.send m)
  repaint := Outbox.Box.repaint
  mark := Outbox.Box.mark
  restart := Outbox.Box.restart
  fill := Outbox.Box.fill
  advance := Outbox.Box.advance
  pending := Outbox.Box.pending
  busy := Outbox.Box.busy
  ready := Outbox.Box.ready
  reads := Outbox.Box.reads
  held := Outbox.Box.held
  shows := Outbox.Box.shows

end Linger.Session
