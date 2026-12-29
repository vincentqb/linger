module

public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Replay
public import Terminal.CoreCode.Vt
import Linger.Session.CoreCode.Wire
import Terminal.CoreCode.Render

public section

namespace Linger.Session.Outbox

open Terminal

abbrev Item : Type := Held Replay.Plan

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

def pending (b : Box) : ByteArray := b.committed

def shows (b : Box) : Bool := b.showing

def held (b : Box) : List Item := b.front ++ b.back.reverse

def ofHeld (pending : ByteArray) (held : List Item) (shows : Bool) : Box where
  committed := pending
  front := held
  weight := (held.map Held.weight).sum
  kept := (held.map Held.keptWeight).sum
  restarting := held.any Held.restarts
  marked := held.getLast?.any Held.marks
  showing := shows

def owing (debt : ByteArray) (shows : Bool) : Box := { committed := debt, showing := shows }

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

def repaint (b : Box) (plan : Replay.Plan) : Box :=
  ofHeld b.committed (Held.place (.repaint plan false) b.held) true

def count (v : Vt.Vt) : Nat × Nat := Outbox.count Vt.Vt.pushes Vt.Vt.takes v

def aged (b : Box) : Option Nat × Box :=
  match Outbox.oldest (!b.committed.isEmpty) b.front with
  | some time => (some time, b)
  | none =>
    let front := b.front ++ b.back.reverse
    (Outbox.oldest (!b.committed.isEmpty) front,
      { b with
        front, back := [] })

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

def restart (b : Box) (since : Nat × Nat) : Box :=
  if !b.showing || b.restarting then b
  else
    { b with
      back := .restart (some since) :: b.back, restarting := true, marked := false }

def skipMarks (front back : List Item) : List Item × List Item :=
  match front.dropWhile Held.marks with
  | [] => (back.reverse.dropWhile Held.marks, [])
  | x :: rest => (x :: rest, back)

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

def advance (b : Box) (n : Nat) : Box :=
  { b with committed := b.committed.extract n b.committed.size }

def busy (b : Box) : Bool := !b.committed.isEmpty || b.front.any (!·.marks) || b.back.any (!·.marks)

def ready (at? : Option Vt.Vt) (b : Box) : Bool :=
  !b.committed.isEmpty ||
    match (skipMarks b.front b.back).1 with
    | [] | .mark _ _ :: _ => false
    | .frame _ _ :: _ | .repaint _ _ :: _ => true
    | .restart _ :: _ => at?.isSome

def reads (cap : Nat) (b : Box) : Bool := decide (b.kept ≤ cap)

end Box

end Linger.Session.Outbox

namespace Linger.Session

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
