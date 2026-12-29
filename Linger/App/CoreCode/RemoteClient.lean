module

public import Linger.App.CoreSpec
import Linger.App.CoreCode.Serve
import ExactJSON.Solution.Render

public section

namespace Linger.App.Serve

private def Remote.tableRelay (id : Id) (grid : Option Table.Grid) (message : ExactJSON.Value) :
    Option Table.Look × List Linger.Session.Wire.Msg :=
  match ExactJSON.RPC.notification? message with
  | some ("session/table/changed", params) =>
    if (member? "subscription" params).bind ExactJSON.RPC.RequestId.of? = some id then
      match Table.Frame.read? params with
      | some frame =>
        (some { grid := Table.Grid.apply grid frame, passed := frame.passed },
          match member? "closed" params with
          | some closed => [Remote.ending closed]
          | none => [])
      | none => (none, [.err Remote.unadmitted])
    else (none, [])
  | _ => (none, Remote.relay id message)

private structure Reader where
  held : ByteArray := .empty
  over : Bool := false

private def Reader.add (cap : Nat) (r : Reader) (bytes : ByteArray) (start stop : Nat) : Reader :=
  match r with
  | { held, over } =>
    if over then { held, over }
    else
      if held.size + (stop - start) ≤ cap then
        { held := bytes.copySlice start held held.size (stop - start) false }
      else { over := true }

private def Reader.ended (r : Reader) : HostLine := if r.over then .overlong else .text r.held

private def Reader.feedAt (cap : Nat) (bytes : ByteArray) (r : Reader) (start i : Nat)
    (lines : Array HostLine) : Reader × Array HostLine :=
  if h : i < bytes.size then
    if bytes[i] = 10 then
      Reader.feedAt cap bytes {} (i + 1) (i + 1) (lines.push (r.add cap bytes start i).ended)
    else Reader.feedAt cap bytes r start (i + 1) lines
  else (r.add cap bytes start bytes.size, lines)
termination_by bytes.size - i

private def Reader.feed (cap : Nat) (r : Reader) (bytes : ByteArray) : Reader × Array HostLine :=
  Reader.feedAt cap bytes r 0 0 #[]

def remote : RemoteClient where
  call := Remote.call
  heard := Remote.heard
  found := Remote.found
  said := Remote.said
  rows := Remote.rows
  unheard := Remote.unheard
  answerMs := Remote.answerMs
  overdue := Remote.overdue
  overdueSays := Remote.overdueSays
  deadMs := Remote.deadMs
  deadSays := Remote.deadSays
  listing := Remote.listing
  relay := Remote.relay
  tableRelay := Remote.tableRelay
  keys := Remote.keys
  handshake := Remote.handshake ExactJSON.Value.render
  request := Remote.request ExactJSON.Value.render
  lines := Remote.lines ExactJSON.Value.render
  up := Remote.up ExactJSON.Value.render
  noted := Remote.noted ExactJSON.Value.render
  forwarded := Remote.forwarded ExactJSON.Value.render Remote.keys
  leave := Remote.leave ExactJSON.Value.render
  tabling := Remote.tabling ExactJSON.Value.render
  H := Reader
  hostStart := {}
  hostFeed := Reader.feed hostLineCap

end Linger.App.Serve
