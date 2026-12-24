module

public import Linger.App.CoreSpec
import Linger.App.CoreCode.Serve
import ExactJSON.Solution.Render

public section

/-! # Linger.App.Serve.remote — what linger does as a remote host's client, one bundle

What linger does as the client of a remote host's `serve`, as the headlines state it: how it writes
a remote call (`Remote.call`), reads what the host wrote and its command's exit status
(`Remote.heard`), finds and says what the host answered (`Remote.found`, `Remote.said`) and makes
the host's rows of the records it listed (`Remote.rows`), what it says of a host that gave no
answer it reads (`Remote.unheard`), how long it waits for a host that notices its call to write
something and what it says of one that wrote nothing in that time (`Remote.deadMs`,
`Remote.deadSays`), what `ls -r` lists of its hosts and what it finds (`Remote.listing`), how it
relays the host's attach (`Remote.relay`) and writes the keys typed into it (`Remote.keys`), what
it takes of the host's table (`Remote.tableRelay`), on which hosts it opens no writable attach or
table (`Remote.refusing`), of which hosts it takes the answers of a send and of a control's keys as
no confirmation (`Remote.sendUncounted`, `Remote.keysUncounted`), and the lines it writes the
host's `serve`, the spec's, each written by ExactJSON's `Value.render`: its handshake
(`Remote.handshake`), a request's line (`Remote.request`), a call's lines (`Remote.lines`), an
attach's, a table's and a forwarded control's lines (`Remote.up`, `Remote.noted`,
`Remote.forwarded`), its leaving (`Remote.leave`) and a table's request (`Remote.tabling`), and how
it reads the lines the host's `serve` writes (`Reader.feed`), as `serve` reads its own input, a line
at a time up to `hostLineCap`. What it takes of the host's table and how it reads the host's lines
are private to this module, so that the program reaches them only through the bundle. -/

namespace Linger.App.Serve

/-- **What linger takes of a line the host's `serve` wrote** for the table `id`, whose subscriber
holds `grid`: an update of the table, the notification `session/table/changed` naming it
(`ExactJSON.RPC.notification?`), is a frame, which it applies to the grid by serve-table 2's rule
(`Table.Grid.apply`), giving the look of the grid its subscriber then holds and of what passed as
the frame carries it, and, when the update carries `closed`, the message that ends the attach as
the host's table ended (`Remote.ending`); a frame serve-table 2 does not admit
(`Table.Frame.read?`) ends it as a lost connection does (`Remote.unadmitted`); and any other line is
relayed as an attach's (`Remote.relay`), the answer of the table's request, when it is no `done`, a
refusal that says what the host said. -/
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

/-! ## A host's lines

linger reads what a host's `serve` writes as `serve` reads its own input (`Received.lines`): a line
at a time, each up to its newline, a line of at most `hostLineCap` bytes as its bytes and a longer
one as no message, whose bytes it drops as they come (`Reader.feed`), so that what it holds of a
line is at most `hostLineCap` bytes, whatever a host writes (`one_request`). -/

/-- The line a reader of lines up to a cap is reading: its bytes so far, at most the cap, and
whether it has passed the cap, after which it holds none of them and drops the rest as they come. -/
private structure Reader where
  /-- The line's bytes so far, at most the cap. -/
  held : ByteArray := .empty
  /-- Whether the line has passed the cap. -/
  over : Bool := false

/-- The line being read after the bytes of `bytes` from `start` to `stop`, of which none is a
newline: a line that passes `cap` holds none of its bytes. The match takes the reader apart before
it appends, so that the bytes it holds have no other owner and the append extends them in place. -/
private def Reader.add (cap : Nat) (r : Reader) (bytes : ByteArray) (start stop : Nat) : Reader :=
  match r with
  | { held, over } =>
    if over then { held, over }
    else
      if held.size + (stop - start) ≤ cap then
        { held := bytes.copySlice start held held.size (stop - start) false }
      else { over := true }

/-- The line a reader has read, once a newline ends it. -/
private def Reader.ended (r : Reader) : HostLine := if r.over then .overlong else .text r.held

/-- The line being read after the bytes of `bytes` from `i`, `r` having read those before `start`
of the line it is reading, and the lines they end after `lines`, in order. -/
private def Reader.feedAt (cap : Nat) (bytes : ByteArray) (r : Reader) (start i : Nat)
    (lines : Array HostLine) : Reader × Array HostLine :=
  if h : i < bytes.size then
    if bytes[i] = 10 then
      Reader.feedAt cap bytes {} (i + 1) (i + 1) (lines.push (r.add cap bytes start i).ended)
    else Reader.feedAt cap bytes r start (i + 1) lines
  else (r.add cap bytes start bytes.size, lines)
termination_by bytes.size - i

/-- **What a reader of lines up to `cap` reads of a chunk**: the line it is reading after it, and
the lines the chunk ends, in order, each up to its newline, a line of at most `cap` bytes as its
bytes and a longer one as overlong. -/
private def Reader.feed (cap : Nat) (r : Reader) (bytes : ByteArray) : Reader × Array HostLine :=
  Reader.feedAt cap bytes r 0 0 #[]

/-- **Whether a message an attach client sends is a control `serve`'s step forwarded**, which the
bridge of `serve`'s attach or table writes as the step forwarded it (`Remote.forwarded`), taking the
oldest kind the step gave of what it forwarded (`Linger.App.Remote.Asks`): a key, a size or key
events; any other message is the client's own. -/
def Remote.isControl : Session.Wire.Msg → Bool
  | .input _ | .resize .. | .keys _ => true
  | _ => false

/-- Whether a control a bridge forwards carries keys, whose answer a host's `serve` before
`Serve.Remote.keyCountBuild` gives whatever its session's daemon dropped
(`Serve.Remote.keysUncounted`): a key or key events. -/
def Remote.carriesKeys : Session.Wire.Msg → Bool
  | .input _ | .keys _ => true
  | _ => false

/-- What linger does as a remote host's client, the bundle `one_request`, `dead_links_found`,
`older_hosts` and `subscriptions_exact` state: each field is the function of its name, which the
pure code calls by that name and the `WorldCode` modules through the bundle, each writer of the
lines linger writes a host's `serve` with ExactJSON's `Value.render`, and those of keys with
`Remote.keys`, and a host's lines read up to `hostLineCap`, from a reader that holds nothing
(`Reader.feed`). -/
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
  refusing := Remote.refusing
  sendUncounted := Remote.sendUncounted
  keysUncounted := Remote.keysUncounted
  handshake := Remote.handshake ExactJSON.Value.render
  request := Remote.request ExactJSON.Value.render
  lines := Remote.lines ExactJSON.Value.render
  up := Remote.up ExactJSON.Value.render Remote.keys
  noted := Remote.noted ExactJSON.Value.render Remote.keys
  forwarded := Remote.forwarded ExactJSON.Value.render Remote.keys
  leave := Remote.leave ExactJSON.Value.render
  tabling := Remote.tabling ExactJSON.Value.render
  H := Reader
  hostStart := {}
  hostFeed := Reader.feed hostLineCap

end Linger.App.Serve
