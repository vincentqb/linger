module

public import Linger.App.CoreSpec
import Linger.App.CoreCode.Serve

public section

/-! # Linger.App.Serve.remote — what linger does as a remote host's client, one bundle

What linger does as the client of a remote host's `serve`, as the headlines state it: how it writes
a remote call (`Remote.call`), reads what the host wrote and its command's exit status
(`Remote.heard`), finds and says what the host answered (`Remote.found`, `Remote.said`) and makes
the host's rows of the records it listed (`Remote.rows`), how it relays the host's attach
(`Remote.relay`) and writes the keys typed into it (`Remote.keys`), what it takes of the host's
table (`Remote.tableRelay`), on which hosts it opens no writable attach or table
(`Remote.refusing`), of which hosts it takes the answers of a send and of a control's keys as no
confirmation (`Remote.sendUncounted`, `Remote.keysUncounted`), and the lines it writes the host's
`serve`, the spec's, each written by ExactJSON's `Value.render`: its handshake
(`Remote.handshake`), a request's line (`Remote.request`), a call's lines (`Remote.lines`), an
attach's, a table's and a forwarded control's lines (`Remote.up`, `Remote.noted`,
`Remote.forwarded`), its leaving (`Remote.leave`) and a table's request (`Remote.tabling`). What it
takes of the host's table is private to this module, so that the program reaches it only through
the bundle. -/

namespace Linger.App.Serve

/-- **What linger takes of a line the host's `serve` wrote** for the table `id`, whose subscriber
holds `grid`: an update of the table, the notification `session/table/changed` naming it
(`notification?`), is a frame, which it applies to the grid by serve-table 1's rule
(`Table.Grid.apply`), giving the grid its subscriber then holds, and, when the update carries
`closed`, the message that ends the attach as the host's table ended (`Remote.ending`); a frame
serve-table 1 does not admit (`Table.Frame.read?`) ends it as a lost connection does
(`Remote.unadmitted`); and any other line is relayed as an attach's (`Remote.relay`), the answer of
the table's request, when it is no `done`, a refusal that says what the host said. -/
private def Remote.tableRelay (id : Id) (grid : Option Table.Grid) (message : ExactJSON.Value) :
    Option Table.Grid × List Linger.Session.Wire.Msg :=
  match notification? message with
  | some ("session/table/changed", params) =>
    if (member? "subscription" params).bind ExactJSON.RPC.RequestId.of? = some id then
      match Table.Frame.read? params with
      | some frame =>
        (some (Table.Grid.apply grid frame),
          match member? "closed" params with
          | some closed => [Remote.ending closed]
          | none => [])
      | none => (none, [.err Remote.unadmitted])
    else (none, [])
  | _ => (none, Remote.relay id message)

/-- What linger does as a remote host's client, the bundle `one_request`, `older_hosts` and
`subscriptions_exact` state: each field is the function of its name, which the pure code calls by
that name and the `WorldCode` modules through the bundle, each writer of the lines linger writes a
host's `serve` with ExactJSON's `Value.render`, and those of keys with `Remote.keys`. -/
def remote : RemoteClient where
  call := Remote.call
  heard := Remote.heard
  found := Remote.found
  said := Remote.said
  rows := Remote.rows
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

end Linger.App.Serve
