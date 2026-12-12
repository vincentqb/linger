module

public import Linger.App.CoreSpec
import Linger.App.CoreCode.Serve

public section

/-! # Linger.App.Serve.remote — what linger does as a remote host's client, one bundle

What linger does as the client of a remote host's `serve`, as the headlines state it: how it writes
a remote call (`Remote.call`), reads what the host wrote and its command's exit status
(`Remote.heard`), finds and says what the host answered (`Remote.found`, `Remote.said`) and makes
the host's rows of the records it listed (`Remote.rows`), how it relays the host's attach
(`Remote.relay`) and writes the keys typed into it (`Remote.keys`), on which hosts it opens no
writable attach or table (`Remote.refusing`), and of which hosts it takes the answers of a send
and of a control's keys as no confirmation (`Remote.sendUncounted`, `Remote.keysUncounted`). -/

namespace Linger.App.Serve

/-- What linger does as a remote host's client, the bundle `one_request` and `subscriptions_exact`
state: each field is the function of its name, which the pure code calls by that name and the
`WorldCode` modules through the bundle. -/
def remote : RemoteClient where
  call := Remote.call
  heard := Remote.heard
  found := Remote.found
  said := Remote.said
  rows := Remote.rows
  relay := Remote.relay
  keys := Remote.keys
  refusing := Remote.refusing
  sendUncounted := Remote.sendUncounted
  keysUncounted := Remote.keysUncounted

end Linger.App.Serve
