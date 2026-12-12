module

import all Linger.App.CoreCode.RemoteClient
import Linger.App.CoreCode.Serve

/-! # What linger does as a remote host's client

Each field of what linger does as a remote host's client, `Linger.App.Serve.remote`, is the
function of its name, by which simp and the proofs of the headlines that state it read the bundle.
-/

namespace Linger.App.Serve

/-- linger writes a remote call as `Remote.call` writes it. -/
@[simp]
theorem remote_call : remote.call = Remote.call := rfl

/-- linger reads what a host's `serve` wrote and its exit status as `Remote.heard` reads them. -/
@[simp]
theorem remote_heard : remote.heard = Remote.heard := rfl

/-- linger finds of a host's answer what `Remote.found` finds. -/
@[simp]
theorem remote_found : remote.found = Remote.found := rfl

/-- linger says of what a host said the lines `Remote.said` gives. -/
@[simp]
theorem remote_said : remote.said = Remote.said := rfl

/-- linger makes a host's rows as `Remote.rows` makes them. -/
@[simp]
theorem remote_rows : remote.rows = Remote.rows := rfl

/-- linger relays a host's attach as `Remote.relay` relays it. -/
@[simp]
theorem remote_relay : remote.relay = Remote.relay := rfl

/-- linger writes the keys typed into a remote attach as `Remote.keys` writes them. -/
@[simp]
theorem remote_keys : remote.keys = Remote.keys := rfl

/-- linger refuses an attach or a table on the hosts `Remote.refusing` names. -/
@[simp]
theorem remote_refusing : remote.refusing = Remote.refusing := rfl

/-- linger takes a send's answer as no confirmation of the hosts `Remote.sendUncounted` names. -/
@[simp]
theorem remote_sendUncounted : remote.sendUncounted = Remote.sendUncounted := rfl

/-- linger takes the answers of a control's keys as no confirmation of the hosts
`Remote.keysUncounted` names. -/
@[simp]
theorem remote_keysUncounted : remote.keysUncounted = Remote.keysUncounted := rfl

end Linger.App.Serve
