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

/-- linger says of a host that gave no answer it reads the lines `Remote.unheard` gives. -/
@[simp]
theorem remote_unheard : remote.unheard = Remote.unheard := rfl

/-- `ls -r` lists of its hosts what `Remote.listing` lists, and finds what it finds. -/
@[simp]
theorem remote_listing : remote.listing = Remote.listing := rfl

/-- linger waits for a host's answer to a call of each method as long as `Remote.answerMs` says. -/
@[simp]
theorem remote_answerMs : remote.answerMs = Remote.answerMs := rfl

/-- linger finds of a host that gave no answer in time what `Remote.overdue` finds. -/
@[simp]
theorem remote_overdue : remote.overdue = Remote.overdue := rfl

/-- linger says of a host that gave no answer in time the lines `Remote.overdueSays` gives. -/
@[simp]
theorem remote_overdueSays : remote.overdueSays = Remote.overdueSays := rfl

/-- linger waits for a host that notices its call to write something as long as `Remote.deadMs`
says. -/
@[simp]
theorem remote_deadMs : remote.deadMs = Remote.deadMs := rfl

/-- linger says of a host whose link it found dead the lines `Remote.deadSays` gives. -/
@[simp]
theorem remote_deadSays : remote.deadSays = Remote.deadSays := rfl

/-- linger relays a host's attach as `Remote.relay` relays it. -/
@[simp]
theorem remote_relay : remote.relay = Remote.relay := rfl

/-- linger takes of a host's table what `Remote.tableRelay` takes. -/
@[simp]
theorem remote_tableRelay : remote.tableRelay = Remote.tableRelay := rfl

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

/-- linger writes a host's `serve` the handshake `Remote.handshake` writes, with `Value.render`. -/
@[simp]
theorem remote_handshake : remote.handshake = Remote.handshake ExactJSON.Value.render := rfl

/-- linger writes a request's line as `Remote.request` writes it, with `Value.render`. -/
@[simp]
theorem remote_request : remote.request = Remote.request ExactJSON.Value.render := rfl

/-- linger writes a call's lines as `Remote.lines` writes them, with `Value.render`. -/
@[simp]
theorem remote_lines : remote.lines = Remote.lines ExactJSON.Value.render := rfl

/-- linger writes an attach's lines as `Remote.up` writes them, with `Value.render` and the keys
`Remote.keys` writes. -/
@[simp]
theorem remote_up : remote.up = Remote.up ExactJSON.Value.render Remote.keys := rfl

/-- linger writes a table's keys and size as `Remote.noted` writes them, with `Value.render` and
the keys `Remote.keys` writes. -/
@[simp]
theorem remote_noted : remote.noted = Remote.noted ExactJSON.Value.render Remote.keys := rfl

/-- linger writes a forwarded control as `Remote.forwarded` writes it, with `Value.render` and the
keys `Remote.keys` writes. -/
@[simp]
theorem remote_forwarded :
    remote.forwarded = Remote.forwarded ExactJSON.Value.render Remote.keys := rfl

/-- linger writes an attach's leaving as `Remote.leave` writes it, with `Value.render`. -/
@[simp]
theorem remote_leave : remote.leave = Remote.leave ExactJSON.Value.render := rfl

/-- linger writes a table's request as `Remote.tabling` writes it, with `Value.render`. -/
@[simp]
theorem remote_tabling : remote.tabling = Remote.tabling ExactJSON.Value.render := rfl

end Linger.App.Serve
