module

import all Linger.App.CoreCode.RemoteClient
import Linger.App.CoreCode.Serve

namespace Linger.App.Serve

@[simp]
theorem remote_call : remote.call = Remote.call := rfl

@[simp]
theorem remote_heard : remote.heard = Remote.heard := rfl

@[simp]
theorem remote_found : remote.found = Remote.found := rfl

@[simp]
theorem remote_said : remote.said = Remote.said := rfl

@[simp]
theorem remote_rows : remote.rows = Remote.rows := rfl

@[simp]
theorem remote_unheard : remote.unheard = Remote.unheard := rfl

@[simp]
theorem remote_listing : remote.listing = Remote.listing := rfl

@[simp]
theorem remote_answerMs : remote.answerMs = Remote.answerMs := rfl

@[simp]
theorem remote_overdue : remote.overdue = Remote.overdue := rfl

@[simp]
theorem remote_overdueSays : remote.overdueSays = Remote.overdueSays := rfl

@[simp]
theorem remote_deadMs : remote.deadMs = Remote.deadMs := rfl

@[simp]
theorem remote_deadSays : remote.deadSays = Remote.deadSays := rfl

@[simp]
theorem remote_relay : remote.relay = Remote.relay := rfl

@[simp]
theorem remote_tableRelay : remote.tableRelay = Remote.tableRelay := rfl

@[simp]
theorem remote_keys : remote.keys = Remote.keys := rfl

@[simp]
theorem remote_handshake : remote.handshake = Remote.handshake ExactJSON.Value.render := rfl

@[simp]
theorem remote_request : remote.request = Remote.request ExactJSON.Value.render := rfl

@[simp]
theorem remote_lines : remote.lines = Remote.lines ExactJSON.Value.render := rfl

@[simp]
theorem remote_up : remote.up = Remote.up ExactJSON.Value.render := rfl

@[simp]
theorem remote_noted : remote.noted = Remote.noted ExactJSON.Value.render := rfl

@[simp]
theorem remote_forwarded :
    remote.forwarded = Remote.forwarded ExactJSON.Value.render Remote.keys := rfl

@[simp]
theorem remote_leave : remote.leave = Remote.leave ExactJSON.Value.render := rfl

@[simp]
theorem remote_tabling : remote.tabling = Remote.tabling ExactJSON.Value.render := rfl

end Linger.App.Serve
