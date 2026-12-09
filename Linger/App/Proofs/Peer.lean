module

import Linger.App.CoreCode.Peer

/-! # serve-table 1's peer

Each field of serve-table 1's peer, `Linger.App.Serve.peer`, is the function of its name, by which
simp and the proofs of the headlines that state it read the bundle.
-/

namespace Linger.App.Serve

/-- The peer's states are `Table.Peer.State`'s. -/
theorem peer_State : peer.State = Table.Peer.State := rfl

/-- The peer starts as `Table.Peer.start` starts it. -/
@[simp]
theorem peer_start : peer.start = Table.Peer.start := rfl

/-- The peer is read-only as `Table.Peer.State.readOnly` says. -/
@[simp]
theorem peer_readOnly : peer.readOnly = Table.Peer.State.readOnly := rfl

/-- The peer's last frame is the one `Table.Peer.State.version` numbers. -/
@[simp]
theorem peer_version : peer.version = Table.Peer.State.version := rfl

/-- The peer's table ended as `Table.Peer.State.ended` says. -/
@[simp]
theorem peer_ended : peer.ended = Table.Peer.State.ended := rfl

/-- The peer reads the pane's controls as `Table.Peer.Control.reader` reads them. -/
@[simp]
theorem peer_reader : peer.reader = Table.Peer.Control.reader := rfl

/-- The peer steps as `Table.Peer.step` steps. -/
@[simp]
theorem peer_step : peer.step = Table.Peer.step := rfl

end Linger.App.Serve
