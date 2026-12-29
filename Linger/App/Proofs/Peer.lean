module

import Linger.App.CoreCode.Peer

namespace Linger.App.Serve

theorem peer_State : peer.State = Table.Peer.State := rfl

@[simp]
theorem peer_start : peer.start = Table.Peer.start := rfl

@[simp]
theorem peer_readOnly : peer.readOnly = Table.Peer.State.readOnly := rfl

@[simp]
theorem peer_version : peer.version = Table.Peer.State.version := rfl

@[simp]
theorem peer_ended : peer.ended = Table.Peer.State.ended := rfl

@[simp]
theorem peer_reader : peer.reader = Table.Peer.Control.reader := rfl

@[simp]
theorem peer_step : peer.step = Table.Peer.step := rfl

end Linger.App.Serve
