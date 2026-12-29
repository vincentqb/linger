module

public import Linger.Session.CoreCode.Machine

public section

namespace Linger.Session

theorem impl_State : impl.State = State := rfl

@[simp]
theorem impl_boot : impl.boot = State.boot := rfl

@[simp]
theorem impl_load : impl.load = Handoff.load := rfl

@[simp]
theorem impl_step : impl.step = step := rfl

@[simp]
theorem impl_client? : impl.client? = State.client? := rfl

@[simp]
theorem impl_peers : impl.peers = State.peers := rfl

@[simp]
theorem impl_snapshot : impl.snapshot = snapshot := rfl

@[simp]
theorem impl_scan : impl.scan = State.scanner := rfl

@[simp]
theorem impl_status : impl.status = State.seen := rfl

@[simp]
theorem impl_owned : impl.owned = State.owned := rfl

@[simp]
theorem impl_saves : impl.saves = State.saves := rfl

@[simp]
theorem impl_wake : impl.wake = State.nextTick := rfl

@[simp]
theorem impl_record : impl.record = infoFields := rfl

@[simp]
theorem impl_metadata : impl.metadata = State.metadata := rfl

@[simp]
theorem impl_infoText : impl.infoText = infoText := rfl

@[simp]
theorem impl_outcomeFields : impl.outcomeFields = outcomeFields := rfl

@[simp]
theorem impl_endingFields : impl.endingFields = endingFields := rfl

@[simp]
theorem impl_bootVt : impl.bootVt = bootVt := rfl

@[simp]
theorem impl_save : impl.save = Handoff.save := rfl

@[simp]
theorem impl_pack : impl.pack = Handoff.pack := rfl

@[simp]
theorem impl_unpack : impl.unpack = Handoff.unpack := rfl

end Linger.Session
