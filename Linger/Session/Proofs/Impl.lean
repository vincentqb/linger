module

public import Linger.Session.CoreCode.Machine

/-! # linger's session machine, field by field

Each field of linger's session machine, `Linger.Session.impl`, is the function of its name, by
which simp and the proofs of the headlines that state it read the bundle. -/

public section

namespace Linger.Session

/-- linger's session machine runs linger's session states. -/
theorem impl_State : impl.State = State := rfl

/-- linger's session machine boots as `State.boot` does. -/
@[simp]
theorem impl_boot : impl.boot = State.boot := rfl

/-- linger's session machine loads a handoff as `Handoff.load` does. -/
@[simp]
theorem impl_load : impl.load = Handoff.load := rfl

/-- linger's session machine steps as `step` does. -/
@[simp]
theorem impl_step : impl.step = step := rfl

/-- linger's session machine finds a connection as `State.client?` does. -/
@[simp]
theorem impl_client? : impl.client? = State.client? := rfl

/-- What linger's session machine shows of its connections is `State.peers`'s. -/
@[simp]
theorem impl_peers : impl.peers = State.peers := rfl

/-- linger's session machine lets go of the text of a paste its connections hold as
`State.unheld` does. -/
@[simp]
theorem impl_unheld : impl.unheld = State.unheld := rfl

/-- What a checkpoint of linger's session machine saves is `snapshot`'s. -/
@[simp]
theorem impl_snapshot : impl.snapshot = snapshot := rfl

/-- linger's session machine's scanner is `State.scanner`'s. -/
@[simp]
theorem impl_scan : impl.scan = State.scanner := rfl

/-- linger's session machine's status is `State.seen`'s. -/
@[simp]
theorem impl_status : impl.status = State.seen := rfl

/-- What linger's session machine's owners told it is `State.owned`'s. -/
@[simp]
theorem impl_owned : impl.owned = State.owned := rfl

/-- What linger's session machine tells of its saves is `State.saves`'s. -/
@[simp]
theorem impl_saves : impl.saves = State.saves := rfl

/-- linger's session machine asks the tick `State.nextTick` asks. -/
@[simp]
theorem impl_wake : impl.wake = State.nextTick := rfl

/-- linger's session machine's record, which its `info` answer lists, is `infoFields`'s. -/
@[simp]
theorem impl_record : impl.record = infoFields := rfl

/-- The metadata linger's session machine holds is `State.metadata`'s. -/
@[simp]
theorem impl_metadata : impl.metadata = State.metadata := rfl

/-- linger's session machine's `info` answer carries the text `infoText` gives. -/
@[simp]
theorem impl_infoText : impl.infoText = infoText := rfl

/-- linger's session machine records a program's outcome as `outcomeFields` does. -/
@[simp]
theorem impl_outcomeFields : impl.outcomeFields = outcomeFields := rfl

/-- linger's session machine records a session's ending as `endingFields` does. -/
@[simp]
theorem impl_endingFields : impl.endingFields = endingFields := rfl

/-- linger's session machine boots from the terminal `bootVt` gives. -/
@[simp]
theorem impl_bootVt : impl.bootVt = bootVt := rfl

/-- linger's session machine saves a handoff as `Handoff.save` does. -/
@[simp]
theorem impl_save : impl.save = Handoff.save := rfl

/-- linger's session machine packs a session as `Handoff.pack` does. -/
@[simp]
theorem impl_pack : impl.pack = Handoff.pack := rfl

/-- linger's session machine unpacks one as `Handoff.unpack` does. -/
@[simp]
theorem impl_unpack : impl.unpack = Handoff.unpack := rfl

end Linger.Session
