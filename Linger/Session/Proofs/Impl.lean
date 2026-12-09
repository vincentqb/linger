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

/-- linger's session machine's terminal is `State.terminal`'s. -/
@[simp]
theorem impl_terminal : impl.terminal = State.terminal := rfl

/-- linger's session machine's connections are `State.roster`'s. -/
@[simp]
theorem impl_roster : impl.roster = State.roster := rfl

/-- linger's session machine's record fields are `State.fieldList`'s. -/
@[simp]
theorem impl_fieldList : impl.fieldList = State.fieldList := rfl

/-- linger's session machine's scanner is `State.scanner`'s. -/
@[simp]
theorem impl_scan : impl.scan = State.scanner := rfl

/-- linger's session machine's status is `State.seen`'s. -/
@[simp]
theorem impl_status : impl.status = State.seen := rfl

/-- What linger's session machine's owners told it is `State.owned`'s. -/
@[simp]
theorem impl_owned : impl.owned = State.owned := rfl

/-- linger's session machine asks the tick `State.nextTick` asks. -/
@[simp]
theorem impl_wake : impl.wake = State.nextTick := rfl

/-- linger's session machine's `info` answer carries the text `infoText` gives. -/
@[simp]
theorem impl_infoText : impl.infoText = infoText := rfl

/-- linger's session machine's `info` answer lists the fields `infoFields` gives. -/
@[simp]
theorem impl_infoFields : impl.infoFields = infoFields := rfl

/-- linger's session machine records a program's outcome as `outcomeFields` does. -/
@[simp]
theorem impl_outcomeFields : impl.outcomeFields = outcomeFields := rfl

/-- linger's session machine records a session's ending as `endingFields` does. -/
@[simp]
theorem impl_endingFields : impl.endingFields = endingFields := rfl

/-- linger's session machine boots from the terminal `bootVt` gives. -/
@[simp]
theorem impl_bootVt : impl.bootVt = bootVt := rfl

/-- linger's session machine writes a handoff as `Handoff.encode` does. -/
@[simp]
theorem impl_encode : impl.encode = Handoff.encode := rfl

/-- linger's session machine reads a handoff as `Handoff.decode` does. -/
@[simp]
theorem impl_decode : impl.decode = Handoff.decode := rfl

/-- linger's session machine saves a handoff as `Handoff.save` does. -/
@[simp]
theorem impl_save : impl.save = Handoff.save := rfl

end Linger.Session
