module

public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Handoff

public section

/-! # Linger.Session.impl — the session machine, one bundle

What a session's daemon runs, as the headlines state it (`Linger.Session.Machine`): the session's
state and how it boots (`State.boot`), loads a handoff (`Handoff.load`) and steps (`step`); what a
state holds of its connections (`State.client?`, `State.roster`), its terminal
(`State.terminal`), its record fields (`State.fieldList`), its scanner (`State.scanner`), its
status (`State.seen`), what its owners told it (`State.owned`) and the tick it asks for
(`State.nextTick`); what its `info` answer says (`infoText`, `infoFields`); the record fields a
program's outcome and a session's ending give (`outcomeFields`, `endingFields`); the terminal a
boot starts from (`bootVt`); and how a handoff of a state is written, read and saved
(`Handoff.encode`, `Handoff.decode`, `Handoff.save`). -/

namespace Linger.Session

/-- **linger's session machine**, the bundle the headlines over a session's states state: each
field is the function of its name, which the pure code calls by that name and the `WorldCode`
modules through the bundle. -/
@[expose]
def impl : Machine Terminal.Vt.Vt Terminal.Replay.Plan where
  State := State
  boot := State.boot
  load := Handoff.load
  step := step
  client? := State.client?
  terminal := State.terminal
  roster := State.roster
  fieldList := State.fieldList
  scan := State.scanner
  status := State.seen
  owned := State.owned
  wake := State.nextTick
  infoText := infoText
  infoFields := infoFields
  outcomeFields := outcomeFields
  endingFields := endingFields
  bootVt := bootVt
  encode := Handoff.encode
  decode := Handoff.decode
  save := Handoff.save

end Linger.Session
