module

public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Handoff

public section

/-! # Linger.Session.impl — the session machine, one bundle

What a session's daemon runs, as the headlines state it (`Linger.Session.Machine`): the session's
state and how it boots (`State.boot`), loads a handoff (`Handoff.load`) and steps (`step`); what the
protocol shows of its connections (`State.peers`) and the state with no text of a paste held
(`State.unheld`); what a checkpoint of it saves (`snapshot`); its scanner (`State.scanner`), its
status (`State.seen`), what its owners told it (`State.owned`), what it tells of its saves
(`State.saves`) and the tick it asks for (`State.nextTick`); what its `info` answer lists, the
metadata that begins it and the text it carries (`infoFields`, `State.metadata`, `infoText`); the
record fields a program's outcome and a session's ending give (`outcomeFields`, `endingFields`); the
terminal a boot starts from (`bootVt`); and how a state's handoff is saved (`Handoff.save`), and
both as byte arrays (`Handoff.pack`, `Handoff.unpack`). -/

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
  peers := State.peers
  unheld := State.unheld
  snapshot := snapshot
  scan := State.scanner
  status := State.seen
  owned := State.owned
  saves := State.saves
  wake := State.nextTick
  record := infoFields
  metadata := State.metadata
  infoText := infoText
  outcomeFields := outcomeFields
  endingFields := endingFields
  bootVt := bootVt
  save := Handoff.save
  pack := Handoff.pack
  unpack := Handoff.unpack

end Linger.Session
