module

public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Handoff

public section

namespace Linger.Session

@[expose]
def impl : Machine Terminal.Vt.Vt Terminal.Replay.Plan where
  State := State
  boot := State.boot
  load := Handoff.load
  step := step
  peers := State.peers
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
