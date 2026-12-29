module

public import Linger.App.CoreSpec.Commands
public import Terminal.CoreCode.Vt
import Linger.App.CoreCode.Capture
import Linger.App.CoreCode.Handover
import Linger.App.CoreCode.Kill
import Linger.App.CoreCode.Named
import Linger.App.CoreSpec.Patience
import Linger.App.CoreCode.Recovery
import Linger.App.CoreCode.Send
import Linger.App.CoreCode.Wait

public section

namespace Linger.App

def client : Client.Policy Terminal.Vt.Vt where
  heldNameMs := Wait.heldNameMs
  wait := Wait.decide Wait.heldNameMs
  kill := Kill.decide
  killHears := Kill.hears
  killSays := Kill.says
  named := Named.decide
  kept := Kept.of
  discard := Kill.discard
  recover := Recovery.decide
  visit := Recovery.visit
  starts := Recovery.starts
  capture := Capture.plan
  phases := Capture.phases
  shows := Capture.shows
  unloaded := Recovery.says
  unresolved := Recovery.unresolved
  handover := Handover.plan
  reach := Handover.Reach.of
  refusal := Handover.Refusal.says
  send := Send.decide
  sendSays := Send.says
  waitingSays := Connect.says
  attachFound := Attach.found
  unsentSays := Attach.says
  summaryMs := Patience.summaryMs
  startWaitMs := Patience.startWaitMs
  socketWaitCapMs := Patience.socketWaitCapMs
  takenWaitMs := Patience.takenWaitMs
  upgradeWaitMs := Patience.upgradeWaitMs

end Linger.App
