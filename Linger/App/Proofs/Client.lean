module

import all Linger.App.CoreCode.Client
import Linger.App.CoreCode.Capture
import Linger.App.CoreCode.Handover
import Linger.App.CoreCode.Kill
import Linger.App.CoreCode.Named
import Linger.App.CoreSpec.Patience
import Linger.App.CoreCode.Recovery
import Linger.App.CoreCode.Send
import Linger.App.CoreCode.Wait

namespace Linger.App

@[simp]
theorem client_heldNameMs : client.heldNameMs = Wait.heldNameMs := rfl

@[simp]
theorem client_wait : client.wait = Wait.decide Wait.heldNameMs := rfl

@[simp]
theorem client_kill : client.kill = Kill.decide := rfl

@[simp]
theorem client_killHears : client.killHears = Kill.hears := rfl

@[simp]
theorem client_killSays : client.killSays = Kill.says := rfl

@[simp]
theorem client_named : client.named = Named.decide := rfl

@[simp]
theorem client_kept : client.kept = Kept.of := rfl

@[simp]
theorem client_discard : client.discard = Kill.discard := rfl

@[simp]
theorem client_recover : client.recover = Recovery.decide := rfl

@[simp]
theorem client_visit : client.visit = Recovery.visit := rfl

@[simp]
theorem client_starts : client.starts = Recovery.starts := rfl

@[simp]
theorem client_capture : client.capture = Capture.plan := rfl

@[simp]
theorem client_phases : client.phases = Capture.phases := rfl

@[simp]
theorem client_shows : client.shows = Capture.shows := rfl

@[simp]
theorem client_unloaded : client.unloaded = Recovery.says := rfl

@[simp]
theorem client_unresolved : client.unresolved = Recovery.unresolved := rfl

@[simp]
theorem client_handover : client.handover = Handover.plan := rfl

@[simp]
theorem client_reach : client.reach = Handover.Reach.of := rfl

@[simp]
theorem client_refusal : client.refusal = Handover.Refusal.says := rfl

@[simp]
theorem client_send : client.send = Send.decide := rfl

@[simp]
theorem client_sendSays : client.sendSays = Send.says := rfl

@[simp]
theorem client_waitingSays : client.waitingSays = Connect.says := rfl

@[simp]
theorem client_attachFound : client.attachFound = Attach.found := rfl

@[simp]
theorem client_unsentSays : client.unsentSays = Attach.says := rfl

@[simp]
theorem client_summaryMs : client.summaryMs = Patience.summaryMs := rfl

@[simp]
theorem client_startWaitMs : client.startWaitMs = Patience.startWaitMs := rfl

@[simp]
theorem client_socketWaitCapMs : client.socketWaitCapMs = Patience.socketWaitCapMs := rfl

@[simp]
theorem client_takenWaitMs : client.takenWaitMs = Patience.takenWaitMs := rfl

@[simp]
theorem client_upgradeWaitMs : client.upgradeWaitMs = Patience.upgradeWaitMs := rfl

end Linger.App
