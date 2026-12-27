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

/-! # linger's client

Each field of what linger's commands decide as a daemon answers them, `Linger.App.client`, is the
function of its name, by which simp reads the bundle in the proofs of the headlines that state it.
-/

namespace Linger.App

/-- linger's commands look at a held name for `Wait.heldNameMs`. -/
@[simp]
theorem client_heldNameMs : client.heldNameMs = Wait.heldNameMs := rfl

/-- linger's `wait` does after a look what `Wait.decide` does with `Wait.heldNameMs`. -/
@[simp]
theorem client_wait : client.wait = Wait.decide Wait.heldNameMs := rfl

/-- linger's `kill` does after a look what `Kill.decide` does. -/
@[simp]
theorem client_kill : client.kill = Kill.decide := rfl

/-- linger's `kill` hears in an ending its session's daemon tells what `Kill.hears` does. -/
@[simp]
theorem client_killHears : client.killHears = Kill.hears := rfl

/-- linger's `kill` says of a look what `Kill.says` does. -/
@[simp]
theorem client_killSays : client.killSays = Kill.says := rfl

/-- linger's `ls NAME` does with what it found of a local name what `Named.decide` does. -/
@[simp]
theorem client_named : client.named = Named.decide := rfl

/-- linger's commands read what a name no daemon answers for keeps as `Kept.of` does. -/
@[simp]
theorem client_kept : client.kept = Kept.of := rfl

/-- linger's `kill` discards of a name no daemon answers for what `Kill.discard` says. -/
@[simp]
theorem client_discard : client.discard = Kill.discard := rfl

/-- linger's commands do with a name no live session holds what `Recovery.decide` does. -/
@[simp]
theorem client_recover : client.recover = Recovery.decide := rfl

/-- linger's attach does with a saved session what `Recovery.visit` does. -/
@[simp]
theorem client_visit : client.visit = Recovery.visit := rfl

/-- linger's attach begins a daemon at a look that found no session as `Recovery.starts` does. -/
@[simp]
theorem client_starts : client.starts = Recovery.starts := rfl

/-- linger's capture of a saved session takes the steps of `Capture.plan`. -/
@[simp]
theorem client_capture : client.capture = Capture.plan := rfl

/-- linger's shell runs a plan's steps in the phases of `Capture.phases`. -/
@[simp]
theorem client_phases : client.phases = Capture.phases := rfl

/-- linger's capture of a name no live session holds shows what `Capture.shows` decides. -/
@[simp]
theorem client_shows : client.shows = Capture.shows := rfl

/-- linger's commands say what they found of a checkpoint or a final screen they could not load as
`Recovery.says` does. -/
@[simp]
theorem client_unloaded : client.unloaded = Recovery.says := rfl

/-- linger's commands answer and say what `Recovery.unresolved` does of a name a read of the names
directory tells nothing of. -/
@[simp]
theorem client_unresolved : client.unresolved = Recovery.unresolved := rfl

/-- linger's commands do with the session's daemon what `Handover.plan` does. -/
@[simp]
theorem client_handover : client.handover = Handover.plan := rfl

/-- linger's commands reach the session's daemon as `Handover.Reach.of` says. -/
@[simp]
theorem client_reach : client.reach = Handover.Reach.of := rfl

/-- linger's commands say why they refuse a daemon as `Handover.Refusal.says` does. -/
@[simp]
theorem client_refusal : client.refusal = Handover.Refusal.says := rfl

/-- linger's commands run the image that started a session's daemon in their place, once neither
a handover nor a takeover reached it, as `Handover.runsImage` decides. -/
@[simp]
theorem client_runsImage : client.runsImage = Handover.runsImage := rfl

/-- linger's `send` answers of what it heard what `Send.decide` does. -/
@[simp]
theorem client_send : client.send = Send.decide := rfl

/-- linger's `send` says of what it heard what `Send.says` does. -/
@[simp]
theorem client_sendSays : client.sendSays = Send.says := rfl

/-- linger's commands say as they wait for their session's daemon what `Connect.says` does. -/
@[simp]
theorem client_waitingSays : client.waitingSays = Connect.says := rfl

/-- linger's attach says of what it typed that its daemon did not take what `Attach.says` does. -/
@[simp]
theorem client_unsentSays : client.unsentSays = Attach.says := rfl

/-- linger's `ls --summary` waits for its daemons `Patience.summaryMs`. -/
@[simp]
theorem client_summaryMs : client.summaryMs = Patience.summaryMs := rfl

/-- linger's `start` and `resume` wait for their daemon's report at most `Patience.startWaitMs`
before they take the request's ticket. -/
@[simp]
theorem client_startWaitMs : client.startWaitMs = Patience.startWaitMs := rfl

/-- linger's attach waits for the socket or the report of a daemon it spawned at most
`Patience.socketWaitCapMs` before it takes the request's ticket. -/
@[simp]
theorem client_socketWaitCapMs : client.socketWaitCapMs = Patience.socketWaitCapMs := rfl

/-- linger's `start`, `resume` and attach wait at most `Patience.takenWaitMs` more for a daemon that
took their request to say whether the program started. -/
@[simp]
theorem client_takenWaitMs : client.takenWaitMs = Patience.takenWaitMs := rfl

/-- A linger command that hands its daemon over waits for the daemon's answer
`Patience.upgradeWaitMs`. -/
@[simp]
theorem client_upgradeWaitMs : client.upgradeWaitMs = Patience.upgradeWaitMs := rfl

end Linger.App
