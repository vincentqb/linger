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

/-! # Linger.App.client — what linger's commands decide as a daemon answers them, one bundle

What linger's commands decide as the daemon of a name answers them, or as no daemon does, as the
headlines state it: how long `wait` looks at a held name, what it and `kill` do after a look, what
`kill` hears in an ending its session's daemon tells and what it says of a look (`Wait`, `Kill`),
what `ls NAME` does with what it found of a local name (`Named`), what a name no daemon answers for
keeps (`Kept.of`) and what `kill` discards of it (`Kill.discard`), what a command does with a name
no live session holds, an attach with a saved session and whether an attach that found no session
begins a daemon (`Recovery`), the steps of a capture of a saved session, the phases it runs them in
and what it shows (`Capture`), what a command does with the session's daemon before it speaks to it
(`Handover.plan`), how it reaches the daemon (`Handover.Reach.of`), what it says when it refuses one
(`Handover.Refusal.says`) and whether it runs the image of a daemon it can neither hand over nor
take over (`Handover.runsImage`), what `send` answers and says of what it heard (`Send`), what a
command says as it waits for its session's daemon (`Connect.says`), and how long its commands wait
for a daemon they begin or hand over (`Patience`). -/

namespace Linger.App

/-- What linger's commands decide as a daemon answers them, the bundle `answers_true`,
`starts_once`, `bounded`, `patient`, `upgrade_continues`, `resume_restores`, `unloaded_told`,
`crash_costs_last_save`, `named_as_listed` and `kept_alike` state: each field is the function of
its name, `wait`'s given `heldNameMs`, which the pure code calls by that name and the `WorldCode`
modules through the bundle. -/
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
  runsImage := Handover.runsImage
  send := Send.decide
  sendSays := Send.says
  waitingSays := Connect.says
  unsentSays := Attach.says
  summaryMs := Patience.summaryMs
  startWaitMs := Patience.startWaitMs
  socketWaitCapMs := Patience.socketWaitCapMs
  takenWaitMs := Patience.takenWaitMs
  upgradeWaitMs := Patience.upgradeWaitMs

end Linger.App
