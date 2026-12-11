module

public import Os.CoreSpec

public section

/-! # Linger.App.Patience — how long linger's commands wait for a daemon

A command that waits for a daemon gives it at least the hang bound, `Os.hangMs`, before it gives
up on it, since a loaded host slows a daemon's answer and never changes it (`patient`):
`ls --summary` asks the daemons it counts all together and waits for them `summaryMs`; `start`
waits for its daemon's report `startWaitMs`, and for the socket of a daemon it spawned at most
`socketWaitCapMs`; and `upgrade`, and an attach that hands its daemon over, wait in silence for
the daemon's answer `upgradeWaitMs`. -/

namespace Linger.App.Patience

/-- How long `ls --summary` waits for the daemons it asks, all of them together, before it counts
what they answered: the hang bound, since a summary counts attention and has no unknown count to
show for a daemon that did not answer. -/
@[expose]
def summaryMs : Nat := Os.hangMs

/-- How long `start` waits for its daemon's report: thirty seconds, since the daemon reports once
its program has started, which a loaded host slows. -/
@[expose]
def startWaitMs : Nat := 30000

/-- The longest a command waits for the socket of a daemon it spawned, while that daemon lives:
thirty seconds. -/
@[expose]
def socketWaitCapMs : Nat := 30000

/-- How long `upgrade`, and an attach that hands its daemon over, wait in silence for the daemon's
answer: a minute, for its probes of the new binary, its saves and the new image's start, which a
loaded host slows. -/
@[expose]
def upgradeWaitMs : Nat := 60000

end Linger.App.Patience
