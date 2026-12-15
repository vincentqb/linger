module

public import Os.CoreSpec

public section

/-! # Linger.App.Patience — how long linger's commands wait for a daemon

A command that waits for a daemon waits as long as this module states, never less than the hang
bound, `Os.hangMs`, before it gives up on it, since a loaded host slows a daemon's answer and never
changes it, and `patient` holds linger's client to each of these waits: `ls --summary` asks the
daemons it counts all together and waits for them `summaryMs`; `start` and `resume` wait for their
daemon's report at most `startWaitMs`, and an attach for the socket or the report of a daemon it
spawned at most `socketWaitCapMs`, and past either a command waits on only while a daemon that took
its request lives, until that daemon reports or ends; and a command that hands its daemon over,
before it speaks the session's wire to it, waits in silence for the daemon's answer
`upgradeWaitMs`, as long as one that begins a daemon to take its session over waits for that daemon
to serve it or give up. -/

namespace Linger.App.Patience

/-- How long `ls --summary` waits for the daemons it asks, all of them together, before it counts
what they answered: the hang bound, since a summary counts attention and has no unknown count to
show for a daemon that did not answer. -/
@[expose]
def summaryMs : Nat := Os.hangMs

/-- The longest `start` and `resume` wait for their daemon's report: thirty seconds, since the
daemon reports once its program has started, which a loaded host slows. Past it, the command waits
on only while a daemon that took its request lives, until that daemon reports or ends. -/
@[expose]
def startWaitMs : Nat := 30000

/-- The longest an attach waits for the socket or the report of a daemon it spawned: thirty
seconds. Past it, the attach waits on only while a daemon that took its request lives, until that
daemon reports, answers on the socket or ends. -/
@[expose]
def socketWaitCapMs : Nat := 30000

/-- How long a command that hands its daemon over, an attach in either mode, a send or a rename,
waits in silence for the daemon's answer to the upgrade it asks for: a minute, for the daemon's
probes of the new binary, its saves and the new image's start, which a loaded host slows; and how
long one that begins a daemon to take its session over from a daemon that hands nothing over waits
for that daemon to serve the session or give up, through checks, waits and a stop each bounded by
the hang bound. -/
@[expose]
def upgradeWaitMs : Nat := 60000

end Linger.App.Patience
