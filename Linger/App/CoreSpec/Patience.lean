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
its request lives, until that daemon reports or ends, and at most `takenWaitMs` more, after which it
says that it cannot tell whether the program started; `kill` and `wait` look at a name its session's
daemon holds, answering nobody, while the session ends `heldNameMs`, the longest it does and a
margin; and a command that hands its daemon over, before it speaks the session's wire to it, waits
in silence for the daemon's answer `upgradeWaitMs`, the longest path to that answer and a margin, as
long as one that begins a daemon to take its session over waits for that daemon to serve it or give
up. Each of these two holds the waits on its path and a margin, as `disk_waits_bounded` states. A
command on a `name@host` session waits for each answer it awaits of its host's `serve`
`remoteWaitMs`, longer than any of these, which `one_request` holds linger's remote client to. A
host's `serve` that has yet to answer a client and has written it nothing for `noticeMs` writes it
that it still works on its requests (`pending_noticed`), so that a `wait` on a `name@host` session,
whose answer comes when its session ends, finds a lost link once the host has written nothing for
`remoteWaitMs`, a silence that a live link, which holds a line at most `lagMs`, never reaches
(`dead_links_found`). -/

namespace Linger.App.Patience

/-- How long `ls --summary` waits for the daemons it asks, all of them together, before it counts
what they answered: the hang bound, since a summary counts attention and has no unknown count to
show for a daemon that did not answer. -/
@[expose]
def summaryMs : Nat := Os.hangMs

/-- The longest `start` and `resume` wait for their daemon's report: thirty seconds, since the
daemon reports once its program has started, which a loaded host slows. Past it, the command waits
on only while a daemon that took its request lives, until that daemon reports or ends, at most
`takenWaitMs` more. -/
@[expose]
def startWaitMs : Nat := 30000

/-- The longest an attach waits for the socket or the report of a daemon it spawned: thirty
seconds. Past it, the attach waits on only while a daemon that took its request lives, until that
daemon reports, answers on the socket or ends, at most `takenWaitMs` more. -/
@[expose]
def socketWaitCapMs : Nat := 30000

/-- How much longer than `startWaitMs`, or an attach's `socketWaitCapMs`, a command waits for a
daemon that took its request's ticket to say whether the program started: thirty seconds, for the
program's start, which a loaded host slows, since the session's first writes are over once its
daemon takes the ticket. Past it, the command says that it cannot tell whether the program started,
which that daemon alone decides, and answers that its time limit passed, so that a daemon that hangs
past its commit point, as one a signal stopped does, holds no command past both waits. -/
@[expose]
def takenWaitMs : Nat := 30000

/-- How long `kill` and `wait` look at a name its session's daemon holds while the session ends,
from when the daemon took the request or from the look that first found the name held with no daemon
answering, and every other command at a name it reads holding it: the waits of the stop sequence
(`Session.Stop.ending`), after which the daemon answers every request until the name is free, and
one reply's margin (`Session.Disk.marginMs`), and fifteen seconds more, for the daemon of an earlier
build, which answers nobody as it drains its connections and waits for its disk: forty-five seconds,
so that no command gives up on a daemon whose session is only ending (`disk_waits_bounded`). -/
@[expose]
def heldNameMs : Nat := 45000

/-- How long a command that hands its daemon over, an attach in either mode, a send or a rename,
waits in silence for the daemon's answer to the upgrade it asks for: the daemon's probes of the new
binary (`Session.Upgrade.probes`), each waiting for its answer and then for its kill's end
(`Session.probeMs`), the longest it holds the session still for its writes (`Session.Disk.stillMs`)
and one reply's margin (`Session.Disk.marginMs`): fifty-five seconds, their sum, so that the longest
path to the daemon's answer fits it with that margin (`disk_waits_bounded`); and how long one that
begins a daemon to take its session over from a daemon that hands nothing over waits for that daemon
to serve the session or give up, through checks, waits and a stop each bounded by the hang bound. -/
@[expose]
def upgradeWaitMs : Nat := 55000

/-- How long a command on a `name@host` session waits for its host's `serve` to answer each
request it awaits of it, from when linger begins to write the request: five minutes. A command on
the host waits for its own daemons at most as this module states, the longest `upgradeWaitMs`, and
a path there adds a few of those waits, so that a host that is only slow answers within it, as
does a transport that first asks its user for a password; past it, linger takes the link as lost,
ends the transport, and says that the host gave no answer in time, so that no lost link holds a
command for the hours a connection takes to fail. `wait`'s answer, which comes as its session
ends, and the conversation of an attach or a table, which a person leaves with the detach key,
wait for none (`Serve.Remote.unawaited`); but `wait` takes the link of a host that notices it
(`Serve.Remote.noticed`) as lost once the host has written nothing for as long, ends the
transport, and says that the host wrote nothing for that long. -/
@[expose]
def remoteWaitMs : Nat := 300000

/-- How long a host's `serve` that has yet to answer a request of its client's writes the client
nothing before it writes that it still works on its requests (`Serve.Effect.pending`): thirty
seconds, so that a client that awaits an answer that may take hours, as `wait`'s, hears from a
live host at least that often, and tells a live link from a lost one by its silence. A later build
may lower it but never raise it: a client of this build or a later one takes the link of a host of
`Serve.Remote.noticeBuild` or a later build as lost once the host was silent for longer than this
and `lagMs` together (`dead_links_found`), and no host's build changes how long an earlier client
waits. -/
@[expose]
def noticeMs : Nat := 30000

/-- The longest a live link holds a line of a host's `serve` past when the host was to write it:
four minutes, for a host so loaded that its notice is late, and for a transport that holds what it
carries while its connection rides out a short outage. A notice reaches a client within `noticeMs`
and this, less than `remoteWaitMs`, past which linger takes a silent host's link as lost. -/
@[expose]
def lagMs : Nat := 240000

end Linger.App.Patience
