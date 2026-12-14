module

public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreCode.Sockets
public import Linger.Session.CoreCode.Start

public section

/-! # Linger.Session.process — how a session's daemon runs its program and itself, one bundle

What the headlines state of a session's daemon apart from its state machine
(`Linger.Session.Process`): the signals its ending sends, how long it drains its connections, how
long its poll waits, what it makes of the signals its signal pipe carried (`stopOf`), what it does
at the end of a poll round (`endOfRound`) and how it decides its off-loop writes
(`Linger.Session`); what a start of a name comes to, how a request's ticket and a save of its
session decide whether its program runs and what the command that asked answers, the program,
variables, reset, metadata, record fields and failure status a start gives, and how a command hands
its environment to the daemon it begins and how much of it, and how, the daemon reads (`Start`);
the descriptors an upgrade's exec keeps, whether a binary takes a handoff and whether an upgrade
proceeds, what a binary's probes print and how a daemon reads them, and how much of a probe's answer
it reads and holds (`Handoff.kept`, `Upgrade`); what a session's daemon listens on (`listens`); and
how long a daemon waits for its name's locks and for an upgrade's probes, and a command for a
daemon's reply (`claimWaitMs`, `probeMs`, `replyMs`); and what a daemon that takes a session over
from one that hands nothing over does next (`Takeover.next`). -/

namespace Linger.Session

/-- **linger's session process**, the bundle `user_alone`, `one_owner`, `runs_what_was_asked`,
`stops_exactly`, `answers_true`, `bounded`, `patient`, `upgrade_continues` and `signals_standard`
state: each field is the function of its name, `runs` the daemon's decision `Start.proceeds` and
`begins` its decision `Start.begins`, which the pure code calls by those names and the `WorldCode`
modules through the bundle. -/
@[expose]
def process : Process where
  ending := ending
  drainTimeoutMs := drainTimeoutMs
  pollTimeout := pollTimeout
  stopOf := stopOf
  endOfRound := endOfRound
  ask := Offloop.ask
  done := Offloop.done
  result := Start.result
  programOf := Start.programOf
  runs := Start.proceeds
  begins := Start.begins
  answer := Start.answer
  environment := Start.environment
  fromCommand := Start.fromCommand
  handEnvironment := Start.handEnvironment
  takeEnvironment := Start.takeEnvironment
  handedCap := Start.handedCap
  reset := Start.reset
  failureStatus := Start.failureStatus
  metadata := Start.metadata
  started := Start.started
  kept := Handoff.kept
  takes := Upgrade.takes
  proceeds := Upgrade.proceeds
  formatsText := Upgrade.formatsText
  readFormats := Upgrade.readFormats
  takesLine := Upgrade.takesLine
  readTakes := Upgrade.readTakes
  answerCap := Upgrade.answerCap
  room := Upgrade.room
  gather := Upgrade.gather
  listens := listens
  claimWaitMs := claimWaitMs
  probeMs := probeMs
  replyMs := replyMs
  takeover := Takeover.next

end Linger.Session
