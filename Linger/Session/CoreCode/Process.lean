module

public import Linger.Session.CoreCode.Disk
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreCode.Lines
public import Linger.Session.CoreCode.Refresh
public import Linger.Session.CoreCode.Sockets
public import Linger.Session.CoreCode.Start
public import Terminal.CoreCode.Mediation

public section

/-! # Linger.Session.process — how a session's daemon runs its program and itself, one bundle

What the headlines state of a session's daemon apart from its state machine
(`Linger.Session.Process`): what a kill asks of its program (`Stop.askOf`) and how the program's end
is told (`Event.programEnd`), how long it drains its connections, how many it takes in a poll round
and which it lets go of at the round's end (`Peer.excess`), how long its poll waits, what it makes
of the signals its signal pipe carried (`stopOf`), when a poll round asks after its program's end
(`asksOf`), what it does at the end of a poll round (`endOfRound`), how it naps and tells its log
after a poll round that failed, never giving its session up for that (`Failures`), and how it
decides its off-loop writes (`Linger.Session`); what a look at a name's socket whose connect failed
comes to, what one ask of a daemon's `info` tells of it, what a start and a resume of a name come
to, how a request's ticket decides whether its program runs, whatever save holds its session, and
what the command that asked answers, whether the daemon keeps the records of a request whose program
did not run, the program, environment, reset, metadata, record fields and failure status a start
gives, what one of whose first writes failed answers, and how a command hands its environment to the
daemon it begins and how much of it, and how, the daemon reads, and what it reads there of SHELL and
HOME (`Start`); the descriptors an upgrade's exec keeps, whether a binary takes a handoff and
whether an upgrade proceeds, what a binary's probes print and how a daemon reads the formats one
reads, and how much of a probe's answer it reads and holds (`Handoff.kept`, `Upgrade`); what a
session's daemon listens on (`listens`), and which of its files' times it refreshes, and when
(`Refresh`); how long a daemon waits for its name's locks, for an upgrade's probe and for each part
of the environment a command hands it, and a look that others wait for for a daemon's answer
(`claimWaitMs`, `probeMs`, `handedWaitMs`, `replyMs`), and whether a command asks a daemon again, of
what a look at it heard; what a daemon that takes a session over from one that hands nothing over
does next (`Takeover.next`); what each of its fences decides of how its off-loop writes stand, which
of them it waits for, which saves it flushes before it decides and which a refusal puts back, and
when it tells a save late (`Disk`); and the threads a daemon starts as its image starts, the thread
its loop hands each call to and how it waits for it, the lines it holds for its log, and how it
offers and takes them (`Loop`). -/

namespace Linger.Session

/-- **linger's session process**, the bundle `user_alone`, `one_owner`, `files_outlast_cleaners`,
`told_once`, `start_keeps_saved`, `runs_what_was_asked`, `environment_exact`, `stops_exactly`,
`answers_true`, `bounded`, `handed_fits`, `patient`, `upgrade_continues`, `signals_standard`,
`stop_heard`, `end_heard`, `disk_waits_bounded`, `kill_waits_for_program`, `last_write_decides`,
`refused_leaves_nothing`, `flushes_follow`, `failures_survived`, `loop_off_disk` and
`log_lines_told` state: each field is the function of its name, `asks` the round's decision
`asksOf`, `resumes` a resume's plan `Start.resumePlan`, `saved` a start's reading of its look at a
checkpoint `Start.savedOf`, `firstSave` how its first checkpoint is placed `Start.firstSave`, `runs`
the daemon's decision `Start.proceeds`, `begins` its decision `Start.begins`, `keeps` its decision
`Start.keeps`, `admits` the places a daemon has left of `maxClients`, `lets` the connections it
keeps no place for, `Peer.excess`, and `programEnv` the environment `Start.programEnv` gives for
this linger's version, which the pure code calls by those names and the `WorldCode` modules through
the bundle. -/
@[expose]
def process : Process where
  stop := Stop.askOf
  programEnd := Event.programEnd
  drainTimeoutMs := drainTimeoutMs
  pollTimeout := pollTimeout
  stopOf := stopOf
  asks := asksOf
  endOfRound := endOfRound
  failedNapMs := Failures.napMs
  failedNapCapMs := Failures.napCapMs
  failedLogMs := Failures.logMs
  failedForMs := none
  ask := Offloop.ask
  done := Offloop.done
  heard := Start.heard
  unreached := Start.unreached
  result := Start.result
  resumes := Start.resumePlan
  saved := Start.savedOf
  firstSave := Start.firstSave
  programOf := Start.programOf
  runs := Start.proceeds
  begins := Start.begins
  answer := Start.answer
  keeps := Start.keeps
  programEnv := Start.programEnv Terminal.Mediation.versionNumber
  handEnvironment := Start.handEnvironment
  takeEnvironment := Start.takeEnvironment
  varOf := Start.readVar
  handedCap := Start.handedCap
  handedStep := Start.handedStep
  handedWaitMs := handedWaitMs
  reset := Start.reset
  failureStatus := Start.failureStatus
  unsaved := Start.unsaved
  metadata := Start.metadata
  started := Start.started
  kept := Handoff.kept
  takes := Upgrade.takes
  proceeds := Upgrade.proceeds
  formatsText := Upgrade.formatsText
  readFormats := Upgrade.readFormats
  takesLine := Upgrade.takesLine
  answerCap := Upgrade.answerCap
  room := Upgrade.room
  gather := Upgrade.gather
  listens := listens
  refreshMs := refreshMs
  refreshDue := refreshDue
  refreshed := refreshed
  claimWaitMs := claimWaitMs
  probeMs := probeMs
  replyMs := replyMs
  again := Start.asksAgain
  attachRoom := Attach.room
  admits held := maxClients - held
  lets := Peer.excess
  takeover := Takeover.next
  lateMs := Disk.lateMs
  fenceDecides := Disk.decides
  putsBack := Disk.putsBack
  fenceFlushes := Disk.flushes
  writers := [.disk, .log, .look, .probe]
  restartAfter := Loop.restartAfter
  callOn c := some c.writer
  awaits := Loop.waits
  logCap := Loop.logCap
  offer := Loop.offer
  take := Loop.take

end Linger.Session
