module

public import Linger.Session.CoreCode.Disk
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreCode.Lines
public import Linger.Session.CoreCode.Refresh
public import Linger.Session.CoreCode.Sockets
public import Linger.Session.CoreCode.Start
public import Terminal.CoreCode.Mediation

public section

namespace Linger.Session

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
  proceeds := Upgrade.proceeds
  formatsText := Upgrade.formatsText
  readFormats := Upgrade.readFormats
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
  knocks := knocksOf
  again := Start.asksAgain
  admits held := maxClients - held
  lets := Peer.excess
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
