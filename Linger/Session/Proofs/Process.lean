module

public import Linger.Session.CoreCode.Process
public import Terminal.CoreCode.Mediation
import all Linger.Session.CoreCode.Start
import all Linger.Os.Proofs.Env

/-! # linger's session process, field by field

`Linger.Session.process` bundles the session's process parts: each of its fields is the part the
session's modules prove things of, so that a statement over `process` reads, once simplified, as
one over the parts. -/

public section

namespace Linger.Session

/-- linger's session process ends a session with the signals of `Stop.ending`. -/
@[simp]
theorem process_ending : process.ending = Stop.ending := rfl

/-- linger's session process drains its connections for `drainTimeoutMs`. -/
@[simp]
theorem process_drainTimeoutMs : process.drainTimeoutMs = drainTimeoutMs := rfl

/-- linger's session process polls for `pollTimeout`. -/
@[simp]
theorem process_pollTimeout : process.pollTimeout = pollTimeout := rfl

/-- linger's session process reads its signal pipe's bytes as `stopOf` does. -/
@[simp]
theorem process_stopOf : process.stopOf = stopOf := rfl

/-- linger's session process asks after its program's end in a poll round as `asksOf` decides. -/
@[simp]
theorem process_asks : process.asks = asksOf := rfl

/-- linger's session process reads a variable that names a path, of the entries a command handed
its daemon, as `Start.readVar` does. -/
@[simp]
theorem process_varOf : process.varOf = Start.readVar := rfl

/-- linger's session process reads a variable that names a path, of the entries a command handed
its daemon, as `Start.varOf` does: as linger's environment policy reads one
(`Linger.Os.Env.pathOf`), of the value the entries give it. -/
theorem process_varOf_eq : process.varOf = Start.varOf := by
  funext entries name
  show Linger.Os.Env.pathOf _ = Linger.Os.Env.pathPolicy _
  rw [Linger.Os.Env.pathOf_eq]

/-- linger's session process ends a poll round as `endOfRound` does. -/
@[simp]
theorem process_endOfRound : process.endOfRound = endOfRound := rfl

/-- linger's session process decides a write asked for off its loop as `Offloop.ask` does. -/
@[simp]
theorem process_ask {R W : Type} (o : Offloop R W) (w : W) : process.ask o w = Offloop.ask o w :=
  rfl

/-- linger's session process decides once its running off-loop write ends as `Offloop.done`
does. -/
@[simp]
theorem process_done {R W : Type} (o : Offloop R W) : process.done o = Offloop.done o := rfl

/-- linger's session process comes to what `Start.result` says of a start. -/
@[simp]
theorem process_result : process.result = Start.result := rfl

/-- linger's session process comes to what `Start.resumePlan` says of a resume. -/
@[simp]
theorem process_resumes : process.resumes = Start.resumePlan := rfl

/-- linger's session process reads a start's look at a name's checkpoint as `Start.savedOf` does. -/
@[simp]
theorem process_saved : process.saved = Start.savedOf := rfl

/-- linger's session process places a new session's first checkpoint as `Start.firstSave` says. -/
@[simp]
theorem process_firstSave : process.firstSave = Start.firstSave := rfl

/-- linger's session process reads one ask of a daemon's `info` as `Start.heard` does. -/
@[simp]
theorem process_heard : process.heard = Start.heard := rfl

/-- linger's session process reads a look whose connect failed as `Start.unreached` does. -/
@[simp]
theorem process_unreached : process.unreached = Start.unreached := rfl

/-- linger's session process answers a start whose first writes did not reach the disk as
`Start.unsaved` says. -/
@[simp]
theorem process_unsaved : process.unsaved = Start.unsaved := rfl

/-- linger's session process starts the program `Start.programOf` gives. -/
@[simp]
theorem process_programOf : process.programOf = Start.programOf := rfl

/-- linger's session process runs a request's program as `Start.proceeds` decides. -/
@[simp]
theorem process_runs : process.runs = Start.proceeds := rfl

/-- linger's session process begins a session's program as `Start.begins` decides. -/
@[simp]
theorem process_begins : process.begins = Start.begins := rfl

/-- linger's session process answers a request as `Start.answer` does. -/
@[simp]
theorem process_answer : process.answer = Start.answer := rfl

/-- linger's session process keeps the records of a request whose program did not run as
`Start.keeps` decides. -/
@[simp]
theorem process_keeps : process.keeps = Start.keeps := rfl

/-- linger's session process gives its program the environment `Start.programEnv` gives for this
linger's version. -/
@[simp]
theorem process_programEnv :
    process.programEnv = Start.programEnv Terminal.Mediation.versionNumber := rfl

/-- linger's session process hands a command's environment to its daemon as
`Start.handEnvironment` writes it. -/
@[simp]
theorem process_handEnvironment : process.handEnvironment = Start.handEnvironment := rfl

/-- linger's session process reads the environment handed to its daemon as `Start.takeEnvironment`
does. -/
@[simp]
theorem process_takeEnvironment : process.takeEnvironment = Start.takeEnvironment := rfl

/-- linger's session process reads at most `Start.handedCap` bytes of the environment handed to its
daemon. -/
@[simp]
theorem process_handedCap : process.handedCap = Start.handedCap := rfl

/-- linger's session process reads the environment handed to its daemon a wait at a time as
`Start.handedStep` does. -/
@[simp]
theorem process_handedStep : process.handedStep = Start.handedStep := rfl

/-- linger's session process waits `handedWaitMs` for each part of the environment handed to its
daemon. -/
@[simp]
theorem process_handedWaitMs : process.handedWaitMs = handedWaitMs := rfl

/-- linger's session process resets what `Start.reset` resets. -/
@[simp]
theorem process_reset : process.reset = Start.reset := rfl

/-- linger's session process gives a program that could not start `Start.failureStatus`. -/
@[simp]
theorem process_failureStatus : process.failureStatus = Start.failureStatus := rfl

/-- linger's session process reports a start's metadata as `Start.metadata` does. -/
@[simp]
theorem process_metadata : process.metadata = Start.metadata := rfl

/-- linger's session process holds the record fields `Start.started` gives. -/
@[simp]
theorem process_started : process.started = Start.started := rfl

/-- linger's session process keeps across an upgrade's exec the descriptors of `Handoff.kept`. -/
@[simp]
theorem process_kept : process.kept = Handoff.kept := rfl

/-- linger's session process takes a handoff as `Upgrade.takes` does. -/
@[simp]
theorem process_takes : process.takes = Upgrade.takes := rfl

/-- linger's session process proceeds with an upgrade as `Upgrade.proceeds` decides. -/
@[simp]
theorem process_proceeds : process.proceeds = Upgrade.proceeds := rfl

/-- linger's session process prints the formats it reads as `Upgrade.formatsText` does. -/
@[simp]
theorem process_formatsText : process.formatsText = Upgrade.formatsText := rfl

/-- linger's session process reads the formats a probe printed as `Upgrade.readFormats` does. -/
@[simp]
theorem process_readFormats : process.readFormats = Upgrade.readFormats := rfl

/-- linger's session process prints whether it takes a handoff as `Upgrade.takesLine` does. -/
@[simp]
theorem process_takesLine : process.takesLine = Upgrade.takesLine := rfl

/-- linger's session process reads whether a binary takes a handoff as `Upgrade.readTakes` does. -/
@[simp]
theorem process_readTakes : process.readTakes = Upgrade.readTakes := rfl

/-- linger's session process holds at most `Upgrade.answerCap` bytes of a probe's answer. -/
@[simp]
theorem process_answerCap : process.answerCap = Upgrade.answerCap := rfl

/-- linger's session process reads a probe's answer a read of `Upgrade.room` at a time. -/
@[simp]
theorem process_room : process.room = Upgrade.room := rfl

/-- linger's session process holds a probe's answer as `Upgrade.gather` does. -/
@[simp]
theorem process_gather : process.gather = Upgrade.gather := rfl

/-- linger's session process listens on what `listens` lists. -/
@[simp]
theorem process_listens : process.listens = listens := rfl

/-- linger's session process refreshes its files' times every `refreshMs`. -/
@[simp]
theorem process_refreshMs : process.refreshMs = refreshMs := rfl

/-- linger's session process decides a refresh of its files' times as `refreshDue` does. -/
@[simp]
theorem process_refreshDue : process.refreshDue = refreshDue := rfl

/-- linger's session process refreshes the times of the files `refreshed` lists. -/
@[simp]
theorem process_refreshed : process.refreshed = refreshed := rfl

/-- linger's session process waits `claimWaitMs` for a name's locks. -/
@[simp]
theorem process_claimWaitMs : process.claimWaitMs = claimWaitMs := rfl

/-- linger's session process waits `probeMs` for each probe of an upgrade's target. -/
@[simp]
theorem process_probeMs : process.probeMs = probeMs := rfl

/-- linger's session process waits `replyMs` in silence for a daemon's reply. -/
@[simp]
theorem process_replyMs : process.replyMs = replyMs := rfl

/-- linger's session process connects again to a full queue of connections for `connectWaitMs`. -/
@[simp]
theorem process_connectWaitMs : process.connectWaitMs = connectWaitMs := rfl

/-- linger's session process decides after a failed connect as `Start.dialOf` does. -/
@[simp]
theorem process_dial : process.dial = Start.dialOf connectWaitMs := rfl

/-- linger's attach client reads its terminal as `Attach.room` says. -/
@[simp]
theorem process_attachRoom : process.attachRoom = Attach.room := rfl

/-- linger's session process takes a session over as `Takeover.next` orders it. -/
@[simp]
theorem process_takeover : process.takeover = Takeover.next := rfl

/-- linger's session process waits `Disk.waitMs` at a fence for its off-loop writes. -/
@[simp]
theorem process_diskWaitMs : process.diskWaitMs = Disk.waitMs := rfl

/-- linger's session process holds a fence it waits at as a `Disk.Gate`… -/
theorem process_Gate : process.Gate = Disk.Gate := rfl

/-- …which it opens as `Disk.gateOf` does… -/
theorem process_gateOf : process.gateOf = Disk.gateOf := rfl

/-- …whose fence does with what it hears what `Disk.hear` does… -/
theorem process_hear : process.hear = Disk.hear := rfl

/-- …and bars an upgrade as `Disk.bars` says. -/
theorem process_bars : process.bars = Disk.bars := rfl

/-- linger's session process naps `Failures.napMs` after the first of the rounds that fail in a
row. -/
theorem process_failedNapMs : process.failedNapMs = Failures.napMs := rfl

/-- linger's session process doubles that nap while its rounds fail, up to `Failures.napCapMs`. -/
theorem process_failedNapCapMs : process.failedNapCapMs = Failures.napCapMs := rfl

/-- linger's session process tells a failed round at most once every `Failures.logMs`. -/
theorem process_failedLogMs : process.failedLogMs = Failures.logMs := rfl

/-- linger's session process never gives its session up for rounds that fail. -/
theorem process_failedForMs : process.failedForMs = none := rfl

/-- linger's session process waits at each fence for the kinds of writes `Disk.waitsFor` says. -/
theorem process_fenceWaits : process.fenceWaits = Disk.waitsFor := rfl

/-- linger's session process flushes, before a fence decides, the saves `Disk.flushes` says. -/
theorem process_fenceFlushes : process.fenceFlushes = Disk.flushes := rfl

/-- linger's session process hands a save of the final screen that a fence waits for as
`Loop.finalCall` says. -/
theorem process_finalCall : process.finalCall = Loop.finalCall := rfl

/-- linger's session process tries again to start a thread its daemon could not start as
`Loop.restartAfter` says. -/
theorem process_restartAfter : process.restartAfter = Loop.restartAfter := rfl

/-- linger's session process holds at most `Loop.logCap` bytes of lines for its log… -/
theorem process_logCap : process.logCap = Loop.logCap := rfl

/-- …offers its log a line as `Loop.offer` does… -/
theorem process_offer {L : Type} (size : L → Nat) : process.offer size = Loop.offer size := rfl

/-- …and has its log's writer take what it writes next as `Loop.take` does. -/
theorem process_take {L : Type} (q : Loop.Lines L) : process.take q = Loop.take q := rfl

/-- linger's session process waits `Disk.waitMs` at most, as its daemon exits, for the last lines
of its log. -/
theorem process_exitLogMs : process.exitLogMs = Disk.waitMs := rfl

/-- A daemon's signal pipe stops it only when it carried one of `stopSignals`. -/
theorem stopOf_none (bytes : List UInt8) : stopOf bytes = none ↔ ∀ b ∈ bytes, b ∉ stopSignals := by
  simp [stopOf, List.find?_eq_none]

/-- The first stop signal the pipe carried stops the daemon, and ends the session before a child's
end that came after it… -/
theorem stopOf_first (signal : UInt8) (rest : List UInt8) (stop : signal ∈ stopSignals) :
    stopOf (signal :: rest) = some (signal, true) := by
  simp only [stopSignals, List.mem_cons, List.not_mem_nil, or_false] at stop
  rcases stop with rfl | rfl | rfl | rfl <;> rfl

/-- …but after one that came before it. -/
theorem stopOf_after (signal : UInt8) (rest : List UInt8) (stop : signal ∈ stopSignals) :
    stopOf (0 :: signal :: rest) = some (signal, false) := by
  simp only [stopSignals, List.mem_cons, List.not_mem_nil, or_false] at stop
  rcases stop with rfl | rfl | rfl | rfl <;> rfl

end Linger.Session
