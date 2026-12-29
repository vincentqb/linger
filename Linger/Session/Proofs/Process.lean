module

public import Linger.Session.CoreCode.Process
public import Terminal.CoreCode.Mediation
import all Linger.Session.CoreCode.Start
import all Linger.Os.Proofs.Env

public section

namespace Linger.Session

@[simp]
theorem process_stop : process.stop = Stop.askOf := rfl

@[simp]
theorem process_programEnd : process.programEnd = Event.programEnd := rfl

@[simp]
theorem process_drainTimeoutMs : process.drainTimeoutMs = drainTimeoutMs := rfl

@[simp]
theorem process_pollTimeout : process.pollTimeout = pollTimeout := rfl

@[simp]
theorem process_stopOf : process.stopOf = stopOf := rfl

@[simp]
theorem process_asks : process.asks = asksOf := rfl

@[simp]
theorem process_varOf : process.varOf = Start.readVar := rfl

theorem process_varOf_eq : process.varOf = Start.varOf := by
  funext entries name
  show Linger.Os.Env.pathOf _ = Linger.Os.Env.pathPolicy _
  rw [Linger.Os.Env.pathOf_eq]

@[simp]
theorem process_endOfRound : process.endOfRound = endOfRound := rfl

@[simp]
theorem process_ask {R W : Type} (o : Offloop R W) (w : W) : process.ask o w = Offloop.ask o w :=
  rfl

@[simp]
theorem process_done {R W : Type} (o : Offloop R W) : process.done o = Offloop.done o := rfl

@[simp]
theorem process_result : process.result = Start.result := rfl

@[simp]
theorem process_resumes : process.resumes = Start.resumePlan := rfl

@[simp]
theorem process_saved : process.saved = Start.savedOf := rfl

@[simp]
theorem process_firstSave : process.firstSave = Start.firstSave := rfl

@[simp]
theorem process_heard : process.heard = Start.heard := rfl

@[simp]
theorem process_unreached : process.unreached = Start.unreached := rfl

@[simp]
theorem process_unsaved : process.unsaved = Start.unsaved := rfl

@[simp]
theorem process_programOf : process.programOf = Start.programOf := rfl

@[simp]
theorem process_runs : process.runs = Start.proceeds := rfl

@[simp]
theorem process_begins : process.begins = Start.begins := rfl

@[simp]
theorem process_answer : process.answer = Start.answer := rfl

@[simp]
theorem process_keeps : process.keeps = Start.keeps := rfl

@[simp]
theorem process_programEnv :
    process.programEnv = Start.programEnv Terminal.Mediation.versionNumber := rfl

@[simp]
theorem process_handEnvironment : process.handEnvironment = Start.handEnvironment := rfl

@[simp]
theorem process_takeEnvironment : process.takeEnvironment = Start.takeEnvironment := rfl

@[simp]
theorem process_handedCap : process.handedCap = Start.handedCap := rfl

@[simp]
theorem process_handedStep : process.handedStep = Start.handedStep := rfl

@[simp]
theorem process_handedWaitMs : process.handedWaitMs = handedWaitMs := rfl

@[simp]
theorem process_reset : process.reset = Start.reset := rfl

@[simp]
theorem process_failureStatus : process.failureStatus = Start.failureStatus := rfl

@[simp]
theorem process_metadata : process.metadata = Start.metadata := rfl

@[simp]
theorem process_started : process.started = Start.started := rfl

@[simp]
theorem process_kept : process.kept = Handoff.kept := rfl

@[simp]
theorem process_proceeds : process.proceeds = Upgrade.proceeds := rfl

@[simp]
theorem process_formatsText : process.formatsText = Upgrade.formatsText := rfl

@[simp]
theorem process_readFormats : process.readFormats = Upgrade.readFormats := rfl

@[simp]
theorem process_answerCap : process.answerCap = Upgrade.answerCap := rfl

@[simp]
theorem process_room : process.room = Upgrade.room := rfl

@[simp]
theorem process_gather : process.gather = Upgrade.gather := rfl

@[simp]
theorem process_listens : process.listens = listens := rfl

@[simp]
theorem process_refreshMs : process.refreshMs = refreshMs := rfl

@[simp]
theorem process_refreshDue : process.refreshDue = refreshDue := rfl

@[simp]
theorem process_refreshed : process.refreshed = refreshed := rfl

@[simp]
theorem process_claimWaitMs : process.claimWaitMs = claimWaitMs := rfl

@[simp]
theorem process_probeMs : process.probeMs = probeMs := rfl

@[simp]
theorem process_replyMs : process.replyMs = replyMs := rfl

@[simp]
theorem process_knocks : process.knocks = knocksOf := rfl

@[simp]
theorem process_again : process.again = Start.asksAgain := rfl

@[simp]
theorem process_admits (held : Nat) : process.admits held = maxClients - held := rfl

@[simp]
theorem process_lets : process.lets = Peer.excess := rfl

@[simp]
theorem process_lateMs : process.lateMs = Disk.lateMs := rfl

theorem process_fenceDecides : process.fenceDecides = Disk.decides := rfl

theorem process_putsBack : process.putsBack = Disk.putsBack := rfl

theorem process_failedNapMs : process.failedNapMs = Failures.napMs := rfl

theorem process_failedNapCapMs : process.failedNapCapMs = Failures.napCapMs := rfl

theorem process_failedLogMs : process.failedLogMs = Failures.logMs := rfl

theorem process_failedForMs : process.failedForMs = none := rfl

theorem process_fenceFlushes : process.fenceFlushes = Disk.flushes := rfl

theorem process_awaits : process.awaits = Loop.waits := rfl

theorem process_restartAfter : process.restartAfter = Loop.restartAfter := rfl

theorem process_logCap : process.logCap = Loop.logCap := rfl

theorem process_offer {L : Type} (size : L → Nat) : process.offer size = Loop.offer size := rfl

theorem process_take {L : Type} (q : Loop.Lines L) : process.take q = Loop.take q := rfl

theorem stopOf_none (bytes : List UInt8) : stopOf bytes = none ↔ ∀ b ∈ bytes, b ∉ stopSignals := by
  simp [stopOf, List.find?_eq_none]

theorem stopOf_first (signal : UInt8) (rest : List UInt8) (stop : signal ∈ stopSignals) :
    stopOf (signal :: rest) = some (signal, true) := by
  simp only [stopSignals, List.mem_cons, List.not_mem_nil, or_false] at stop
  rcases stop with rfl | rfl | rfl | rfl <;> rfl

theorem stopOf_after (signal : UInt8) (rest : List UInt8) (stop : signal ∈ stopSignals) :
    stopOf (0 :: signal :: rest) = some (signal, false) := by
  simp only [stopSignals, List.mem_cons, List.not_mem_nil, or_false] at stop
  rcases stop with rfl | rfl | rfl | rfl <;> rfl

end Linger.Session
