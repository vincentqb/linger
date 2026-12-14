module

public import Linger.App.CoreSpec
import all Linger.App.Proofs.Cli
import all Linger.Os.CoreCode.Answer
import all Linger.Os.CoreCode.Env
import all Linger.Os.Proofs.Answer
import all Linger.Os.Proofs.Env
import Linger.Session.CoreCode.Process
import all Linger.Session.CoreCode.Start

/-! # Standard signals: what every exit status and variable means

`signals_standard` states each exit status and each environment variable linger reads as its
standard means it, once, as `Linger.App.Signals.Standard`. The headlines it took the place of are
derived here of any parts that meet it, and it is proved of linger's own. -/

public section

namespace Linger.Os.Env

/-- linger colors what it writes, by the standard, exactly when it writes to a terminal, NO_COLOR
is unset or empty and TERM names a terminal other than `dumb`. -/
theorem colorOf_iff (terminal : Bool) (noColor term : Option String) :
    colorOf terminal noColor term = true ↔
      terminal = true ∧
        (noColor = none ∨ noColor = some "") ∧
        ∃ name, term = some name ∧ name ≠ "" ∧ name ≠ "dumb" := by
  cases noColor <;> cases term <;> simp [colorOf, and_assoc]

end Linger.Os.Env

namespace Linger.App.Signals

variable {C : Cli} {P : Session.Process} {E : Os.Env.Policy}

/-- **`code_documented`, which `signals_standard` replaced**: of any parts that meet the standard,
each answer has its documented code, a signal's status says which signal, and a program's status
passes through. -/
theorem Standard.code_documented (h : Standard C P E) (status : UInt32) (signal : UInt8) :
    C.code .done = 0 ∧
      C.code .notDone = 1 ∧
      C.code .usage = 2 ∧
      C.code .timedOut = 124 ∧
      C.code .failed = 125 ∧
      C.code .cannotRun = 126 ∧
      C.code .notFound = 127 ∧
      C.code .cancelled = 130 ∧
      C.code (.stopped signal) = 128 + signal.toUInt32 ∧
      C.code (.saved signal) = 128 + signal.toUInt32 ∧ C.code (.program status) = status := by
  obtain ⟨codes, -⟩ := h
  rw [codes]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`failureStatus_exact`, which `signals_standard` replaced**: of any parts that meet the
standard, a program that could not start gives the status a shell or `env -C` gives. -/
theorem Standard.failureStatus_exact (h : Standard C P E) (why : String) :
    P.failureStatus (.directory why) = 125 ∧
      P.failureStatus (.notFound why) = 127 ∧ P.failureStatus (.notRunnable why) = 126 := by
  obtain ⟨-, status, -⟩ := h
  rw [status]
  exact ⟨rfl, rfl, rfl⟩

/-- **`env_defaults`, which `signals_standard` replaced**: of any parts that meet the standard,
SHELL, HOME and LINGER_NO_DETACH_KEY mean what they say, unset and empty included. -/
theorem Standard.env_defaults (h : Standard C P E) (home flag : Option String)
    (shell dir saved : String) (named : shell ≠ "") (set : dir ≠ "") :
    (E.shellOf (some shell) = shell ∧ E.shellOf none = "sh" ∧ E.shellOf (some "") = "sh") ∧
      (E.remotesFile home = none ↔ home = none ∨ home = some "") ∧
      (E.detachEnabled true flag = true ∧ E.detachEnabled false flag = flag.isNone) ∧
      E.resumeDir home saved true = some saved ∧
      E.resumeDir (some dir) saved false = some dir ∧
      E.resumeDir none saved false = none ∧ E.resumeDir (some "") saved false = none := by
  obtain ⟨-, -, -, shellOf, detachEnabled, remotesFile, resumeDir, -⟩ := h
  rw [shellOf, detachEnabled, remotesFile, resumeDir]
  refine ⟨⟨?_, rfl, ?_⟩, ?_, ⟨?_, ?_⟩, rfl, ?_, rfl, ?_⟩
  · simp [Os.Env.shellPolicy, Option.filter, named]
  · simp [Os.Env.shellPolicy, Option.filter]
  · cases home <;> simp [Os.Env.remotesOf, Option.filter]
  · simp [Os.Env.detachPolicy]
  · simp [Os.Env.detachPolicy]
  · simp [Os.Env.resumeOf, Option.filter, set]
  · simp [Os.Env.resumeOf, Option.filter]

/-- **`withColor_iff`, which `signals_standard` replaced**: of any parts that meet the standard,
linger colors its output exactly when it goes to a terminal, NO_COLOR is unset or empty and TERM
names a terminal other than `dumb`. -/
theorem Standard.withColor_iff (h : Standard C P E) (terminal : Bool)
    (noColor term : Option String) :
    E.withColor terminal noColor term = true ↔
      terminal = true ∧
        (noColor = none ∨ noColor = some "") ∧
        ∃ name, term = some name ∧ name ≠ "" ∧ name ≠ "dumb" := by
  obtain ⟨-, -, withColor, -⟩ := h
  rw [withColor]
  exact Os.Env.colorOf_iff terminal noColor term

/-- **A status read back gives an answer with that status**: of any parts that meet the standard,
the answer a status read back gives exits with that status, as `Os.Answer.code_ofCode` states of
linger's own. -/
theorem Standard.code_ofCode (h : Standard C P E) (status : UInt32) :
    C.code (C.ofCode status) = status := by
  obtain ⟨codes, -, -, -, -, -, -, ofCode⟩ := h
  rw [codes, ofCode]
  exact Os.Answer.standard_ofCode status

end Linger.App.Signals

end

namespace Linger.App.Signals

/-- linger's exit statuses and environment policy are the standard's. -/
theorem standard_holds : Standard cli Session.process Os.env := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl⟩
  · rw [cli_code]
    funext answer
    cases answer <;> rfl
  · funext failure
    cases failure <;> rfl
  · funext terminal noColor term
    change Os.Env.withColor terminal noColor term = Os.Env.colorOf terminal noColor term
    rw [Bool.eq_iff_iff, Os.Env.withColor_iff, Os.Env.colorOf_iff]
  · funext shell
    cases shell with
    | none => rfl
    | some shell =>
      by_cases empty : shell = "" <;> simp [Os.env, Os.Env.shellPolicy, Option.filter, empty]
  · funext home
    cases home with
    | none => rfl
    | some home =>
      by_cases empty : home = "" <;> simp [Os.env, Os.Env.remotesOf, Option.filter, empty]
  · funext home saved savedIsDir
    cases savedIsDir with
    | true => rfl
    | false =>
      cases home with
      | none => rfl
      | some home =>
        by_cases empty : home = "" <;> simp [Os.env, Os.Env.resumeOf, Option.filter, empty]

end Linger.App.Signals
