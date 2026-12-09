module

public import Linger.App.CoreSpec
import all Linger.Os.CoreCode.Answer
import all Linger.Os.CoreCode.Env
import all Linger.Os.Proofs.Env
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

variable {code : Os.Answer → UInt32} {failureStatus : Session.Spawn.Failure → UInt8}
  {withColor : Bool → Option String → Option String → Bool} {shellOf : Option String → String}
  {detachEnabled : Bool → Option String → Bool} {remotesFile : Option String → Option String}
  {resumeDir : Option String → String → Bool → Option String}

/-- **`code_documented`, which `signals_standard` replaced**: of any parts that meet the standard,
each answer has its documented code, a signal's status says which signal, and a program's status
passes through. -/
theorem Standard.code_documented
    (h : Standard code failureStatus withColor shellOf detachEnabled remotesFile resumeDir)
    (status : UInt32) (signal : UInt8) :
    code .done = 0 ∧
      code .notDone = 1 ∧
      code .usage = 2 ∧
      code .timedOut = 124 ∧
      code .failed = 125 ∧
      code .cannotRun = 126 ∧
      code .notFound = 127 ∧
      code .cancelled = 130 ∧
      code (.stopped signal) = 128 + signal.toUInt32 ∧
      code (.saved signal) = 128 + signal.toUInt32 ∧ code (.program status) = status := by
  obtain ⟨rfl, -⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`failureStatus_exact`, which `signals_standard` replaced**: of any parts that meet the
standard, a program that could not start gives the status a shell or `env -C` gives. -/
theorem Standard.failureStatus_exact
    (h : Standard code failureStatus withColor shellOf detachEnabled remotesFile resumeDir)
    (why : String) :
    failureStatus (.directory why) = 125 ∧
      failureStatus (.notFound why) = 127 ∧ failureStatus (.notRunnable why) = 126 := by
  obtain ⟨-, rfl, -⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- **`env_defaults`, which `signals_standard` replaced**: of any parts that meet the standard,
SHELL, HOME and LINGER_NO_DETACH_KEY mean what they say, unset and empty included. -/
theorem Standard.env_defaults
    (h : Standard code failureStatus withColor shellOf detachEnabled remotesFile resumeDir)
    (home flag : Option String) (shell dir saved : String) (named : shell ≠ "") (set : dir ≠ "") :
    (shellOf (some shell) = shell ∧ shellOf none = "sh" ∧ shellOf (some "") = "sh") ∧
      (remotesFile home = none ↔ home = none ∨ home = some "") ∧
      (detachEnabled true flag = true ∧ detachEnabled false flag = flag.isNone) ∧
      resumeDir home saved true = some saved ∧
      resumeDir (some dir) saved false = some dir ∧
      resumeDir none saved false = none ∧ resumeDir (some "") saved false = none := by
  obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := h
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
theorem Standard.withColor_iff
    (h : Standard code failureStatus withColor shellOf detachEnabled remotesFile resumeDir)
    (terminal : Bool) (noColor term : Option String) :
    withColor terminal noColor term = true ↔
      terminal = true ∧
        (noColor = none ∨ noColor = some "") ∧
        ∃ name, term = some name ∧ name ≠ "" ∧ name ≠ "dumb" := by
  obtain ⟨-, -, rfl, -⟩ := h
  exact Os.Env.colorOf_iff terminal noColor term

end Linger.App.Signals

end

namespace Linger.App.Signals

/-- linger's exit statuses and environment policies are the standard's. -/
theorem standard_holds :
    Standard Os.Answer.code Session.Start.failureStatus Os.Env.withColor Os.Env.shellOf
      Os.Env.detachEnabled Os.Env.remotesFile Os.Env.resumeDir := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · funext answer
    cases answer <;> rfl
  · funext failure
    cases failure <;> rfl
  · funext terminal noColor term
    rw [Bool.eq_iff_iff, Os.Env.withColor_iff, Os.Env.colorOf_iff]
  · funext shell
    cases shell with
    | none => rfl
    | some shell =>
      by_cases empty : shell = "" <;>
        simp [Os.Env.shellOf, Os.Env.shellPolicy, Option.filter, empty]
  · funext home
    cases home with
    | none => rfl
    | some home =>
      by_cases empty : home = "" <;>
        simp [Os.Env.remotesFile, Os.Env.remotesOf, Option.filter, empty]
  · funext home saved savedIsDir
    cases savedIsDir with
    | true => rfl
    | false =>
      cases home with
      | none => rfl
      | some home =>
        by_cases empty : home = "" <;>
          simp [Os.Env.resumeDir, Os.Env.resumeOf, Option.filter, empty]

end Linger.App.Signals
