module

public import Linger.App.CoreSpec
import Os.WorldSpec
import Linger.Session.WorldSpec
import all Linger.App.Proofs.Cli
import all Linger.Os.CoreCode.Answer
import all Linger.Os.CoreCode.Env
import all Linger.Os.Proofs.Answer
import all Linger.Os.Proofs.Env
import Linger.Session.Proofs.Process
import all Linger.Session.CoreCode.Start

public section

namespace Linger.Os.Env

theorem escapesOf_iff (terminal : Bool) (term : Option String) :
    escapesOf terminal term = true ↔ terminal = true ∧ term ≠ some "dumb" := by
  cases term <;> simp [escapesOf]

theorem colorOf_iff (terminal : Bool) (noColor term : Option String) :
    colorOf terminal noColor term = true ↔
      terminal = true ∧ term ≠ some "dumb" ∧ (noColor = none ∨ noColor = some "") := by
  cases noColor <;> cases term <;> simp [colorOf, escapesOf, and_assoc]

end Linger.Os.Env

namespace Linger.App.Signals

variable {C : Cli} {P : Session.Process} {E : Os.Env.Policy}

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

theorem Standard.failureStatus_exact (h : Standard C P E) (why : String) :
    P.failureStatus (.directory why) = 125 ∧
      P.failureStatus (.notFound why) = 127 ∧ P.failureStatus (.notRunnable why) = 126 := by
  obtain ⟨-, ⟨status, -⟩, -⟩ := h
  rw [status]
  exact ⟨rfl, rfl, rfl⟩

theorem Standard.env_defaults (h : Standard C P E) (home flag : Option String)
    (shell dir saved : String) (named : shell ≠ "") (set : dir ≠ "") :
    (E.shellOf (some shell) = shell ∧ E.shellOf none = "sh" ∧ E.shellOf (some "") = "sh") ∧
      (E.remotesFile home = none ↔ home = none ∨ home = some "") ∧
      (E.detachEnabled true flag = true ∧ E.detachEnabled false flag = flag.isNone) ∧
      E.resumeDir home saved true = some saved ∧
      E.resumeDir (some dir) saved false = some dir ∧
      E.resumeDir none saved false = none ∧ E.resumeDir (some "") saved false = none := by
  obtain ⟨-, -, -, -, shellOf, detachEnabled, remotesFile, resumeDir, -⟩ := h
  rw [shellOf, detachEnabled, remotesFile, resumeDir]
  refine ⟨⟨?_, rfl, ?_⟩, ?_, ⟨?_, ?_⟩, rfl, ?_, rfl, ?_⟩
  · simp [Os.Env.shellPolicy, Option.filter, named]
  · simp [Os.Env.shellPolicy, Option.filter]
  · cases home <;> simp [Os.Env.remotesOf, Option.filter]
  · simp [Os.Env.detachPolicy]
  · simp [Os.Env.detachPolicy]
  · simp [Os.Env.resumeOf, Option.filter, set]
  · simp [Os.Env.resumeOf, Option.filter]

theorem Standard.withColor_iff (h : Standard C P E) (terminal : Bool)
    (noColor term : Option String) :
    E.withColor terminal noColor term = true ↔
      terminal = true ∧ term ≠ some "dumb" ∧ (noColor = none ∨ noColor = some "") := by
  obtain ⟨-, -, withColor, -⟩ := h
  rw [withColor]
  exact Os.Env.colorOf_iff terminal noColor term

theorem Standard.escapes_iff (h : Standard C P E) (terminal : Bool) (term : Option String) :
    E.escapes terminal term = true ↔ terminal = true ∧ term ≠ some "dumb" := by
  obtain ⟨-, -, -, escapes, -⟩ := h
  rw [escapes]
  exact Os.Env.escapesOf_iff terminal term

theorem Standard.code_ofCode (h : Standard C P E) (status : UInt32) :
    C.code (C.ofCode status) = status := by
  obtain ⟨codes, -, -, -, -, -, -, -, ofCode, -⟩ := h
  rw [codes, ofCode]
  exact Os.Answer.standard_ofCode status

theorem Standard.stopOf_eq (h : Standard C P E) : P.stopOf = Session.stopOf := h.2.2.2.2.2.2.2.2.2.1

theorem Standard.endOfRound_eq (h : Standard C P E) : P.endOfRound = Session.endOfRound :=
  h.2.2.2.2.2.2.2.2.2.2.1

theorem Standard.round_first (h : Standard C P E) (signal : UInt8) (rest : List UInt8)
    (stop : signal ∈ Session.stopSignals) (ended : List Session.Event) :
    P.endOfRound (P.stopOf (signal :: rest)) ended = (true, .signal signal :: ended) := by
  rw [h.stopOf_eq, h.endOfRound_eq, Session.stopOf_first signal rest stop]
  simp [Session.endOfRound]

theorem Standard.round_after (h : Standard C P E) (signal : UInt8) (rest : List UInt8)
    (stop : signal ∈ Session.stopSignals) (ended : List Session.Event) :
    P.endOfRound (P.stopOf (0 :: signal :: rest)) ended = (true, ended ++ [.signal signal]) := by
  rw [h.stopOf_eq, h.endOfRound_eq, Session.stopOf_after signal rest stop]
  simp [Session.endOfRound]

theorem Standard.round_none (h : Standard C P E) (bytes : List UInt8)
    (quiet : ∀ b ∈ bytes, b ∉ Session.stopSignals) (ended : List Session.Event) :
    P.endOfRound (P.stopOf bytes) ended = (!ended.isEmpty, ended) := by
  rw [h.stopOf_eq, h.endOfRound_eq, (Session.stopOf_none bytes).mpr quiet]
  simp [Session.endOfRound]

end Linger.App.Signals

end

namespace Linger.App.Signals

theorem standard_holds : Standard cli Session.process Os.env := by
  refine
    ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, Os.Env.pathOf_eq, Os.Env.xdgOf_eq,
      Session.process_varOf_eq, Os.Env.env_homeDir_eq, Os.Env.env_stateDir_eq, cli_uncaught,
      cli_noThread⟩
  · rw [cli_code]
    funext answer
    cases answer <;> rfl
  · refine ⟨?_, rfl⟩
    funext failure
    cases failure <;> rfl
  · funext terminal noColor term
    change Os.Env.withColor terminal noColor term = Os.Env.colorOf terminal noColor term
    rw [Bool.eq_iff_iff, Os.Env.withColor_iff, Os.Env.colorOf_iff]
  · funext terminal term
    change Os.Env.escapes terminal term = Os.Env.escapesOf terminal term
    rw [Bool.eq_iff_iff, Os.Env.escapes_iff, Os.Env.escapesOf_iff]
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

theorem drained_piped :
    Os.Signal.Piped fun held came =>
      [Os.Signal.kinds.filter fun b => decide (b ∈ held ∨ b ∈ came)] := by
  intro held came kinds
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r mem
    simp only [List.mem_singleton] at mem
    subst mem
    exact List.Sublist.nodup List.filter_sublist (by decide)
  · intro r mem b heard
    simp only [List.mem_singleton] at mem
    subst mem
    simpa using (List.mem_filter.1 heard).2
  · intro b arrived
    exact
      ⟨_, List.mem_singleton_self _,
        List.mem_filter.2 ⟨kinds b (by simp [arrived]), by simp [arrived]⟩⟩
  · intro _ b kept
    exact
      ⟨_, List.mem_singleton_self _, List.mem_filter.2 ⟨kinds b (by simp [kept]), by simp [kept]⟩⟩

theorem stop_heard_holds (reads : List UInt8 → List UInt8 → List (List UInt8))
    (piped : Os.Signal.Piped reads) : StopHeard reads Session.process := by
  intro held came kinds
  obtain ⟨-, within, cameRead, heldRead⟩ := piped held came kinds
  refine
    ⟨fun r read ended =>
      ⟨fun s first => ⟨within r read s (List.mem_of_find?_eq_some first), ?_⟩, fun quiet => ?_⟩, ?_⟩
  · rw [Session.process_stopOf, Session.process_endOfRound]
    unfold Session.stopOf Session.endOfRound
    rw [first]
    cases (r.takeWhile (!Session.stopSignals.contains ·)).contains 0 <;> simp
  · rw [Session.process_stopOf, Session.process_endOfRound]
    simp [Session.stopOf, Session.endOfRound, quiet]
  · rintro (⟨s, mem, stop⟩ | ⟨nonempty, s, mem, stop⟩)
    · obtain ⟨r, read, heard⟩ := cameRead s mem
      exact ⟨r, read, s, heard, stop⟩
    · obtain ⟨r, read, heard⟩ := heldRead nonempty s mem
      exact ⟨r, read, s, heard, stop⟩

theorem end_heard_holds (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool)
    (piped : Os.Signal.Piped reads) (hung : Linger.Session.Pty.Hangs hangs) :
    EndHeard reads hangs Session.process := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun held came kinds => ⟨?_, fun _ _ => ?_⟩⟩
  · obtain ⟨-, -, cameRead, heldRead⟩ := piped held came kinds
    rintro (mem | ⟨nonempty, mem⟩)
    · obtain ⟨r, read, heard⟩ := cameRead 0 mem
      exact ⟨r, read, heard, fun _ => rfl⟩
    · obtain ⟨r, read, heard⟩ := heldRead nonempty 0 mem
      exact ⟨r, read, heard, fun _ => rfl⟩
  · simp [Session.asksOf, hung]

end Linger.App.Signals
