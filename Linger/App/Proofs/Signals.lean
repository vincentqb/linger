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

/-! # Standard signals: what every exit status, variable and stop signal means

`signals_standard` states each exit status and each environment variable linger reads, and each
signal a daemon hears, as its standard means it, once, as `Linger.App.Signals.Standard`. The
headlines it took the place of are derived here of any parts that meet it, and it is proved of
linger's own. `stop_heard`, that a daemon hears each stop that comes, as
`Linger.App.Signals.StopHeard`, is proved here of linger's own under the world claim of what its
signal pipe's reads hold, which reads that drain the pipe at once meet, and so is `end_heard`, that
a daemon hears its program's end, as `Linger.App.Signals.EndHeard`, under that claim and the one
that a terminal's master reads its end once no process holds the terminal. -/

public section

namespace Linger.Os.Env

/-- linger writes escape sequences, by the standard, exactly where it writes to a terminal and
TERM does not name `dumb`, an unset or empty TERM included. -/
theorem escapesOf_iff (terminal : Bool) (term : Option String) :
    escapesOf terminal term = true ↔ terminal = true ∧ term ≠ some "dumb" := by
  cases term <;> simp [escapesOf]

/-- linger colors what it writes, by the standard, exactly when it writes to a terminal, TERM does
not name `dumb`, an unset or empty TERM included, and NO_COLOR is unset or empty. -/
theorem colorOf_iff (terminal : Bool) (noColor term : Option String) :
    colorOf terminal noColor term = true ↔
      terminal = true ∧ term ≠ some "dumb" ∧ (noColor = none ∨ noColor = some "") := by
  cases noColor <;> cases term <;> simp [colorOf, escapesOf, and_assoc]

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
  obtain ⟨-, ⟨status, -⟩, -⟩ := h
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

/-- **`withColor_iff`, which `signals_standard` replaced**: of any parts that meet the standard,
linger colors its output exactly when it goes to a terminal, TERM does not name `dumb`, an unset
or empty TERM included, and NO_COLOR is unset or empty. -/
theorem Standard.withColor_iff (h : Standard C P E) (terminal : Bool)
    (noColor term : Option String) :
    E.withColor terminal noColor term = true ↔
      terminal = true ∧ term ≠ some "dumb" ∧ (noColor = none ∨ noColor = some "") := by
  obtain ⟨-, -, withColor, -⟩ := h
  rw [withColor]
  exact Os.Env.colorOf_iff terminal noColor term

/-- Of any parts that meet the standard, linger writes escape sequences exactly where it writes to
a terminal and TERM does not name `dumb`, an unset or empty TERM included. -/
theorem Standard.escapes_iff (h : Standard C P E) (terminal : Bool) (term : Option String) :
    E.escapes terminal term = true ↔ terminal = true ∧ term ≠ some "dumb" := by
  obtain ⟨-, -, -, escapes, -⟩ := h
  rw [escapes]
  exact Os.Env.escapesOf_iff terminal term

/-- **A status read back gives an answer with that status**: of any parts that meet the standard,
the answer a status read back gives exits with that status, as `Os.Answer.code_ofCode` states of
linger's own. -/
theorem Standard.code_ofCode (h : Standard C P E) (status : UInt32) :
    C.code (C.ofCode status) = status := by
  obtain ⟨codes, -, -, -, -, -, -, -, ofCode, -⟩ := h
  rw [codes, ofCode]
  exact Os.Answer.standard_ofCode status

/-- Of any parts that meet the standard, a daemon reads the bytes its signal pipe carried in a
poll round as the spec does (`Session.stopOf`): SIGHUP, SIGINT, SIGQUIT and SIGTERM stop it, a
child's end does not, and the first stop signal the round heard is the one that stops it, before
the program's end when it came first. -/
theorem Standard.stopOf_eq (h : Standard C P E) : P.stopOf = Session.stopOf := h.2.2.2.2.2.2.2.2.2.1

/-- Of any parts that meet the standard, a daemon ends a poll round as the spec does
(`Session.endOfRound`): when the round ends the session, it reads each open connection once more
for the fences the session answers before it ends, and it gives the session the stop signal ahead
of the program's end when it came first and behind it otherwise. -/
theorem Standard.endOfRound_eq (h : Standard C P E) : P.endOfRound = Session.endOfRound :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- **A stop signal that came first ends the session ahead of the program's end**: of any parts
that meet the standard, a round whose signal pipe carried a stop signal first reads each open
connection's fences and gives the session that signal ahead of the events of the program's end. -/
theorem Standard.round_first (h : Standard C P E) (signal : UInt8) (rest : List UInt8)
    (stop : signal ∈ Session.stopSignals) (ended : List Session.Event) :
    P.endOfRound (P.stopOf (signal :: rest)) ended = (true, .signal signal :: ended) := by
  rw [h.stopOf_eq, h.endOfRound_eq, Session.stopOf_first signal rest stop]
  simp [Session.endOfRound]

/-- **…and behind it when a child's end came first**: of any parts that meet the standard, a round
whose signal pipe carried a child's end, then a stop signal, reads each open connection's fences
and gives the session the events of the program's end ahead of that signal. -/
theorem Standard.round_after (h : Standard C P E) (signal : UInt8) (rest : List UInt8)
    (stop : signal ∈ Session.stopSignals) (ended : List Session.Event) :
    P.endOfRound (P.stopOf (0 :: signal :: rest)) ended = (true, ended ++ [.signal signal]) := by
  rw [h.stopOf_eq, h.endOfRound_eq, Session.stopOf_after signal rest stop]
  simp [Session.endOfRound]

/-- **A round without a stop signal gives the session its program's end alone**: of any parts that
meet the standard, a round whose signal pipe carried no stop signal gives the session the events of
the program's end, and reads each open connection's fences only when the program ended. -/
theorem Standard.round_none (h : Standard C P E) (bytes : List UInt8)
    (quiet : ∀ b ∈ bytes, b ∉ Session.stopSignals) (ended : List Session.Event) :
    P.endOfRound (P.stopOf bytes) ended = (!ended.isEmpty, ended) := by
  rw [h.stopOf_eq, h.endOfRound_eq, (Session.stopOf_none bytes).mpr quiet]
  simp [Session.endOfRound]

end Linger.App.Signals

end

namespace Linger.App.Signals

/-- linger's exit statuses and environment policy are the standard's. -/
theorem standard_holds : Standard cli Session.process Os.env := by
  refine
    ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, Os.Env.pathOf_eq, Os.Env.xdgOf_eq,
      Session.process_varOf_eq, Os.Env.env_homeDir_eq, Os.Env.env_stateDir_eq, cli_uncaught,
      cli_noThread⟩
  · rw [cli_code]
    funext answer
    cases answer <;> rfl
  · refine ⟨?_, fun _ => rfl⟩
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

/-- Reads that drain a signal pipe at once meet the world claim of what its reads hold: one read
that holds each kind held or come once, in the order of `Os.Signal.kinds`. -/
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

/-- linger's daemon hears each stop that comes: it reads what its signal pipe carried as the spec
does, so that each read's first stop signal, which was held or came, ends the round, and each stop
that came, or that was held across an exec once any kind came after it, is in some read. -/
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

/-- linger's daemon hears its program's end: it asks after it in a poll round as the spec decides,
so in every round when it has no signal pipe, in the round of a read that holds a child's end,
which some read does when it came, and when it was held, once any kind came after it, and in the
round that reads the end of the terminal of a program that alone held it, which the system hangs
up. -/
theorem end_heard_holds (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool)
    (piped : Os.Signal.Piped reads) (hung : Linger.Session.Pty.Hangs hangs) :
    EndHeard reads hangs Session.process := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, fun held came kinds => ⟨?_, fun _ _ _ => ?_⟩⟩
  · obtain ⟨-, -, cameRead, heldRead⟩ := piped held came kinds
    rintro (mem | ⟨nonempty, mem⟩)
    · obtain ⟨r, read, heard⟩ := cameRead 0 mem
      exact ⟨r, read, heard, fun _ _ => rfl⟩
    · obtain ⟨r, read, heard⟩ := heldRead nonempty 0 mem
      exact ⟨r, read, heard, fun _ _ => rfl⟩
  · simp [Session.asksOf, hung]

end Linger.App.Signals
