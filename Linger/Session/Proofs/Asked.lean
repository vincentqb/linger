module

public import Linger.Session.CoreSpec
public import Linger.Session.WorldSpec
import all Linger.Session.CoreCode.Start
import all Linger.Session.Proofs.Start

/-! # A start runs what was asked

`runs_what_was_asked` states what a start asks the operating system for, its program, words,
variables and what it resets, and what the session's `info` and record name of the start, as
`Linger.Session.Start.RunsWhatWasAsked`. The headlines it took the place of are derived here of
any parts that meet it, what a started program sees under the world claims of how the operating
system runs and starts a program, and it is proved of linger's own. -/

public section

namespace Linger.Session.Start

variable {version : String} {programOf : String → List String → String × Array String}
  {environment : String → String → List String → List (String × Option String)}
  {reset : Spawn.Reset}
  {metadata : String → String → String → String → String → Option String → List (String × String)}
  {started : String → List (String × String)}

/-- **`start_runs`, which `runs_what_was_asked` replaced**: of any parts that run what was asked, a
program the operating system starts as linger asks (`Spawn.Runs`) sees the command's words, or
the shell alone, runs in the directory asked, reads the session's variables as the start sets
them, none of linger's own, and every other as the command that asked had it. -/
theorem RunsWhatWasAsked.start_runs
    (h : RunsWhatWasAsked version programOf environment reset metadata started)
    (inherited : String → Option String)
    (start :
      String →
        String → Array String → List (String × Option String) → Spawn.Reset → Option Spawn.Started)
    (runs : Spawn.Runs inherited start) (names : List String)
    (named : ∀ key, (inherited key).isSome → key ∈ names) (id notify dir shell : String)
    (argv : List String) {program : Spawn.Started}
    (ok :
      start dir (programOf shell argv).1 (programOf shell argv).2 (environment id notify names)
          reset =
        some program) :
    program.argv = argv.headD shell :: argv.drop 1 ∧
      program.dir = dir ∧
      program.env "LINGER_SESSION" = some id ∧
      program.env "TERM" = some "xterm-256color" ∧
      program.env "COLORTERM" = some "truecolor" ∧
      program.env "TERM_PROGRAM" = some "linger" ∧
      program.env "TERM_PROGRAM_VERSION" = some version ∧
      program.env "NOTIFY_SOCKET" = some notify ∧
      ∀ key,
        key ∉
            ["LINGER_SESSION", "TERM", "COLORTERM", "TERM_PROGRAM", "TERM_PROGRAM_VERSION",
              "NOTIFY_SOCKET"] →
          program.env key = if lingers key then none else inherited key := by
  obtain ⟨hargv, hdir, henv⟩ := runs _ _ _ _ _ _ ok
  rw [h.1] at hargv
  refine ⟨by simpa using hargv, hdir, ?_, ?_, ?_, ?_, ?_, ?_, fun key hkey => ?_⟩
  all_goals rw [henv, h.2.1]
  · simp [envOf]
  · simp [envOf]
  · simp [envOf]
  · simp [envOf]
  · simp [envOf]
  · simp [envOf]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hkey
    simp only [envOf, hkey.1, hkey.2.1, hkey.2.2.1, hkey.2.2.2.1, hkey.2.2.2.2.1, hkey.2.2.2.2.2,
      ite_false]
    by_cases own : lingers key = true
    · by_cases listed : key ∈ names
      · simp [listed, own]
      · have absent : inherited key = none := by
          cases e : inherited key with
          | none => rfl
          | some _ => exact absurd (named key (by simp [e])) listed
        simp [listed, own, absent]
    · simp [own]

/-- **`start_clean`, which `runs_what_was_asked` replaced**: of any parts that run what was asked,
a program the operating system starts as clean as linger asks (`Spawn.Clean`) ignores no signal,
blocks none, and has only its terminal open, on descriptors 0, 1 and 2. -/
theorem RunsWhatWasAsked.start_clean
    (h : RunsWhatWasAsked version programOf environment reset metadata started)
    (start :
      String →
        String → Array String → List (String × Option String) → Spawn.Reset → Option Spawn.Started)
    (clean : Spawn.Clean start) (name notify dir shell : String) (names argv : List String)
    {program : Spawn.Started}
    (ok :
      start dir (programOf shell argv).1 (programOf shell argv).2 (environment name notify names)
          reset =
        some program) :
    (∀ sig, program.ignored sig = false) ∧
      (∀ sig, program.blocked sig = false) ∧
      ∀ fd, program.descriptor fd = if fd < 3 then some .terminal else none := by
  obtain ⟨terminal, ignored, blocked, closed⟩ := clean _ _ _ _ _ _ ok
  rw [h.2.2.1] at ignored blocked closed
  refine ⟨ignored rfl, blocked rfl, fun fd => ?_⟩
  by_cases low : fd < 3
  · rw [ite_eq_left low]
    exact terminal fd low
  · rw [ite_eq_right low]
    exact closed rfl fd (Nat.le_of_not_lt low)

/-- A start's metadata names the directory its program runs in, and a saved directory exactly
when a resume runs it elsewhere. -/
theorem metadataOf_dirs (name pid created cmd dir : String) (saved : Option String) :
    ("start_dir", dir) ∈ metadataOf name pid created cmd dir saved ∧
      ∀ d,
        ("saved_dir", d) ∈ metadataOf name pid created cmd dir saved ↔
          saved = some d ∧ d ≠ dir := by
  refine ⟨by simp [metadataOf], fun d => ?_⟩
  cases saved with
  | none => simp [metadataOf]
  | some s =>
    by_cases same : s = dir
    · subst same
      simp [metadataOf]
    · simp [metadataOf, Option.filter, same]
      constructor
      · intro e
        subst e
        exact ⟨rfl, same⟩
      · rintro ⟨rfl, _⟩
        rfl

/-- **`metadata_dirs`, which `runs_what_was_asked` replaced**: of any parts that run what was
asked, a start's `info` names the directory its program runs in, and a saved directory exactly
when a resume runs it elsewhere. -/
theorem RunsWhatWasAsked.metadata_dirs
    (h : RunsWhatWasAsked version programOf environment reset metadata started)
    (name pid created cmd dir : String) (saved : Option String) :
    ("start_dir", dir) ∈ metadata name pid created cmd dir saved ∧
      ∀ d,
        ("saved_dir", d) ∈ metadata name pid created cmd dir saved ↔ saved = some d ∧ d ≠ dir := by
  rw [h.2.2.2.1]
  exact metadataOf_dirs name pid created cmd dir saved

end Linger.Session.Start

end

namespace Linger.Session.Start

/-! ## linger's start -/

/-- The variables a session's program reads unlike the command that asked for it are `envOf`'s. -/
theorem environment_envOf (id notify : String) (names : List String) (key : String) :
    (environment id notify names).reverse.lookup key =
      envOf Terminal.Mediation.versionNumber id notify names key := by
  have unsets :
    ∀ keys : List String,
      List.lookup key (keys.map fun x => (x, (none : Option String))) =
        if key ∈ keys then some none else none := by
    intro keys
    induction keys with
    | nil => simp
    | cons x xs ih =>
      by_cases e : key = x
      · subst e
        simp
      · simp [List.lookup, e, ih, beq_eq_false_iff_ne.2 e]
  unfold environment
  rw [List.reverse_append, List.lookup_append, ← List.map_reverse (l := names.filter lingers),
    unsets]
  unfold envOf
  by_cases h1 : key = "LINGER_SESSION"
  · subst h1; rfl
  by_cases h2 : key = "TERM"
  · subst h2; rfl
  by_cases h5 : key = "COLORTERM"
  · subst h5; rfl
  by_cases h3 : key = "TERM_PROGRAM"
  · subst h3; rfl
  by_cases h4 : key = "TERM_PROGRAM_VERSION"
  · subst h4; rfl
  by_cases h6 : key = "NOTIFY_SOCKET"
  · subst h6; rfl
  have none_set :
    List.lookup key ((session id notify).map fun (key, value) => (key, some value)).reverse =
      none := by
    simp [session, List.lookup, beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2,
      beq_eq_false_iff_ne.2 h5, beq_eq_false_iff_ne.2 h3, beq_eq_false_iff_ne.2 h4,
      beq_eq_false_iff_ne.2 h6]
  rw [none_set]
  simp only [h1, h2, h5, h3, h4, h6, ite_false, Option.none_or]
  by_cases own : lingers key = true
  · by_cases listed : key ∈ names
    · simp [listed, own]
    · simp [listed, own]
  · simp [own]

/-- linger's start metadata is `metadataOf`'s. -/
theorem metadata_metadataOf (name pid created cmd dir : String) (saved : Option String) :
    metadata name pid created cmd dir saved = metadataOf name pid created cmd dir saved := by
  unfold metadata metadataOf
  cases saved with
  | none => rfl
  | some s =>
    by_cases same : s = dir
    · simp [same]
    · simp [same, Option.filter]

/-- linger's start runs what was asked. -/
theorem runs_what_was_asked_holds :
    RunsWhatWasAsked Terminal.Mediation.versionNumber programOf environment reset metadata
      started := ⟨programOf_exact, environment_envOf, rfl, metadata_metadataOf, fun _ => rfl⟩

end Linger.Session.Start
