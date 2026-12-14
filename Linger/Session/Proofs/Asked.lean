module

public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.Session.WorldSpec
import Linger.Session.CoreCode.Process
import all Linger.Session.CoreCode.Start
import all Linger.Session.Proofs.Start
import all Init.Data.String.Legacy

/-! # A start runs what was asked

`runs_what_was_asked` states what a start asks the operating system for, its program, words,
variables and what it resets, and what the session's `info` and record name of the start, as
`Linger.Session.Start.RunsWhatWasAsked`. The headlines it took the place of are derived here of
any parts that meet it, what a started program sees under the world claims of how the operating
system runs and starts a program, and it is proved of linger's own. -/

public section

namespace Linger.Session.Start

variable {version : String} {P : Process}

/-- A name that no pair of a list names finds nothing there. -/
theorem lookup_eq_none_of_not_mem {key : String} {l : List (String × String)}
    (absent : key ∉ l.map (·.1)) : l.lookup key = none := by
  induction l with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨k, v⟩ := pair
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    simp [List.lookup, beq_eq_false_iff_ne.2 absent.1, ih absent.2]

/-- **`start_runs`, which `runs_what_was_asked` replaced**: of any parts that run what was asked, a
program the operating system starts as linger asks (`Spawn.Runs`), in a daemon whose environment
is `own`, for a command whose environment is `command`, sees the command's words, or the shell
alone, runs in the directory asked, reads the session's variables as the start sets them, none of
linger's own, and every other as the command had it, whatever `own` holds. -/
theorem RunsWhatWasAsked.start_runs (h : RunsWhatWasAsked version P)
    (inherited : String → Option String)
    (start :
      String →
        String → Array String → List (String × Option String) → Spawn.Reset → Option Spawn.Started)
    (runs : Spawn.Runs inherited start) (own command : List (String × String))
    (owned : ∀ key, inherited key = own.lookup key) (id notify dir shell : String)
    (argv : List String) {program : Spawn.Started}
    (ok :
      start dir (P.programOf shell argv).1 (P.programOf shell argv).2
          (P.fromCommand own command ++ P.environment id notify (command.map (·.1))) P.reset =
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
          program.env key = if lingers key then none else command.lookup key := by
  obtain ⟨hargv, hdir, henv⟩ := runs _ _ _ _ _ _ ok
  rw [h.1] at hargv
  -- the session's variables first, then the command's over the daemon's own
  have reads :
    ∀ key,
      program.env key =
        ((P.environment id notify (command.map (·.1))).reverse.lookup key).getD
          (command.lookup key) := by
    intro key
    rw [henv, List.reverse_append, List.lookup_append, owned]
    cases (P.environment id notify (command.map (·.1))).reverse.lookup key with
    | some _ => rfl
    | none => exact h.2.2.1 own command key
  refine ⟨by simpa using hargv, hdir, ?_, ?_, ?_, ?_, ?_, ?_, fun key hkey => ?_⟩
  all_goals rw [reads, h.2.1]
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
    · by_cases listed : key ∈ command.map (·.1)
      · simp [listed, own]
      · simp [listed, own, lookup_eq_none_of_not_mem listed]
    · simp [own]

/-- **`start_clean`, which `runs_what_was_asked` replaced**: of any parts that run what was asked,
a program the operating system starts as clean as linger asks (`Spawn.Clean`) ignores no signal,
blocks none, and has only its terminal open, on descriptors 0, 1 and 2, whatever variables the
start sets. -/
theorem RunsWhatWasAsked.start_clean (h : RunsWhatWasAsked version P)
    (start :
      String →
        String → Array String → List (String × Option String) → Spawn.Reset → Option Spawn.Started)
    (clean : Spawn.Clean start) (dir shell : String) (argv : List String)
    (extra : List (String × Option String)) {program : Spawn.Started}
    (ok :
      start dir (P.programOf shell argv).1 (P.programOf shell argv).2 extra P.reset =
        some program) :
    (∀ sig, program.ignored sig = false) ∧
      (∀ sig, program.blocked sig = false) ∧
      ∀ fd, program.descriptor fd = if fd < 3 then some .terminal else none := by
  obtain ⟨terminal, ignored, blocked, closed⟩ := clean _ _ _ _ _ _ ok
  rw [h.2.2.2.1] at ignored blocked closed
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
theorem RunsWhatWasAsked.metadata_dirs (h : RunsWhatWasAsked version P)
    (name pid created cmd dir : String) (saved : Option String) :
    ("start_dir", dir) ∈ P.metadata name pid created cmd dir saved ∧
      ∀ d,
        ("saved_dir", d) ∈ P.metadata name pid created cmd dir saved ↔
          saved = some d ∧ d ≠ dir := by
  rw [h.2.2.2.2.1]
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

/-- A name finds something in a list exactly when a pair of it names it. -/
theorem lookup_isSome_iff (key : String) (l : List (String × String)) :
    (l.lookup key).isSome ↔ key ∈ l.map (·.1) := by
  induction l with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨k, v⟩ := pair
    by_cases e : key = k
    · subst e
      simp [List.lookup]
    · simp [List.lookup, beq_eq_false_iff_ne.2 e, e, ih]

/-- Of names each paired with a value of its own, those of `keys` that `p` keeps, a name finds its
value when `keys` holds it and `p` keeps it, and nothing otherwise, whichever pair counts. -/
theorem lookup_keyed (key : String) (keys : List String) (p : String → Bool)
    (value : String → Option String) :
    (((keys.filter p).map fun k => (k, value k)).reverse.lookup key) =
      if key ∈ keys ∧ p key = true then some (value key) else none := by
  have keyedIn :
    ∀ ks : List String,
      ((ks.filter p).map fun k => (k, value k)).lookup key =
        if key ∈ ks ∧ p key = true then some (value key) else none := by
    intro ks
    induction ks with
    | nil => simp
    | cons k rest ih =>
      by_cases e : key = k
      · subst e
        by_cases kept : p key = true
        · simp [kept]
        · simp only [Bool.not_eq_true] at kept
          simp [kept, ih]
      · by_cases kept : p k = true
        · simp [kept, List.lookup, beq_eq_false_iff_ne.2 e, e, ih]
        · simp only [Bool.not_eq_true] at kept
          simp [kept, e, ih]
  rw [← List.map_reverse, ← List.filter_reverse, keyedIn]
  simp only [List.mem_reverse]

/-- The variables linger's start sets and unsets for the command's environment leave each as the
command has it, the first pair of a name counting, whatever its daemon's environment holds. -/
theorem fromCommand_lookup (own command : List (String × String)) (key : String) :
    ((fromCommand own command).reverse.lookup key).getD (own.lookup key) = command.lookup key := by
  unfold fromCommand
  rw [List.reverse_append, List.lookup_append, lookup_keyed, lookup_keyed]
  have inOwn := lookup_isSome_iff key own
  have inCommand := lookup_isSome_iff key command
  cases hc : command.lookup key with
  | some v =>
    have listed : key ∈ command.map (·.1) := inCommand.1 (by simp [hc])
    by_cases same : own.lookup key = some v
    · simp [listed, same]
    · simp [listed, same]
  | none =>
    have unlisted : key ∉ command.map (·.1) := fun h => by simpa [hc] using inCommand.2 h
    cases ho : own.lookup key with
    | some w =>
      have listed : key ∈ own.map (·.1) := inOwn.1 (by simp [ho])
      simp [unlisted, listed]
    | none =>
      have unlistedOwn : key ∉ own.map (·.1) := fun h => by simpa [ho] using inOwn.2 h
      simp [unlisted, unlistedOwn]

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

/-! ## The wrong readers of a handed environment

What each wrong part a kill of `runs_what_was_asked` puts in place of linger's reader of the
environment a command hands its daemon does where it differs from the spec: the handoff of no
variable, `linger-env 1 0` and a NUL, which `handEnvironment` writes of an empty environment, and
that handoff cut short of the variable its header counts, `linger-env 1 1` and a NUL. -/

theorem decoded (text : String) : String.fromUTF8? text.toByteArray = some text := by
  simp only [String.fromUTF8?, text.isValidUTF8, dite_true]
  rfl

theorem header_zero : handedHeader 0 = "linger-env 1 0" := by
  rw [← String.toList_inj]
  simp [handedHeader, Nat.repr_of_lt, toString]

theorem split_none : "linger-env 1 0\x00".splitOn "\x00" = ["linger-env 1 0", ""] := by
  unfold String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only [↓reduceIte])

theorem split_cut : "linger-env 1 1\x00".splitOn "\x00" = ["linger-env 1 1", ""] := by
  unfold String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only [↓reduceIte])

theorem split_empty : "".splitOn "\x00" = [""] := by
  unfold String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only)

/-- A daemon reads the handoff of no variable as an environment of none. -/
theorem takeEnvironment_none : takeEnvironment "linger-env 1 0\x00".toUTF8 = some [] := by
  simp [takeEnvironment, decoded, split_none, header_zero, guard]

/-- A daemon refuses a handoff cut short of the variable its header counts. -/
theorem takeEnvironment_cut : takeEnvironment "linger-env 1 1\x00".toUTF8 = none := by
  simp [takeEnvironment, decoded, split_cut, header_zero, guard]

/-- A daemon refuses no bytes at all. -/
theorem takeEnvironment_empty : takeEnvironment ByteArray.empty = none := by
  have nothing : String.fromUTF8? ByteArray.empty = some "" := by decide
  simp [takeEnvironment, nothing, split_empty, guard]

/-- The reader that skips the header's count reads the handoff cut short as an environment of
none. -/
theorem headless_cut : headless "linger-env 1 1\x00".toUTF8 = some [] := by
  simp [headless, decoded, split_cut, guard]

/-- linger's start runs what was asked. -/
theorem runs_what_was_asked_holds : RunsWhatWasAsked Terminal.Mediation.versionNumber process :=
  ⟨programOf_exact, environment_envOf, fromCommand_lookup, rfl, metadata_metadataOf, fun _ => rfl,
    rfl, rfl⟩

end Linger.Session.Start
