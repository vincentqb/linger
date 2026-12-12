module

public import Linger.Session.CoreCode.Start
import all Linger.Session.CoreCode.Start

/-! # What `start` does with a name

`start` takes a name only when no session holds it, and otherwise says which kind of session
does; the report of what a daemon did reads back as written. -/

namespace Linger.Session.Start

/-- `start` takes a name only when no live session holds it and none is saved, and otherwise
says which holds it, a live one first. -/
theorem plan_eq (live saved : Bool) :
    plan live saved = if live then .running else if saved then .saved else .take := rfl

/-- `start` takes a name exactly when no session holds it. -/
public theorem plan_take_iff (live saved : Bool) :
    plan live saved = .take ↔ live = false ∧ saved = false := by
  cases live <;> cases saved <;> simp [plan]

/-- A start's result is what its plan and its program's start make of it. -/
theorem result_eq (live saved : Bool) (fails : Option Spawn.Failure) :
    result live saved fails =
      match plan live saved with
      | .take =>
        match fails with
        | none => .started
        | some why => .failed why
      | holder => .held holder := rfl

/-- **One owner a name**: a start's program runs exactly when no session, live or saved, holds
the name and the program could start; a session that holds the name keeps it, as `plan` says
which; and a program that could not start under a name no session holds fails for its own
reason, whatever it is. -/
public theorem start_one_owner (live saved : Bool) (fails : Option Spawn.Failure) :
    (result live saved fails = .started ↔ live = false ∧ saved = false ∧ fails = none) ∧
      (∀ holder,
        result live saved fails = .held holder ↔ plan live saved = holder ∧ holder ≠ .take) ∧
      (∀ why,
        result live saved fails = .failed why ↔
          live = false ∧ saved = false ∧ fails = some why) := by
  cases live <;> cases saved <;> cases fails <;> simp [result, plan]

/-- **`resume` starts only a saved session**: it runs a program exactly when no live session holds
the name and a saved one does, -/
theorem resumePlan_resume_iff (live saved : Bool) :
    resumePlan live saved = .resume ↔ live = false ∧ saved = true := by
  cases live <;> cases saved <;> simp [resumePlan]

/-- …and starts nothing for a name no session holds. -/
theorem resumePlan_missing_iff (live saved : Bool) :
    resumePlan live saved = .missing ↔ live = false ∧ saved = false := by
  cases live <;> cases saved <;> simp [resumePlan]

/-- A report reads back as itself. -/
theorem decode_encode (r : Report) : Report.decode r.encode = some r := by
  cases r with
  | failed status why => rfl
  | _ => rfl

/-- A session runs exactly the program and words it was given, and without a command its shell,
alone. -/
theorem programOf_exact (shell : String) (argv : List String) :
    programOf shell argv = (argv.headD shell, (argv.drop 1).toArray) := by cases argv <;> rfl

/-- A session's program reads each variable `session` sets as it sets it, none of linger's own
of the command that asked for the session, and every other as that command had it. -/
theorem environment_lookup (name notify key : String) (names : List String)
    (inherited : String → Option String) (named : (inherited key).isSome → key ∈ names) :
    ((environment name notify names).reverse.lookup key).getD (inherited key) =
      if key = "LINGER_SESSION" then some name
      else
        if key = "TERM" then some "xterm-256color"
        else
          if key = "COLORTERM" then some "truecolor"
          else
            if key = "TERM_PROGRAM" then some "linger"
            else
              if key = "TERM_PROGRAM_VERSION" then some Terminal.Mediation.versionNumber
              else
                if key = "NOTIFY_SOCKET" then some notify
                else if lingers key then none else inherited key := by
  have unsets :
    ∀ keys : List String,
      List.lookup key (keys.map fun x => (x, (none : Option String))) =
        if key ∈ keys then some none else none := by
    intro keys
    induction keys with
    | nil => simp
    | cons x xs ih =>
      by_cases h : key = x
      · subst h
        simp
      · simp [List.lookup, h, ih, beq_eq_false_iff_ne.2 h]
  unfold environment
  rw [List.reverse_append, List.lookup_append, ← List.map_reverse (l := names.filter lingers),
    unsets]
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
    List.lookup key ((session name notify).map fun (key, value) => (key, some value)).reverse =
      none := by
    simp [session, List.lookup, beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2,
      beq_eq_false_iff_ne.2 h5, beq_eq_false_iff_ne.2 h3, beq_eq_false_iff_ne.2 h4,
      beq_eq_false_iff_ne.2 h6]
  rw [none_set]
  simp only [h1, h2, h5, h3, h4, h6, ite_false, Option.none_or]
  by_cases own : lingers key = true
  · by_cases listed : key ∈ names
    · simp [listed, own]
    · have absent : inherited key = none := by
        cases h : inherited key with
        | none => rfl
        | some _ => exact absurd (named (by simp [h])) listed
      simp [listed, own, absent]
  · simp [own]

/-- A session's program starts with every signal at its default action, none blocked, and no
descriptor open past the three of its terminal. -/
theorem reset_clean : reset.dispositions = true ∧ reset.mask = true ∧ reset.descriptors = true :=
  ⟨rfl, rfl, rfl⟩

/-- A program that could not start makes `start` return what a shell or `env -C` reports. -/
theorem failureStatus_exact (why : String) :
    failureStatus (.directory why) = 125 ∧
      failureStatus (.notFound why) = 127 ∧
      failureStatus (.notRunnable why) = 126 := ⟨rfl, rfl, rfl⟩

/-- `info` names the directory a session's program runs in, and the saved directory exactly
when a resume runs it elsewhere. -/
theorem metadata_dirs (name pid created cmd dir : String) (saved : Option String) :
    ("start_dir", dir) ∈ metadata name pid created cmd dir saved ∧
      ∀ d,
        ("saved_dir", d) ∈ metadata name pid created cmd dir saved ↔ saved = some d ∧ d ≠ dir := by
  refine ⟨by simp [metadata], fun d => ?_⟩
  cases saved with
  | none => simp [metadata]
  | some s =>
    by_cases h : s = dir
    · subst h; simp [metadata]; intro e; exact e.symm
    · simp [metadata, h]; constructor
      · intro e; subst e; exact ⟨rfl, h⟩
      · rintro ⟨rfl, _⟩; rfl

/-- The daemon runs a program only when it took the request's ticket. -/
theorem proceeds_iff (took : Bool) : proceeds took = true ↔ took = true := Iff.rfl

/-- The daemon begins a session's program only when a save on disk holds the session. -/
theorem begins_iff (saved : Bool) : begins saved = true ↔ saved = true := Iff.rfl

/-- A command answers that the program runs exactly when the daemon took the ticket and the
program runs. -/
theorem answer_eq_started_iff (took runs : Bool) :
    answer took runs = .started ↔ took = false ∧ runs = true := by
  cases took <;> cases runs <;> simp [answer]

/-- A command that took the ticket answers that the program does not run. -/
theorem answer_command (runs : Bool) : answer true runs = .notStarted := rfl

/-- What holds of every request reached: before anyone takes the ticket nothing has happened;
when the command took it the program does not run and the command said so; when the daemon took
it, the program does not run before the daemon decides, and the command answers only after, with
what the program does; and the program runs only once a save on disk holds its session. -/
theorem reachable_inv {r : Request} (h : Reachable proceeds begins answer r) :
    (r.taker = none → r.settled = false ∧ r.runs = false ∧ r.answer = none) ∧
      (r.taker = some .command → r.runs = false ∧ r.answer = some .notStarted) ∧
      (r.taker = some .daemon →
        (r.settled = false → r.runs = false ∧ r.answer = none) ∧
          ∀ a, r.answer = some a → a = answer false r.runs) ∧
      (r.runs = true → r.saved = true) := by
  induction h with
  | init => simp
  | @step r s _ hstep ih =>
    obtain ⟨hnone, hcmd, hdmn, hsaved⟩ := ih
    cases hstep with
    | daemonTakes free =>
      obtain ⟨hs, hr, ha⟩ := hnone free
      simp [hs, hr, ha]
    | daemonDecides taken fresh saved ok =>
      cases ht : r.taker with
      | none => simp [ht] at taken
      | some t =>
        cases t with
        | command =>
          obtain ⟨_, ha⟩ := hcmd ht
          simp [ha, proceeds]
        | daemon =>
          obtain ⟨_, ha⟩ := (hdmn ht).1 fresh
          cases saved <;> simp [ha, begins]
    | commandTakes free unanswered =>
      obtain ⟨_, hr, _⟩ := hnone free
      simp [hr, answer]
    | commandAnswers lost decided unanswered =>
      exact ⟨by simp [lost], by simp [lost], by simp [lost, decided], hsaved⟩

/-- **A request's answer is true.** Whichever of the command and its daemon takes the ticket first
decides, so the command answers that the program runs only when it does, and that it does not
only when it does not; answers are final, so after `notStarted` the program never runs. The
program runs only once a save on disk holds its session, so the command says it runs only then. -/
theorem answer_true {r : Request} (h : Reachable proceeds begins answer r) :
    (r.answer = some .started → r.runs = true) ∧
      (r.answer = some .started → r.saved = true) ∧
      (r.answer = some .notStarted → r.runs = false) := by
  obtain ⟨hnone, hcmd, hdmn, hsaved⟩ := reachable_inv h
  have runs : r.answer = some .started → r.runs = true := by
    intro hs
    cases ht : r.taker with
    | none =>
      obtain ⟨_, _, ha⟩ := hnone ht
      simp [ha] at hs
    | some t =>
      cases t with
      | command =>
        obtain ⟨_, ha⟩ := hcmd ht
        simp [ha] at hs
      | daemon => exact ((answer_eq_started_iff false r.runs).mp ((hdmn ht).2 _ hs).symm).2
  refine ⟨runs, fun hs => hsaved (runs hs), fun hn => ?_⟩
  cases ht : r.taker with
  | none =>
    obtain ⟨_, _, ha⟩ := hnone ht
    simp [ha] at hn
  | some t =>
    cases t with
    | command => exact (hcmd ht).1
    | daemon =>
      have heq := (hdmn ht).2 _ hn
      cases hruns : r.runs with
      | false => rfl
      | true => simp [answer, hruns] at heq

/-- **A daemon that took a request's ticket starts its program.** At a request whose daemon holds
the ticket undecided, its decision with a save on disk holding the session and a program that
could start runs the program. -/
theorem daemon_runs {r : Request} (held : r.taker = some .daemon) (fresh : r.settled = false) :
    ∃ s, Step proceeds begins answer r s ∧ s.saved = true ∧ s.runs = true :=
  ⟨_, .daemonDecides r (by simp [held]) fresh true true, rfl, by simp [held, proceeds, begins]⟩

end Linger.Session.Start
