module

public import Linger.Session.CoreCode.Start
import all Linger.Session.CoreCode.Start

/-! # What `start` does with a name

`start` takes a name only when no session holds it, and otherwise says which kind of session
does; the report of what a daemon did reads back as written. -/

namespace Linger.Session.Start

/-- `start` takes a name only when no daemon answers for it and none is saved, and otherwise says
which holds it, a live one first and then one that ended. -/
theorem plan_eq (heard : Heard) (saved : Bool) :
    plan heard saved =
      match heard with
      | .live => .running
      | .ended => .ending
      | .nobody => if saved then .saved else .take := rfl

/-- `start` takes a name exactly when no session holds it. -/
public theorem plan_take_iff (heard : Heard) (saved : Bool) :
    plan heard saved = .take ↔ heard = .nobody ∧ saved = false := by
  cases heard <;> cases saved <;> simp [plan]

/-- A start's result is what its plan and its program's start make of it. -/
theorem result_eq (heard : Heard) (saved : Bool) (fails : Option Spawn.Failure) :
    result heard saved fails =
      match plan heard saved with
      | .take =>
        match fails with
        | none => .started
        | some why => .failed why
      | holder => .held holder := rfl

/-- **One owner a name**: a start's program runs exactly when no session, live, ended or saved,
holds the name and the program could start; a session that holds the name keeps it, as `plan` says
which; and a program that could not start under a name no session holds fails for its own reason,
whatever it is. -/
public theorem start_one_owner (heard : Heard) (saved : Bool) (fails : Option Spawn.Failure) :
    (result heard saved fails = .started ↔ heard = .nobody ∧ saved = false ∧ fails = none) ∧
      (∀ holder,
        result heard saved fails = .held holder ↔ plan heard saved = holder ∧ holder ≠ .take) ∧
      (∀ why,
        result heard saved fails = .failed why ↔
          heard = .nobody ∧ saved = false ∧ fails = some why) := by
  cases heard <;> cases saved <;> cases fails <;> simp [result, plan]

/-- **`resume` starts only a saved session**: it runs a program exactly when no daemon answers for
the name and a saved session holds it, -/
theorem resumePlan_resume_iff (heard : Heard) (saved : Bool) :
    resumePlan heard saved = .resume ↔ heard = .nobody ∧ saved = true := by
  cases heard <;> cases saved <;> simp [resumePlan]

/-- …and starts nothing for a name no session holds. -/
theorem resumePlan_missing_iff (heard : Heard) (saved : Bool) :
    resumePlan heard saved = .missing ↔ heard = .nobody ∧ saved = false := by
  cases heard <;> cases saved <;> simp [resumePlan]

/-- A report reads back as itself. -/
theorem decode_encode (r : Report) : Report.decode r.encode = some r := by
  cases r with
  | saved why => rfl
  | failed status why => rfl
  | missing why => rfl
  | _ => rfl

/-- A session runs exactly the program and words it was given, and without a command its shell,
alone. -/
theorem programOf_exact (shell : String) (argv : List String) :
    programOf shell argv = (argv.headD shell, (argv.drop 1).toArray) := by cases argv <;> rfl

/-- A session's program starts with every signal at its default action, none blocked, no
descriptor open past the three of its terminal, and its opt-out of transparent huge pages
cleared. -/
theorem reset_clean :
    reset.dispositions = true ∧
      reset.mask = true ∧ reset.descriptors = true ∧ reset.hugePages = true := ⟨rfl, rfl, rfl, rfl⟩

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

/-- A command answers that the program runs exactly when the daemon took the ticket and said that
the program runs. -/
theorem answer_eq_started_iff (took : Bool) (said : Option Bool) :
    answer took said = .started ↔ took = false ∧ said = some true := by
  cases took <;>
    cases said with
    | none => simp [answer]
    | some runs => cases runs <;> simp [answer]

/-- A command that took the ticket answers that the program does not run. -/
theorem answer_command (said : Option Bool) : answer true said = .notStarted := by
  cases said with
  | none => rfl
  | some runs => cases runs <;> rfl

/-- A command says that it cannot tell whether the program runs exactly when the daemon took the
ticket and did not say. -/
theorem answer_eq_unknown_iff (took : Bool) (said : Option Bool) :
    answer took said = .unknown ↔ took = false ∧ said = none := by
  cases took <;>
    cases said with
    | none => simp [answer]
    | some runs => cases runs <;> simp [answer]

/-- What holds of every request reached: before anyone takes the ticket nothing has happened;
when the command took it the program does not run and the command said so; when the daemon took
it, the program does not run before the daemon decides, before which the command answers only
that it cannot tell, and otherwise the command answers that or what the program does; and the
program runs only once a save on disk holds its session. -/
theorem reachable_inv {r : Request} (h : Reachable proceeds begins answer r) :
    (r.taker = none → r.settled = false ∧ r.runs = false ∧ r.answer = none) ∧
      (r.taker = some .command → r.runs = false ∧ r.answer = some .notStarted) ∧
      (r.taker = some .daemon →
        (r.settled = false → r.runs = false ∧ (r.answer = none ∨ r.answer = some .unknown)) ∧
          ∀ a, r.answer = some a → a = .unknown ∨ a = answer false (some r.runs)) ∧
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
          rcases ha with ha | ha <;> cases saved <;> simp [ha, begins]
    | commandTakes free unanswered =>
      obtain ⟨_, hr, _⟩ := hnone free
      simp [hr, answer]
    | commandAnswers lost decided unanswered =>
      exact ⟨by simp [lost], by simp [lost], by simp [lost, decided], hsaved⟩
    | commandGivesUp lost
      unanswered =>
      refine ⟨by simp [lost], by simp [lost], fun _ => ⟨fun fresh => ?_, fun a told => ?_⟩, hsaved⟩
      · exact ⟨((hdmn lost).1 fresh).1, .inr rfl⟩
      · exact .inl (Option.some.inj told).symm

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
      | daemon =>
        rcases (hdmn ht).2 _ hs with told | told
        · exact absurd told (by decide)
        · exact Option.some.inj ((answer_eq_started_iff false (some r.runs)).mp told.symm).2
  refine ⟨runs, fun hs => hsaved (runs hs), fun hn => ?_⟩
  cases ht : r.taker with
  | none =>
    obtain ⟨_, _, ha⟩ := hnone ht
    simp [ha] at hn
  | some t =>
    cases t with
    | command => exact (hcmd ht).1
    | daemon =>
      rcases (hdmn ht).2 _ hn with told | told
      · exact absurd told (by decide)
      · cases hruns : r.runs with
        | false => rfl
        | true => simp [answer, hruns] at told

/-- **A daemon that took a request's ticket starts its program.** At a request whose daemon holds
the ticket undecided, its decision with a save on disk holding the session and a program that
could start runs the program. -/
theorem daemon_runs {r : Request} (held : r.taker = some .daemon) (fresh : r.settled = false) :
    ∃ s, Step proceeds begins answer r s ∧ s.saved = true ∧ s.runs = true :=
  ⟨_, .daemonDecides r (by simp [held]) fresh true true, rfl, by simp [held, proceeds, begins]⟩

end Linger.Session.Start
