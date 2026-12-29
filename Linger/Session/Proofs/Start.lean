module

public import Linger.Session.CoreCode.Start
import all Linger.Session.CoreCode.Start

namespace Linger.Session.Start

theorem plan_eq (heard : Heard) (saved : Bool) :
    plan heard saved =
      match heard with
      | .live => .running
      | .ended => .ending
      | .nobody => if saved then .saved else .take := rfl

public theorem plan_take_iff (heard : Heard) (saved : Bool) :
    plan heard saved = .take ↔ heard = .nobody ∧ saved = false := by
  cases heard <;> cases saved <;> simp [plan]

theorem result_eq (heard : Heard) (saved : Bool) (fails : Option Spawn.Failure) :
    result heard saved fails =
      match plan heard saved with
      | .take =>
        match fails with
        | none => .started
        | some why => .failed why
      | holder => .held holder := rfl

public theorem start_one_owner (heard : Heard) (saved : Bool) (fails : Option Spawn.Failure) :
    (result heard saved fails = .started ↔ heard = .nobody ∧ saved = false ∧ fails = none) ∧
      (∀ holder,
        result heard saved fails = .held holder ↔ plan heard saved = holder ∧ holder ≠ .take) ∧
      (∀ why,
        result heard saved fails = .failed why ↔
          heard = .nobody ∧ saved = false ∧ fails = some why) := by
  cases heard <;> cases saved <;> cases fails <;> simp [result, plan]

theorem resumePlan_resume_iff (heard : Heard) (saved : Bool) :
    resumePlan heard saved = .resume ↔ heard = .nobody ∧ saved = true := by
  cases heard <;> cases saved <;> simp [resumePlan]

theorem resumePlan_missing_iff (heard : Heard) (saved : Bool) :
    resumePlan heard saved = .missing ↔ heard = .nobody ∧ saved = false := by
  cases heard <;> cases saved <;> simp [resumePlan]

theorem decode_encode (r : Report) : Report.decode r.encode = some r := by
  cases r with
  | saved why => rfl
  | failed status why => rfl
  | missing why => rfl
  | _ => rfl

theorem programOf_exact (shell : String) (argv : List String) :
    programOf shell argv = (argv.headD shell, (argv.drop 1).toArray) := by cases argv <;> rfl

theorem reset_clean :
    reset.dispositions = true ∧
      reset.mask = true ∧ reset.descriptors = true ∧ reset.hugePages = true := ⟨rfl, rfl, rfl, rfl⟩

theorem failureStatus_exact (why : String) :
    failureStatus (.directory why) = 125 ∧
      failureStatus (.notFound why) = 127 ∧
      failureStatus (.notRunnable why) = 126 := ⟨rfl, rfl, rfl⟩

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

theorem proceeds_iff (took : Bool) : proceeds took = true ↔ took = true := Iff.rfl

theorem begins_true (saved : Bool) : begins saved = true := rfl

theorem answer_eq_started_iff (took : Bool) (said : Option Bool) :
    answer took said = .started ↔ took = false ∧ said = some true := by
  cases took <;>
    cases said with
    | none => simp [answer]
    | some runs => cases runs <;> simp [answer]

theorem answer_command (said : Option Bool) : answer true said = .notStarted := by
  cases said with
  | none => rfl
  | some runs => cases runs <;> rfl

theorem answer_eq_unknown_iff (took : Bool) (said : Option Bool) :
    answer took said = .unknown ↔ took = false ∧ said = none := by
  cases took <;>
    cases said with
    | none => simp [answer]
    | some runs => cases runs <;> simp [answer]

theorem reachable_inv {r : Request} (h : Reachable proceeds begins answer r) :
    (r.taker = none → r.settled = false ∧ r.runs = false ∧ r.answer = none) ∧
      (r.taker = some .command → r.runs = false ∧ (r.answer = none ∨ r.answer = some .notStarted)) ∧
      (r.taker = some .daemon →
        (r.settled = false → r.runs = false ∧ (r.answer = none ∨ r.answer = some .unknown)) ∧
          ∀ a, r.answer = some a → a = .unknown ∨ a = answer false (some r.runs)) := by
  induction h with
  | init => simp
  | @step r s _ hstep ih =>
    obtain ⟨hnone, hcmd, hdmn⟩ := ih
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
          rcases ha with ha | ha <;> simp [ha, proceeds]
        | daemon =>
          obtain ⟨_, ha⟩ := (hdmn ht).1 fresh
          rcases ha with ha | ha <;> simp [ha]
    | commandTakes free unanswered =>
      obtain ⟨_, hr, _⟩ := hnone free
      simp [hr, answer]
    | commandGoes free unanswered =>
      obtain ⟨_, hr, _⟩ := hnone free
      simp [hr, unanswered]
    | commandAnswers lost decided unanswered =>
      exact ⟨by simp [lost], by simp [lost], by simp [lost, decided]⟩
    | commandGivesUp lost
      unanswered =>
      refine ⟨by simp [lost], by simp [lost], fun _ => ⟨fun fresh => ?_, fun a told => ?_⟩⟩
      · exact ⟨((hdmn lost).1 fresh).1, .inr rfl⟩
      · exact .inl (Option.some.inj told).symm

theorem answer_true {r : Request} (h : Reachable proceeds begins answer r) :
    (r.answer = some .started → r.runs = true) ∧
      (r.answer = some .notStarted → r.runs = false) := by
  obtain ⟨hnone, hcmd, hdmn⟩ := reachable_inv h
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
        rcases ha with ha | ha <;> simp [ha] at hs
      | daemon =>
        rcases (hdmn ht).2 _ hs with told | told
        · exact absurd told (by decide)
        · exact Option.some.inj ((answer_eq_started_iff false (some r.runs)).mp told.symm).2
  refine ⟨runs, fun hn => ?_⟩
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

theorem daemon_runs {r : Request} (held : r.taker = some .daemon) (fresh : r.settled = false)
    (saved : Bool) : ∃ s, Step proceeds begins answer r s ∧ s.saved = saved ∧ s.runs = true :=
  ⟨_, .daemonDecides r (by simp [held]) fresh saved true, rfl, by simp [held, proceeds, begins]⟩

end Linger.Session.Start
