module

public import Linger.App.CoreSpec
import all Linger.Session.CoreCode.Start
import all Linger.Session.CoreCode.Claim
import Linger.Session.CoreCode.Names
import Linger.Session.CoreCode.Process
import all Linger.Import.CoreCode.Resurrect
import all Linger.Session.Proofs.Claim
import all Linger.Session.Proofs.Start

public section

namespace Linger.App

variable {V : Type} {grant : Session.Claim.State → Nat → Nat → Bool} {N : Session.Names.Directory}
  {P : Session.Process} {I : Import.Importer V}

theorem OneOwner.one_owner (h : OneOwner grant N P I) {s : Session.Claim.State}
    (reached : Session.Claim.Reachable grant N.enters s) {a b resource : Nat}
    {left right : Session.Claim.Lease} (ha : s.active a = some left) (hb : s.active b = some right)
    (leftUses : left.Uses resource) (rightUses : right.Uses resource) : a = b :=
  h.1 s reached a b resource left right ha hb leftUses rightUses

theorem OneOwner.start_plan (h : OneOwner grant N P I) (heard : Session.Start.Heard) (saved : Bool)
    (fails : Option Session.Spawn.Failure) :
    ((∀ p, P.result heard saved fails ≠ .held p) ↔ heard = .nobody ∧ saved = false) ∧
      (P.result heard saved fails = .held .running ↔ heard = .live) ∧
      (P.result heard saved fails = .held .ending ↔ heard = .ended) ∧
      (P.result heard saved fails = .held .saved ↔ heard = .nobody ∧ saved = true) := by
  rw [h.2.1.2.1]
  cases heard <;> cases saved <;> cases fails <;>
    simp [Session.Start.expected, Session.Start.planOf]

theorem OneOwner.start_one_owner (h : OneOwner grant N P I) (heard : Session.Start.Heard)
    (saved : Bool) (fails : Option Session.Spawn.Failure) :
    (P.result heard saved fails = .started ↔ heard = .nobody ∧ saved = false ∧ fails = none) ∧
      (∀ p,
        P.result heard saved fails = .held p ↔ Session.Start.planOf heard saved = p ∧ p ≠ .take) ∧
      ∀ why,
        P.result heard saved fails = .failed why ↔
          heard = .nobody ∧ saved = false ∧ fails = some why := by
  rw [h.2.1.2.1]
  refine ⟨?_, fun p => ?_, fun why => ?_⟩ <;> cases heard <;> cases saved <;> cases fails <;>
    (try cases p) <;>
    simp [Session.Start.expected, Session.Start.planOf]

theorem OneOwner.resume_plan (h : OneOwner grant N P I) (heard : Session.Start.Heard)
    (saved : Bool) :
    (P.resumes heard saved = .resume ↔ heard = .nobody ∧ saved = true) ∧
      (P.resumes heard saved = .missing ↔ heard = .nobody ∧ saved = false) ∧
      (P.resumes heard saved = .running ↔ heard = .live) ∧
      (P.resumes heard saved = .ending ↔ heard = .ended) := by
  rw [h.2.1.2.2]
  cases heard <;> cases saved <;> simp [Session.Start.resumeOf, Session.Start.planOf]

theorem OneOwner.lost_tells_nothing (h : OneOwner grant N P I) :
    P.heard .lost = none ∧ P.heard .silent = none := ⟨h.2.1.1.1 .lost, h.2.1.1.1 .silent⟩

theorem OneOwner.unreached_heard (h : OneOwner grant N P I) (failure : Os.Connect.Failure) :
    P.heard (P.unreached failure) = if failure = .busy then none else some .nobody := by
  rw [h.2.1.1.2, h.2.1.1.1]
  cases failure <;> rfl

theorem OneOwner.start_answer_true (h : OneOwner grant N P I) (r : Session.Start.Request)
    (reached : Session.Start.Reachable P.runs P.begins P.answer r) :
    (r.answer = some .started → r.runs = true) ∧ (r.answer = some .notStarted → r.runs = false) :=
  ⟨(h.2.2.1 r reached).1, (h.2.2.1 r reached).2.1⟩

theorem OneOwner.start_runs (h : OneOwner grant N P I) (r : Session.Start.Request)
    (reached : Session.Start.Reachable P.runs P.begins P.answer r) (held : r.taker = some .daemon)
    (fresh : r.settled = false) (saved : Bool) :
    ∃ s, Session.Start.Step P.runs P.begins P.answer r s ∧ s.saved = saved ∧ s.runs = true :=
  (h.2.2.1 r reached).2.2 held fresh saved

theorem OneOwner.runs_begins (h : OneOwner grant N P I) (saved : Bool) :
    P.runs true = true ∧ P.begins saved = true := by
  have taken : Session.Start.Reachable P.runs P.begins P.answer _ :=
    .step .init (.daemonTakes {} rfl)
  obtain ⟨s, step, held, runs⟩ := h.start_runs _ taken rfl rfl saved
  cases step with
  | daemonTakes free => simp at free
  | daemonDecides _ _ saved' ok =>
    change saved' = saved at held
    subst held
    simp at runs
    exact runs.1
  | commandTakes free _ => simp at free
  | commandGoes free _ => simp at free
  | commandAnswers _ decided _ => simp at decided
  | commandGivesUp => simp at runs

theorem OneOwner.runs_pinned (h : OneOwner grant N P I) (took : Bool) : P.runs took = took := by
  obtain ⟨runs, begins⟩ := h.runs_begins true
  cases took with
  | true => exact runs
  | false =>
    have taken : Session.Start.Reachable P.runs P.begins P.answer _ :=
      .step .init (.commandTakes {} rfl rfl)
    have decided := Session.Start.Reachable.step taken (.daemonDecides _ rfl rfl true true)
    obtain ⟨started, -, -⟩ := h.2.2.1 _ taken
    obtain ⟨-, idle, -⟩ := h.2.2.1 _ decided
    cases answered : P.answer true (some false) with
    | started =>
      have ran := started (by simp [answered])
      simp at ran
    | notStarted =>
      have ran := idle (by simp [answered])
      have lost : (Session.Start.Taker.command == .daemon) = false := by decide
      simpa [begins, lost] using ran
    | unknown => exact absurd (h.2.2.2.1 _ _ answered).1 (by decide)

theorem OneOwner.begins_pinned (h : OneOwner grant N P I) (saved : Bool) : P.begins saved = true :=
  (h.runs_begins saved).2

theorem OneOwner.listed_unrecorded (h : OneOwner grant N P I) (records : Session.Records)
    (panes : List Import.Resurrect.Pane) (pane : Import.Resurrect.Pane) :
    pane ∈ I.listed records panes ↔ pane ∈ panes ∧ records.holds pane.name = false := by
  rw [h.2.2.2.2.1]
  simp

theorem OneOwner.adopt_exclusive (h : OneOwner grant N P I) (records : Session.Records)
    (pane : Import.Resurrect.Pane) (contents : Option String) :
    I.adopt records pane contents =
      if records.holds pane.name then none else some (I.checkpoint pane contents) :=
  h.2.2.2.2.2.1 records pane contents

theorem OneOwner.locks_named (h : OneOwner grant N P I) (records : Session.Records) (name : String)
    (before : ∀ held ∈ records.locks, held = name ∨ records.holds held = true) :
    (N.release records name).sockets = records.sockets ∧
      (N.release records name).notifies = records.notifies ∧
      (N.release records name).checkpoints = records.checkpoints ∧
      (N.release records name).endings = records.endings ∧
      (∀ held ∈ records.locks, records.holds held = true → held ∈ (N.release records name).locks) ∧
      ∀ held ∈ (N.release records name).locks, (N.release records name).holds held = true := by
  rw [h.2.2.2.2.2.2.1]
  refine ⟨rfl, rfl, rfl, rfl, fun held member holds => ?_, fun held member => ?_⟩
  · simp [Session.Locks.releaseOf, member, holds]
  · simp only [Session.Locks.releaseOf, List.mem_filter, Bool.or_eq_true, bne_iff_ne,
      ne_eq] at member
    obtain ⟨member, kept⟩ := member
    have named : records.holds held = true := by
      rcases before held member with same | holds
      · rcases kept with other | holds
        · exact absurd same other
        · exact holds
      · exact holds
    simpa [Session.Locks.releaseOf, Session.Records.holds] using named

end Linger.App

end

namespace Linger.App

theorem result_expected (heard : Session.Start.Heard) (saved : Bool)
    (fails : Option Session.Spawn.Failure) :
    Session.Start.result heard saved fails = Session.Start.expected heard saved fails := by
  cases heard <;> cases saved <;> cases fails <;> rfl

theorem heard_heardOf (look : Session.Start.Look) :
    Session.Start.heard look = Session.Start.heardOf look := by cases look <;> rfl

theorem unreached_unreachedOf (failure : Os.Connect.Failure) :
    Session.Start.unreached failure = Session.Start.unreachedOf failure := by cases failure <;> rfl

theorem resumePlan_resumeOf (heard : Session.Start.Heard) (saved : Bool) :
    Session.Start.resumePlan heard saved = Session.Start.resumeOf heard saved := by
  cases heard <;> cases saved <;> rfl

theorem one_owner_holds (grant : Session.Claim.State → Nat → Nat → Bool)
    (exclusive : Session.Claim.Exclusive grant) :
    OneOwner grant Session.names Session.process Import.impl :=
  ⟨fun _ reached _ _ _ _ _ ha hb leftUses rightUses =>
    Session.Claim.at_most_one_owner exclusive reached ha hb leftUses rightUses,
    ⟨⟨heard_heardOf, unreached_unreachedOf⟩, result_expected, resumePlan_resumeOf⟩, fun _ reached =>
      have ⟨runs, idle⟩ := Session.Start.answer_true reached
      ⟨runs, idle, Session.Start.daemon_runs⟩,
    fun took said => (Session.Start.answer_eq_unknown_iff took said).mp, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def freeGrant : Session.Claim.State → Nat → Nat → Bool := fun s _ resource =>
  s.locks resource == none

theorem freeGrant_exclusive : Session.Claim.Exclusive freeGrant := fun s _ resource granted => by
  simpa [freeGrant] using granted

end Linger.App
