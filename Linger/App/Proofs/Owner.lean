module

public import Linger.App.CoreSpec
import all Linger.Session.CoreCode.Start
import all Linger.Session.CoreCode.Claim
import Linger.Session.CoreCode.Names
import Linger.Session.CoreCode.Process
import all Linger.Import.CoreCode.Resurrect
import all Linger.Session.Proofs.Claim
import all Linger.Session.Proofs.Start

/-! # A session has at most one owner

`one_owner` states who a session's leases, a start, a request's answer, an import of a saved
pane and a release of a name's locks leave holding the name, and that a process acts as a
session's owner exactly when it holds both its locks, as `Linger.App.OneOwner`. The
headlines it took the place of are derived here of any parts that meet it, and it is proved of
linger's own, where the operating system grants each lock to one process at a time
(`Session.Claim.Exclusive`). -/

public section

namespace Linger.App

variable {V : Type} {grant : Session.Claim.State → Nat → Nat → Bool} {N : Session.Names.Directory}
  {P : Session.Process} {I : Import.Importer V}

/-- **The leases' `one_owner`, which the new `one_owner` took in**: of any parts that meet it, at
every state the leases reach, two processes that have entered leases sharing a resource are
one. -/
theorem OneOwner.one_owner (h : OneOwner grant N P I) {s : Session.Claim.State}
    (reached : Session.Claim.Reachable grant N.enters s) {a b resource : Nat}
    {left right : Session.Claim.Lease} (ha : s.active a = some left) (hb : s.active b = some right)
    (leftUses : left.Uses resource) (rightUses : right.Uses resource) : a = b :=
  h.1 s reached a b resource left right ha hb leftUses rightUses

/-- **`start_plan`, which `one_owner` replaced**: of any parts that meet it, a start takes a name
exactly when no daemon answers for it and no saved session holds it, and otherwise the session that
holds it keeps it, a live one first, then one that ended. -/
theorem OneOwner.start_plan (h : OneOwner grant N P I) (heard : Session.Start.Heard) (saved : Bool)
    (fails : Option Session.Spawn.Failure) :
    ((∀ p, P.result heard saved fails ≠ .held p) ↔ heard = .nobody ∧ saved = false) ∧
      (P.result heard saved fails = .held .running ↔ heard = .live) ∧
      (P.result heard saved fails = .held .ending ↔ heard = .ended) ∧
      (P.result heard saved fails = .held .saved ↔ heard = .nobody ∧ saved = true) := by
  rw [h.2.1.2.1]
  cases heard <;> cases saved <;> cases fails <;>
    simp [Session.Start.expected, Session.Start.planOf]

/-- **`start_one_owner`, which `one_owner` replaced**: of any parts that meet it, a start runs its
program exactly when no daemon answers for the name, no saved session holds it and the program
starts, a session that holds the name keeps it, as `Session.Start.planOf` says which, and a program
that cannot start fails for its own reason. -/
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

/-- Of any parts that meet `one_owner`, a resume runs a saved session's program again exactly when
no daemon answers for the name and a saved session holds it, finds no session exactly when neither
holds it, and otherwise leaves the session that holds the name as it is, a live one first, then one
whose daemon holds the name for its last writes. -/
theorem OneOwner.resume_plan (h : OneOwner grant N P I) (heard : Session.Start.Heard)
    (saved : Bool) :
    (P.resumes heard saved = .resume ↔ heard = .nobody ∧ saved = true) ∧
      (P.resumes heard saved = .missing ↔ heard = .nobody ∧ saved = false) ∧
      (P.resumes heard saved = .running ↔ heard = .live) ∧
      (P.resumes heard saved = .ending ↔ heard = .ended) := by
  rw [h.2.1.2.2]
  cases heard <;> cases saved <;> simp [Session.Start.resumeOf, Session.Start.planOf]

/-- Of any parts that meet `one_owner`, an ask of a daemon's `info` whose connection was lost, or
silent through its wait, tells nothing of the daemon that answers for the name. -/
theorem OneOwner.lost_tells_nothing (h : OneOwner grant N P I) :
    P.heard .lost = none ∧ P.heard .silent = none := ⟨h.2.1.1.1 .lost, h.2.1.1.1 .silent⟩

/-- Of any parts that meet `one_owner`, a look at a name's socket whose connect failed tells that
no daemon answers for the name exactly when its queue of connections was not full, and nothing when
it was, whose listener lives. -/
theorem OneOwner.unreached_heard (h : OneOwner grant N P I) (failure : Os.Connect.Failure) :
    P.heard (P.unreached failure) = if failure = .busy then none else some .nobody := by
  rw [h.2.1.1.2, h.2.1.1.1]
  cases failure <;> rfl

/-- **`start_answer_true`, which `one_owner` replaced**: of any parts that meet it, at every state
a request reaches, a command says its program started only when it runs, and that it did not
only when it does not. -/
theorem OneOwner.start_answer_true (h : OneOwner grant N P I) (r : Session.Start.Request)
    (reached : Session.Start.Reachable P.runs P.begins P.answer r) :
    (r.answer = some .started → r.runs = true) ∧ (r.answer = some .notStarted → r.runs = false) :=
  ⟨(h.2.2.1 r reached).1, (h.2.2.1 r reached).2.2.1⟩

/-- Of any parts that meet `one_owner`, at every state a request reaches, a command says its
program started only once a save on disk holds its session. -/
theorem OneOwner.start_saved (h : OneOwner grant N P I) (r : Session.Start.Request)
    (reached : Session.Start.Reachable P.runs P.begins P.answer r) :
    r.answer = some .started → r.saved = true := (h.2.2.1 r reached).2.1

/-- Of any parts that meet `one_owner`, at every state a request reaches where the daemon holds its
ticket undecided, the daemon's decision with a save on disk and a program that could start runs
the program. -/
theorem OneOwner.start_runs (h : OneOwner grant N P I) (r : Session.Start.Request)
    (reached : Session.Start.Reachable P.runs P.begins P.answer r) (held : r.taker = some .daemon)
    (fresh : r.settled = false) :
    ∃ s, Session.Start.Step P.runs P.begins P.answer r s ∧ s.saved = true ∧ s.runs = true :=
  (h.2.2.1 r reached).2.2.2 held fresh

/-- Of any parts that meet `one_owner`, a daemon that took a request's ticket decides to run its
program, and decides to begin it when a save on disk holds its session. -/
theorem OneOwner.runs_begins (h : OneOwner grant N P I) :
    P.runs true = true ∧ P.begins true = true := by
  have taken : Session.Start.Reachable P.runs P.begins P.answer _ :=
    .step .init (.daemonTakes {} rfl)
  obtain ⟨s, step, saved, runs⟩ := h.start_runs _ taken rfl rfl
  cases step with
  | daemonTakes free => simp at free
  | daemonDecides _ _ saved' ok =>
    change saved' = true at saved
    subst saved
    simp at runs
    exact runs.1
  | commandTakes free _ => simp at free
  | commandAnswers _ decided _ => simp at decided
  | commandGivesUp => simp at runs

/-- Of any parts that meet `one_owner`, a daemon decides at its commit point to go on exactly when
it took the request's ticket, as linger's `Session.Start.proceeds` does: the start clause is no
weaker than a pin of `runs`. -/
theorem OneOwner.runs_pinned (h : OneOwner grant N P I) (took : Bool) : P.runs took = took := by
  obtain ⟨runs, begins⟩ := h.runs_begins
  cases took with
  | true => exact runs
  | false =>
    -- the command takes the ticket and answers, and the daemon then decides with a save on disk
    -- and a program that could start
    have taken : Session.Start.Reachable P.runs P.begins P.answer _ :=
      .step .init (.commandTakes {} rfl rfl)
    have decided := Session.Start.Reachable.step taken (.daemonDecides _ rfl rfl true true)
    obtain ⟨started, -, -, -⟩ := h.2.2.1 _ taken
    obtain ⟨-, -, idle, -⟩ := h.2.2.1 _ decided
    cases answered : P.answer true (some false) with
    | started =>
      have ran := started (by simp [answered])
      simp at ran
    | notStarted =>
      have ran := idle (by simp [answered])
      have lost : (Session.Start.Taker.command == .daemon) = false := by decide
      simpa [begins, lost] using ran
    | unknown => exact absurd (h.2.2.2.1 _ _ answered).1 (by decide)

/-- Of any parts that meet `one_owner`, a daemon decides to begin a session's program exactly when
a save on disk holds the session, as linger's `Session.Start.begins` does: the start clause is no
weaker than a pin of `begins`. -/
theorem OneOwner.begins_pinned (h : OneOwner grant N P I) (saved : Bool) :
    P.begins saved = saved := by
  obtain ⟨runs, begins⟩ := h.runs_begins
  cases saved with
  | true => exact begins
  | false =>
    -- the daemon takes the ticket and decides with no save on disk and a program that could
    -- start, and the command then answers
    have taken : Session.Start.Reachable P.runs P.begins P.answer _ :=
      .step .init (.daemonTakes {} rfl)
    have decided := Session.Start.Reachable.step taken (.daemonDecides _ rfl rfl false true)
    have told := Session.Start.Reachable.step decided (.commandAnswers _ rfl rfl rfl)
    obtain ⟨-, unsaved, idle, -⟩ := h.2.2.1 _ told
    cases begun : P.begins false with
    | false => rfl
    | true =>
      cases answered : P.answer false (some true) with
      | started =>
        have kept := unsaved (by simp [runs, begun, answered])
        simp at kept
      | notStarted =>
        have ran := idle (by simp [runs, begun, answered])
        simp [runs, begun] at ran
      | unknown => exact absurd (h.2.2.2.1 _ _ answered).2 (by decide)

/-- **`listed_unrecorded`, which `one_owner` replaced**: of any parts that meet it, an import
offers exactly the panes no record holds. -/
theorem OneOwner.listed_unrecorded (h : OneOwner grant N P I) (records : Session.Records)
    (panes : List Import.Resurrect.Pane) (pane : Import.Resurrect.Pane) :
    pane ∈ I.listed records panes ↔ pane ∈ panes ∧ records.holds pane.name = false := by
  rw [h.2.2.2.2.1]
  simp

/-- **`adopt_exclusive`, which `one_owner` replaced**: of any parts that meet it, an attach or a
resume of a saved pane writes the pane's checkpoint only when no record holds its name. -/
theorem OneOwner.adopt_exclusive (h : OneOwner grant N P I) (records : Session.Records)
    (pane : Import.Resurrect.Pane) (contents : Option String) :
    I.adopt records pane contents =
      if records.holds pane.name then none else some (I.checkpoint pane contents) :=
  h.2.2.2.2.2.1 records pane contents

/-- **`locks_named`, which `one_owner` replaced**: of any parts that meet it, a release of a
name's locks, where every lock is the name's or one a record holds, keeps the records, every lock
a record holds, and only such locks. -/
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

/-! ## linger's owners -/

/-- linger's start comes to what `Session.Start.expected` says. -/
theorem result_expected (heard : Session.Start.Heard) (saved : Bool)
    (fails : Option Session.Spawn.Failure) :
    Session.Start.result heard saved fails = Session.Start.expected heard saved fails := by
  cases heard <;> cases saved <;> cases fails <;> rfl

/-- linger's ask of a daemon's `info` tells what `Session.Start.heardOf` says. -/
theorem heard_heardOf (look : Session.Start.Look) :
    Session.Start.heard look = Session.Start.heardOf look := by cases look <;> rfl

/-- linger's look at a name's socket whose connect failed comes to what
`Session.Start.unreachedOf` says. -/
theorem unreached_unreachedOf (failure : Os.Connect.Failure) :
    Session.Start.unreached failure = Session.Start.unreachedOf failure := by cases failure <;> rfl

/-- linger's resume comes to what `Session.Start.resumeOf` says. -/
theorem resumePlan_resumeOf (heard : Session.Start.Heard) (saved : Bool) :
    Session.Start.resumePlan heard saved = Session.Start.resumeOf heard saved := by
  cases heard <;> cases saved <;> rfl

/-- linger's session has at most one owner, where the operating system grants each lock to one
process at a time. -/
theorem one_owner_holds (grant : Session.Claim.State → Nat → Nat → Bool)
    (exclusive : Session.Claim.Exclusive grant) :
    OneOwner grant Session.names Session.process Import.impl :=
  ⟨fun _ reached _ _ _ _ _ ha hb leftUses rightUses =>
    Session.Claim.at_most_one_owner exclusive reached ha hb leftUses rightUses,
    ⟨⟨heard_heardOf, unreached_unreachedOf⟩, result_expected, resumePlan_resumeOf⟩, fun _ reached =>
      have ⟨runs, saved, idle⟩ := Session.Start.answer_true reached
      ⟨runs, saved, idle, Session.Start.daemon_runs⟩,
    fun took said => (Session.Start.answer_eq_unknown_iff took said).mp, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## For the kills -/

/-- An operating system that grants every free lock, and only a free one. -/
def freeGrant : Session.Claim.State → Nat → Nat → Bool := fun s _ resource =>
  s.locks resource == none

/-- An operating system that grants only free locks grants each lock to one process at a time. -/
theorem freeGrant_exclusive : Session.Claim.Exclusive freeGrant := fun s _ resource granted => by
  simpa [freeGrant] using granted

end Linger.App
