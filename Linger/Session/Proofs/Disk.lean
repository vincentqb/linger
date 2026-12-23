module

public import Linger.Session.CoreSpec
import Linger.Session.CoreCode.Process
import all Linger.Session.CoreCode.Disk

/-! # A fence asks each act once, as what owes it rises

A fence's gate holds what it heard (`Disk.hear`). Given that each write lands or fails at most
once, what the fence decided stays decided as it hears more (`decision_append`), and so does each
undo it owes (`undoing_append`) and the name's release (`releasing_append`). It asks each act as
what owes it rises, so it asks each once, and once it owes the release it asks nothing more, so
the release is its last act (`told_holds`); and the disk holds, of each kind, what the fence's last
word on it left (`undone_holds`). -/

namespace Linger.Session.Disk

/-! ## What a fence heard in time -/

theorem takeWhile_prefix {α : Type} (p : α → Bool) (l m : List α) :
    ∃ r, (l ++ m).takeWhile p = l.takeWhile p ++ r := by
  induction l with
  | nil => exact ⟨m.takeWhile p, by simp⟩
  | cons a l ih =>
    obtain ⟨r, h⟩ := ih
    cases pa : p a
    · exact ⟨[], by simp [pa]⟩
    · exact ⟨r, by simp [pa, h]⟩

theorem takeWhile_stop {α : Type} (p : α → Bool) (l m : List α) :
    (∃ a ∈ l, p a = false) → (l ++ m).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro stop
    cases pa : p a
    · simp [pa]
    · obtain ⟨b, mem, pb⟩ := stop
      rcases List.mem_cons.mp mem with same | mem
      · subst same
        simp [pa] at pb
      · simp [pa, ih ⟨b, mem, pb⟩]

theorem inTime_prefix (dl : Nat) (l m : List Op) : ∃ r, inTime dl (l ++ m) = inTime dl l ++ r := by
  unfold inTime
  exact takeWhile_prefix _ l m

theorem inTime_subset (dl : Nat) (l : List Op) : ∀ op ∈ inTime dl l, op ∈ l := by
  unfold inTime
  exact fun _ mem => List.takeWhile_subset _ mem

theorem inTime_late {dl : Nat} {l : List Op} (m : List Op) (h : late dl l = true) :
    inTime dl (l ++ m) = inTime dl l := by
  unfold inTime
  apply takeWhile_stop
  unfold late at h
  obtain ⟨op, mem, h⟩ := List.any_eq_true.mp h
  refine ⟨op, mem, ?_⟩
  cases op with
  | tick now =>
    simp at h ⊢
    omega
  | lands k => simp at h
  | fails k => simp at h

theorem late_append (dl : Nat) (l m : List Op) : late dl (l ++ m) = (late dl l || late dl m) := by
  simp only [late, List.any_append]

theorem allLand_iff {waits : List Kind} {ops : List Op} :
    allLand waits ops = true ↔ ∀ k ∈ waits, Op.lands k ∈ ops := by simp [allLand]

theorem anyFails_iff {waits : List Kind} {ops : List Op} :
    anyFails waits ops = true ↔ ∃ k ∈ waits, Op.fails k ∈ ops := by simp [anyFails]

theorem allDone_iff {waits : List Kind} {ops : List Op} :
    allDone waits ops = true ↔ ∀ k ∈ waits, Op.lands k ∈ ops ∨ Op.fails k ∈ ops := by simp [allDone]

theorem isEmpty_false {a : List Op} (ne : a ≠ []) : (!a.isEmpty) = true := by
  cases a with
  | nil => exact absurd rfl ne
  | cons => rfl

/-! ## A decision, once reached, stays -/

theorem decision_nil (waits : List Kind) (dl : Nat) : decision waits dl [] = none := by
  unfold decision
  simp [late, anyFails, inTime]

theorem once_left {l m : List Op}
    (once : ∀ j, (l ++ m).count (.lands j) + (l ++ m).count (.fails j) ≤ 1) :
    ∀ j, l.count (.lands j) + l.count (.fails j) ≤ 1 := by
  intro j
  have := once j
  simp only [List.count_append] at this
  omega

theorem decision_append {waits : List Kind} {dl : Nat} {l : List Op} (m : List Op) {b : Bool}
    (once : ∀ j, (l ++ m).count (.lands j) + (l ++ m).count (.fails j) ≤ 1)
    (h : decision waits dl l = some b) : decision waits dl (l ++ m) = some b := by
  obtain ⟨r, hr⟩ := inTime_prefix dl l m
  have landed (all : allLand waits (inTime dl l) = true) :
    allLand waits (inTime dl (l ++ m)) = true := by
    rw [hr, allLand_iff]
    exact fun k mem => List.mem_append_left r (allLand_iff.mp all k mem)
  have failed (one : anyFails waits (inTime dl l) = true) :
    anyFails waits (inTime dl (l ++ m)) = true := by
    obtain ⟨k, mem, fails⟩ := anyFails_iff.mp one
    rw [hr]
    exact anyFails_iff.mpr ⟨k, mem, List.mem_append_left r fails⟩
  unfold decision at h ⊢
  by_cases c1 : (!l.isEmpty && allLand waits (inTime dl l)) = true
  · rw [ite_eq_left c1] at h
    cases h
    have ne : l ≠ [] := by
      rintro rfl
      simp at c1
    rw [Bool.and_eq_true] at c1
    have c1' : (!(l ++ m).isEmpty && allLand waits (inTime dl (l ++ m))) = true := by
      rw [Bool.and_eq_true]
      exact ⟨isEmpty_false (by simp [ne]), landed c1.2⟩
    rw [ite_eq_left c1']
  · rw [ite_eq_right c1] at h
    by_cases c2 : (late dl l || anyFails waits (inTime dl l)) = true
    · rw [ite_eq_left c2] at h
      cases h
      rw [Bool.or_eq_true] at c2
      have c2' : (late dl (l ++ m) || anyFails waits (inTime dl (l ++ m))) = true := by
        rw [Bool.or_eq_true]
        rcases c2 with lt | fl
        · exact .inl (by rw [late_append, lt, Bool.true_or])
        · exact .inr (failed fl)
      have c1' : ¬(!(l ++ m).isEmpty && allLand waits (inTime dl (l ++ m))) = true := by
        rw [Bool.and_eq_true]
        rintro ⟨-, all⟩
        rcases c2 with lt | fl
        · rw [inTime_late m lt] at all
          have ne : l ≠ [] := by
            rintro rfl
            simp [late] at lt
          exact c1 ((Bool.and_eq_true _ _).mpr ⟨isEmpty_false ne, all⟩)
        · obtain ⟨k, mem, fails⟩ := anyFails_iff.mp fl
          have landsIn := inTime_subset dl (l ++ m) _ (allLand_iff.mp all k mem)
          have failsIn : Op.fails k ∈ l ++ m := List.mem_append_left m (inTime_subset dl l _ fails)
          have := once k
          have := List.count_pos_iff.mpr landsIn
          have := List.count_pos_iff.mpr failsIn
          omega
      rw [ite_eq_right c1', ite_eq_left c2']
    · rw [ite_eq_right c2] at h
      cases h

/-! ## What a gate owes -/

theorem undoing_iff (f : Fence) (waits : List Kind) (dl : Nat) (l : List Op) (k : Kind) :
    (⟨f, waits, dl, l⟩ : Gate).undoing k = true ↔
      decision waits dl l = some false ∧ undoes f k = true ∧ k ∈ waits ∧ Op.lands k ∈ l := by
  simp [Gate.undoing, Gate.decided, and_assoc]

theorem releasing_iff (f : Fence) (waits : List Kind) (dl : Nat) (l : List Op) :
    (⟨f, waits, dl, l⟩ : Gate).releasing = true ↔
      (decision waits dl l).map (fun b => releases f (nextOf f b)) = some true ∧
        allDone waits l = true := by
  simp only [Gate.releasing, Gate.decided, Bool.and_eq_true, beq_iff_eq]

theorem undoing_append {f : Fence} {waits : List Kind} {dl : Nat} {l : List Op} (m : List Op)
    {k : Kind} (once : ∀ j, (l ++ m).count (.lands j) + (l ++ m).count (.fails j) ≤ 1)
    (h : (⟨f, waits, dl, l⟩ : Gate).undoing k = true) :
    (⟨f, waits, dl, l ++ m⟩ : Gate).undoing k = true := by
  obtain ⟨d, u, w, landed⟩ := (undoing_iff f waits dl l k).mp h
  exact
    (undoing_iff f waits dl (l ++ m) k).mpr
      ⟨decision_append m once d, u, w, List.mem_append_left m landed⟩

theorem releasing_append {f : Fence} {waits : List Kind} {dl : Nat} {l : List Op} (m : List Op)
    (once : ∀ j, (l ++ m).count (.lands j) + (l ++ m).count (.fails j) ≤ 1)
    (h : (⟨f, waits, dl, l⟩ : Gate).releasing = true) :
    (⟨f, waits, dl, l ++ m⟩ : Gate).releasing = true := by
  obtain ⟨d, done⟩ := (releasing_iff f waits dl l).mp h
  refine (releasing_iff f waits dl (l ++ m)).mpr ⟨?_, ?_⟩
  · cases e : decision waits dl l with
    | none =>
      rw [e] at d
      cases d
    | some b =>
      rw [decision_append m once e]
      rw [e] at d
      exact d
  · exact
      allDone_iff.mpr fun k mem =>
        (allDone_iff.mp done k mem).imp (List.mem_append_left m) (List.mem_append_left m)

theorem undoing_landed {f : Fence} {waits : List Kind} {dl : Nat} {l : List Op} {op : Op} {k : Kind}
    (once : ∀ j, (l ++ [op]).count (.lands j) + (l ++ [op]).count (.fails j) ≤ 1)
    (u : (⟨f, waits, dl, l⟩ : Gate).undoing k = true) : op ≠ Op.lands k := by
  intro same
  subst same
  obtain ⟨-, -, -, landed⟩ := (undoing_iff f waits dl l k).mp u
  have h1 := List.count_pos_iff.mpr landed
  have h2 := once k
  simp only [List.count_append, List.count_singleton_self] at h2
  omega

/-! ## What a fence asks as it hears -/

theorem hear_fst (f : Fence) (waits : List Kind) (dl : Nat) (l : List Op) (op : Op) :
    (hear (⟨f, waits, dl, l⟩ : Gate) op).1 = ⟨f, waits, dl, l ++ [op]⟩ := rfl

theorem hear_snd (f : Fence) (waits : List Kind) (dl : Nat) (l : List Op) (op : Op) :
    (hear (⟨f, waits, dl, l⟩ : Gate) op).2 =
      ((if (decision waits dl l).isNone then
            ((decision waits dl (l ++ [op])).map fun b => Act.next (nextOf f b)).toList
          else []) ++
          (kinds.filter fun k =>
                (⟨f, waits, dl, l ++ [op]⟩ : Gate).undoing k &&
                  !(⟨f, waits, dl, l⟩ : Gate).undoing k).map
            Act.undo) ++
        if
            (⟨f, waits, dl, l ++ [op]⟩ : Gate).releasing &&
              !(⟨f, waits, dl, l⟩ : Gate).releasing then
          [Act.release]
        else [] := rfl

theorem run_fst (f : Fence) (waits : List Kind) (dl : Nat) (l ops : List Op) :
    (run hear (⟨f, waits, dl, l⟩ : Gate) ops).1 = ⟨f, waits, dl, l ++ ops⟩ := by
  induction ops generalizing l with
  | nil => simp [run]
  | cons op ops ih =>
    simp only [run, hear_fst, ih]
    simp

theorem filterMap_next_hear (f : Fence) (waits : List Kind) (dl : Nat) (l : List Op) (op : Op) :
    (hear (⟨f, waits, dl, l⟩ : Gate) op).2.filterMap Act.next? =
      if (decision waits dl l).isNone then ((decision waits dl (l ++ [op])).map (nextOf f)).toList
      else [] := by
  have undos : ∀ ks : List Kind, (ks.map Act.undo).filterMap Act.next? = [] := by
    intro ks
    simp [Act.next?]
  have release : ∀ c : Bool, (if c = true then [Act.release] else []).filterMap Act.next? = [] := by
    intro c
    cases c <;> simp [Act.next?]
  have nexts :
    ∀ (c : Bool) (o : Option Bool),
      (if c = true then (o.map fun b => Act.next (nextOf f b)).toList else []).filterMap Act.next? =
        if c = true then (o.map (nextOf f)).toList else [] := by
    intro c o
    cases c <;> cases o <;> simp [Act.next?]
  rw [hear_snd, List.filterMap_append, List.filterMap_append, undos, release, nexts]
  simp only [List.append_nil]

theorem count_undos (p : Kind → Bool) (k : Kind) :
    ((kinds.filter p).map Act.undo).count (.undo k) = if p k = true then 1 else 0 := by
  cases k <;> simp only [kinds, List.filter_cons, List.filter_nil] <;> cases p Kind.checkpoint <;>
    cases p Kind.record <;>
    cases p Kind.final <;>
    cases p Kind.handoff <;>
    cases p Kind.log <;>
    simp

theorem count_undo_hear (f : Fence) (waits : List Kind) (dl : Nat) (l : List Op) (op : Op)
    (k : Kind) :
    (hear (⟨f, waits, dl, l⟩ : Gate) op).2.count (.undo k) =
      if
          ((⟨f, waits, dl, l ++ [op]⟩ : Gate).undoing k && !(⟨f, waits, dl, l⟩ : Gate).undoing k) =
            true then
        1
      else 0 := by
  have nexts :
    ∀ (c : Bool) (o : Option Bool),
      (if c = true then (o.map fun b => Act.next (nextOf f b)).toList else []).count (Act.undo k) =
        0 := by
    intro c o
    cases c <;> cases o <;> simp
  have release : ∀ c : Bool, (if c = true then [Act.release] else []).count (Act.undo k) = 0 := by
    intro c
    cases c <;> simp
  rw [hear_snd, List.count_append, List.count_append, nexts, release, count_undos]
  simp

theorem count_release_hear (f : Fence) (waits : List Kind) (dl : Nat) (l : List Op) (op : Op) :
    (hear (⟨f, waits, dl, l⟩ : Gate) op).2.count .release =
      if
          ((⟨f, waits, dl, l ++ [op]⟩ : Gate).releasing && !(⟨f, waits, dl, l⟩ : Gate).releasing) =
            true then
        1
      else 0 := by
  have nexts :
    ∀ (c : Bool) (o : Option Bool),
      (if c = true then (o.map fun b => Act.next (nextOf f b)).toList else []).count Act.release =
        0 := by
    intro c o
    cases c <;> cases o <;> simp
  have undos : ∀ ks : List Kind, (ks.map Act.undo).count Act.release = 0 := by
    intro ks
    simp [List.count_eq_zero]
  have release :
    ∀ c : Bool,
      (if c = true then [Act.release] else []).count Act.release = if c = true then 1 else 0 := by
    intro c
    cases c <;> simp
  rw [hear_snd, List.count_append, List.count_append, nexts, undos, release]
  simp

theorem undo_mem_hear (f : Fence) (waits : List Kind) (dl : Nat) (l : List Op) (op : Op)
    (k : Kind) :
    Act.undo k ∈ (hear (⟨f, waits, dl, l⟩ : Gate) op).2 ↔
      ((⟨f, waits, dl, l ++ [op]⟩ : Gate).undoing k && !(⟨f, waits, dl, l⟩ : Gate).undoing k) =
        true := by
  rw [← List.count_pos_iff, count_undo_hear]
  split <;> simp_all

/-- Once a gate owes the release, it asks nothing more. -/
theorem hear_quiet (f : Fence) (waits : List Kind) (dl : Nat) (l : List Op) (op : Op)
    (once : ∀ j, (l ++ [op]).count (.lands j) + (l ++ [op]).count (.fails j) ≤ 1)
    (r : (⟨f, waits, dl, l⟩ : Gate).releasing = true) :
    (hear (⟨f, waits, dl, l⟩ : Gate) op).2 = [] := by
  obtain ⟨d, done⟩ := (releasing_iff f waits dl l).mp r
  obtain ⟨b, db⟩ : ∃ b, decision waits dl l = some b := by
    cases e : decision waits dl l with
    | none =>
      rw [e] at d
      cases d
    | some b => exact ⟨b, rfl⟩
  have db' := decision_append [op] once db
  have undos :
    (kinds.filter fun k =>
        (⟨f, waits, dl, l ++ [op]⟩ : Gate).undoing k && !(⟨f, waits, dl, l⟩ : Gate).undoing k) =
      [] := by
    rw [List.filter_eq_nil_iff]
    intro k _ owed
    simp only [Bool.and_eq_true] at owed
    have u0 : (⟨f, waits, dl, l⟩ : Gate).undoing k = false := by simpa using owed.2
    obtain ⟨dk, uk, wk, lk⟩ := (undoing_iff f waits dl (l ++ [op]) k).mp owed.1
    have dl0 : decision waits dl l = some false := by
      rw [db]
      rw [db'] at dk
      exact dk
    have lk0 : Op.lands k ∈ l := by
      rcases List.mem_append.mp lk with lk | lk
      · exact lk
      · rcases allDone_iff.mp done k wk with landed | failed
        · exact landed
        · exfalso
          have h1 := List.count_pos_iff.mpr (List.mem_append_right l lk)
          have h2 := List.count_pos_iff.mpr (List.mem_append_left [op] failed)
          have := once k
          omega
    have := (undoing_iff f waits dl l k).mpr ⟨dl0, uk, wk, lk0⟩
    rw [u0] at this
    cases this
  rw [hear_snd, undos]
  simp [db, r]

/-! ## What a fence asks over its run -/

theorem run_next (f : Fence) (waits : List Kind) (dl : Nat) (l ops : List Op)
    (once : ∀ j, (l ++ ops).count (.lands j) + (l ++ ops).count (.fails j) ≤ 1) :
    (run hear (⟨f, waits, dl, l⟩ : Gate) ops).2.filterMap Act.next? =
      if (decision waits dl l).isNone then ((decision waits dl (l ++ ops)).map (nextOf f)).toList
      else [] := by
  induction ops generalizing l with
  | nil => cases e : decision waits dl l <;> simp [run, e]
  | cons op ops ih =>
    have e : l ++ [op] ++ ops = l ++ op :: ops := by simp
    have once' :
      ∀ j, (l ++ [op] ++ ops).count (.lands j) + (l ++ [op] ++ ops).count (.fails j) ≤ 1 := by
      rw [e]
      exact once
    simp only [run, hear_fst, List.filterMap_append, filterMap_next_hear, ih (l ++ [op]) once']
    rw [e]
    cases d : decision waits dl l with
    | some b =>
      have d' := decision_append [op] (once_left once') d
      simp [d']
    | none =>
      cases d' : decision waits dl (l ++ [op]) with
      | some b =>
        have d'' := decision_append ops once' d'
        rw [e] at d''
        simp [d'']
      | none => simp

theorem run_undo (f : Fence) (waits : List Kind) (dl : Nat) (k : Kind) (l ops : List Op)
    (once : ∀ j, (l ++ ops).count (.lands j) + (l ++ ops).count (.fails j) ≤ 1) :
    (run hear (⟨f, waits, dl, l⟩ : Gate) ops).2.count (.undo k) =
      if
          (⟨f, waits, dl, l ++ ops⟩ : Gate).undoing k = true ∧
            (⟨f, waits, dl, l⟩ : Gate).undoing k = false then
        1
      else 0 := by
  induction ops generalizing l with
  | nil => cases h : (⟨f, waits, dl, l⟩ : Gate).undoing k <;> simp [run, h]
  | cons op ops ih =>
    have e : l ++ [op] ++ ops = l ++ op :: ops := by simp
    have once' :
      ∀ j, (l ++ [op] ++ ops).count (.lands j) + (l ++ [op] ++ ops).count (.fails j) ≤ 1 := by
      rw [e]
      exact once
    have m1 :=
      undoing_append (f := f) (waits := waits) (dl := dl) (l := l) [op] (k := k) (once_left once')
    have m2 :=
      undoing_append (f := f) (waits := waits) (dl := dl) (l := l ++ [op]) ops (k := k) once'
    simp only [run, hear_fst, List.count_append, count_undo_hear, ih (l ++ [op]) once']
    rw [e] at m2 ⊢
    revert m1 m2
    cases (⟨f, waits, dl, l⟩ : Gate).undoing k <;>
      cases (⟨f, waits, dl, l ++ [op]⟩ : Gate).undoing k <;>
      cases (⟨f, waits, dl, l ++ op :: ops⟩ : Gate).undoing k <;>
      decide

theorem run_release (f : Fence) (waits : List Kind) (dl : Nat) (l ops : List Op)
    (once : ∀ j, (l ++ ops).count (.lands j) + (l ++ ops).count (.fails j) ≤ 1) :
    (run hear (⟨f, waits, dl, l⟩ : Gate) ops).2.count .release =
      if
          (⟨f, waits, dl, l ++ ops⟩ : Gate).releasing = true ∧
            (⟨f, waits, dl, l⟩ : Gate).releasing = false then
        1
      else 0 := by
  induction ops generalizing l with
  | nil => cases h : (⟨f, waits, dl, l⟩ : Gate).releasing <;> simp [run, h]
  | cons op ops ih =>
    have e : l ++ [op] ++ ops = l ++ op :: ops := by simp
    have once' :
      ∀ j, (l ++ [op] ++ ops).count (.lands j) + (l ++ [op] ++ ops).count (.fails j) ≤ 1 := by
      rw [e]
      exact once
    have m1 := releasing_append (f := f) (waits := waits) (dl := dl) (l := l) [op] (once_left once')
    have m2 := releasing_append (f := f) (waits := waits) (dl := dl) (l := l ++ [op]) ops once'
    simp only [run, hear_fst, List.count_append, count_release_hear, ih (l ++ [op]) once']
    rw [e] at m2 ⊢
    revert m1 m2
    cases (⟨f, waits, dl, l⟩ : Gate).releasing <;>
      cases (⟨f, waits, dl, l ++ [op]⟩ : Gate).releasing <;>
      cases (⟨f, waits, dl, l ++ op :: ops⟩ : Gate).releasing <;>
      decide

theorem run_quiet (f : Fence) (waits : List Kind) (dl : Nat) (l ops : List Op)
    (once : ∀ j, (l ++ ops).count (.lands j) + (l ++ ops).count (.fails j) ≤ 1)
    (r : (⟨f, waits, dl, l⟩ : Gate).releasing = true) :
    (run hear (⟨f, waits, dl, l⟩ : Gate) ops).2 = [] := by
  induction ops generalizing l with
  | nil => rfl
  | cons op ops ih =>
    have e : l ++ [op] ++ ops = l ++ op :: ops := by simp
    have once' :
      ∀ j, (l ++ [op] ++ ops).count (.lands j) + (l ++ [op] ++ ops).count (.fails j) ≤ 1 := by
      rw [e]
      exact once
    simp only [run, hear_fst, hear_quiet f waits dl l op (once_left once') r, List.nil_append]
    exact ih (l ++ [op]) once' (releasing_append [op] (once_left once') r)

theorem run_last (f : Fence) (waits : List Kind) (dl : Nat) (l ops : List Op)
    (once : ∀ j, (l ++ ops).count (.lands j) + (l ++ ops).count (.fails j) ≤ 1) :
    Act.release ∈ (run hear (⟨f, waits, dl, l⟩ : Gate) ops).2 →
      (run hear (⟨f, waits, dl, l⟩ : Gate) ops).2.getLast? = some .release := by
  induction ops generalizing l with
  | nil => simp [run]
  | cons op ops ih =>
    intro mem
    have e : l ++ [op] ++ ops = l ++ op :: ops := by simp
    have once' :
      ∀ j, (l ++ [op] ++ ops).count (.lands j) + (l ++ [op] ++ ops).count (.fails j) ≤ 1 := by
      rw [e]
      exact once
    simp only [run, hear_fst] at mem ⊢
    by_cases r : (⟨f, waits, dl, l ++ [op]⟩ : Gate).releasing = true
    · rw [run_quiet f waits dl (l ++ [op]) ops once' r, List.append_nil] at mem ⊢
      by_cases r0 : (⟨f, waits, dl, l⟩ : Gate).releasing = true
      · rw [hear_quiet f waits dl l op (once_left once') r0] at mem
        cases mem
      · have r00 : (⟨f, waits, dl, l⟩ : Gate).releasing = false := by simpa using r0
        rw [hear_snd]
        simp [r, r00]
    · have notHere : Act.release ∉ (hear (⟨f, waits, dl, l⟩ : Gate) op).2 := by
        intro here
        have pos := List.count_pos_iff.mpr here
        rw [count_release_hear] at pos
        simp [r] at pos
      have there : Act.release ∈ (run hear (⟨f, waits, dl, l ++ [op]⟩ : Gate) ops).2 := by
        rcases List.mem_append.mp mem with here | there
        · exact absurd here notHere
        · exact there
      rw [List.getLast?_append, ih (l ++ [op]) once' there]
      rfl

/-! ## The headlines -/

theorem told_gate (f : Fence) (waits : List Kind) (dl : Nat) (ops : List Op)
    (once : ∀ k, ops.count (.lands k) + ops.count (.fails k) ≤ 1) :
    (run hear (⟨f, waits, dl, []⟩ : Gate) ops).2.filterMap Act.next? =
        ((decision waits dl ops).map (nextOf f)).toList ∧
      (∀ k,
        (run hear (⟨f, waits, dl, []⟩ : Gate) ops).2.count (.undo k) =
          if
              decision waits dl ops = some false ∧
                undoes f k = true ∧ k ∈ waits ∧ Op.lands k ∈ ops then
            1
          else 0) ∧
      (run hear (⟨f, waits, dl, []⟩ : Gate) ops).2.count .release =
        (if
            (decision waits dl ops).map (fun b => releases f (nextOf f b)) = some true ∧
              allDone waits ops = true then
          1
        else 0) ∧
      (Act.release ∈ (run hear (⟨f, waits, dl, []⟩ : Gate) ops).2 →
        (run hear (⟨f, waits, dl, []⟩ : Gate) ops).2.getLast? = some .release) ∧
      bars (run hear (⟨f, waits, dl, []⟩ : Gate) ops).1 =
        (decision waits dl ops == some false && !allDone waits ops) := by
  have once' :
    ∀ k,
      (([] : List Op) ++ ops).count (.lands k) + (([] : List Op) ++ ops).count (.fails k) ≤ 1 := by
    simpa using once
  refine ⟨?_, fun k => ?_, ?_, run_last f waits dl [] ops once', ?_⟩
  · rw [run_next f waits dl [] ops once', decision_nil]
    simp
  · rw [run_undo f waits dl k [] ops once']
    have u0 : (⟨f, waits, dl, []⟩ : Gate).undoing k = false := by
      cases h : (⟨f, waits, dl, []⟩ : Gate).undoing k
      · rfl
      · obtain ⟨-, -, -, landed⟩ := (undoing_iff f waits dl [] k).mp h
        cases landed
    simp only [u0, List.nil_append, and_true]
    by_cases c :
      decision waits dl ops = some false ∧ undoes f k = true ∧ k ∈ waits ∧ Op.lands k ∈ ops
    · rw [ite_eq_left ((undoing_iff f waits dl ops k).mpr c), ite_eq_left c]
    · rw [ite_eq_right fun h => c ((undoing_iff f waits dl ops k).mp h), ite_eq_right c]
  · rw [run_release f waits dl [] ops once']
    have r0 : (⟨f, waits, dl, []⟩ : Gate).releasing = false := by
      cases h : (⟨f, waits, dl, []⟩ : Gate).releasing
      · rfl
      · obtain ⟨d, -⟩ := (releasing_iff f waits dl []).mp h
        rw [decision_nil] at d
        cases d
    simp only [r0, List.nil_append, and_true]
    by_cases c :
      (decision waits dl ops).map (fun b => releases f (nextOf f b)) = some true ∧
        allDone waits ops = true
    · rw [ite_eq_left ((releasing_iff f waits dl ops).mpr c), ite_eq_left c]
    · rw [ite_eq_right fun h => c ((releasing_iff f waits dl ops).mp h), ite_eq_right c]
  · rw [run_fst]
    simp only [bars, Gate.decided, List.nil_append]

/-- linger's fences tell what they decided, undo what they owe and give the name up last. -/
theorem told_holds : Told process := fun f waits since ops once =>
  told_gate f waits (since + waitMs) ops once

/-! ## What a fence leaves on disk -/

theorem fold_at (before : Kind → Option (List UInt8)) (k : Kind)
    {step : (Kind → Option (List UInt8)) → Act → Kind → Option (List UInt8)}
    (hstep : ∀ d a, step d a k = if a = Act.undo k then before k else d k) :
    ∀ (acts : List Act) (d : Kind → Option (List UInt8)),
      (acts.foldl step d) k = if Act.undo k ∈ acts then before k else d k := by
  intro acts
  induction acts with
  | nil =>
    intro d
    simp
  | cons a acts ih =>
    intro d
    rw [List.foldl_cons, ih, hstep]
    by_cases e : a = Act.undo k
    · subst e
      simp
    · have e' : ¬Act.undo k = a := fun h => e h.symm
      simp [e, e']

theorem files_cons {G : Type} (hear : G → Op → G × List Act)
    (before writes : Kind → Option (List UInt8)) (g : G) (held : Kind → Option (List UInt8))
    (op : Op) (ops : List Op) :
    files hear before writes g held (op :: ops) =
      files hear before writes (hear g op).1 (files hear before writes g held [op]) ops := rfl

theorem files_one (before writes : Kind → Option (List UInt8)) (g : Gate)
    (held : Kind → Option (List UInt8)) (op : Op) (k : Kind) :
    files hear before writes g held [op] k =
      if Act.undo k ∈ (hear g op).2 then before k
      else if op = Op.lands k then writes k else held k := by
  simp only [files]
  rw [fold_at before k]
  · cases op with
    | lands j =>
      by_cases h : k = j
      · subst h
        simp
      · have h' : ¬j = k := fun e => h e.symm
        simp [h, h']
    | fails j => simp
    | tick now => simp
  · intro d a
    cases a with
    | undo j =>
      by_cases h : k = j
      · subst h
        simp
      · have h' : ¬j = k := fun e => h e.symm
        simp [h, h']
    | next n => simp
    | release => simp

theorem files_at (f : Fence) (waits : List Kind) (dl : Nat)
    (before writes : Kind → Option (List UInt8)) (k : Kind) (l ops : List Op)
    (held : Kind → Option (List UInt8))
    (once : ∀ j, (l ++ ops).count (.lands j) + (l ++ ops).count (.fails j) ≤ 1)
    (inv :
      held k =
        if Op.lands k ∈ l ∧ (⟨f, waits, dl, l⟩ : Gate).undoing k = false then writes k
        else before k) :
    files hear before writes (⟨f, waits, dl, l⟩ : Gate) held ops k =
      if Op.lands k ∈ l ++ ops ∧ (⟨f, waits, dl, l ++ ops⟩ : Gate).undoing k = false then writes k
      else before k := by
  induction ops generalizing l held with
  | nil => simpa [files] using inv
  | cons op ops ih =>
    have e : l ++ [op] ++ ops = l ++ op :: ops := by simp
    have once' :
      ∀ j, (l ++ [op] ++ ops).count (.lands j) + (l ++ [op] ++ ops).count (.fails j) ≤ 1 := by
      rw [e]
      exact once
    rw [files_cons, hear_fst, ih (l ++ [op]) _ once', e]
    rw [files_one, inv]
    have m1 :=
      undoing_append (f := f) (waits := waits) (dl := dl) (l := l) [op] (k := k) (once_left once')
    by_cases hu : (⟨f, waits, dl, l⟩ : Gate).undoing k = true
    · have nm : Act.undo k ∉ (hear (⟨f, waits, dl, l⟩ : Gate) op).2 := by
        rw [undo_mem_hear]
        simp [hu]
      have nl := undoing_landed (once_left once') hu
      simp [nm, nl, hu, m1 hu]
    · have hu0 : (⟨f, waits, dl, l⟩ : Gate).undoing k = false := by simpa using hu
      by_cases hu' : (⟨f, waits, dl, l ++ [op]⟩ : Gate).undoing k = true
      · have hm : Act.undo k ∈ (hear (⟨f, waits, dl, l⟩ : Gate) op).2 := by
          rw [undo_mem_hear]
          simp [hu0, hu']
        simp [hm, hu']
      · have nm : Act.undo k ∉ (hear (⟨f, waits, dl, l⟩ : Gate) op).2 := by
          rw [undo_mem_hear]
          simp [hu']
        have hu'0 : (⟨f, waits, dl, l ++ [op]⟩ : Gate).undoing k = false := by simpa using hu'
        by_cases hop : op = Op.lands k
        · subst hop
          simp [nm, hu'0]
        · have hop' : ¬Op.lands k = op := fun h => hop h.symm
          simp [nm, hop, hop', hu0, hu'0]

/-- linger's fences leave, of each write they wait on, what it wrote unless they undo it. -/
theorem undone_holds : Undone process := by
  intro f waits since ops before writes _ once k mem
  have once' :
    ∀ j,
      (([] : List Op) ++ ops).count (.lands j) + (([] : List Op) ++ ops).count (.fails j) ≤ 1 := by
    simpa using once
  have key := files_at f waits (since + waitMs) before writes k [] ops before once' (by simp)
  show
    files hear before writes (⟨f, waits, since + waitMs, []⟩ : Gate) before ops k =
      if
          Op.lands k ∈ ops ∧
            ¬(decision waits (since + waitMs) ops = some false ∧ undoes f k = true) then
        writes k
      else before k
  rw [key, List.nil_append]
  by_cases c :
    Op.lands k ∈ ops ∧ ¬(decision waits (since + waitMs) ops = some false ∧ undoes f k = true)
  · have hu : (⟨f, waits, since + waitMs, ops⟩ : Gate).undoing k = false := by
      cases h : (⟨f, waits, since + waitMs, ops⟩ : Gate).undoing k
      · rfl
      · obtain ⟨d, u, -, -⟩ := (undoing_iff f waits (since + waitMs) ops k).mp h
        exact absurd ⟨d, u⟩ c.2
    rw [ite_eq_left ⟨c.1, hu⟩, ite_eq_left c]
  · have nc : ¬(Op.lands k ∈ ops ∧ (⟨f, waits, since + waitMs, ops⟩ : Gate).undoing k = false) := by
      rintro ⟨hl, hu⟩
      apply c
      refine ⟨hl, fun ⟨d, u⟩ => ?_⟩
      have := (undoing_iff f waits (since + waitMs) ops k).mpr ⟨d, u, mem, hl⟩
      rw [hu] at this
      cases this
    rw [ite_eq_right nc, ite_eq_right c]

end Linger.Session.Disk
