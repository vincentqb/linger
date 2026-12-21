module

public import Linger.Session.CoreCode.Migrate
public import Linger.Session.CoreSpec
import all Linger.Session.CoreCode.Migrate

public section

/-! # A migration moves each session ID whole

`plan` moves every file of each group that moves, gives each of its names the first of that
name's candidates that is free, and removes the lock files of each stale group; no file is in two
groups and no name in two, so a file or a name of a group that moves is in the plan exactly once
and a file of any other group is in neither list but as a stale lock (`plan_movesWhole`). From the
second on, no two of a name's candidates are the same name (`candidate_inj`), so one of the first
`taken.length + 2` is free, whatever is taken (`firstFree_first`), and the search for a free name,
which looks no further, finds the first (`firstFree_spec`). The first and a later one can be the
same name, as a name of 117 `a`s and `-12` is its own twelfth, so a search may need all
`taken.length + 2`; over a plan, each name it gives is a candidate numbered at most what the target
goes by, plus the plan's own names, plus one (`plan_names_bound`). -/

namespace Linger.Session.Migrate

/-- A decimal digit names its value alone. -/
theorem digitChar_inj {a b : Nat} (ha : a < 10) (hb : b < 10) (h : a.digitChar = b.digitChar) :
    a = b := by
  have e := congrArg (fun c : Char => c.toNat - 48) h
  simp only [Nat.toNat_digitChar_sub_48_of_lt_ten ha, Nat.toNat_digitChar_sub_48_of_lt_ten hb] at e
  exact e

/-- The decimal digits of a number name it alone. -/
theorem toDigits_inj {a b : Nat} (h : Nat.toDigits 10 a = Nat.toDigits 10 b) : a = b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a
    ih =>
    rw [Nat.toDigits_eq_ite (b := 10) (n := a) (by decide),
      Nat.toDigits_eq_ite (b := 10) (n := b) (by decide)] at h
    by_cases ha : a < 10
    · by_cases hb : b < 10
      · rw [ite_eq_left ha, ite_eq_left hb] at h
        exact digitChar_inj ha hb (List.cons.inj h).1
      · rw [ite_eq_left ha, ite_eq_right hb] at h
        have e := congrArg List.length h
        simp only [List.length_cons, List.length_nil, List.length_append] at e
        exact
          (Nat.toDigits_ne_nil
              (List.length_eq_zero_iff.mp (by omega : (Nat.toDigits 10 (b / 10)).length = 0))).elim
    · by_cases hb : b < 10
      · rw [ite_eq_right ha, ite_eq_left hb] at h
        have e := congrArg List.length h
        simp only [List.length_cons, List.length_nil, List.length_append] at e
        exact
          (Nat.toDigits_ne_nil
              (List.length_eq_zero_iff.mp (by omega : (Nat.toDigits 10 (a / 10)).length = 0))).elim
      · rw [ite_eq_right ha, ite_eq_right hb] at h
        obtain ⟨high, low⟩ := List.append_inj' h rfl
        have e := ih (a / 10) (Nat.div_lt_self (by omega) (by decide)) (b := b / 10) high
        have m :=
          digitChar_inj (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide)) (List.cons.inj low).1
        omega

/-- Of two lists that each end in `x` and then a part without `x`, the parts are the same. -/
theorem tail_of_last {α : Type} {x : α} {s₁ s₂ : List α} (h₁ : x ∉ s₁) (h₂ : x ∉ s₂) :
    ∀ {l₁ l₂ : List α}, l₁ ++ x :: s₁ = l₂ ++ x :: s₂ → s₁ = s₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => exact (List.cons.inj h).2
    | cons y l₂ =>
      have e : s₁ = l₂ ++ x :: s₂ := (List.cons.inj h).2
      exact (h₁ (e ▸ List.mem_append_right l₂ (List.mem_cons_self (a := x) (l := s₂)))).elim
  | cons a l₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      have e : l₁ ++ x :: s₁ = s₂ := (List.cons.inj h).2
      exact (h₂ (e ▸ List.mem_append_right l₁ (List.mem_cons_self (a := x) (l := s₁)))).elim
    | cons b l₂ => exact ih (List.cons.inj h).2

/-- A number's decimal digits hold no `-`. -/
theorem dash_not_digit (n : Nat) : '-' ∉ Nat.toDigits 10 n := fun h =>
  absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h) (by decide)

/-- A name's candidate from the second on, as characters: a start of the name as a title shows
it, cut between glyphs, `-`, and the decimal digits of its number. -/
theorem candidate_toList {name : String} {k : Nat} (hk : 2 ≤ k) :
    (Names.candidate name k).toList =
      Terminal.Vt.Ref.glyphsWithin Char.utf8Size (Target.Name.maxBytes - 1 - (toString k).length)
          (Target.Name.shown name).toList ++
        '-' :: Nat.toDigits 10 k := by
  have digits : (toString k).toList = Nat.toDigits 10 k := Nat.toList_repr
  rw [Names.candidate, ite_eq_right (show ¬k < 2 by omega)]
  simp only [String.toList_append, String.toList_ofList, String.reduceToList, digits,
    List.append_assoc, List.singleton_append]

/-- **From the second on, no two of a name's candidates are the same name**: each ends in `-` and
the decimal digits of its number, which hold no `-`. -/
theorem candidate_inj {name : String} {j k : Nat} (hj : 2 ≤ j) (hk : 2 ≤ k)
    (h : Names.candidate name j = Names.candidate name k) : j = k := by
  have hl := congrArg String.toList h
  rw [candidate_toList hj, candidate_toList hk] at hl
  exact toDigits_inj (tail_of_last (dash_not_digit j) (dash_not_digit k) hl)

/-- **A free name is near**: whatever names are taken, one of the first `taken.length + 2`
candidates of a name is free, since from the second on no two are the same name
(`candidate_inj`). -/
theorem firstFree_first (taken : List String) (name : String) :
    ∃ i, i < taken.length + 2 ∧ Names.candidate name (i + 1) ∉ taken := by
  refine Classical.byContradiction fun full => ?_
  have apart :
    ∀ a b : Nat, a ≠ b → Names.candidate name (a + 1 + 1) ≠ Names.candidate name (b + 1 + 1) :=
    fun a b ne same =>
    ne
      (by
        have := candidate_inj (by omega) (by omega) same; omega)
  have nd : ((List.range (taken.length + 1)).map fun i => Names.candidate name (i + 1 + 1)).Nodup :=
    List.Pairwise.map (R := fun a b : Nat => a ≠ b) (fun i => Names.candidate name (i + 1 + 1))
      apart List.nodup_range
  have sub :
    ((List.range (taken.length + 1)).map fun i => Names.candidate name (i + 1 + 1)) ⊆ taken := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    refine Classical.byContradiction fun free => full ⟨i + 1, ?_, free⟩
    have := List.mem_range.mp hi
    omega
  have := nd.length_le_of_subset sub
  simp only [List.length_map, List.length_range] at this
  omega

/-- What `find?` finds among `f 0`, `f 1` and on to `f (N - 1)`: the first `f i` that `p` takes. -/
theorem find?_range_map {α : Type} (f : Nat → α) (p : α → Bool) (N : Nat) :
    ∀ {b : α},
      ((List.range N).map f).find? p = some b →
        ∃ i, i < N ∧ b = f i ∧ p (f i) = true ∧ ∀ j, j < i → p (f j) = false := by
  induction N with
  | zero =>
    intro b h
    simp at h
  | succ N ih =>
    intro b h
    have e : List.range (N + 1) = List.range N ++ [N] := List.range_succ
    rw [e, List.map_append, List.find?_append] at h
    cases first : ((List.range N).map f).find? p with
    | some c =>
      rw [first, Option.some_or] at h
      cases h
      obtain ⟨i, hi, e, hp, before⟩ := ih first
      exact ⟨i, by omega, e, hp, before⟩
    | none =>
      rw [first, Option.none_or, List.map_cons, List.map_nil, List.find?_singleton] at h
      have before := List.find?_eq_none.mp first
      by_cases hp : p (f N) = true
      · rw [ite_eq_left hp] at h
        cases h
        refine ⟨N, by omega, rfl, hp, fun j hj => ?_⟩
        have := before (f j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        simpa using this
      · rw [ite_eq_right hp] at h
        cases h

/-- A name is free of `taken` exactly when `taken` does not hold it. -/
theorem free_iff {taken : List String} {c : String} : (!taken.contains c) = true ↔ c ∉ taken := by
  simp

/-- **The search for a free name finds the first**: the name `firstFree` gives is the first of the
name's candidates that `taken` does not hold, the `k`th for some `k` at most `taken.length + 2`. -/
theorem firstFree_spec (taken : List String) (name : String) :
    ∃ k,
      k ≤ taken.length + 2 ∧
        firstFree taken name = Names.candidate name k ∧
        FirstFree taken name (firstFree taken name) := by
  obtain ⟨i, hi, free⟩ := firstFree_first taken name
  have found :
    (((List.range (taken.length + 2)).map fun i => Names.candidate name (i + 1)).find? fun c =>
        !taken.contains c).isSome := by
    rw [List.find?_isSome]
    exact ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, free_iff.mpr free⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨k, hk, e, hp, before⟩ := find?_range_map _ _ _ hb
  have given : firstFree taken name = Names.candidate name (k + 1) := by
    rw [firstFree, hb, Option.getD_some]
    exact e
  refine ⟨k + 1, by omega, given, ?_⟩
  unfold FirstFree
  refine ⟨k + 1, by omega, given, ?_, ?_⟩
  · rw [given]
    exact free_iff.mp hp
  · intro j hj hjk
    have h := before (j - 1) (by omega)
    have e : j - 1 + 1 = j := by omega
    rw [e] at h
    refine Classical.byContradiction fun out => ?_
    have t := free_iff.mpr out
    rw [h] at t
    cases t

/-- The name `firstFree` gives is the first of the name's candidates that `taken` does not hold
(`FirstFree`). -/
theorem firstFree_firstFree (taken : List String) (name : String) :
    FirstFree taken name (firstFree taken name) := by
  obtain ⟨_, _, _, first⟩ := firstFree_spec taken name
  exact first

/-- The names `assign` gives, each the first free of its candidates, in order (`Assigns`). -/
theorem assign_assigns (ids taken names : List String) :
    Assigns ids taken (assign ids taken names) := by
  induction names generalizing taken with
  | nil => simp only [assign, Assigns]
  | cons name rest ih =>
    simp only [assign, Assigns]
    exact ⟨firstFree_firstFree _ name, ih _⟩

/-- `assign` gives each name a name, in order. -/
theorem assign_fst (ids taken names : List String) :
    (assign ids taken names).map Prod.fst = names := by
  induction names generalizing taken with
  | nil => simp only [assign, List.map_nil]
  | cons name rest ih => simp only [assign, List.map_cons, ih]

/-- `assign` gives as many names as it is given. -/
theorem assign_length (ids taken names : List String) :
    (assign ids taken names).length = names.length := by
  induction names generalizing taken with
  | nil => simp only [assign, List.length_nil]
  | cons name rest ih => simp only [assign, List.length_cons, ih]

/-- Each name `assign` gives is the candidate of the name it moves numbered at most what `taken`
holds, plus the IDs that arrive, plus the names it is given, plus one. -/
theorem assign_bound (ids taken names : List String) :
    ∀ p ∈ assign ids taken names,
      ∃ k, k ≤ taken.length + ids.length + names.length + 1 ∧ p.2 = Names.candidate p.1 k := by
  induction names generalizing taken with
  | nil =>
    intro p hp
    simp [assign] at hp
  | cons name rest ih =>
    intro p hp
    simp only [assign, List.mem_cons] at hp
    rcases hp with rfl | hp
    · obtain ⟨k, hk, given, _⟩ := firstFree_spec (taken ++ ids.filter (· != name)) name
      refine ⟨k, ?_, given⟩
      have short := List.length_filter_le (· != name) ids
      simp only [List.length_append, List.length_cons] at hk ⊢
      omega
    · obtain ⟨k, hk, given⟩ := ih _ p hp
      refine ⟨k, ?_, given⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hk ⊢
      omega

/-- What a selection of the groups' lists holds: the list of each group it keeps. -/
theorem mem_select {α : Type} {sel : Group → List α} {keep : Group → Bool} {old : List Group}
    {x : α} :
    x ∈ old.flatMap (fun g => if keep g then sel g else []) ↔
      ∃ g ∈ old, keep g = true ∧ x ∈ sel g := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hx⟩
    by_cases k : keep g = true
    · exact ⟨g, hg, k, by simpa [k] using hx⟩
    · simp [k] at hx
  · rintro ⟨g, hg, k, hx⟩
    exact ⟨g, hg, by simpa [k] using hx⟩

/-- A selection of the groups' lists is a sublist of them all. -/
theorem select_sublist {α : Type} (sel : Group → List α) (keep : Group → Bool) (old : List Group) :
    (old.flatMap fun g => if keep g then sel g else []).Sublist (old.flatMap sel) := by
  induction old with
  | nil => simp
  | cons g rest ih =>
    simp only [List.flatMap_cons]
    refine List.Sublist.append ?_ ih
    split
    · exact List.Sublist.refl _
    · exact List.nil_sublist _

/-- Of the groups of a list whose files are all distinct, at most one holds a file. -/
theorem group_unique {old : List Group} (nd : (old.flatMap Group.files).Nodup) {g g' : Group}
    (hg : g ∈ old) (hg' : g' ∈ old) {f : File} (hf : f ∈ g.files) (hf' : f ∈ g'.files) :
    g = g' := by
  induction old with
  | nil => cases hg
  | cons a rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at nd
    obtain ⟨_, ndRest, apart⟩ := nd
    rcases List.mem_cons.mp hg with e | gr <;> rcases List.mem_cons.mp hg' with e' | gr'
    · exact e.trans e'.symm
    · subst e
      exact absurd rfl (apart f hf f (List.mem_flatMap.mpr ⟨g', gr', hf'⟩))
    · subst e'
      exact absurd rfl (apart f hf' f (List.mem_flatMap.mpr ⟨g, gr, hf⟩))
    · exact ih ndRest gr gr'

/-- A file the plan moves is a file of a group that moves. -/
theorem mem_moves {old : List Group} {target : Target} {f : File} :
    f ∈ (plan old target).moves ↔ ∃ g ∈ old, g.moving target = true ∧ f ∈ g.files := by
  show f ∈ old.flatMap (fun g => if g.moving target then g.files else []) ↔ _
  exact mem_select

/-- A file the plan removes is a lock file of a stale group. -/
theorem mem_removes {old : List Group} {target : Target} {f : File} :
    f ∈ (plan old target).removes ↔ ∃ g ∈ old, g.stale = true ∧ f ∈ g.locks := by
  show f ∈ old.flatMap (fun g => if g.stale then g.locks else []) ↔ _
  exact mem_select

/-- The names whose entries the plan removes alone are the names of the stale groups. -/
theorem mem_unnames {old : List Group} {target : Target} {n : String} :
    n ∈ (plan old target).unnames ↔ ∃ g ∈ old, g.stale = true ∧ n ∈ g.names := by
  show n ∈ old.flatMap (fun g => if g.stale then g.names else []) ↔ _
  exact mem_select

/-- The names the plan moves are the names of the groups that move, in order. -/
theorem plan_names_fst (old : List Group) (target : Target) :
    (plan old target).names.map Prod.fst =
      old.flatMap fun g => if g.moving target then g.names else [] := assign_fst _ _ _

/-- **The search for each name a plan gives is bounded**: each is the candidate of the name it
moves numbered at most what the target goes by (`Target.taken`), plus the groups that move, plus
the plan's own names, plus one. -/
theorem plan_names_bound (old : List Group) (target : Target) :
    ∀ p ∈ (plan old target).names,
      ∃ k,
        k ≤
            target.taken.length + (old.filter (·.moving target)).length +
              (plan old target).names.length +
              1 ∧
          p.2 = Names.candidate p.1 k := by
  intro p hp
  obtain ⟨k, hk, given⟩ := assign_bound _ target.taken _ p hp
  refine ⟨k, ?_, given⟩
  have e :
    (plan old target).names.length =
      (old.flatMap fun g => if g.moving target then g.names else []).length :=
    assign_length _ _ _
  simp only [List.length_map] at hk
  omega

/-- A lock file of a group is one of its files. -/
theorem lock_file {g : Group} {f : File} (h : f ∈ g.locks) : f ∈ g.files :=
  List.mem_append_right g.records h

/-- A group that moves is one that no process holds, that has records and whose files and ID the
target does not hold. -/
theorem moving_spec {g : Group} {target : Target} (m : g.moving target = true) :
    g.held = false ∧ g.records ≠ [] ∧ g.blocked target = false := by
  simp only [Group.moving, Bool.and_eq_true, Bool.not_eq_true'] at m
  exact ⟨m.1.1, fun e => by simp [e] at m, m.2⟩

/-- A stale group is one that no process holds and that has no record. -/
theorem stale_spec {g : Group} (s : g.stale = true) : g.held = false ∧ g.records = [] := by
  simp only [Group.stale, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at s
  exact s

/-- **A migration moves each session ID whole**: `plan` moves each group that no process holds,
that has records and whose files and ID the target does not hold, each of its names entries under
the first free of that name's candidates, and removes only the lock files and the names entries
of each group that no process holds and that has no record (`MovesWhole`). -/
theorem plan_movesWhole : MovesWhole plan := by
  intro old target nd ndNames
  have movesNodup : (plan old target).moves.Nodup :=
    (select_sublist Group.files (fun g => g.moving target) old).nodup nd
  have namesNodup : ((plan old target).names.map Prod.fst).Nodup := by
    rw [plan_names_fst]
    exact (select_sublist Group.names (fun g => g.moving target) old).nodup ndNames
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg held f hf
    constructor
    · intro hm
      obtain ⟨g', hg', m, hf'⟩ := mem_moves.mp hm
      cases group_unique nd hg hg' hf hf'
      simp [Group.moving, held] at m
    · intro hr
      obtain ⟨g', hg', s, hl⟩ := mem_removes.mp hr
      cases group_unique nd hg hg' hf (lock_file hl)
      simp [Group.stale, held] at s
  · intro g hg held norec
    have s : g.stale = true := by simp [Group.stale, held, norec]
    refine ⟨fun f hf => ⟨mem_removes.mpr ⟨g, hg, s, hf⟩, ?_⟩, fun n hn => ?_⟩
    · intro hm
      obtain ⟨g', hg', m, hf'⟩ := mem_moves.mp hm
      cases group_unique nd hg hg' (lock_file hf) hf'
      simp [Group.moving, norec] at m
    · exact mem_unnames.mpr ⟨g, hg, s, hn⟩
  · intro g hg _ rec blocked f hf
    constructor
    · intro hm
      obtain ⟨g', hg', m, hf'⟩ := mem_moves.mp hm
      cases group_unique nd hg hg' hf hf'
      simp [Group.moving, blocked] at m
    · intro hr
      obtain ⟨g', hg', s, hl⟩ := mem_removes.mp hr
      cases group_unique nd hg hg' hf (lock_file hl)
      simp [Group.stale, rec] at s
  · intro g hg held rec unblocked
    have m : g.moving target = true := by simp [Group.moving, held, rec, unblocked]
    refine ⟨fun f hf => ⟨movesNodup.count_of_mem (mem_moves.mpr ⟨g, hg, m, hf⟩), ?_⟩, ?_⟩
    · intro hr
      obtain ⟨g', hg', s, hl⟩ := mem_removes.mp hr
      cases group_unique nd hg hg' hf (lock_file hl)
      simp [Group.stale, rec] at s
    · intro n hn
      refine namesNodup.count_of_mem ?_
      rw [plan_names_fst]
      exact mem_select.mpr ⟨g, hg, m, hn⟩
  · intro f hm
    obtain ⟨g, hg, m, hf⟩ := mem_moves.mp hm
    refine ⟨fun ht => ?_, g, hg, hf⟩
    have blocked : g.blocked target = true := by
      simp only [Group.blocked, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨f, hf, List.contains_iff_mem.mpr ht⟩
    simp [Group.moving, blocked] at m
  · intro p hp
    have named : p.1 ∈ (plan old target).names.map Prod.fst := List.mem_map_of_mem hp
    rw [plan_names_fst] at named
    obtain ⟨g, hg, m, hn⟩ := mem_select.mp named
    obtain ⟨held, rec, unblocked⟩ := moving_spec m
    exact ⟨g, hg, held, rec, unblocked, hn⟩
  · exact assign_assigns _ _ _
  · intro f hr
    obtain ⟨g, hg, s, hl⟩ := mem_removes.mp hr
    obtain ⟨held, norec⟩ := stale_spec s
    exact ⟨g, hg, held, norec, hl⟩
  · intro n hn
    obtain ⟨g, hg, s, hn'⟩ := mem_unnames.mp hn
    obtain ⟨held, norec⟩ := stale_spec s
    exact ⟨g, hg, held, norec, hn'⟩
  · intro g hg
    by_cases m : g.moving target = true
    · exact Or.inl fun f hf => mem_moves.mpr ⟨g, hg, m, hf⟩
    · refine Or.inr fun f hf hm => ?_
      obtain ⟨g', hg', m', hf'⟩ := mem_moves.mp hm
      cases group_unique nd hg hg' hf hf'
      exact m m'

end Linger.Session.Migrate
