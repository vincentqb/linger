module

import all Linger.Selector.CoreCode.Picker
import all Linger.Target.CoreCode.Name
import all Linger.Display.CoreCode.Listing
import all Linger.Target.CoreCode.Remote
import all Init.Data.String.Legacy
import Linger.Target.Proofs.Name
import all Linger.Selector.Proofs.Search
import Linger.Target.Proofs.Remote
import Input.Proofs
import all Linger.Display.Proofs.View
import all Linger.Display.Proofs.Listing
public import Linger.Selector.CoreSpec

namespace Linger.Selector.Picker

theorem listingRows_error (text error : String) (h : listingRows text = .error error) :
    error = "a listing that is not the JSON Lines of session records" := by
  unfold listingRows at h
  split at h
  · cases h
  · cases h; rfl

theorem targets_sound (seen : List String) (records : List (List (String × String)))
    (ts : List String) (h : targets seen records = .ok ts) :
    (∀ t ∈ ts, Linger.Target.Remote.targetValid t = true) ∧
      ts.Nodup ∧ (∀ t ∈ ts, t ∉ seen) ∧ ts = records.filterMap (·.lookup "name") := by
  induction records generalizing seen ts with
  | nil =>
    simp only [targets, Except.ok.injEq] at h
    subst ts
    simp
  | cons record rest ih =>
    simp only [targets] at h
    cases hname : record.lookup "name" with
    | none =>
      simp only [hname] at h
      obtain ⟨valid, distinct, fresh, eq⟩ := ih seen ts h
      exact ⟨valid, distinct, fresh, by simp [hname, eq]⟩
    | some target =>
      simp only [hname] at h
      split at h
      · cases h
      · rename_i valid
        split at h
        · cases h
        · rename_i fresh
          cases hrest : targets (target :: seen) rest with
          | error e => simp [hrest, Except.map] at h
          | ok more =>
            simp only [hrest, Except.map, Except.ok.injEq] at h
            subst ts
            obtain ⟨valids, distinct, freshes, eq⟩ := ih (target :: seen) more hrest
            refine ⟨?_, ?_, ?_, by simp [hname, eq]⟩
            · intro t member
              rcases List.mem_cons.mp member with rfl | member
              · simpa using valid
              · exact valids t member
            · exact List.nodup_cons.mpr ⟨fun inMore => freshes target inMore (by simp), distinct⟩
            · intro t member
              rcases List.mem_cons.mp member with rfl | member
              · simpa using fresh
              · exact fun inSeen => freshes t member (List.mem_cons_of_mem _ inSeen)

theorem targets_error (seen : List String) (records : List (List (String × String)))
    (error : String) (h : targets seen records = .error error) :
    error = "invalid session target in listing" ∨
      error = "duplicate session target in listing" := by
  induction records generalizing seen with
  | nil => simp [targets] at h
  | cons record rest ih =>
    simp only [targets] at h
    cases hname : record.lookup "name" with
    | none =>
      simp only [hname] at h; exact ih seen h
    | some target =>
      simp only [hname] at h
      split at h
      · cases h; exact .inl rfl
      · split at h
        · cases h; exact .inr rfl
        · cases hrest : targets (target :: seen) rest with
          | error e =>
            simp only [hrest, Except.map, Except.error.injEq] at h
            subst e
            exact ih (target :: seen) hrest
          | ok more => simp [hrest, Except.map] at h

theorem parseSnapshot_complete (text : String) (snapshot : Snapshot)
    (h : Linger.Selector.Picker.parseSnapshot text = .ok snapshot) :
    listingRows text = .ok snapshot.records ∧
      targets [] snapshot.records = .ok snapshot.candidates := by
  unfold parseSnapshot at h
  cases hr : listingRows text with
  | error e => simp [hr, bind, Except.bind] at h
  | ok records =>
    simp only [hr, bind, Except.bind] at h
    cases ht : targets [] records with
    | error e => simp [ht] at h
    | ok candidates =>
      simp only [ht, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, ht⟩

theorem parseSnapshot_valid (text : String) (snapshot : Snapshot)
    (h : Linger.Selector.Picker.parseSnapshot text = .ok snapshot) :
    snapshot.candidates.Nodup ∧
      ∀ target ∈ snapshot.candidates,
        target ≠ "" ∧
          Linger.Target.Name.Accepted ((target.splitOn "@").headD "") ∧
          (∀ char ∈ target.toList, 32 ≤ char.toNat ∧ (char.toNat < 127 ∨ 160 ≤ char.toNat)) ∧
          ((target.splitOn "@").tail = [] ∨
            String.intercalate "@" (target.splitOn "@").tail ≠ "") := by
  obtain ⟨valid, distinct, -⟩ := targets_sound [] _ _ (parseSnapshot_complete text snapshot h).2
  refine ⟨distinct, ?_⟩
  intro target ht
  obtain ⟨nonempty, nameValid, clean, host⟩ :=
    (Linger.Target.Remote.targetValid_iff target).mp (valid target ht)
  exact ⟨nonempty, nameValid, clean, host⟩

theorem parseSnapshot_provenance (text : String) (snapshot : Snapshot)
    (h : Linger.Selector.Picker.parseSnapshot text = .ok snapshot) (target : String)
    (ht : target ∈ snapshot.candidates) :
    ∃ record ∈ snapshot.records, record.lookup "name" = some target := by
  obtain ⟨-, -, -, eq⟩ := targets_sound [] _ _ (parseSnapshot_complete text snapshot h).2
  rw [eq] at ht
  obtain ⟨record, member, named⟩ := List.mem_filterMap.mp ht
  exact ⟨record, member, named⟩

theorem parseSnapshot_error_safe (text error : String)
    (h : Linger.Selector.Picker.parseSnapshot text = .error error) :
    ∀ char ∈ error.toList, 32 ≤ char.toNat ∧ char.toNat < 127 := by
  unfold parseSnapshot at h
  cases hr : listingRows text with
  | error e =>
    simp only [hr, bind, Except.bind] at h
    cases h
    rw [listingRows_error _ _ hr]
    decide
  | ok records =>
    simp only [hr, bind, Except.bind] at h
    cases ht : targets [] records with
    | error e =>
      simp only [ht] at h
      cases h
      rcases targets_error [] records _ ht with rfl | rfl <;> decide
    | ok candidates => simp [ht, pure, Except.pure] at h

theorem remoteTarget_check (name : String) (h : Linger.Target.Name.check name = some name) :
    remoteTarget name = false := by
  have hvalid := ((Linger.Target.Name.check_eq_some_iff name name).mp h).2
  unfold remoteTarget
  cases hc : name.toList.contains '@' with
  | false => rfl
  | true =>
    have hmem : '@' ∈ name.toList := by simpa using hc
    exact absurd rfl (Linger.Target.Name.okChar_no_at '@' (hvalid.2.2.1 '@' hmem))

theorem find?_filter_of_imp {α : Type} (p q : α → Bool) (xs : List α)
    (imp : ∀ x, p x = true → q x = true) : (xs.filter q).find? p = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases hp : p x = true
    · simp [imp x hp, hp]
    · by_cases hq : q x = true
      · simp [hq, hp, ih]
      · simp [hq, hp, ih]

theorem find?_filter_none {α : Type} (p q : α → Bool) (xs : List α)
    (none' : ∀ x, p x = true → q x = false) : (xs.filter q).find? p = none := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases hq : q x = true
    · have hp : p x = false := by
        cases h : p x with
        | false => rfl
        | true => exact absurd hq (by simp [none' x h])
      simp [hq, hp, ih]
    · simp [hq, ih]

theorem remoteRecord_named (record : List (String × String)) (target : String)
    (named : (record.lookup "name" == some target) = true) :
    remoteRecord record = remoteTarget target := by
  have : record.lookup "name" = some target := by simpa using named
  simp [remoteRecord, this]

theorem mem_withRemote (latest full : Snapshot) (target : String) :
    target ∈ (latest.withRemote full).candidates ↔
      target ∈ latest.candidates ∧ remoteTarget target = false ∨
        target ∈ full.candidates ∧ remoteTarget target = true := by
  simp [Snapshot.withRemote, List.mem_filter]

theorem withRemote_nodup (latest full : Snapshot) (hlatest : latest.candidates.Nodup)
    (hfull : full.candidates.Nodup) : (latest.withRemote full).candidates.Nodup := by
  simp only [Snapshot.withRemote]
  rw [List.nodup_append]
  refine ⟨hlatest.filter _, hfull.filter _, ?_⟩
  intro a ha b hb hab
  subst hab
  simp only [List.mem_filter] at ha hb
  rw [hb.2] at ha
  exact absurd ha.2 (by decide)

theorem withRemote_row_local (latest full : Snapshot) (target : String)
    (hlocal : remoteTarget target = false) :
    rowOf (latest.withRemote full) target = rowOf latest target := by
  simp only [rowOf, Snapshot.withRemote, List.find?_append]
  rw [find?_filter_of_imp _ _ _ fun record named => by
      simp [remoteRecord_named record target named, hlocal],
    find?_filter_none _ _ _ fun record named => by
      simp [remoteRecord_named record target named, hlocal]]
  simp

theorem withRemote_row_remote (latest full : Snapshot) (target : String)
    (hremote : remoteTarget target = true) :
    rowOf (latest.withRemote full) target = rowOf full target := by
  simp only [rowOf, Snapshot.withRemote, List.find?_append]
  rw [find?_filter_none _ _ _ fun record named => by
      simp [remoteRecord_named record target named, hremote],
    find?_filter_of_imp _ _ _ fun record named => by
      simp [remoteRecord_named record target named, hremote]]
  simp

theorem carryBack_projection (chars : List HighlightedChar) (begins : List Bool) :
    (carryBack chars begins).map (fun char => (char.char, char.style)) =
      chars.map (fun char => (char.char, char.style)) := by
  induction chars generalizing begins with
  | nil => rfl
  | cons char chars ih => simp only [carryBack, List.map_cons, ih]

theorem emphasizeCells_projection (chars : List HighlightedChar) :
    (emphasizeCells chars).map (fun char => (char.char, char.style)) =
      chars.map (fun char => (char.char, char.style)) := carryBack_projection chars _

theorem item_target (target : String) :
    Item.target (.existing target) = target ∧ Item.target (.create target) = target := ⟨rfl, rfl⟩

theorem holds_empty (text : String) : holds (Leeway.search · ·) "" text = true := by
  rw [holds_iff]
  exact ⟨⟨0, 0, 0, 0⟩, ⟨[], [], _, rfl, List.not_mem_nil, rfl, rfl, rfl, .none⟩, rfl⟩

theorem ranks_eq (s : State) :
    ranks s =
      s.candidates.filterMap fun target => (rank (Leeway.search · ·) s target).map (target, ·) := by
  unfold ranks
  split
  · rename_i empty
    obtain ⟨candidates, query, cursor, allowCreate, descriptions⟩ := s
    obtain rfl := String.isEmpty_iff.mp empty
    unfold rank
    simp only [holds_empty, ite_true, Option.map_some, List.filterMap_eq_map']
    refine List.map_congr_left fun target _ => ?_
    by_cases blank : target = ""
    · simp [blank]
    · have part : whole (Leeway.search · ·) "" target = false := by
        refine Bool.eq_false_iff.mpr fun held => blank (String.utf8ByteSize_eq_zero_iff.mp ?_)
        obtain ⟨hit, first, all⟩ := (Option.any_eq_true _ _).mp held
        have empty := found_empty first
        simp only [Bool.and_eq_true, beq_iff_eq] at all
        omega
      simp [blank, part, String.isEmpty_iff]
  · rfl

theorem ofRank_filterMap (rankOf : String → Option Nat) (targets : List String) (r : Nat) :
    ofRank (targets.filterMap fun target => (rankOf target).map (target, ·)) r =
      targets.filter (rankOf · == some r) := by
  unfold ofRank
  induction targets with
  | nil => rfl
  | cons target rest ih =>
    cases ranked : rankOf target with
    | none => simpa [ranked] using ih
    | some other =>
      by_cases same : other = r
      · simpa [ranked, same] using ih
      · simpa [ranked, same] using ih

theorem listed_eq (s : State) :
    listed s = (matching (Leeway.search · ·) s, nearest (Leeway.search · ·) s) := by
  have ranked (r : Nat) : ofRank (ranks s) r = ranked (Leeway.search · ·) s r := by
    rw [ranks_eq, ofRank_filterMap]
    rfl
  have all : (ranks s).map (·.2) = s.candidates.filterMap (rank (Leeway.search · ·) s) := by
    rw [ranks_eq, List.map_filterMap]
    simp [Function.comp_def]
  have exact :
    ofRank (ranks s) 0 ++ ofRank (ranks s) 1 ++ ofRank (ranks s) 2 ++ ofRank (ranks s) 3 =
      matching (Leeway.search · ·) s := by
    simp [ranked, matching, List.range, List.range.loop]
  unfold listed nearest
  simp only [exact, all]
  rw [show ofRank (ranks s) = Picker.ranked (Leeway.search · ·) s from funext ranked]

theorem items_rows (s : State) : items s = rows (Leeway.search · ·) s := by
  unfold items rows created
  simp only [listed_eq, Linger.Target.Remote.targetValid_eq]

theorem matchCount_rows (s : State) : matchCount s = (matching (Leeway.search · ·) s).length := by
  unfold matchCount
  rw [listed_eq]

theorem matchCount_push (s : State) (c : Char) :
    matchCount { s with query := s.query.push c } ≤ matchCount s := by
  rw [matchCount_rows, matchCount_rows]
  exact matching_push s c

theorem matching_mem {search : Search} {s : State} {target : String}
    (listed : target ∈ matching search s) : target ∈ s.candidates := by
  obtain ⟨_, -, member⟩ := List.mem_flatMap.mp listed
  exact (List.mem_filter.mp member).1

theorem nearest_mem {search : Search} {s : State} {target : String}
    (listed : target ∈ nearest search s) : target ∈ s.candidates := by
  unfold nearest at listed
  split at listed
  · cases least : (s.candidates.filterMap (rank search s)).min? with
    | none =>
      rw [least] at listed
      cases listed
    | some r =>
      rw [least] at listed
      exact (List.mem_filter.mp listed).1
  · cases listed

theorem rows_existing {search : Search} {s : State} {target : String}
    (listed : .existing target ∈ rows search s) : target ∈ s.candidates := by
  unfold rows at listed
  rcases List.mem_append.mp listed with listed | listed
  · rcases List.mem_append.mp listed with listed | listed
    · obtain ⟨_, member, same⟩ := List.mem_map.mp listed
      cases same
      exact matching_mem member
    · split at listed <;> simp at listed
  · obtain ⟨_, member, same⟩ := List.mem_map.mp listed
    cases same
    exact nearest_mem member

theorem rows_create {search : Search} {s : State} {i : Nat} {target : String}
    (row : (rows search s)[i]? = some (.create target)) :
    i = (matching search s).length ∧
      target = created s ∧
      s.allowCreate = true ∧
      Linger.Target.Remote.validOf Linger.Target.Name.accepting target = true ∧
      target ∉ s.candidates := by
  unfold rows at row
  have existing (targets : List String) (j : Nat) :
    (targets.map Item.existing)[j]? ≠ some (.create target) := by
    rw [List.getElem?_map]
    cases targets[j]? <;> simp
  rw [List.append_assoc, List.getElem?_append] at row
  split at row
  · exact absurd row (existing _ _)
  · rename_i past
    rw [List.length_map] at past row
    split at row
    · rename_i offered
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at offered
      cases at' : i - (matching search s).length with
      | zero =>
        rw [at'] at row
        obtain rfl : created s = target := by simpa using row
        exact ⟨by omega, rfl, offered.1.1, offered.1.2, offered.2⟩
      | succ j =>
        rw [at'] at row
        exact absurd row (existing _ j)
    · exact absurd row (existing _ _)

theorem items_cursor (s : State) (cursor : Nat) : items { s with cursor } = items s := rfl

theorem selected_rows (s : State) : selected s = (rows (Leeway.search · ·) s)[s.cursor]? := by
  unfold selected
  rw [items_rows]

theorem refresh_query (s : State) (candidates : List String) :
    (refresh s candidates).query = s.query := by simp [refresh]

theorem refresh_candidates (s : State) (candidates : List String) :
    (refresh s candidates).candidates = candidates := by simp [refresh]

theorem refresh_allowCreate (s : State) (candidates : List String) :
    (refresh s candidates).allowCreate = s.allowCreate := by simp [refresh]

theorem refresh_valid (s : State) (candidates : List String)
    (hquery : s.query.length ≤ maxQueryLength) : (refresh s candidates).Valid := by
  simp only [refresh, State.Valid]
  refine ⟨?_, hquery⟩
  cases hf :
    (items { s with candidates }).findIdx?
      (fun item => some item.target == (selected s).map Item.target) with
  | none => exact Nat.min_le_right _ _
  | some index =>
    have bound := (List.findIdx?_eq_some_iff_findIdx_eq.mp hf).1
    exact show index ≤ (items { s with candidates }).length - 1 by omega

theorem refresh_selected (s : State) (candidates : List String) (item : Item)
    (hselected : selected s = some item)
    (hpresent : ∃ next ∈ items { s with candidates }, next.target = item.target) :
    (selected (refresh s candidates)).map Item.target = some item.target := by
  let choices := items { s with candidates }
  let predicate := fun next : Item => some next.target == (selected s).map Item.target
  have found : ∃ next, next ∈ choices ∧ predicate next = true := by
    obtain ⟨next, member, target⟩ := hpresent
    exact ⟨next, member, by simp [predicate, hselected, target]⟩
  have hf := List.findIdx?_eq_some_of_exists found
  have bound := List.findIdx_lt_length_of_exists found
  have target := List.findIdx_getElem (xs := choices) (p := predicate) (w := bound)
  change
    (some choices[choices.findIdx predicate].target == (selected s).map Item.target) =
      true at target
  simp only [hselected, Option.map_some, beq_iff_eq, Option.some.injEq] at target
  change
    (choices[(choices.findIdx? predicate).getD (min s.cursor (choices.length - 1))]?).map
        Item.target =
      some item.target
  rw [hf]
  simpa only [Option.getD_some, List.getElem?_eq_getElem bound, Option.map_some] using
    congrArg some target

theorem refresh_missing (s : State) (candidates : List String)
    (hmissing :
      ∀ item ∈ items { s with candidates }, some item.target ≠ (selected s).map Item.target) :
    (refresh s candidates).cursor = min s.cursor ((items { s with candidates }).length - 1) := by
  have hf :
    (items { s with candidates }).findIdx?
        (fun item => some item.target == (selected s).map Item.target) =
      none :=
    List.findIdx?_eq_none_iff.mpr (by simpa using hmissing)
  simp [refresh, hf]

theorem relist_rows (s : State) (resort : Bool) (ordered : List String)
    (descriptions : List (String × String)) :
    (relist s resort ordered descriptions).candidates =
        (if resort then ordered
        else
          s.candidates.filter (fun t => ordered.contains t) ++
            ordered.filter fun t => !s.candidates.contains t) ∧
      (relist s resort ordered descriptions).query = s.query ∧
      (relist s resort ordered descriptions).descriptions = descriptions := by
  simp [relist, refresh, arrange]

theorem relist_allowCreate (s : State) (resort : Bool) (ordered : List String)
    (descriptions : List (String × String)) :
    (relist s resort ordered descriptions).allowCreate = s.allowCreate := rfl

theorem enter_returns (s : State) (shown : List String) (focus : Option String)
    (ordered : List String) (descriptions : List (String × String)) :
    (enter s shown focus ordered descriptions).candidates =
        shown.filter (fun t => ordered.contains t) ++ ordered.filter (fun t => !shown.contains t) ∧
      (enter s shown focus ordered descriptions).query = s.query ∧
      (∀ t,
        focus = some t →
          s.query = "" →
          t ∈ ordered →
          (enter s shown focus ordered
                  descriptions).candidates[(enter s shown focus ordered descriptions).cursor]? =
            some t) ∧
      ((∀ t, focus = some t → s.query = "" → t ∉ ordered) →
        (enter s shown focus ordered descriptions).cursor = 0) := by
  have listed (t : String) : (arrange shown ordered).contains t = true ↔ t ∈ ordered := by
    simp only [arrange, List.contains_iff_mem, List.mem_append, List.mem_filter]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> simpa using h
    · intro h
      by_cases hs : t ∈ shown
      · exact Or.inl ⟨hs, by simpa using h⟩
      · exact Or.inr ⟨h, by simpa using hs⟩
  refine ⟨by simp [enter, arrange], by simp [enter], ?_, ?_⟩
  · intro t hfocus hquery hmem
    have hc := (listed t).mpr hmem
    have bound := List.idxOf_lt_length_of_mem (List.contains_iff_mem.mp hc)
    simp only [enter, hfocus, hquery, hc]
    simp [List.getElem?_eq_getElem bound, List.getElem_idxOf bound]
  · intro hnone
    cases hfocus : focus with
    | none => simp [enter]
    | some t =>
      by_cases hquery : s.query = ""
      · have hc : (arrange shown ordered).contains t = false := by
          cases h : (arrange shown ordered).contains t
          · rfl
          · exact absurd ((listed t).mp h) (hnone t hfocus hquery)
        simp only [enter, hc]
        simp
      · simp [enter, hquery]

theorem enter_keeps (s : State) (shown : List String) (focus : Option String)
    (ordered : List String) (descriptions : List (String × String)) :
    (enter s shown focus ordered descriptions).descriptions = descriptions ∧
      (enter s shown focus ordered descriptions).allowCreate = s.allowCreate := ⟨rfl, rfl⟩

theorem init_valid (candidates : List String) (allowCreate : Bool := true) :
    (init candidates allowCreate).Valid := by simp [init, State.Valid, maxQueryLength]

theorem init_allowCreate (candidates : List String) (allowCreate : Bool) :
    (init candidates allowCreate).allowCreate = allowCreate := by simp [init]

theorem valid_cursor (s : State) (h : s.Valid) :
    s.cursor < (items s).length ∨ (items s = [] ∧ s.cursor = 0) := by
  obtain ⟨cursor, -⟩ := h
  cases hs : items s with
  | nil =>
    right
    simp only [hs, List.length_nil, Nat.zero_sub] at cursor
    exact ⟨rfl, Nat.eq_zero_of_le_zero cursor⟩
  | cons head tail =>
    left
    simp only [hs, List.length_cons] at cursor ⊢
    omega

theorem step_stay_valid (s next : State) (key : Linger.Selector.Key) (hs : s.Valid)
    (h : step s key = .stay next) : next.Valid := by
  obtain ⟨cursor, query⟩ := hs
  cases key with
  | text char =>
    simp only [step] at h
    split at h
    · rename_i edit
      cases h
      refine ⟨Nat.zero_le _, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at edit
      simp only [String.length_push]
      omega
    · cases h
      exact ⟨cursor, query⟩
  | backspace =>
    cases h
    refine ⟨Nat.zero_le _, ?_⟩
    simp only [String.length_ofList, List.length_dropLast, String.length_toList]
    omega
  | clear =>
    cases h
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | up =>
    cases h
    split
    · exact ⟨cursor, query⟩
    · rename_i rows
      have := Nat.mod_lt (s.cursor + (items s).length - 1) (Nat.pos_of_ne_zero rows)
      refine ⟨?_, query⟩
      simp only [items_cursor]
      omega
  | down =>
    cases h
    split
    · exact ⟨cursor, query⟩
    · rename_i rows
      have := Nat.mod_lt (s.cursor + 1) (Nat.pos_of_ne_zero rows)
      refine ⟨?_, query⟩
      simp only [items_cursor]
      omega
  | first =>
    cases h
    exact ⟨Nat.zero_le _, query⟩
  | last =>
    cases h
    exact ⟨Nat.le_refl _, query⟩
  | accept =>
    simp only [step] at h
    cases he : selected s with
    | none =>
      simp only [he] at h
      cases h
      exact ⟨cursor, query⟩
    | some item => cases item <;> simp [he] at h
  | cancel => cases h
  | deleteCharEof =>
    simp only [step] at h
    split at h
    · cases h
    · cases h
      exact ⟨cursor, query⟩
  | refresh =>
    cases h
    exact ⟨cursor, query⟩

theorem step_stay_candidates (s next : State) (key : Linger.Selector.Key)
    (h : step s key = .stay next) : next.candidates = s.candidates := by
  cases key <;> simp only [step] at h
  all_goals
    repeat' split at h
    all_goals cases h <;> rfl

theorem step_stay_allowCreate (s next : State) (key : Linger.Selector.Key)
    (h : step s key = .stay next) : next.allowCreate = s.allowCreate := by
  cases key <;> simp only [step] at h
  all_goals
    repeat' split at h
    all_goals cases h <;> rfl

theorem step_attach_iff (s : State) (key : Linger.Selector.Key) (target : String) :
    step s key = .attach target ↔ key = .accept ∧ selected s = some (.existing target) := by
  cases key <;>
    simp only [step, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq, false_and, iff_false,
      true_and]
  all_goals split <;> simp_all

theorem step_create_iff (s : State) (key : Linger.Selector.Key) (target : String) :
    step s key = .create target ↔ key = .accept ∧ selected s = some (.create target) := by
  cases key <;>
    simp only [step, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq, false_and, iff_false,
      true_and]
  all_goals split <;> simp_all

theorem step_no_create (s : State) (key : Linger.Selector.Key) (target : String)
    (disabled : s.allowCreate = false) : step s key ≠ .create target := by
  intro h
  have row := ((step_create_iff s key target).mp h).2
  rw [selected_rows] at row
  exact Bool.false_ne_true (disabled.symm.trans (rows_create row).2.2.1)

theorem step_attach_mem (s : State) (key : Linger.Selector.Key) (target : String)
    (h : step s key = .attach target) : target ∈ s.candidates := by
  have row := ((step_attach_iff s key target).mp h).2
  rw [selected_rows] at row
  exact rows_existing (List.mem_of_getElem? row)

theorem step_create_valid (s : State) (key : Linger.Selector.Key) (target : String)
    (h : step s key = .create target) :
    s.cursor = matchCount s ∧
      target = created s ∧
      target ∉ s.candidates ∧
      target ≠ "" ∧
      Linger.Target.Name.Accepted ((target.splitOn "@").headD "") ∧
      (∀ char ∈ target.toList, 32 ≤ char.toNat ∧ (char.toNat < 127 ∨ 160 ≤ char.toNat)) ∧
      ((target.splitOn "@").tail = [] ∨ String.intercalate "@" (target.splitOn "@").tail ≠ "") := by
  have row := ((step_create_iff s key target).mp h).2
  rw [selected_rows] at row
  obtain ⟨last, exactTarget, -, valid, absent⟩ := rows_create row
  rw [← Linger.Target.Remote.targetValid_eq] at valid
  obtain ⟨nonempty, nameValid, printable, suffix⟩ :=
    (Linger.Target.Remote.targetValid_iff target).mp valid
  exact
    ⟨last.trans (matchCount_rows s).symm, exactTarget, absent, nonempty, nameValid, printable,
      suffix⟩

theorem step_empty_accept (s : State) (h : items s = []) : step s .accept = .stay s := by
  simp [step, selected, h]

theorem step_init_empty : step (init []) .accept = .create Linger.Target.Name.defaultName := by cbv

theorem step_cancel (s : State) : step s .cancel = .cancel := by simp [step]

theorem step_deleteCharEof (s : State) :
    step s .deleteCharEof = if s.query = "" then .cancel else .stay s := by
  simp [step, String.isEmpty_iff]

theorem accept_stays_iff (s : State) (i : Nat) :
    (∃ next, step { s with cursor := i } .accept = .stay next) ↔ (items s).length ≤ i := by
  simp only [step, selected, items_cursor]
  cases hi : (items s)[i]? with
  | none => exact ⟨fun _ => List.getElem?_eq_none_iff.mp hi, fun _ => ⟨_, rfl⟩⟩
  | some item =>
    have bound := (List.getElem?_eq_some_iff.mp hi).1
    constructor
    · rintro ⟨next, h⟩
      cases item <;> simp at h
    · intro hle
      omega

theorem rows_eq (s : State) (n : Nat)
    (rows : ∀ i, (∃ next, step { s with cursor := i } .accept = .stay next) ↔ n ≤ i) :
    n = (items s).length := by
  have past := (accept_stays_iff s n).mp ((rows n).mpr (Nat.le_refl n))
  have last := (rows _).mp ((accept_stays_iff s _).mpr (Nat.le_refl _))
  omega

theorem step_down (s : State) (cursor : Nat) :
    step { s with cursor } .down =
      .stay
        (if (items s).length = 0 then { s with cursor }
        else { s with cursor := (cursor + 1) % (items s).length }) := rfl

theorem step_up (s : State) (cursor : Nat) :
    step { s with cursor } .up =
      .stay
        (if (items s).length = 0 then { s with cursor }
        else { s with cursor := (cursor + (items s).length - 1) % (items s).length }) := rfl

theorem press_down (s : State) (cursor k : Nat)
    (row : cursor < (items s).length ∨ (items s).length = 0) :
    press step { s with cursor } (List.replicate k .down) =
      .stay
        (if (items s).length = 0 then { s with cursor }
        else { s with cursor := (cursor + k) % (items s).length }) := by
  induction k generalizing cursor with
  | zero =>
    simp only [List.replicate_zero, press, Nat.add_zero]
    split
    · rfl
    · rename_i rows
      rw [Nat.mod_eq_of_lt (row.resolve_right rows)]
  | succ k ih =>
    rw [List.replicate_succ, press, step_down]
    by_cases rows : (items s).length = 0
    · rw [ite_eq_left rows, ite_eq_left rows]
      dsimp only
      rw [ih cursor row, ite_eq_left rows]
    · rw [ite_eq_right rows, ite_eq_right rows]
      dsimp only
      rw [ih _ (Or.inl (Nat.mod_lt _ (Nat.pos_of_ne_zero rows))), ite_eq_right rows,
        Nat.mod_add_mod, show cursor + 1 + k = cursor + (k + 1) by omega]

theorem press_up (s : State) (cursor k : Nat)
    (row : cursor < (items s).length ∨ (items s).length = 0) :
    press step { s with cursor } (List.replicate k .up) =
      .stay
        (if (items s).length = 0 then { s with cursor }
        else { s with cursor := ((cursor - k : Int) % (items s).length).toNat }) := by
  induction k generalizing cursor with
  | zero =>
    simp only [List.replicate_zero, press, Int.natCast_zero, Int.sub_zero]
    split
    · rfl
    · rename_i rows
      have bound := row.resolve_right rows
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  | succ k ih =>
    rw [List.replicate_succ, press, step_up]
    by_cases rows : (items s).length = 0
    · rw [ite_eq_left rows, ite_eq_left rows]
      dsimp only
      rw [ih cursor row, ite_eq_left rows]
    · rw [ite_eq_right rows, ite_eq_right rows]
      dsimp only
      have positive := Nat.pos_of_ne_zero rows
      rw [ih _ (Or.inl (Nat.mod_lt _ positive)), ite_eq_right rows]
      congr 3
      rw [Int.natCast_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      have shift :
        ((cursor + (items s).length - 1 : Nat) : Int) - k =
          (cursor - (k + 1 : Nat) : Int) + (items s).length := by
        omega
      rw [shift, Int.add_emod_right]

theorem moves_cycle (s : State) (n k : Nat)
    (rows : ∀ i, (∃ next, step { s with cursor := i } .accept = .stay next) ↔ n ≤ i)
    (row : s.cursor < n ∨ n = 0) :
    press step s (List.replicate k .down) =
        .stay (if n = 0 then s else { s with cursor := (s.cursor + k) % n }) ∧
      press step s (List.replicate k .up) =
        .stay (if n = 0 then s else { s with cursor := ((s.cursor - k : Int) % n).toNat }) := by
  obtain rfl := rows_eq s n rows
  exact ⟨press_down s s.cursor k row, press_up s s.cursor k row⟩

theorem step_control_ignored (s : State) (char : Char)
    (h : char.toNat < 32 ∨ (127 ≤ char.toNat ∧ char.toNat < 160)) :
    step s (.text char) = .stay s := by
  have hc : Input.printable char = false := by
    simp only [Bool.eq_false_iff]
    intro hp
    have clean := (Input.printable_iff char).mp hp
    omega
  simp [step, hc]

theorem step_full_query (s : State) (char : Char) (h : maxQueryLength ≤ s.query.length) :
    step s (.text char) = .stay s := by
  have hn : ¬s.query.length < maxQueryLength := by omega
  simp [step, hn]

theorem frameLines_length (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (rows : Nat) :
    (frameLines state snapshot statusOf loaded paint savedTmux remoteAge rows).length ≤
      max 1 rows := by
  unfold frameLines
  exact List.length_take_le _ _

theorem hold_keeps (previous incoming : Snapshot) (status : String → Linger.Display.Status.Status) :
    hold previous incoming status =
      { incoming with
        records :=
          incoming.records.map fun record =>
            (record.lookup "name").elim record fun target =>
              if
                  record.lookup "state" = some "live" ∧
                    (status target).state = .unknown ∧ target ∈ previous.candidates then
                rowOf previous target
              else record } := rfl

theorem printable_iff_Printable (c : Char) :
    Input.printable c = true ↔ Linger.Display.Printable c := by
  rw [Input.printable_iff]
  unfold Linger.Display.Printable
  constructor <;> intro h <;> omega

theorem step_onKey (s : State) (key : Linger.Selector.Key) : step s key = onKey items s key := by
  cases key with
  | text c =>
    by_cases printable : Linger.Display.Printable c
    · have decoded := (printable_iff_Printable c).mpr printable
      simp [step, onKey, decoded, printable]
    · have decoded : Input.printable c = false := by
        cases taken : Input.printable c
        · rfl
        · exact absurd ((printable_iff_Printable c).mp taken) printable
      simp [step, onKey, decoded, printable]
  | up
  | down
  | last
  | accept => rfl
  | deleteCharEof => exact step_deleteCharEof s
  | backspace => rfl
  | clear => rfl
  | first => rfl
  | cancel => rfl
  | refresh => rfl

theorem relist_cursor (s : State) (resort : Bool) (ordered : List String)
    (descriptions : List (String × String)) :
    (relist s resort ordered descriptions).cursor =
      ((items (relist s resort ordered descriptions)).findIdx? fun item =>
            some item.target == ((items s)[s.cursor]?).map Item.target).getD
        (min s.cursor ((items (relist s resort ordered descriptions)).length - 1)) := rfl

end Linger.Selector.Picker

namespace Linger.Selector

theorem impl_step : impl.step = Picker.step := rfl

theorem impl_keyOf : impl.keyOf = Key.ofInput := rfl

theorem impl_enter : impl.enter = Picker.enter := rfl

theorem impl_relist : impl.relist = Picker.relist := rfl

theorem impl_rows : impl.rows = Picker.items := rfl

theorem impl_matchCount : impl.matchCount = Picker.matchCount := rfl

theorem impl_frame : impl.frame = Picker.frame := rfl

theorem impl_frameRows : impl.frameRows = Picker.frameRows := rfl

theorem impl_update : impl.update = Picker.update := rfl

theorem impl_fetch : impl.fetch = Picker.fetch := rfl

theorem impl_enterAnsi : impl.enterAnsi = Picker.enterAnsi := rfl

theorem impl_exitAnsi : impl.exitAnsi = Picker.exitAnsi := rfl

theorem impl_parseSnapshot : impl.parseSnapshot = Picker.parseSnapshot := rfl

theorem impl_row : impl.row = Picker.rowOf := rfl

theorem impl_descriptions : impl.descriptions = Picker.Snapshot.descriptions := rfl

theorem impl_hold : impl.hold = Picker.hold := rfl

theorem impl_takes : impl.takes = Picker.takes := rfl

end Linger.Selector
