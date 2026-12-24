module

public import Linger.App.CoreSpec.Remote
public import ExactJSON.Derive
import ExactJSON.Solution.RPC.MessageLaws

public section

/-! # A response and a notification, read

What linger reads of a message of `serve`'s (`ExactJSON.RPC.response?`,
`ExactJSON.RPC.notification?`): a response object, as JSON-RPC writes it, reads back as its id and
its result or its error, and a notification linger writes as its method and its params. A response
holds no method and its id, a notification is no response, and a response or a message that carries
an id is no notification. -/

namespace Linger.App.Serve

open ExactJSON (Value)

/-- A member of an object is its member as ExactJSON looks it up. -/
theorem member?_eq_get? (key : String) (v : Value) : member? key v = v.get? key := by
  cases v <;> rfl

/-- A member of an object built of members is the first of them under its key. -/
theorem member?_tableOf (key : String) (l : List (String × Value)) :
    member? key (Value.tableOf l) = l.lookup key := by rw [member?_eq_get?, ExactJSON.get?_tableOf]

/-- An object built of members is a table whose members, under each key, are the first of them. -/
theorem tableOf_members (l : List (String × Value)) :
    ∃ ms : ExactJSON.Members none,
      Value.tableOf l = .table ms ∧ ∀ k, ms.toList.lookup k = l.lookup k :=
  ⟨_, rfl, fun k => ExactJSON.get?_tableOf l k⟩

/-- Two objects built of members that agree under every key are one. -/
theorem tableOf_ext {l l' : List (String × Value)} (h : ∀ k, l.lookup k = l'.lookup k) :
    Value.tableOf l = Value.tableOf l' := by
  obtain ⟨ns, eq, listed⟩ := tableOf_members l'
  rw [eq]
  exact ExactJSON.tableOf_eq fun k => (h k).trans (listed k).symm

/-- The first member under a key of the members a filter of keys keeps is the first of all of them
under a key it keeps, and none under another. -/
theorem lookup_filterKeys (l : List (String × Value)) (p : String → Bool) (k : String) :
    (l.filter fun m => p m.1).lookup k = if p k then l.lookup k else none := by
  induction l with
  | nil => simp
  | cons m rest ih =>
    obtain ⟨k', v⟩ := m
    by_cases same : k = k'
    · subst same
      by_cases kept : p k <;> simp [List.lookup, kept, ih]
    · have other : (k == k') = false := beq_false_of_ne same
      by_cases kept : p k' <;> simp [List.lookup, kept, ih, other]

/-- The object of the members a filter of keys keeps of a table is the object of those it keeps of
members whose first under each key are the table's. -/
theorem tableOf_filterKeys (l : List (String × Value)) (p : String → Bool)
    (ms : ExactJSON.Members none) (listed : ∀ k, ms.toList.lookup k = l.lookup k) :
    Value.tableOf (ms.toList.filter fun m => p m.1) = Value.tableOf (l.filter fun m => p m.1) :=
  tableOf_ext fun k => by rw [lookup_filterKeys, lookup_filterKeys, listed]

/-- Members hold none under a key none of them has. -/
theorem lookup_eq_none {l : List (String × Value)} {k : String} (h : k ∉ l.map (·.1)) :
    l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons m rest ih =>
    obtain ⟨k', v⟩ := m
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have other : (k == k') = false := beq_false_of_ne h.1
    simp [List.lookup, other, ih h.2]

/-- Two objects built of members are one just when, under each key either has, their first members
are one. -/
theorem tableOf_eq_tableOf_iff (l l' : List (String × Value)) :
    Value.tableOf l = Value.tableOf l' ↔
      ∀ k ∈ l.map (·.1) ++ l'.map (·.1), l.lookup k = l'.lookup k := by
  constructor
  · intro h k _
    have := congrArg (·.get? k) h
    simpa [ExactJSON.get?_tableOf] using this
  · intro h
    apply tableOf_ext
    intro k
    by_cases mem : k ∈ l.map (·.1) ++ l'.map (·.1)
    · exact h k mem
    · simp only [List.mem_append, not_or] at mem
      rw [lookup_eq_none mem.1, lookup_eq_none mem.2]

/-- The object of no members is the table of none. -/
theorem tableOf_nil : Value.tableOf [] = .table .nil := ExactJSON.Value.tableOf_toList .nil

/-- The object of one member is the table of it. -/
theorem tableOf_one (k : String) (v : Value) : Value.tableOf [(k, v)] = .table (.cons k rfl v .nil) :=
  ExactJSON.Derive.ofTag_eq k v

/-- An object of members by increasing key is the table that lists them. -/
theorem tableOf_listed (l : List (String × Value))
    (sorted : ExactJSON.Derive.keysIncrease (l.map (·.1)) = true) :
    ∃ ms : ExactJSON.Members none, Value.tableOf l = .table ms ∧ ms.toList = l := by
  have pairwise := (ExactJSON.Derive.keysIncrease_iff _).mp sorted
  exact ⟨_, ExactJSON.Value.tableOf_sorted pairwise, ExactJSON.Members.toList_ofSorted_none pairwise⟩

/-- Members a part of others hold a member under each key they have one. -/
theorem MembersPart.lookup_isSome :
    ∀ {ms ns : List (String × Value)}, ExactJSON.MembersPart ms ns →
      ∀ k, (ms.lookup k).isSome → (ns.lookup k).isSome
  | _, _, .nil, _, found => found
  | _, _, @ExactJSON.MembersPart.keep k' _ _ _ _ _ t, k, found => by
    by_cases same : k = k'
    · subst same
      simp [List.lookup]
    · have other : (k == k') = false := beq_false_of_ne same
      simp only [List.lookup, other] at found ⊢
      exact MembersPart.lookup_isSome t k found
  | _, _, @ExactJSON.MembersPart.drop m _ _ t, k, found => by
    by_cases same : k = m.1
    · subst same
      simp [List.lookup]
    · have other : (k == m.1) = false := beq_false_of_ne same
      simp only [List.lookup, other]
      exact MembersPart.lookup_isSome t k found

/-- An object built of members that is a part of another holds a member under each key it has
one. -/
theorem tableOf_part_lookup {l l' : List (String × Value)}
    (part : (Value.tableOf l).Part (Value.tableOf l')) (k : String) (found : (l.lookup k).isSome) :
    (l'.lookup k).isSome := by
  obtain ⟨ms, eq, listed⟩ := tableOf_members l
  obtain ⟨ns, eq', listed'⟩ := tableOf_members l'
  rw [eq, eq'] at part
  cases part with
  | table members =>
    rw [← listed']
    exact MembersPart.lookup_isSome members k (by rw [listed]; exact found)

/-- The first member under a key of members whose values under `key` are made with `f` is the
first of them, made with `f` when the key is `key`. -/
theorem lookup_mapAt (l : List (String × Value)) (key : String) (f : Value → Value) (k : String) :
    (l.map fun m => if m.1 = key then (m.1, f m.2) else m).lookup k =
      (l.lookup k).map fun v => if k = key then f v else v := by
  induction l with
  | nil => rfl
  | cons m rest ih =>
    obtain ⟨k', v⟩ := m
    by_cases same : k = k'
    · subst same
      by_cases at_key : k = key <;> simp [List.lookup, at_key]
    · have other : (k == k') = false := beq_false_of_ne same
      by_cases at_key : k' = key
      · subst at_key
        simp [List.lookup, ih, other, same]
      · simp [List.lookup, at_key, ih, other]

/-- An error object, as JSON-RPC writes it, reads back as the error. -/
theorem errorObject?_value (e : ExactJSON.RPC.Error) : ExactJSON.RPC.Error.of? e.value = some e :=
  ExactJSON.RPC.Error.of?_value e

/-- A response object, as JSON-RPC writes it, reads back as its id and its result or error. -/
theorem response?_response (key : Id) (r : Except ExactJSON.RPC.Error Value) :
    ExactJSON.RPC.response? (ExactJSON.RPC.response key r) = some (key, r) :=
  ExactJSON.RPC.response?_response key r

/-- A response object is no notification. -/
theorem notification?_response (key : Id) (r : Except ExactJSON.RPC.Error Value) :
    ExactJSON.RPC.notification? (ExactJSON.RPC.response key r) = none := by
  rw [ExactJSON.RPC.notification?, ExactJSON.RPC.request?_response]

/-- A notification of an object, as linger writes it, reads back as its method and params. -/
theorem notification?_table (method : String) (ms : ExactJSON.Members none) :
    ExactJSON.RPC.notification? (ExactJSON.RPC.notification method (.table ms)) =
      some (method, .table ms) :=
  ExactJSON.RPC.notification?_notification method rfl

/-- What reads as a request object holds its method. -/
theorem request?_method {m : Value} {i : Option Id} {method : String} {params : Value}
    (h : ExactJSON.RPC.request? m = some (i, method, params)) :
    member? "method" m = some (.string method) := by
  rw [member?_eq_get?]
  unfold ExactJSON.RPC.request? at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, _⟩ := h
    assumption
  · cases h

/-- A response has no method, and holds its id. -/
theorem response?_some {m : Value} {key : Id} {r : Except ExactJSON.RPC.Error Value}
    (h : ExactJSON.RPC.response? m = some (key, r)) :
    member? "method" m = none ∧ (member? "id" m).bind ExactJSON.RPC.RequestId.of? = some key := by
  rw [member?_eq_get?, member?_eq_get?]
  unfold ExactJSON.RPC.response? at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨by assumption, by assumption⟩
  · obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, _⟩ := same
    exact ⟨by assumption, by assumption⟩
  · cases h

/-- A notification is no response. -/
theorem response?_notification {m : Value} {method : String} {params : Value}
    (h : ExactJSON.RPC.notification? m = some (method, params)) :
    ExactJSON.RPC.response? m = none := by
  unfold ExactJSON.RPC.notification? at h
  split at h
  · exact ExactJSON.RPC.response?_of_request? (by assumption)
  · cases h

/-- A message by an id is no notification. -/
theorem notification?_id {m : Value} {k : Id} (h : member? "id" m = some k.value) :
    ExactJSON.RPC.notification? m = none := by
  rw [member?_eq_get?] at h
  unfold ExactJSON.RPC.notification?
  cases read : ExactJSON.RPC.request? m with
  | none => rfl
  | some r =>
    obtain ⟨i, method, params⟩ := r
    unfold ExactJSON.RPC.request? at read
    rw [h] at read
    simp only [ExactJSON.RPC.id?, ExactJSON.RPC.RequestId.of?_value, Option.map_some] at read
    split at read
    · rename_i same
      simp only [Option.some.injEq, Prod.mk.injEq] at read same
      obtain ⟨rfl, _, _⟩ := read
      rw [← same]
    · cases read

end Linger.App.Serve
