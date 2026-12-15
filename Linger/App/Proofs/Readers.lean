module

public import Linger.App.CoreSpec.Remote

public section

/-! # A response and a notification, read

What linger reads of a message of `serve`'s (`response?`, `notification?`): a response object, as
JSON-RPC writes it, reads back as its id and its result or its error, and a notification linger
writes as its method and its params. A response holds no method and its id, a notification is no
response, and a response or a message that carries an id is no notification. -/

namespace Linger.App.Serve

open ExactJSON (Value)

/-- An error object, as JSON-RPC writes it, reads back as the error. -/
theorem errorObject?_value (e : ExactJSON.RPC.Error) : errorObject? e.value = some e := by
  obtain ⟨code, message, data?⟩ := e
  cases data? <;> simp [errorObject?, ExactJSON.RPC.Error.value, member?, List.lookup]

/-- A response object, as JSON-RPC writes it, reads back as its id and its result or error. -/
theorem response?_response (key : Id) (r : Except ExactJSON.RPC.Error Value) :
    response? (ExactJSON.RPC.response key r) = some (key, r) := by
  have read : ExactJSON.RPC.RequestId.of? key.value = some key := by cases key <;> rfl
  cases r <;>
    simp [response?, ExactJSON.RPC.response, member?, List.lookup, read, errorObject?_value]

/-- A response object is no notification. -/
theorem notification?_response (key : Id) (r : Except ExactJSON.RPC.Error Value) :
    notification? (ExactJSON.RPC.response key r) = none := by
  cases r <;> simp [notification?, ExactJSON.RPC.request?, ExactJSON.RPC.response, List.lookup]

/-- A notification of an object, as linger writes it, reads back as its method and params. -/
theorem notification?_table (method : String) (ms : Array (String × Value)) :
    notification? (notification method (.table ms)) = some (method, .table ms) := by
  simp [notification?, ExactJSON.RPC.request?, notification, List.lookup, ExactJSON.RPC.params?,
    ExactJSON.RPC.id?]

/-- What reads as a request object holds its method. -/
theorem request?_method {m : Value} {i : Option Id} {method : String} {params : Value}
    (h : ExactJSON.RPC.request? m = some (i, method, params)) :
    member? "method" m = some (.string method) := by
  cases m with
  | table members =>
    obtain ⟨ms⟩ := members
    simp only [ExactJSON.RPC.request?] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, _⟩ := h
      simp_all [member?]
    · cases h
  | _ => simp [ExactJSON.RPC.request?] at h

/-- A response has no method, and holds its id. -/
theorem response?_some {m : Value} {key : Id} {r : Except ExactJSON.RPC.Error Value}
    (h : response? m = some (key, r)) :
    member? "method" m = none ∧ (member? "id" m).bind ExactJSON.RPC.RequestId.of? = some key := by
  unfold response? at h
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
    (h : notification? m = some (method, params)) : response? m = none := by
  simp only [notification?] at h
  split at h
  · rename_i method' params' asked
    have named := request?_method asked
    cases read : response? m with
    | none => rfl
    | some answer =>
      obtain ⟨key, r⟩ := answer
      rw [(response?_some read).1] at named
      cases named
  · cases h

/-- A message by an id is no notification. -/
theorem notification?_id {m : Value} {k : Id} (h : member? "id" m = some k.value) :
    notification? m = none := by
  have read : ExactJSON.RPC.RequestId.of? k.value = some k := by cases k <;> rfl
  cases m with
  | table members =>
    obtain ⟨ms⟩ := members
    simp only [member?] at h
    simp only [notification?, ExactJSON.RPC.request?, ExactJSON.RPC.id?]
    rw [h]
    simp only [Option.map_some, read]
    split <;> rename_i heq <;> (try split at heq) <;> simp_all
  | _ => simp [member?] at h

end Linger.App.Serve
