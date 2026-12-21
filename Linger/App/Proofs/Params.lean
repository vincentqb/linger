module

public import Linger.App.CoreSpec.Serve
public import Linger.App.CoreCode.Codec
public import Linger.App.Proofs.Method
import ExactJSON.Write

/-! # Why `serve` and its peer refuse a call: as the spec's params say

`Linger.App.CoreSpec` states the params of the methods `serve` answers (`Method.params`) and of
serve-table 2's controls (`Table.Peer.Control.params`): each member's key, whether a call may leave
it out, what a call sees of its value and why its value does not read, and so why a call's params
do not read (`Params.why`, `Params.callWhy`). This module proves that a reader ExactJSON derives
for params refuses a valid value as `Params.why` says, a member at a time, given why each member's
reader refuses a value (`decodeFields_reason`): so the peer's codec refuses a control of valid
params as `Table.Peer.Control.params` says, and `Method`'s codec refuses a call of a method `serve`
answers, of valid params, whenever `Method.params` says why (`Method.reason_isSome`), though it
names a member that holds an object by the object's type where the spec names the member.
`serve`'s reader, which words the codec's refusals as `Method.params` does (`Method.refusal`),
thus refuses each such call saying why as the spec does; each reader reads its calls as the spec
states them (`Params.Reads`), and any two readers that do read each such call alike
(`Params.Reads.unique`). -/

@[expose] public section

namespace Linger.App.Serve.Params

open ExactJSON ExactJSON.Derive
universe u

/-- Why a read fails, none when it reads. -/
def reason {α : Type u} : Except String α → Option String
  | .ok _ => none
  | .error e => some e

theorem reason_withContext {α : Type u} (c : String) (x : Except String α) :
    reason (withContext c x) = (reason x).map fun e => s!"{c}: {e}" := by cases x <;> rfl

theorem reason_map {α β : Type u} (f : α → β) (x : Except String α) :
    reason (f <$> x) = reason x := by cases x <;> rfl

/-- ExactJSON's writer quotes a key as the canonical text of the string it is. -/
theorem pushString_eq (s : String) : pushString "" s = stringText s :=
  Value.render_eq_write (.string s)

theorem typeMismatch_reason {α : Type u} (what : String) (v : Value) :
    reason (typeMismatch what v : Except String α) = some (mismatch what v) := by
  cases v <;>
    simp only [typeMismatch, reason, mismatch, Value.typeName, kind, Value.render_eq_write]

theorem text_reason (v : Value) : reason (fromValue? v : Except String String) = text v := by
  cases v <;>
    first
    | rfl
    | exact typeMismatch_reason _ _

theorem flag_reason (v : Value) : reason (fromValue? v : Except String Bool) = flag v := by
  cases v <;>
    first
    | rfl
    | exact typeMismatch_reason _ _

theorem count_reason (v : Value) : reason (fromValue? v : Except String Nat) = count v := by
  cases v
  case integer
    k =>
    show reason (if 0 ≤ k then pure k.toNat else typeMismatch "a natural number" (.integer k)) = _
    by_cases h : 0 ≤ k
    · simp only [h, ite_true, count]
      rfl
    · simp only [h, ite_false, count]
      exact typeMismatch_reason _ _
  all_goals exact typeMismatch_reason _ _

theorem requestId_reason (v : Value) : reason (fromValue? v : Except String Id) = requestId v := by
  cases v <;> rfl

theorem go_reason {β : Type} (f : Nat → Value → Except String β) (why : Value → Option String)
    (hf : ∀ i v, reason (f i v) = (why v).map fun e => s!"[{i}]: {e}") :
    ∀ (xs : List Value) (acc : Array β),
      reason (List.mapIdxM.go f xs acc) = firstItem why acc.size xs
  | [], acc => rfl
  | x :: xs, acc => by
    have hx := hf acc.size x
    simp only [List.mapIdxM.go]
    cases h : f acc.size x with
    | error e =>
      rw [h] at hx
      cases hw : why x with
      | none =>
        rw [hw] at hx; cases hx
      | some e' =>
        rw [hw] at hx
        simp only [firstItem, hw]
        exact hx
    | ok b =>
      rw [h] at hx
      cases hw : why x with
      | some e' =>
        rw [hw] at hx; cases hx
      | none =>
        simp only [firstItem, hw]
        have ih := go_reason f why hf xs (acc.push b)
        rw [Array.size_push] at ih
        exact ih

theorem items_reason {α : Type} [FromValue α] {why : Value → Option String}
    (h : ∀ v, reason (fromValue? v : Except String α) = why v) (v : Value) :
    reason (fromValue? v : Except String (List α)) = items why v := by
  show reason (Array.toList <$> (fromValue? v : Except String (Array α))) = _
  rw [reason_map]
  cases v with
  | array xs =>
    obtain ⟨xs⟩ := xs
    show
      reason
          (Array.mapIdxM (fun i v => withContext s!"[{i}]" (fromValue? v : Except String α))
            xs.toArray) =
        firstItem why 0 xs
    rw [List.mapIdxM_toArray, reason_map]
    refine go_reason _ why (fun i v => ?_) xs #[]
    rw [reason_withContext, h]
    congr 1
    funext e
    simp only [toString, String.append_assoc]
    rfl
  | _ => exact typeMismatch_reason _ _

theorem go_reason_valid {β : Type} (f : Nat → Value → Except String β) (why : Value → Option String)
    (hf : ∀ i v, v.Valid → reason (f i v) = (why v).map fun e => s!"[{i}]: {e}") :
    ∀ (xs : List Value) (acc : Array β),
      itemsValid xs = true → reason (List.mapIdxM.go f xs acc) = firstItem why acc.size xs
  | [], acc, _ => rfl
  | x :: xs, acc, hxs => by
    simp only [itemsValid, Bool.and_eq_true] at hxs
    have hx := hf acc.size x hxs.1
    simp only [List.mapIdxM.go]
    cases h : f acc.size x with
    | error e =>
      rw [h] at hx
      cases hw : why x with
      | none =>
        rw [hw] at hx; cases hx
      | some e' =>
        rw [hw] at hx
        simp only [firstItem, hw]
        exact hx
    | ok b =>
      rw [h] at hx
      cases hw : why x with
      | some e' =>
        rw [hw] at hx; cases hx
      | none =>
        simp only [firstItem, hw]
        have ih := go_reason_valid f why hf xs (acc.push b) hxs.2
        rw [Array.size_push] at ih
        exact ih

theorem items_reason_valid {α : Type} [FromValue α] {why : Value → Option String}
    (h : ∀ v, v.Valid → reason (fromValue? v : Except String α) = why v) (v : Value)
    (hv : v.Valid) : reason (fromValue? v : Except String (List α)) = items why v := by
  show reason (Array.toList <$> (fromValue? v : Except String (Array α))) = _
  rw [reason_map]
  cases v with
  | array xs =>
    obtain ⟨xs⟩ := xs
    have hxs : itemsValid xs = true := hv
    show
      reason
          (Array.mapIdxM (fun i v => withContext s!"[{i}]" (fromValue? v : Except String α))
            xs.toArray) =
        firstItem why 0 xs
    rw [List.mapIdxM_toArray, reason_map]
    refine go_reason_valid _ why (fun i v hv => ?_) xs #[] hxs
    rw [reason_withContext, h v hv]
    congr 1
    funext e
    simp only [toString, String.append_assoc]
    rfl
  | _ => exact typeMismatch_reason _ _

/-! ## Sorted keys -/

theorem pairwise_of_from {a : String} :
    ∀ {l : List String}, keysIncreaseFrom a l = true → (a :: l).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | k :: rest, h => by
    simp only [keysIncreaseFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_from h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Std.lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hx)

theorem pairwise_of_increase : ∀ {l : List String}, keysIncrease l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | _ :: _, h => pairwise_of_from h

theorem lookup_none_of_lt {key : String} :
    ∀ {ms : List (String × Value)}, (∀ m ∈ ms, key < m.1) → ms.lookup key = none
  | [], _ => rfl
  | (k, v) :: rest, h => by
    have hk : key < k := h (k, v) (List.mem_cons_self ..)
    have hne : (key == k) = false := by
      rw [beq_eq_false_iff_ne]; intro e; subst e; exact Std.lt_irrefl hk
    simp only [List.lookup, hne]
    exact lookup_none_of_lt fun m hm => h m (List.mem_cons_of_mem _ hm)

theorem lookup_cons_of_ne {k key : String} {v : Value} {rest : List (String × Value)}
    (h : key ≠ k) : ((k, v) :: rest).lookup key = rest.lookup key := by
  have hne : (key == k) = false := beq_eq_false_iff_ne.mpr h
  simp only [List.lookup, hne]

theorem find?_congr' {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.find?_cons, h x (List.mem_cons_self ..),
      find?_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- `slots` of members sorted by key, all of them keys of a sorted schema: the first key the schema
needs that they lack, or each schema key's value. -/
theorem slots_sorted {name : String} :
    ∀ {schema : List (String × Bool)} {ms : List (String × Value)},
      (schema.map (·.1)).Pairwise (· < ·) →
        (ms.map (·.1)).Pairwise (· < ·) →
        (∀ m ∈ ms, m.1 ∈ schema.map (·.1)) →
        slots name schema ms =
          match schema.find? (fun p => !p.2 && (ms.lookup p.1).isNone) with
          | some p => .error s!"missing key {pushString "" p.1}"
          | none => .ok (schema.map fun p => ms.lookup p.1)
  | [], [], _, _, _ => rfl
  | [], m :: _, _, _, hw => absurd (hw m (List.mem_cons_self ..)) (by simp)
  | (key, opt) :: schema, [], hs, _, _ => by
    have ih :=
      slots_sorted (name := name) (schema := schema) (ms := []) (List.pairwise_cons.mp hs).2
        List.Pairwise.nil (fun m hm => by cases hm)
    cases opt with
    | false => simp [slots]
    | true =>
      have hfind :
        ((key, true) :: schema).find?
            (fun p => !p.2 && (([] : List (String × Value)).lookup p.1).isNone) =
          schema.find? (fun p => !p.2 && (([] : List (String × Value)).lookup p.1).isNone) := by
        simp
      simp only [slots, ite_true]
      rw [ih, hfind]
      cases schema.find? (fun p => !p.2 && (([] : List (String × Value)).lookup p.1).isNone) with
      | some p => rfl
      | none => simp [Functor.map, Except.map, List.lookup]
  | (key, opt) :: schema, (k, v) :: rest, hs, hm, hw => by
    have hsk : ∀ x ∈ schema.map (·.1), key < x := (List.pairwise_cons.mp hs).1
    have hrk : ∀ x ∈ rest.map (·.1), k < x := (List.pairwise_cons.mp hm).1
    by_cases hk : k = key
    · subst hk
      have ih :=
        slots_sorted (name := name) (schema := schema) (ms := rest) (List.pairwise_cons.mp hs).2
          (List.pairwise_cons.mp hm).2
          (by
            intro m hmem
            have hin := hw m (List.mem_cons_of_mem _ hmem)
            have hgt : k < m.1 := hrk m.1 (List.mem_map_of_mem hmem)
            rcases List.mem_cons.mp hin with he | he
            · exact absurd (he ▸ hgt) Std.lt_irrefl
            · exact he)
      have hfind :
        ((k, opt) :: schema).find? (fun p => !p.2 && (((k, v) :: rest).lookup p.1).isNone) =
          schema.find? (fun p => !p.2 && (rest.lookup p.1).isNone) := by
        simp only [List.find?_cons, List.lookup, beq_self_eq_true, Option.isNone_some,
          Bool.and_false]
        apply find?_congr'
        intro p hp
        have : k < p.1 := hsk p.1 (List.mem_map_of_mem hp)
        have hne : (p.1 == k) = false :=
          beq_eq_false_iff_ne.mpr (fun e : p.1 = k => Std.lt_irrefl (e ▸ this))
        simp [hne]
      have hmap : ∀ p ∈ schema, ((k, v) :: rest).lookup p.1 = rest.lookup p.1 := by
        intro p hp
        have : k < p.1 := hsk p.1 (List.mem_map_of_mem hp)
        exact lookup_cons_of_ne (fun e => Std.lt_irrefl (e ▸ this))
      simp only [slots, beq_self_eq_true, ite_true]
      rw [ih, hfind]
      cases schema.find? (fun p => !p.2 && (rest.lookup p.1).isNone) with
      | some p => rfl
      | none =>
        simp only [List.map_cons]
        rw [List.map_congr_left hmap]
        simp [List.lookup, Functor.map, Except.map]
    · have hkin : k ∈ schema.map (·.1) := by
        rcases List.mem_cons.mp (hw (k, v) (List.mem_cons_self ..)) with he | he
        · exact absurd he hk
        · exact he
      have hlt : key < k := hsk k hkin
      have hnone : ((k, v) :: rest).lookup key = none :=
        lookup_none_of_lt fun m hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact hlt
          · exact Std.lt_trans hlt (hrk m.1 (List.mem_map_of_mem hmem))
      have hbeq : (k == key) = false := beq_eq_false_iff_ne.mpr hk
      have hnlt : ¬k < key := fun h => Std.lt_irrefl (Std.lt_trans h hlt)
      cases opt with
      | false =>
        simp only [slots, hbeq, Bool.false_eq_true, ite_false, hnlt]
        simp [hnone]
      | true =>
        have ih :=
          slots_sorted (name := name) (schema := schema) (ms := (k, v) :: rest)
            (List.pairwise_cons.mp hs).2 hm
            (by
              intro m hmem
              rcases List.mem_cons.mp hmem with rfl | hmem
              · exact hkin
              · have hin := hw m (List.mem_cons_of_mem _ hmem)
                have hgt : key < m.1 := Std.lt_trans hlt (hrk m.1 (List.mem_map_of_mem hmem))
                rcases List.mem_cons.mp hin with he | he
                · exact absurd (he ▸ hgt) Std.lt_irrefl
                · exact he)
        simp only [slots, hbeq, Bool.false_eq_true, ite_false, ite_true]
        rw [ih]
        have hfind :
          ((key, true) :: schema).find? (fun p => !p.2 && (((k, v) :: rest).lookup p.1).isNone) =
            schema.find? (fun p => !p.2 && (((k, v) :: rest).lookup p.1).isNone) := by
          simp
        rw [hfind]
        cases schema.find? (fun p => !p.2 && (((k, v) :: rest).lookup p.1).isNone) with
        | some p => rfl
        | none => simp [Functor.map, Except.map, hnone]

/-! ## A call's params -/

/-- What a member's slot gives: of a value, why it does not read, by the member's key; of none,
nothing when a call may leave the member out, and else that it is missing. -/
def slot (m : Member) : Option Value → Option String
  | some v => (m.why v).map fun e => s!"{m.key}: {e}"
  | none => if m.optional then none else some s!"missing key {m.key}"

/-- The first slot of `members` that does not read, saying why; none when each reads. -/
def firstSlot : List Member → List (Option Value) → Option String
  | m :: ms, e :: es =>
    match slot m e with
    | some x => some x
    | none => firstSlot ms es
  | _, _ => none

/-- `r` reads the slots of the members `rms` lists in reverse, each as a member's reader of its
type: by `req` a member a call must give and by `opt` one it may leave out, each read of a valid
value refusing it as its member's `why` says. -/
inductive Chain : {β : Type} → Rd β → List Member → Prop
  /-- A reader of no slot, which gives `b`. -/
  | pure {β : Type} (b : β) : Chain (Rd.pure b) []
  /-- A reader of the slots of `rms` and then of a member a call must give, of key `key`. -/
  |
  req {α β : Type} {r : Rd (α → β)} {rms : List Member} {read : Value → Except String α}
    {m : Member} {key : String} (hk : m.key = key) (hm : m.optional = false)
    (hr : ∀ v, v.Valid → reason (read v) = m.why v) (h : Chain r rms) :
    Chain (Rd.ap r (Derive.req read key)) (m :: rms)
  /-- A reader of the slots of `rms` and then of a member a call may leave out, of key `key`. -/
  |
  opt {α β : Type} {r : Rd (Option α → β)} {rms : List Member} {read : Value → Except String α}
    {m : Member} {key : String} (hk : m.key = key) (hm : m.optional = true)
    (hr : ∀ v, v.Valid → reason (read v) = m.why v) (h : Chain r rms) :
    Chain (Rd.ap r (Derive.opt read key)) (m :: rms)

theorem firstSlot_append :
    ∀ {ms : List Member} {es : List (Option Value)} (m : Member) (e : Option Value),
      es.length = ms.length →
        firstSlot (ms ++ [m]) (es ++ [e]) =
          match firstSlot ms es with
          | some x => some x
          | none => slot m e
  | [], [], m, e, _ => by
    simp only [List.nil_append, firstSlot]
    cases slot m e <;> rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | m' :: ms, e' :: es, m, e, h => by
    simp only [List.cons_append, firstSlot]
    cases slot m' e' with
    | some x => rfl
    | none => exact firstSlot_append m e (Nat.succ.inj h)

theorem req_slot {α : Type} {read : Value → Except String α} {m : Member} (hm : m.optional = false)
    (hr : ∀ v, v.Valid → reason (read v) = m.why v) :
    ∀ e : Option Value, (∀ v, e = some v → v.Valid) → reason (Derive.req read m.key e) = slot m e
  | none, _ => by simp [Derive.req, reason, slot, hm]
  | some v, hv => by
    simp only [Derive.req, slot]
    rw [reason_withContext, hr v (hv v rfl)]

theorem opt_slot {α : Type} {read : Value → Except String α} {m : Member} (hm : m.optional = true)
    (hr : ∀ v, v.Valid → reason (read v) = m.why v) :
    ∀ e : Option Value, (∀ v, e = some v → v.Valid) → reason (Derive.opt read m.key e) = slot m e
  | none, _ => by simp [Derive.opt, reason, slot, hm]
  | some v, hv => by
    simp only [Derive.opt, slot]
    rw [reason_map, reason_withContext, hr v (hv v rfl)]

theorem Chain.run {β : Type} {r : Rd β} {rms : List Member} (h : Chain r rms) :
    ∀ (es rest : List (Option Value)),
      es.length = rms.length →
        (∀ v, some v ∈ es → v.Valid) →
        reason (r (es ++ rest)) = firstSlot rms.reverse es ∧
          (firstSlot rms.reverse es = none → ∃ b, r (es ++ rest) = .ok (b, rest)) := by
  induction h with
  | pure b =>
    intro es rest hl _
    cases es with
    | nil => exact ⟨rfl, fun _ => ⟨b, rfl⟩⟩
    | cons _ _ => cases hl
  | @req α β r rms read m key hk hm hr _ ih =>
    subst hk
    intro es rest hl hv
    obtain ⟨es', e, rfl⟩ : ∃ es' e, es = es' ++ [e] := by
      rcases List.eq_nil_or_concat es with rfl | ⟨es', e, rfl⟩
      · cases hl
      · exact ⟨es', e, by simp⟩
    have hl' : es'.length = rms.length := by simpa using hl
    have hv' : ∀ v, some v ∈ es' → v.Valid := fun v hm' => hv v (List.mem_append_left _ hm')
    have he : ∀ v, e = some v → v.Valid := fun v hev => hv v (by simp [hev])
    obtain ⟨ihr, iho⟩ := ih es' (e :: rest) hl' hv'
    simp only [List.reverse_cons]
    rw [firstSlot_append m e (by simpa using hl')]
    have happ : es' ++ [e] ++ rest = es' ++ e :: rest := by simp
    rw [happ]
    unfold Rd.ap
    cases hf : firstSlot rms.reverse es' with
    | some x =>
      rw [hf] at ihr
      cases hr' : r (es' ++ e :: rest) with
      | ok p =>
        rw [hr'] at ihr; cases ihr
      | error err =>
        rw [hr'] at ihr
        exact ⟨ihr, fun h => by cases h⟩
    | none =>
      obtain ⟨g, hg⟩ := iho hf
      rw [hg]
      have hs := req_slot hm hr e he
      simp only
      cases hread : Derive.req read m.key e with
      | ok a =>
        rw [hread] at hs
        exact ⟨hs, fun _ => ⟨g a, rfl⟩⟩
      | error err =>
        rw [hread] at hs
        exact
          ⟨hs, fun h => by
            rw [← hs] at h; cases h⟩
  | @opt α β r rms read m key hk hm hr _ ih =>
    subst hk
    intro es rest hl hv
    obtain ⟨es', e, rfl⟩ : ∃ es' e, es = es' ++ [e] := by
      rcases List.eq_nil_or_concat es with rfl | ⟨es', e, rfl⟩
      · cases hl
      · exact ⟨es', e, by simp⟩
    have hl' : es'.length = rms.length := by simpa using hl
    have hv' : ∀ v, some v ∈ es' → v.Valid := fun v hm' => hv v (List.mem_append_left _ hm')
    have he : ∀ v, e = some v → v.Valid := fun v hev => hv v (by simp [hev])
    obtain ⟨ihr, iho⟩ := ih es' (e :: rest) hl' hv'
    simp only [List.reverse_cons]
    rw [firstSlot_append m e (by simpa using hl')]
    have happ : es' ++ [e] ++ rest = es' ++ e :: rest := by simp
    rw [happ]
    unfold Rd.ap
    cases hf : firstSlot rms.reverse es' with
    | some x =>
      rw [hf] at ihr
      cases hr' : r (es' ++ e :: rest) with
      | ok p =>
        rw [hr'] at ihr; cases ihr
      | error err =>
        rw [hr'] at ihr
        exact ⟨ihr, fun h => by cases h⟩
    | none =>
      obtain ⟨g, hg⟩ := iho hf
      rw [hg]
      have hs := opt_slot hm hr e he
      simp only
      cases hread : Derive.opt read m.key e with
      | ok a =>
        rw [hread] at hs
        exact ⟨hs, fun _ => ⟨g a, rfl⟩⟩
      | error err =>
        rw [hread] at hs
        exact
          ⟨hs, fun h => by
            rw [← hs] at h; cases h⟩

theorem lookup_filter {keys : List String} {k : String} (hk : k ∈ keys) :
    ∀ ms : List (String × Value), (ms.filter fun m => keys.contains m.1).lookup k = ms.lookup k
  | [] => rfl
  | (k', v) :: rest => by
    by_cases he : k = k'
    · subst he
      have hc : keys.contains k = true := List.contains_iff_mem.mpr hk
      rw [List.filter_cons_of_pos (p := fun m : String × Value => keys.contains m.1) hc]
      simp [List.lookup]
    · have hne : (k == k') = false := beq_eq_false_iff_ne.mpr he
      by_cases hc : keys.contains k' = true
      · rw [List.filter_cons_of_pos (p := fun m : String × Value => keys.contains m.1) hc]
        simp only [List.lookup, hne]
        exact lookup_filter hk rest
      · rw [List.filter_cons_of_neg (p := fun m : String × Value => keys.contains m.1) hc]
        simp only [List.lookup, hne]
        exact lookup_filter hk rest

theorem mem_of_lookup {k : String} {v : Value} :
    ∀ {ms : List (String × Value)}, ms.lookup k = some v → (k, v) ∈ ms
  | [], h => by cases h
  | (k', v') :: rest, h => by
    by_cases he : k = k'
    · subst he
      simp only [List.lookup, beq_self_eq_true] at h
      cases h
      exact List.mem_cons_self ..
    · rw [lookup_cons_of_ne he] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem valid_of_mem :
    ∀ {ms : List (String × Value)} {k : String} {v : Value},
      membersValid ms = true → (k, v) ∈ ms → v.Valid
  | [], _, _, _, hm => by cases hm
  | (k', v') :: rest, k, v, h, hm => by
    simp only [membersValid, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1
    · exact valid_of_mem h.2 hm

theorem firstSlot_lookups {ms : List (String × Value)} :
    ∀ {members : List Member},
      members.find? (fun m => !m.optional && (ms.lookup m.key).isNone) = none →
        firstSlot members (members.map fun m => ms.lookup m.key) =
          members.findSome? fun m =>
            (ms.lookup m.key).bind fun v => (m.why v).map fun e => s!"{m.key}: {e}"
  | [], _ => rfl
  | m :: rest, h => by
    simp only [List.find?_cons] at h
    split at h
    · cases h
    · rename_i hm
      have ih := firstSlot_lookups (ms := ms) (members := rest) h
      simp only [List.map_cons, firstSlot, List.findSome?_cons]
      cases hl : ms.lookup m.key with
      | none =>
        rw [hl] at hm
        cases hopt : m.optional
        · rw [hopt] at hm; simp at hm
        · simp only [slot, hopt, ite_true, Option.bind_none]
          exact ih
      | some v =>
        simp only [slot, Option.bind_some]
        cases (m.why v).map fun e => s!"{m.key}: {e}" with
        | some x => rfl
        | none => exact ih

/-- **How a derived reader of params of `members` refuses a valid value**: as `Params.why` says,
given that its slots are read in order as `members`' readers read them. -/
theorem decodeFields_reason {β : Type} {name : String} {members rms : List Member}
    {schema : List (String × Bool)} {r : Rd β} (hc : Chain r rms) (hm : rms.reverse = members)
    (hschema : members.map (fun m => (m.key, m.optional)) = schema)
    (hs : keysIncrease (schema.map (·.1)) = true) {v : Value} (hv : v.Valid) :
    reason (decodeFields name schema r v) = Params.why name members v := by
  subst hschema
  have hkeys : (members.map fun m => (m.key, m.optional)).map (·.1) = members.map (·.key) := by
    simp [List.map_map, Function.comp_def]
  cases v with
  | table t =>
    obtain ⟨ms⟩ := t
    simp only [Value.Valid, Value.isValid, Bool.and_eq_true] at hv
    obtain ⟨hinc, hvalid⟩ := hv
    have hpair : (ms.map (·.1)).Pairwise (· < ·) := pairwise_of_increase hinc
    let keys := (members.map fun m => (m.key, m.optional)).map (·.1)
    have hf :
      (ms.filter fun m => keys.contains m.1).map (·.1) =
        (ms.map (·.1)).filter fun k => keys.contains k := by
      simp [List.filter_map, Function.comp_def]
    have hsorted : ((ms.filter fun m => keys.contains m.1).map (·.1)).Pairwise (· < ·) := by
      rw [hf]; exact hpair.filter _
    have hwithin : ∀ m ∈ ms.filter (fun m => keys.contains m.1), m.1 ∈ keys := by
      intro m hm
      have := (List.mem_filter.mp hm).2
      simpa using this
    have hlook :
      ∀ m ∈ members, (ms.filter fun m => keys.contains m.1).lookup m.key = ms.lookup m.key := by
      intro m hm
      apply lookup_filter
      simp only [keys, hkeys]
      exact List.mem_map_of_mem hm
    have hslots :=
      slots_sorted (name := name) (schema := members.map fun m => (m.key, m.optional)) (ms :=
        ms.filter fun m => keys.contains m.1) (pairwise_of_increase hs) hsorted hwithin
    have hfind :
      (members.map fun m => (m.key, m.optional)).find?
          (fun p => !p.2 && ((ms.filter fun m => keys.contains m.1).lookup p.1).isNone) =
        (members.find? fun m => !m.optional && (ms.lookup m.key).isNone).map fun m =>
          (m.key, m.optional) := by
      rw [List.find?_map]
      congr 1
      apply find?_congr'
      intro m hm
      simp only [Function.comp_def, hlook m hm]
    have hlmap :
      (members.map fun m => (m.key, m.optional)).map
          (fun p => (ms.filter fun m => keys.contains m.1).lookup p.1) =
        members.map fun m => ms.lookup m.key := by
      rw [List.map_map]
      exact List.map_congr_left fun m hm => hlook m hm
    have hfields :
      fields name (members.map fun m => (m.key, m.optional)) (.table ⟨ms⟩) =
        slots name (members.map fun m => (m.key, m.optional))
          (ms.filter fun m => keys.contains m.1) :=
      rfl
    unfold decodeFields
    rw [hfields, hslots, hfind]
    cases hfm : members.find? (fun m => !m.optional && (ms.lookup m.key).isNone) with
    | some m => simp only [Option.map_some, Params.why, hfm, reason, pushString_eq]
    | none =>
      simp only [Option.map_none, Params.why, hfm, hlmap]
      have hlen : (members.map fun m => ms.lookup m.key).length = rms.length := by
        rw [List.length_map, ← hm, List.length_reverse]
      have hvals : ∀ x, some x ∈ members.map (fun m => ms.lookup m.key) → x.Valid := by
        intro x hx
        obtain ⟨m, _, hmx⟩ := List.mem_map.mp hx
        exact valid_of_mem hvalid (mem_of_lookup hmx)
      have hrun := (Chain.run hc (members.map fun m => ms.lookup m.key) [] hlen hvals).1
      rw [List.append_nil, hm, firstSlot_lookups hfm] at hrun
      cases hr : r (members.map fun m => ms.lookup m.key) with
      | ok p =>
        rw [hr] at hrun
        exact hrun
      | error err =>
        rw [hr] at hrun
        exact hrun
  | null => exact typeMismatch_reason (α := β) s!"a table ({name})" .null
  | string s => exact typeMismatch_reason (α := β) s!"a table ({name})" (.string s)
  | integer n => exact typeMismatch_reason (α := β) s!"a table ({name})" (.integer n)
  | decimal d => exact typeMismatch_reason (α := β) s!"a table ({name})" (.decimal d)
  | boolean b => exact typeMismatch_reason (α := β) s!"a table ({name})" (.boolean b)
  | array a => exact typeMismatch_reason (α := β) s!"a table ({name})" (.array a)

/-- How a derived reader of a sum reads the object of one member that names one of its
constructors: as that constructor's reader reads the member's value, after its name. -/
theorem decodeTagged_listed {α : Type u} {alts : List (String × (Value → Except String α))}
    {n : String} {alt : Value → Except String α} {p : Value} (hnd : (alts.map (·.1)).Nodup)
    (hmem : (n, alt) ∈ alts) : decodeTagged alts (.table #[(n, p)]) = withContext n (alt p) := by
  show decodeTagged alts (ofTag n p) = _
  simp only [decodeTagged, only_ofTag (List.mem_map_of_mem (f := (·.1)) hmem), tag?_ofTag]
  exact dispatch_of_mem hnd hmem

/-! ## Members alike -/

/-- Two members alike but in what their reasons say: of one key, both optional or neither, each
refusing a value when the other does. -/
def Alike (a b : Member) : Prop :=
  a.key = b.key ∧ a.optional = b.optional ∧ ∀ v, (a.why v).isSome = (b.why v).isSome

/-- Lists of members alike, member by member. -/
def AllAlike : List Member → List Member → Prop
  | [], [] => True
  | a :: as, b :: bs => Alike a b ∧ AllAlike as bs
  | _, _ => False

theorem find?_alike {t : List (String × Value)} :
    ∀ {ms ms' : List Member},
      AllAlike ms ms' →
        (ms.find? fun m => !m.optional && (t.lookup m.key).isNone).isSome =
          (ms'.find? fun m => !m.optional && (t.lookup m.key).isNone).isSome
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | a :: ms, b :: ms', ⟨⟨hk, ho, _⟩, h⟩ => by
    simp only [List.find?_cons, hk, ho]
    split
    · rfl
    · exact find?_alike h

theorem findSome?_alike {t : List (String × Value)} :
    ∀ {ms ms' : List Member},
      AllAlike ms ms' →
        (ms.findSome? fun m =>
              (t.lookup m.key).bind fun v => (m.why v).map fun e => s!"{m.key}: {e}").isSome =
          (ms'.findSome? fun m =>
              (t.lookup m.key).bind fun v => (m.why v).map fun e => s!"{m.key}: {e}").isSome
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | a :: ms, b :: ms', ⟨⟨hk, _, hw⟩, h⟩ => by
    simp only [List.findSome?_cons, hk]
    cases hl : t.lookup b.key with
    | none => simpa using findSome?_alike h
    | some v =>
      have := hw v
      cases ha : a.why v <;> cases hb : b.why v <;> simp_all [findSome?_alike h]

/-- **Members alike refuse alike**: params of members alike but in what their reasons say are
refused by both or neither, whatever names them. -/
theorem why_alike {name name' : String} {ms ms' : List Member} (h : AllAlike ms ms') (v : Value) :
    (Params.why name ms v).isSome = (Params.why name' ms' v).isSome := by
  cases v with
  | table t =>
    obtain ⟨t⟩ := t
    have hf := find?_alike (t := t) h
    simp only [Params.why]
    cases h1 : ms.find? (fun m => !m.optional && (t.lookup m.key).isNone) <;>
      cases h2 : ms'.find? (fun m => !m.optional && (t.lookup m.key).isNone) <;>
      simp_all [findSome?_alike h]
  | _ => rfl

theorem alike_refl : ∀ ms : List Member, AllAlike ms ms
  | [] => trivial
  | _ :: ms => ⟨⟨rfl, rfl, fun _ => rfl⟩, alike_refl ms⟩

theorem lookup_bind {calls : List (String × List Member)} {n : String}
    {f : List Member → Option String} (h : (calls.lookup n).isSome = true) :
    (calls.lookup n).bind f = f ((calls.lookup n).getD []) := by
  cases hl : calls.lookup n with
  | none =>
    rw [hl] at h; cases h
  | some ms => rfl

/-- **Two readers that read the calls `calls` lists as it states them read each such call alike**,
of valid params: each reads it as the call whose object the value is, which they see alike, and
refuses it saying why as `Params.callWhy` does. -/
theorem Reads.unique {α : Type} {json : α → Value} {r₁ r₂ : FromValue α}
    {calls : List (String × List Member)} (h₁ : Params.Reads json r₁ calls)
    (h₂ : Params.Reads json r₂ calls) {method : String} {params : Value} (hp : params.Valid)
    (hm : method ∈ calls.map (·.1)) :
    r₁.fromValue? (.table #[(method, params)]) = r₂.fromValue? (.table #[(method, params)]) := by
  have l₁ := h₁.1
  have l₂ := h₂.1
  cases e₁ : r₁.fromValue? (.table #[(method, params)]) with
  | ok
    a =>
    have seen : r₂.view (.table #[(method, params)]) = json a := by
      rw [h₂.2.1, ← h₁.2.1]
      exact (l₁.fromValue_iff a _).mp e₁
    exact ((l₂.fromValue_iff a _).mpr seen).symm
  | error x =>
    cases e₂ : r₂.fromValue? (.table #[(method, params)]) with
    | ok
      a =>
      have seen : r₁.view (.table #[(method, params)]) = json a := by
        rw [h₁.2.1, ← h₂.2.1]
        exact (l₂.fromValue_iff a _).mp e₂
      rw [(l₁.fromValue_iff a _).mpr seen] at e₁
      cases e₁
    | error y =>
      have hx := h₁.2.2 method params x hp hm e₁
      have hy := h₂.2.2 method params y hp hm e₂
      rw [hx] at hy
      cases hy
      rfl

end Linger.App.Serve.Params

/-- Prove that a derived reader's slots read as their members' readers do (`Params.Chain`), one
member at a time, each a text, a flag, a count, a request's id or items of text. -/
local macro "reason_chain" : tactic =>
  `(tactic|
    repeat'
      first
      | exact Linger.App.Serve.Params.Chain.pure _
      | refine Linger.App.Serve.Params.Chain.req rfl rfl ?_ ?_
      | refine Linger.App.Serve.Params.Chain.opt rfl rfl ?_ ?_
      | exact fun v _ => Linger.App.Serve.Params.text_reason v
      | exact fun v _ => Linger.App.Serve.Params.flag_reason v
      | exact fun v _ => Linger.App.Serve.Params.count_reason v
      | exact fun v _ => Linger.App.Serve.Params.requestId_reason v
      | exact fun v _ => Linger.App.Serve.Params.items_reason Linger.App.Serve.Params.text_reason v)

namespace Linger.App.Serve.Stroke

open ExactJSON ExactJSON.Derive Params

/-- How the codec of key events reads a key's members, as its derived codec does. -/
def Read.key : Value → Except String Stroke :=
  decodeFields "key" [("alt", true), ("ctrl", true), ("name", false), ("shift", true)]
    (Rd.ap
      (Rd.ap (Rd.ap (Rd.ap (Rd.pure Stroke.key) (opt fromValue? "alt")) (opt fromValue? "ctrl"))
        (req fromValue? "name"))
      (opt fromValue? "shift"))

/-- How the codec of key events reads a mouse event's members, as its derived codec does. -/
def Read.mouse : Value → Except String Stroke :=
  decodeFields "mouse"
    [("action", false), ("alt", true), ("button", false), ("col", false), ("ctrl", true),
      ("row", false), ("shift", true), ("x", true), ("y", true)]
    (Rd.ap
      (Rd.ap
        (Rd.ap
          (Rd.ap
            (Rd.ap
              (Rd.ap
                (Rd.ap
                  (Rd.ap (Rd.ap (Rd.pure Stroke.mouse) (req fromValue? "action"))
                    (opt fromValue? "alt"))
                  (req fromValue? "button"))
                (req fromValue? "col"))
              (opt fromValue? "ctrl"))
            (req fromValue? "row"))
          (opt fromValue? "shift"))
        (opt fromValue? "x"))
      (opt fromValue? "y"))

/-- How the codec of key events reads a paste's members, as its derived codec does. -/
def Read.paste : Value → Except String Stroke :=
  decodeFields "paste" [("text", false)] (Rd.ap (Rd.pure Stroke.paste) (req fromValue? "text"))

/-- Each kind's reader, by its name, as the derived codec of key events holds them. -/
def alts : List (String × (Value → Except String Stroke)) :=
  [("key", Read.key), ("mouse", Read.mouse), ("paste", Read.paste)]

theorem fromValue_eq (w : Value) : (fromValue? w : Except String Stroke) = decodeTagged alts w :=
  rfl

theorem tags_nodup : (["key", "mouse", "paste"] : List String).Nodup :=
  nodup_of_increase
    (keysIncrease_cons
      (keysIncreaseFrom_cons (string_lt rfl)
        (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)))

theorem reason_key {p : Value} (hp : p.Valid) :
    reason (Read.key p) = Params.why "key" ((Stroke.params.lookup "key").getD []) p := by
  refine
    decodeFields_reason (rms := ((Stroke.params.lookup "key").getD []).reverse) ?_
      (List.reverse_reverse _) rfl
      (keysIncrease_cons
        (keysIncreaseFrom_cons (string_lt rfl)
          (keysIncreaseFrom_cons (string_lt rfl)
            (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil))))
      hp
  reason_chain

theorem reason_mouse {p : Value} (hp : p.Valid) :
    reason (Read.mouse p) = Params.why "mouse" ((Stroke.params.lookup "mouse").getD []) p := by
  refine
    decodeFields_reason (rms := ((Stroke.params.lookup "mouse").getD []).reverse) ?_
      (List.reverse_reverse _) rfl
      (keysIncrease_cons
        (keysIncreaseFrom_cons (string_lt rfl)
          (keysIncreaseFrom_cons (string_lt rfl)
            (keysIncreaseFrom_cons (string_lt rfl)
              (keysIncreaseFrom_cons (string_lt rfl)
                (keysIncreaseFrom_cons (string_lt rfl)
                  (keysIncreaseFrom_cons (string_lt rfl)
                    (keysIncreaseFrom_cons (string_lt rfl)
                      (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)))))))))
      hp
  reason_chain

theorem reason_paste {p : Value} (hp : p.Valid) :
    reason (Read.paste p) = Params.why "paste" ((Stroke.params.lookup "paste").getD []) p := by
  refine
    decodeFields_reason (rms := ((Stroke.params.lookup "paste").getD []).reverse) ?_
      (List.reverse_reverse _) rfl (keysIncrease_cons keysIncreaseFrom_nil) hp
  reason_chain

theorem tag?_single (k : String) (p : Value) : tag? (.table ⟨[(k, p)]⟩) = some (k, p) := rfl

theorem tag?_none : ∀ {l : List (String × Value)}, l.length ≠ 1 → tag? (.table ⟨l⟩) = none
  | [], _ => rfl
  | [_], h => absurd rfl h
  | _ :: _ :: _, _ => rfl

theorem reason_kind {k : String} {p : Value} (hp : p.Valid)
    (hk : k ∈ (["key", "mouse", "paste"] : List String)) :
    reason (dispatch k p alts) = Params.callWhy Stroke.params k p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · rw [dispatch_of_mem (alts := alts) tags_nodup (List.Mem.head _), reason_withContext,
      reason_key hp]
    rfl
  · rw [dispatch_of_mem (alts := alts) tags_nodup (List.Mem.tail _ (List.Mem.head _)),
      reason_withContext, reason_mouse hp]
    rfl
  · rw [dispatch_of_mem (alts := alts) tags_nodup
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
      reason_withContext, reason_paste hp]
    rfl

/-- **Why the codec of key events refuses a valid value**: as `Stroke.why` says. -/
theorem reason_stroke {v : Value} (hv : v.Valid) :
    reason (fromValue? v : Except String Stroke) = Stroke.why v := by
  rw [fromValue_eq]
  cases v with
  | table t =>
    obtain ⟨ms⟩ := t
    have hvalid : membersValid ms = true := by
      simp only [Value.Valid, Value.isValid, Bool.and_eq_true] at hv
      exact hv.2
    have h1 : alts.map (·.1) = ["key", "mouse", "paste"] := rfl
    have h2 : Stroke.params.map (·.1) = ["key", "mouse", "paste"] := rfl
    simp only [decodeTagged, only, Stroke.why, h1, h2]
    generalize hf :
      List.filter (fun m => (["key", "mouse", "paste"] : List String).contains m.1) ms = f
    have hsub : f.Sublist ms := hf ▸ List.filter_sublist
    have hkinds : ∀ m ∈ f, m.1 ∈ (["key", "mouse", "paste"] : List String) := by
      intro m hm
      rw [← hf] at hm
      simpa using (List.mem_filter.mp hm).2
    rcases f with _ | ⟨⟨k, p⟩, _ | ⟨b, rest⟩⟩
    · rw [tag?_none (by simp)]
      rcases ms with _ | ⟨⟨k, q⟩, _ | ⟨b, rest⟩⟩
      · exact typeMismatch_reason _ _
      · rw [tag?_single]
        simp only [reason, pushString_eq]
      · rw [tag?_none (by simp)]
        exact typeMismatch_reason _ _
    · rw [tag?_single]
      exact
        reason_kind (valid_of_mem hvalid (hsub.subset (List.Mem.head _)))
          (hkinds _ (List.Mem.head _))
    · have hlen := hsub.length_le
      rw [tag?_none (by simp)]
      rcases ms with _ | ⟨_, _ | ⟨_, _⟩⟩
      · simp at hlen
      · simp at hlen
      · rw [tag?_none (by simp)]
        exact typeMismatch_reason _ _
  | null => exact typeMismatch_reason (α := Stroke) _ .null
  | string s => exact typeMismatch_reason (α := Stroke) _ (.string s)
  | integer n => exact typeMismatch_reason (α := Stroke) _ (.integer n)
  | decimal d => exact typeMismatch_reason (α := Stroke) _ (.decimal d)
  | boolean b => exact typeMismatch_reason (α := Stroke) _ (.boolean b)
  | array a => exact typeMismatch_reason (α := Stroke) _ (.array a)

/-- **Why the codec of key events refuses valid items**: as `Params.items` of `Stroke.why` says. -/
theorem reason_events {v : Value} (hv : v.Valid) :
    reason (fromValue? v : Except String (List Stroke)) = Params.items Stroke.why v :=
  items_reason_valid (fun _ hv => reason_stroke hv) v hv

end Linger.App.Serve.Stroke

namespace Linger.App.Serve.Method

open ExactJSON ExactJSON.Derive Params

/-- The members of a method's params, as `Method.params` lists them, and none of a method it does
not list. -/
def listed (n : String) : List Member := (Method.params.lookup n).getD []

theorem reason_noParams {v : Value} (hv : v.Valid) :
    reason (fromValue? v : Except String NoParams) = Params.why "Linger.App.Serve.NoParams" [] v :=
  decodeFields_reason (rms := []) (Chain.pure _) rfl rfl rfl hv

theorem reason_info {v : Value} (hv : v.Valid) :
    reason (fromValue? v : Except String Info) =
      Params.why "Linger.App.Serve.Info" Info.members v := by
  refine
    decodeFields_reason (rms := Info.members.reverse) ?_ (List.reverse_reverse _) rfl
      (keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)) hv
  reason_chain

/-- `initialize`'s members as the derived reader names its nested tables: by their types. -/
def initializeTyped : List Member :=
  [{ key := "capabilities", optional := true, view := Params.view [],
     why := Params.why "Linger.App.Serve.NoParams" [] },
    { key := "clientInfo", optional := false, view := Params.view Info.members,
      why := Params.why "Linger.App.Serve.Info" Info.members },
    .must "protocolVersion" Params.text]

theorem reason_initialize {p : Value} (hp : p.Valid) :
    reason (Read.initialize p) = Params.why "initialize" initializeTyped p := by
  refine
    decodeFields_reason (rms := initializeTyped.reverse) ?_ (List.reverse_reverse _) rfl
      keys_initialize hp
  refine Chain.req rfl rfl (fun v _ => text_reason v) ?_
  refine Chain.req rfl rfl (fun _ hv => reason_info hv) ?_
  exact Chain.opt rfl rfl (fun _ hv => reason_noParams hv) (Chain.pure _)

theorem initializeTyped_alike : AllAlike initializeTyped (listed "initialize") :=
  ⟨⟨rfl, rfl, fun v => why_alike (ms := []) (ms' := []) trivial v⟩,
    ⟨rfl, rfl, fun v => why_alike (alike_refl _) v⟩, ⟨rfl, rfl, fun _ => rfl⟩, trivial⟩

theorem reason_initialized {p : Value} (hp : p.Valid) :
    reason (Read.initialized p) = Params.why "initialized" (listed "initialized") p := by
  refine
    decodeFields_reason (rms := (listed "initialized").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_initialized) hp
  reason_chain

theorem reason_sessionAttach {p : Value} (hp : p.Valid) :
    reason (Read.sessionAttach p) = Params.why "session/attach" (listed "session/attach") p := by
  refine
    decodeFields_reason (rms := (listed "session/attach").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionAttach) hp
  reason_chain

theorem reason_sessionCapture {p : Value} (hp : p.Valid) :
    reason (Read.sessionCapture p) = Params.why "session/capture" (listed "session/capture") p := by
  refine
    decodeFields_reason (rms := (listed "session/capture").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionCapture) hp
  reason_chain

theorem reason_sessionDetach {p : Value} (hp : p.Valid) :
    reason (Read.sessionDetach p) = Params.why "session/detach" (listed "session/detach") p := by
  refine
    decodeFields_reason (rms := (listed "session/detach").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionDetach) hp
  reason_chain

theorem reason_sessionHistory {p : Value} (hp : p.Valid) :
    reason (Read.sessionHistory p) = Params.why "session/history" (listed "session/history") p := by
  refine
    decodeFields_reason (rms := (listed "session/history").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionHistory) hp
  reason_chain

theorem reason_sessionInput {p : Value} (hp : p.Valid) :
    reason (Read.sessionInput p) = Params.why "session/input" (listed "session/input") p := by
  refine
    decodeFields_reason (rms := (listed "session/input").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionInput) hp
  reason_chain

theorem reason_sessionKeys {p : Value} (hp : p.Valid) :
    reason (Read.sessionKeys p) = Params.why "session/keys" (listed "session/keys") p := by
  refine
    decodeFields_reason (rms := (listed "session/keys").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionKeys) hp
  refine Chain.req rfl rfl (fun v _ => requestId_reason v) ?_
  exact Chain.req rfl rfl (fun _ hv => Stroke.reason_events hv) (Chain.pure _)

theorem reason_sessionKill {p : Value} (hp : p.Valid) :
    reason (Read.sessionKill p) = Params.why "session/kill" (listed "session/kill") p := by
  refine
    decodeFields_reason (rms := (listed "session/kill").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionKill) hp
  reason_chain

theorem reason_sessionRename {p : Value} (hp : p.Valid) :
    reason (Read.sessionRename p) = Params.why "session/rename" (listed "session/rename") p := by
  refine
    decodeFields_reason (rms := (listed "session/rename").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionRename) hp
  reason_chain

theorem reason_sessionResize {p : Value} (hp : p.Valid) :
    reason (Read.sessionResize p) = Params.why "session/resize" (listed "session/resize") p := by
  refine
    decodeFields_reason (rms := (listed "session/resize").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionResize) hp
  reason_chain

theorem reason_sessionResume {p : Value} (hp : p.Valid) :
    reason (Read.sessionResume p) = Params.why "session/resume" (listed "session/resume") p := by
  refine
    decodeFields_reason (rms := (listed "session/resume").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionResume) hp
  reason_chain

theorem reason_sessionScreen {p : Value} (hp : p.Valid) :
    reason (Read.sessionScreen p) = Params.why "session/screen" (listed "session/screen") p := by
  refine
    decodeFields_reason (rms := (listed "session/screen").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionScreen) hp
  reason_chain

theorem reason_sessionSend {p : Value} (hp : p.Valid) :
    reason (Read.sessionSend p) = Params.why "session/send" (listed "session/send") p := by
  refine
    decodeFields_reason (rms := (listed "session/send").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionSend) hp
  reason_chain

theorem reason_sessionStart {p : Value} (hp : p.Valid) :
    reason (Read.sessionStart p) = Params.why "session/start" (listed "session/start") p := by
  refine
    decodeFields_reason (rms := (listed "session/start").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionStart) hp
  reason_chain

theorem reason_sessionTable {p : Value} (hp : p.Valid) :
    reason (Read.sessionTable p) = Params.why "session/table" (listed "session/table") p := by
  refine
    decodeFields_reason (rms := (listed "session/table").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionTable) hp
  reason_chain

theorem reason_sessionWait {p : Value} (hp : p.Valid) :
    reason (Read.sessionWait p) = Params.why "session/wait" (listed "session/wait") p := by
  refine
    decodeFields_reason (rms := (listed "session/wait").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionWait) hp
  reason_chain

theorem reason_sessionsList {p : Value} (hp : p.Valid) :
    reason (Read.sessionsList p) = Params.why "sessions/list" (listed "sessions/list") p := by
  refine
    decodeFields_reason (rms := (listed "sessions/list").reverse) ?_ (List.reverse_reverse _) rfl
      (keys_sessionsList) hp
  reason_chain

theorem reason_sessionsSubscribe {p : Value} (hp : p.Valid) :
    reason (Read.sessionsSubscribe p) =
      Params.why "sessions/subscribe" (listed "sessions/subscribe") p := by
  refine
    decodeFields_reason (rms := (listed "sessions/subscribe").reverse) ?_ (List.reverse_reverse _)
      rfl (keys_sessionsSubscribe) hp
  reason_chain

theorem reason_sessionsUnsubscribe {p : Value} (hp : p.Valid) :
    reason (Read.sessionsUnsubscribe p) =
      Params.why "sessions/unsubscribe" (listed "sessions/unsubscribe") p := by
  refine
    decodeFields_reason (rms := (listed "sessions/unsubscribe").reverse) ?_ (List.reverse_reverse _)
      rfl (keys_sessionsUnsubscribe) hp
  reason_chain

/-- **How the derived reader refuses a call of a method `serve` answers**: when `Method.params`
says why, as it names a nested table by its type rather than by its member. -/
theorem reason_isSome {n : String} (hn : n ∈ Method.params.map (·.1)) {p : Value} (hp : p.Valid) :
    (reason (fromValue? (Value.table #[(n, p)]) : Except String Method)).isSome =
      (Params.callWhy Method.params n p).isSome := by
  have hl : (Method.params.lookup n).isSome = true := by
    simp only [Method.params, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rfl
  simp only [Params.callWhy, lookup_bind hl, Option.isSome_map]
  change
    (reason (fromValue? (Value.table #[(n, p)]) : Except String Method)).isSome =
      (Params.why n (listed n) p).isSome
  rw [fromValue_eq]
  simp only [Method.params, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_initialize, reason_withContext,
      reason_initialize hp, Option.isSome_map]
    exact why_alike initializeTyped_alike p
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_initialized, reason_withContext,
      reason_initialized hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionAttach, reason_withContext,
      reason_sessionAttach hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionCapture, reason_withContext,
      reason_sessionCapture hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionDetach, reason_withContext,
      reason_sessionDetach hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionHistory, reason_withContext,
      reason_sessionHistory hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionInput, reason_withContext,
      reason_sessionInput hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionKeys, reason_withContext,
      reason_sessionKeys hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionKill, reason_withContext,
      reason_sessionKill hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionRename, reason_withContext,
      reason_sessionRename hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionResize, reason_withContext,
      reason_sessionResize hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionResume, reason_withContext,
      reason_sessionResume hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionScreen, reason_withContext,
      reason_sessionScreen hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionSend, reason_withContext,
      reason_sessionSend hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionStart, reason_withContext,
      reason_sessionStart hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionTable, reason_withContext,
      reason_sessionTable hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionWait, reason_withContext,
      reason_sessionWait hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionsList, reason_withContext,
      reason_sessionsList hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionsSubscribe, reason_withContext,
      reason_sessionsSubscribe hp, Option.isSome_map]
  · rw [decodeTagged_listed (alts := alts) tags_nodup mem_sessionsUnsubscribe, reason_withContext,
      reason_sessionsUnsubscribe hp, Option.isSome_map]

/-- **How `serve`'s reader sees a call**: as `Method.params` says the params of the methods `serve`
answers see it. -/
theorem reader_view : Method.reader.view = Params.callView Method.params := funext fun _ => rfl

/-- **Why `serve` refuses a call of a method it answers**, of valid params: as `Method.params`
says. -/
theorem reader_says :
    ∀ method params e,
      params.Valid →
        method ∈ Method.params.map (·.1) →
        Method.reader.fromValue? (.table #[(method, params)]) = .error e →
        Params.callWhy Method.params method params = some e := by
  intro method params e hp hn he
  have hs := reason_isSome hn hp
  change
    Except.mapError (Method.refusal (Value.table #[(method, params)]))
        (fromValue? (Value.table #[(method, params)]) : Except String Method) =
      .error e at he
  cases hd : (fromValue? (Value.table #[(method, params)]) : Except String Method) with
  | ok m =>
    rw [hd] at he; cases he
  | error e0 =>
    rw [hd] at he hs
    cases hw : Params.callWhy Method.params method params with
    | none => simp [Params.reason, hw] at hs
    | some
      x =>
      have hr : Method.refusal (Value.table #[(method, params)]) e0 = x := by
        show (Params.callWhy Method.params method params).getD e0 = x
        rw [hw]
        rfl
      simp only [Except.mapError, hr] at he
      cases he
      rfl

/-- **`serve` reads the calls of the methods it answers as `Method.params` states them**:
lawfully, seeing what their params see, and refusing a call of valid params saying why as
`Params.callWhy` does. -/
theorem reader_reads : Params.Reads Method.json Method.reader Method.params :=
  ⟨reader_lawful, reader_view, reader_says⟩

/-- **What `serve` does with a call of a method it answers is what `Method.params` states**: a
reader that reads the calls as `Method.params` states them reads each such call, of valid params,
as `serve`'s reader does. -/
theorem reader_unique {r : FromValue Method} (h : Params.Reads Method.json r Method.params)
    {method : String} {params : Value} (hp : params.Valid) (hm : method ∈ Method.params.map (·.1)) :
    r.fromValue? (.table #[(method, params)]) =
      Method.reader.fromValue? (.table #[(method, params)]) :=
  Params.Reads.unique h reader_reads hp hm

end Linger.App.Serve.Method

namespace Linger.App.Serve.Table.Peer.Control

open ExactJSON ExactJSON.Derive Params

/-- How the peer's codec reads the params of `ui/input`, as its derived codec does. -/
def Read.input : Value → Except String Peer.Control :=
  decodeFields "ui/input" [("bytes", false)]
    (Rd.ap (Rd.pure Peer.Control.«ui/input») (req fromValue? "bytes"))

/-- How the peer's codec reads the params of `ui/keys`, as its derived codec does. -/
def Read.keys : Value → Except String Peer.Control :=
  decodeFields "ui/keys" [("events", false)]
    (Rd.ap (Rd.pure Peer.Control.«ui/keys») (req fromValue? "events"))

/-- How the peer's codec reads the params of `ui/resize`, as its derived codec does. -/
def Read.resize : Value → Except String Peer.Control :=
  decodeFields "ui/resize" [("cols", false), ("rows", false)]
    (Rd.ap (Rd.ap (Rd.pure Peer.Control.«ui/resize») (req fromValue? "cols"))
      (req fromValue? "rows"))

/-- Each control's reader, by its method, as the peer's derived codec holds them. -/
def alts : List (String × (Value → Except String Peer.Control)) :=
  [("ui/input", Read.input), ("ui/keys", Read.keys), ("ui/resize", Read.resize)]

theorem fromValue_eq (w : Value) : Peer.Control.reader.fromValue? w = decodeTagged alts w := rfl

theorem tags_nodup : (["ui/input", "ui/keys", "ui/resize"] : List String).Nodup :=
  nodup_of_increase
    (keysIncrease_cons
      (keysIncreaseFrom_cons (string_lt rfl)
        (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)))

theorem reason_input {p : Value} (hp : p.Valid) :
    reason (Read.input p) = Params.why "ui/input" [.must "bytes" Params.text] p := by
  refine
    decodeFields_reason (rms := ([.must "bytes" Params.text] : List Member).reverse) ?_
      (List.reverse_reverse _) rfl rfl hp
  reason_chain

theorem reason_resize {p : Value} (hp : p.Valid) :
    reason (Read.resize p) =
      Params.why "ui/resize" [.must "cols" Params.count, .must "rows" Params.count] p := by
  refine
    decodeFields_reason (rms :=
      ([.must "cols" Params.count, .must "rows" Params.count] : List Member).reverse) ?_
      (List.reverse_reverse _) rfl
      (keysIncrease_cons (keysIncreaseFrom_cons (string_lt rfl) keysIncreaseFrom_nil)) hp
  reason_chain

theorem reason_keys {p : Value} (hp : p.Valid) :
    reason (Read.keys p) =
      Params.why "ui/keys" [.must "events" (Params.items Stroke.why) (Params.each Stroke.view)]
        p := by
  refine
    decodeFields_reason (rms :=
      ([.must "events" (Params.items Stroke.why) (Params.each Stroke.view)] : List Member).reverse)
      ?_ (List.reverse_reverse _) rfl (keysIncrease_cons keysIncreaseFrom_nil) hp
  exact Chain.req rfl rfl (fun _ hv => Stroke.reason_events hv) (Chain.pure _)

/-- **Why the peer refuses a control of valid params**: as `Peer.Control.params` says. -/
theorem reader_reason {n : String} (hn : n ∈ Peer.Control.params.map (·.1)) {p : Value}
    (hp : p.Valid) :
    reason (Peer.Control.reader.fromValue? (.table #[(n, p)])) =
      Params.callWhy Peer.Control.params n p := by
  rw [fromValue_eq]
  simp only [Peer.Control.params, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hn
  rcases hn with rfl | rfl | rfl
  · rw [decodeTagged_listed (alts := alts) tags_nodup (List.Mem.head _), reason_withContext,
      reason_input hp]
    rfl
  · rw [decodeTagged_listed (alts := alts) tags_nodup (List.Mem.tail _ (List.Mem.head _)),
      reason_withContext, reason_keys hp]
    rfl
  · rw [decodeTagged_listed (alts := alts) tags_nodup
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
      reason_withContext, reason_resize hp]
    rfl

/-- **The peer refuses a control of valid params saying why as `Peer.Control.params` does.** -/
theorem reader_says :
    ∀ method params e,
      params.Valid →
        method ∈ Peer.Control.params.map (·.1) →
        Peer.Control.reader.fromValue? (.table #[(method, params)]) = .error e →
        Params.callWhy Peer.Control.params method params = some e := by
  intro method params e hp hn he
  rw [← reader_reason hn hp, he]
  rfl

end Linger.App.Serve.Table.Peer.Control
