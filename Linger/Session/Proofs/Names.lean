module

public import Linger.Session.CoreCode.Names
public import Os.WorldSpec
public import Linger.Target.CoreCode.Remote
import all Linger.Session.CoreCode.Names
import Linger.Target.Proofs.Name
import all Linger.Target.CoreCode.Name
import all Linger.Target.CoreCode.Remote
public import Linger.Session.CoreSpec.Wrong
public import Linger.Target.CoreSpec

public section

/-! # Names lead to IDs one to one

In a table linger keeps (`Names.Wf`), `resolve` and `nameOf` are inverse, so no two names lead
to one ID (`resolve_iff_nameOf`, `resolve_injective`); with no entries, the old layout, every valid
name leads to itself (`resolve_nil`). A rename moves the name and keeps the ID (`rename_moves`), a
start's fresh ID joins the table without touching another name (`claim_fresh`), a fresh ID never
shows as a name (`nameOf_shown`), and of two placements onto one name the second fails
(`call_second_fails`). -/

namespace Linger.Session.Names

theorem lookup_mem {t : Table} {a i : String} (h : t.lookup a = some i) : (a, i) ∈ t := by
  induction t with
  | nil => simp at h
  | cons e t ih =>
    obtain ⟨k, v⟩ := e
    rw [List.lookup_cons] at h
    by_cases hk : a = k
    · subst hk
      simp at h
      simp [h]
    · have : (a == k) = false := by simpa using hk
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_none {t : Table} {a : String} (h : t.lookup a = none) : ∀ e ∈ t, e.1 ≠ a := by
  induction t with
  | nil => simp
  | cons e t ih =>
    obtain ⟨k, v⟩ := e
    rw [List.lookup_cons] at h
    by_cases hk : a = k
    · subst hk
      simp at h
    · have : (a == k) = false := by simpa using hk
      rw [this] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact fun h' => hk h'.symm
      · exact ih h x hx

theorem lookup_of_none {t : Table} {a : String} (h : ∀ e ∈ t, e.1 ≠ a) : t.lookup a = none := by
  induction t with
  | nil => simp
  | cons e t ih =>
    obtain ⟨k, v⟩ := e
    rw [List.lookup_cons]
    have hk : (a == k) = false := by simpa using fun h' => h (k, v) (by simp) h'.symm
    rw [hk]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem lookup_of_mem {t : Table} (nd : (t.map (·.1)).Nodup) {a i : String} (h : (a, i) ∈ t) :
    t.lookup a = some i := by
  induction t with
  | nil => simp at h
  | cons e t ih =>
    obtain ⟨k, v⟩ := e
    rw [List.lookup_cons]
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h with hh | ht
    · cases hh
      simp
    · have hk : a ≠ k := by
        intro hak
        subst hak
        exact nd.1 (List.mem_map.mpr ⟨(a, i), ht, rfl⟩)
      have : (a == k) = false := by simpa using hk
      rw [this]
      exact ih nd.2 ht

theorem find_of_mem {t : Table} (nd : (t.map (·.2)).Nodup) {e : String × String} (h : e ∈ t) :
    t.find? (fun x => x.2 == e.2) = some e := by
  induction t with
  | nil => simp at h
  | cons x t ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rw [List.find?_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hx : x.2 ≠ e.2 := by
        intro hx
        exact nd.1 (List.mem_map.mpr ⟨e, h, hx.symm⟩)
      have : (x.2 == e.2) = false := by simpa using hx
      rw [this]
      exact ih nd.2 h

theorem check_some {s : String} (h : (Linger.Target.Name.check s).isSome = true) :
    Linger.Target.Name.check s = some s := by
  cases hc : Linger.Target.Name.check s with
  | none => simp [hc] at h
  | some r => exact congrArg some ((Linger.Target.Name.check_eq_some_iff s r).mp hc).1

/-- No key starts with `=`, which is no `Name.okChar`. -/
theorem check_eq_none_of_eq (rest : String) : Linger.Target.Name.check ("=" ++ rest) = none := by
  cases hc : Linger.Target.Name.check ("=" ++ rest) with
  | none => rfl
  | some r =>
    have valid := ((Linger.Target.Name.check_eq_some_iff _ r).mp hc).2
    have := valid.2.2.1 '=' (by simp)
    simp [Linger.Target.Name.okChar] at this

/-! ## A name in hexadecimal -/

theorem digitValue_hexChar : ∀ n, n < 16 → digitValue (hexChar n) = some n := by decide

theorem unhex_hexChars (bytes done : List UInt8) :
    unhex (hexChars bytes) done = some (done.reverse ++ bytes) := by
  induction bytes generalizing done with
  | nil => simp [hexChars, unhex]
  | cons b bytes
    ih =>
    have high : b.toNat / 16 < 16 := by
      have := b.toNat_lt; omega
    have low : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have byte : UInt8.ofNat (16 * (b.toNat / 16) + b.toNat % 16) = b := by
      rw [Nat.div_add_mod]
      exact UInt8.ofNat_toNat
    simp only [hexChars, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    simp [unhex, digitValue_hexChar _ high, digitValue_hexChar _ low, byte, ih]

/-- **A spelled word reads back as itself.** -/
theorem decodeWord_encodeWord (word : String) : decodeWord (encodeWord word) = some word := by
  simp only [decodeWord, encodeWord, String.toList_ofList, unhex_hexChars, List.reverse_nil,
    List.nil_append, Option.bind_some, Array.toArray_toList]
  show String.fromUTF8? word.toUTF8 = some word
  simp only [String.fromUTF8?, String.toUTF8_eq_toByteArray, word.isValidUTF8, dite_true]
  rfl

/-- **A name's entry holds the name**, for every name a command takes: the entry file `entryFile`
gives a name that is clean text or a key an older linger kept reads back as it. -/
theorem entryName_entryFile_accepted (name : String) (accepted : Linger.Target.Name.Accepted name) :
    entryName (entryFile name) = some name := by
  unfold entryFile
  cases hk : (Linger.Target.Name.check name).isSome
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold entryName
    rw [check_eq_none_of_eq]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, String.toList_append]
    show
      (decodeWord (String.ofList (encodeWord name).toList)).bind Linger.Target.Name.accept =
        some name
    rw [String.ofList_toList, decodeWord_encodeWord]
    exact (Linger.Target.Name.accept_eq_some_iff name name).mpr ⟨rfl, accepted⟩
  · simp only [↓reduceIte]
    unfold entryName
    simp [hk]

/-- **A name's entry holds the name**: the entry file `entryFile` gives a name clean text as an
older linger took it, which may hold bidirectional controls, reads back as it. -/
theorem entryName_entryFile (name : String) (kept : Linger.Target.Name.Kept name) :
    entryName (entryFile name) = some name := entryName_entryFile_accepted name (.inl kept)

/-! ## An entry's bytes -/

/-- A fresh ID is one by `isFresh`. -/
theorem isFresh_of_fresh {id : String} (fresh : Fresh id) : isFresh id = true := by
  obtain ⟨digits, spelled, nonempty, hex⟩ := fresh
  unfold isFresh
  rw [spelled]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
  exact ⟨nonempty, hex⟩

/-- Every ID a session may have, a fresh one or a key, may key its files (`validKey`). -/
theorem validKey_of {id : String} (h : Fresh id ∨ Linger.Target.Name.Valid id) :
    validKey id = true := by
  unfold validKey
  rcases h with fresh | valid
  · simp [isFresh_of_fresh fresh]
  · simp [valid]

/-- A text's UTF-8 reads back as the text. -/
theorem fromUTF8?_toUTF8 (text : String) : String.fromUTF8? text.toUTF8 = some text := by
  simp only [String.fromUTF8?, String.toUTF8_eq_toByteArray, text.isValidUTF8, dite_true]
  rfl

/-- **An entry's bytes hold its ID**: the bytes `entryBytes` gives every ID a session may have, a
fresh one or a key, read back as it. -/
theorem idOf_entryBytes (id : String) (h : Fresh id ∨ Linger.Target.Name.Valid id) :
    idOf (entryBytes id) = some id := by
  unfold idOf entryBytes
  simp only [Array.toArray_toList]
  rw [show String.fromUTF8? (ByteArray.mk id.toUTF8.data) = some id from fromUTF8?_toUTF8 id]
  simp [validKey_of h]

/-- **A name record holds the name it carries**: the bytes `recordBytes` gives every name a new
session can have and every key begin with the header of the format this version writes and read
back as that name (`NameRecord.decode`). -/
theorem decode_recordBytes (name : String)
    (named : Linger.Target.Name.Usable name ∨ Linger.Target.Name.Valid name) :
    NameRecord.decode (recordBytes name) = some name ∧
      NameRecord.headed NameRecord.version (recordBytes name) = true := by
  have headed : NameRecord.headed 1 (NameRecord.header 1 ++ name.toUTF8.data.toList) = true := by
    unfold NameRecord.headed
    rw [List.take_left]
    exact beq_self_eq_true _
  refine ⟨?_, headed⟩
  unfold NameRecord.decode recordBytes
  rw [show NameRecord.version = 1 from rfl, ite_eq_left headed, List.drop_left,
    Array.toArray_toList]
  rw [show String.fromUTF8? (ByteArray.mk name.toUTF8.data) = some name from fromUTF8?_toUTF8 name]
  simpa using named

/-- With no entries, as in the old layout, every valid name leads to itself. -/
theorem resolve_nil (a : String) : resolve [] a = Linger.Target.Name.check a := by
  unfold resolve
  simp only [List.lookup_nil, List.any_nil, Bool.not_false, Bool.and_true]
  cases hc : Linger.Target.Name.check a with
  | none => simp
  | some r =>
    have := ((Linger.Target.Name.check_eq_some_iff a r).mp hc).1
    simp [this]

/-- In a table linger keeps, a name leads to an ID exactly when that ID shows as the name. -/
theorem resolve_iff_nameOf {t : Table} (wf : Wf t) (a id : String) :
    resolve t a = some id ↔ nameOf t id = some a := by
  obtain ⟨names, ids⟩ := wf
  unfold resolve nameOf
  constructor
  · intro h
    cases hl : t.lookup a with
    | some j =>
      rw [hl] at h
      cases h
      have mem := lookup_mem hl
      have := find_of_mem ids mem
      simp only at this
      rw [this]
    | none =>
      rw [hl] at h
      simp only at h
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
        have nofind : t.find? (fun e => e.2 == a) = none := by
          rw [List.find?_eq_none]
          intro x hx hp
          have : t.any (fun e => e.2 == a) = true := List.any_eq_true.mpr ⟨x, hx, hp⟩
          rw [hc.2] at this
          cases this
        rw [nofind]
        have nofst : t.any (fun e => e.1 == a) = false := by
          cases hany : t.any (fun e => e.1 == a) with
          | false => rfl
          | true =>
            obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp hany
            exact absurd (by simpa using hp) (lookup_none hl x hx)
        simp [hc.1, nofst]
      · cases h
  · intro h
    cases hf : t.find? (fun e => e.2 == id) with
    | some e =>
      rw [hf] at h
      cases h
      have mem := List.mem_of_find?_eq_some hf
      have snd : e.2 = id := by simpa using List.find?_some hf
      have := lookup_of_mem names (a := e.1) (i := e.2) mem
      rw [this, snd]
    | none =>
      rw [hf] at h
      simp only at h
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
        have nolookup : t.lookup a = none := by
          apply lookup_of_none
          intro x hx hxa
          have : t.any (fun e => e.1 == a) = true := List.any_eq_true.mpr ⟨x, hx, by simp [hxa]⟩
          rw [hc.2] at this
          cases this
        rw [nolookup]
        have nosnd : t.any (fun e => e.2 == a) = false := by
          cases hany : t.any (fun e => e.2 == a) with
          | false => rfl
          | true =>
            obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp hany
            exact absurd hp (List.find?_eq_none.mp hf x hx)
        simp [hc.1, nosnd]
      · cases h

/-- In a table linger keeps, no two names lead to one ID. -/
theorem resolve_injective {t : Table} (wf : Wf t) {a b id : String} (ha : resolve t a = some id)
    (hb : resolve t b = some id) : a = b := by
  have := (resolve_iff_nameOf wf a id).mp ha
  rw [(resolve_iff_nameOf wf b id).mp hb] at this
  exact (Option.some.inj this).symm

theorem lookup_rename_new (t : Table) (old new id : String) :
    (rename t old new id).lookup new = some id := by simp [rename]

theorem lookup_filter_ne {t : Table} {old n : String} (h : n ≠ old) :
    (t.filter (fun e => e.1 != old)).lookup n = t.lookup n := by
  induction t with
  | nil => simp
  | cons e t ih =>
    obtain ⟨k, v⟩ := e
    by_cases hk : k = old
    · subst hk
      have : (n == k) = false := by simpa using h
      simp [List.lookup_cons, this, ih]
    · by_cases hn : n = k
      · subst hn
        simp [hk]
      · have : (n == k) = false := by simpa using hn
        simp [List.lookup_cons, hk, this, ih]

theorem lookup_filter_old (t : Table) (old : String) :
    (t.filter (fun e => e.1 != old)).lookup old = none := by
  apply lookup_of_none
  intro x hx
  have := (List.mem_filter.mp hx).2
  simpa using this

theorem any_snd_rename (t : Table) (old new id n : String) :
    (rename t old new id).any (fun e => e.2 == n) = true ↔
      (id = n ∨ ∃ x ∈ t, x.1 ≠ old ∧ x.2 = n) := by
  simp [rename, List.any_eq_true]

/-- The entry `old` has, if any, holds the ID `old` leads to. -/
theorem old_entries {t : Table} (names : (t.map (·.1)).Nodup) {old id : String}
    (found : resolve t old = some id) : ∀ x ∈ t, x.1 = old → x.2 = id := by
  intro x hx hxo
  unfold resolve at found
  have hl := lookup_of_mem names (a := x.1) (i := x.2) hx
  rw [hxo] at hl
  rw [hl] at found
  exact Option.some.inj found

/-- A rename keeps the table one a directory holds, moves the name to the same ID, leaves the
old name leading elsewhere, and changes no other name's ID. -/
theorem rename_moves {t : Table} (wf : Wf t) {old new id : String} (found : resolve t old = some id)
    (free : t.lookup new = none) (other : old ≠ new) :
    Wf (rename t old new id) ∧
      resolve (rename t old new id) new = some id ∧
      resolve (rename t old new id) old ≠ some id ∧
      ∀ n, n ≠ old → n ≠ new → resolve (rename t old new id) n = resolve t n := by
  obtain ⟨names, ids⟩ := wf
  have entries := old_entries names found
  have implicit : t.lookup old = none → id = old ∧ ∀ x ∈ t, x.2 ≠ old := by
    intro hl
    unfold resolve at found
    rw [hl] at found
    simp only at found
    split at found
    · rename_i hc
      cases found
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      refine ⟨rfl, fun x hx hxo => ?_⟩
      have : t.any (fun e => e.2 == old) = true := List.any_eq_true.mpr ⟨x, hx, by simp [hxo]⟩
      rw [hc.2] at this
      cases this
    · cases found
  have idFree : id ∉ (t.filter (fun e => e.1 != old)).map (·.2) := by
    intro hm
    obtain ⟨x, hx, hxid⟩ := List.mem_map.mp hm
    have ⟨xmem, xne⟩ := List.mem_filter.mp hx
    have xne : x.1 ≠ old := by simpa using xne
    cases hl : t.lookup old with
    | some j =>
      have omem := lookup_mem hl
      have j_id := entries _ omem rfl
      simp only at j_id
      subst j_id
      have e1 := find_of_mem ids omem
      have e2 := find_of_mem ids xmem
      simp only at e1 e2
      rw [hxid, e1] at e2
      cases e2
      exact xne rfl
    | none =>
      obtain ⟨rfl, none⟩ := implicit hl
      exact none x xmem hxid
  have wf' : Wf (rename t old new id) := by
    constructor
    · simp only [rename, List.map_cons, List.nodup_cons]
      refine ⟨?_, names.sublist ((List.filter_sublist).map _)⟩
      intro hm
      obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
      exact lookup_none free x (List.mem_filter.mp hx).1 hxn
    · simp only [rename, List.map_cons, List.nodup_cons]
      exact ⟨idFree, ids.sublist ((List.filter_sublist).map _)⟩
  refine ⟨wf', ?_, ?_, ?_⟩
  · unfold resolve
    rw [lookup_rename_new]
  · unfold resolve
    have : (rename t old new id).lookup old = none := by
      simp only [rename, List.lookup_cons]
      have : (old == new) = false := by simpa using other
      rw [this, lookup_filter_old]
    rw [this]
    simp only
    intro h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      have : (rename t old new old).any (fun e => e.2 == old) = true :=
        (any_snd_rename t old new old old).mpr (Or.inl rfl)
      rw [hc.2] at this
      cases this
    · cases h
  · intro n hno hnn
    unfold resolve
    have hlook : (rename t old new id).lookup n = t.lookup n := by
      simp only [rename, List.lookup_cons]
      have : (n == new) = false := by simpa using hnn
      rw [this, lookup_filter_ne hno]
    rw [hlook]
    cases t.lookup n with
    | some j => rfl
    | none =>
      simp only
      have same : (rename t old new id).any (fun e => e.2 == n) = t.any (fun e => e.2 == n) := by
        apply Bool.eq_iff_iff.mpr
        rw [any_snd_rename, List.any_eq_true]
        constructor
        · rintro (rfl | ⟨x, hx, _, hxn⟩)
          · cases hl : t.lookup old with
            | some j =>
              have omem := lookup_mem hl
              have := entries _ omem rfl
              exact ⟨_, omem, by simpa using this⟩
            | none => exact absurd (implicit hl).1 hno
          · exact ⟨x, hx, by simpa using hxn⟩
        · rintro ⟨x, hx, hxn⟩
          have hxn : x.2 = n := by simpa using hxn
          by_cases hxo : x.1 = old
          · exact Or.inl ((entries x hx hxo).symm.trans hxn)
          · exact Or.inr ⟨x, hx, hxo, hxn⟩
      rw [same]

/-- A start's fresh ID, which no entry holds, for a name that leads nowhere, keeps the table one
a directory holds, makes the name lead to the ID, and changes no other name's ID. -/
theorem claim_fresh {t : Table} (wf : Wf t) {name id : String} (unnamed : resolve t name = none)
    (fresh : Fresh id) (unused : id ∉ t.map (·.2)) :
    Wf (claim t name id) ∧
      resolve (claim t name id) name = some id ∧
      ∀ n, n ≠ name → resolve (claim t name id) n = resolve t n := by
  obtain ⟨names, ids⟩ := wf
  have hl : t.lookup name = none := by
    unfold resolve at unnamed
    cases h : t.lookup name with
    | none => rfl
    | some j =>
      rw [h] at unnamed; cases unnamed
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [claim, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, names⟩
    obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
    exact lookup_none hl x hx hxn
  · simp only [claim, List.map_cons, List.nodup_cons]
    exact ⟨unused, ids⟩
  · simp [resolve, claim]
  · intro n hn
    unfold resolve
    have : (claim t name id).lookup n = t.lookup n := by
      have : (n == name) = false := by simpa using hn
      simp [claim, List.lookup_cons, this]
    rw [this]
    cases t.lookup n with
    | some j => rfl
    | none =>
      simp only
      have notName : (Linger.Target.Name.check n).isSome = true → id ≠ n := by
        intro hc hid
        subst hid
        obtain ⟨digits, hd, _, _⟩ := fresh
        have hv := ((Linger.Target.Name.check_eq_some_iff id id).mp (check_some hc)).2
        exact
          hv.2.2.2
            (by
              rw [hd]; rfl)
      by_cases hc : (Linger.Target.Name.check n).isSome = true
      · have hne := notName hc
        have : (id == n) = false := by simpa using hne
        simp only [claim, List.any_cons, this, Bool.false_or]
      · simp [hc]

/-- An ID shows as the name of its entry, or as itself only when it is a valid name: a fresh ID
never shows. -/
theorem nameOf_shown (t : Table) (id name : String) (shown : nameOf t id = some name) :
    (name, id) ∈ t ∨ Linger.Target.Name.check id = some name := by
  unfold nameOf at shown
  cases hf : t.find? (fun e => e.2 == id) with
  | some e =>
    rw [hf] at shown
    cases shown
    have mem := List.mem_of_find?_eq_some hf
    have snd : e.2 = id := by simpa using List.find?_some hf
    left
    rw [← snd]
    exact mem
  | none =>
    rw [hf] at shown
    simp only at shown
    split at shown
    · rename_i hc
      cases shown
      simp only [Bool.and_eq_true] at hc
      exact Or.inr (check_some hc.1)
    · cases shown

/-- `Rename.plan` refuses as its doc says, in that order. -/
theorem rename_plan_eq (valid oldHeld older newHeld : Bool) :
    Rename.plan valid oldHeld older newHeld =
      if !valid then .refuse .invalid
      else
        if !oldHeld then .refuse .missing
        else if newHeld then .refuse .taken else if older then .refuse .older else .move := by
  unfold Rename.plan
  rfl

/-- Linger places a name with a link or a rename that may not replace, never with one that
replaces. -/
theorem call_safe (op : Op) : call op = .link ∨ call op = .renameNew := by cases op <;> simp [call]

/-- Whatever call places a name, once it places it the name holds the source's file, when the
operating system never replaces a name. -/
theorem Call.run_keeps
    {placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)}
    (noReplace : Os.Place.NoReplace placed) (c : Call) {names : String → Option Nat}
    {src dst : String} {file : Nat} (named : names src = some file) {after : String → Option Nat}
    (placedOnce : c.run placed names src dst = some after) : after dst = some file := by
  cases c <;> simp only [Call.run] at placedOnce
  · rw [((noReplace false names src dst).2 after placedOnce).2.1, named]
  · rw [((noReplace true names src dst).2 after placedOnce).2.1, named]
  · obtain rfl := Option.some.inj placedOnce
    simp [named]

/-- Of two placements onto one name, whichever comes first, the second fails and the name keeps
the first one's file, when the operating system never replaces a name. -/
theorem call_second_fails
    {placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)}
    (noReplace : Os.Place.NoReplace placed) (first second : Op) {names : String → Option Nat}
    {src src' dst : String} {file : Nat} (named : names src = some file)
    {after : String → Option Nat}
    (placedFirst : (call first).run placed names src dst = some after) :
    after dst = some file ∧ (call second).run placed after src' dst = none := by
  have keeps : after dst = some file := Call.run_keeps noReplace (call first) named placedFirst
  refine ⟨keeps, ?_⟩
  have taken : (after dst).isSome = true := by
    rw [keeps]; rfl
  rcases call_safe second with h | h <;> rw [h] <;> simp only [Call.run]
  · exact (noReplace false after src' dst).1 taken
  · exact (noReplace true after src' dst).1 taken

end Linger.Session.Names

namespace Linger.Session

/-! ## linger's names directory

`names` bundles the names directory's parts: each of its fields is the part these modules prove
things of, so that a statement over `names` reads, once simplified, as one over the parts. -/

/-- linger's names directory leads a name to an ID as `Names.resolve` does. -/
@[simp]
theorem names_resolve : names.resolve = Names.resolve := rfl

/-- linger's names directory shows an ID as a name as `Names.nameOf` does. -/
@[simp]
theorem names_nameOf : names.nameOf = Names.nameOf := rfl

/-- linger's names directory claims a name for a start as `Names.claim` does. -/
@[simp]
theorem names_claim : names.claim = Names.claim := rfl

/-- linger's names directory renames a session as `Names.rename` does. -/
@[simp]
theorem names_rename : names.rename = Names.rename := rfl

/-- linger's names directory plans a rename as `Names.Rename.plan` does. -/
@[simp]
theorem names_renamePlan : names.renamePlan = Names.Rename.plan := rfl

/-- linger's names directory places a name on disk as `Names.call` says. -/
@[simp]
theorem names_call : names.call = Names.call := rfl

/-- linger's names directory spells a name's entry file as `Names.entryFile` does. -/
@[simp]
theorem names_entryFile : names.entryFile = Names.entryFile := rfl

/-- linger's names directory reads a name from an entry file as `Names.entryName` does. -/
@[simp]
theorem names_entryName : names.entryName = Names.entryName := rfl

/-- linger's names directory writes an entry's bytes as `Names.entryBytes` does. -/
@[simp]
theorem names_entryBytes : names.entryBytes = Names.entryBytes := rfl

/-- linger's names directory reads an ID from an entry's bytes as `Names.idOf` does. -/
@[simp]
theorem names_idOf : names.idOf = Names.idOf := rfl

/-- linger's names directory writes a session's name record as `Names.recordBytes` does. -/
@[simp]
theorem names_recordBytes : names.recordBytes = Names.recordBytes := rfl

/-- linger's names directory lets a process act as a session's owner as `Claim.enters` does. -/
@[simp]
theorem names_enters : names.enters = Claim.enters := rfl

/-- linger's names directory lets a name's locks go as `Locks.release` does. -/
@[simp]
theorem names_release : names.release = Locks.release := rfl

/-- linger's names directory has a rename wait `Names.lockWaitMs` for the names lock. -/
@[simp]
theorem names_lockWaitMs : names.lockWaitMs = Names.lockWaitMs := rfl

/-- linger's names directory does about a session's lock what `Claim.move` does. -/
@[simp]
theorem names_onLock : names.onLock = Claim.move := rfl

/-- linger's names directory migrates the table a command loads as `Names.migrate` does. -/
@[simp]
theorem names_migrate : names.migrate = Names.migrate := rfl

/-- linger's names directory plans a migration of an older linger's state as `Migrate.plan`
does. -/
@[simp]
theorem names_relocate : names.relocate = Migrate.plan := rfl

/-- linger's names directory sweeps the files of the state directory as `Names.swept` says of a
names table and a listing its reads found whole, and removes nothing otherwise. -/
@[simp]
theorem names_sweep : names.sweep = Names.sweepOf := rfl

/-- linger's names directory tells the sessions whose records a sweep keeps though no name leads
to them and which it cannot re-link as `Names.orphaned` says of a names table and a listing its
reads found whole, and tells none otherwise. -/
@[simp]
theorem names_orphans : names.orphans = Names.orphansOf := rfl

/-- linger's names directory re-links the orphans a sweep finds as `Names.relinked` says of a names
table and a listing its reads found whole, and re-links none otherwise. -/
@[simp]
theorem names_relinks : names.relinks = Names.relinksOf := rfl

/-- linger's names directory writes the name records `Names.restored` says of a names table and a
listing its reads found whole, and writes none otherwise. -/
@[simp]
theorem names_records : names.records = Names.recordsOf := rfl

/-- linger's names directory prunes the names table as `Names.pruned` says of a names table and a
listing its reads found whole, and removes no entry otherwise. -/
@[simp]
theorem names_prune : names.prune = Names.pruneOf := rfl

/-- linger's names directory flushes to the device what `Names.flushes` says: the bytes of each
entry it places before placing them, and the directory once a change returned. -/
@[simp]
theorem names_flushes : names.flushes = Names.flushes := rfl

/-- linger's names directory leads a name where `Names.lookupIn` says of what a read of the names
directory found and of what a read of its key's name record found: nowhere it can tell where the
name's entry holds no ID or could not be read, or the names directory could not be listed, and a
key no entry has as its record lets it (`Names.keyed`). -/
@[simp]
theorem names_lookup : names.lookup = Names.lookupIn := rfl

/-- linger's names directory shows a session in a listing by the name `Names.shownIn` gives. -/
@[simp]
theorem names_shows : names.shows = Names.shownIn := rfl

/-- linger's names directory tells the entries a read of the names directory found but could not
read as `Names.unreadIn` says: each whose bytes hold no ID or whose read failed, with its name and
why. -/
@[simp]
theorem names_unread : names.unread = Names.unreadIn := rfl

/-- linger's names directory makes a sweep's writes of what it read holding the names lock as
`Names.writesFor` says, and none where it took no lock. -/
@[simp]
theorem names_writes : names.writes = Names.writesFor := rfl

/-- linger's names directory starts a sweep's next write as `Names.writeNext` says. -/
@[simp]
theorem names_nextWrite : names.nextWrite = Names.writeNext := rfl

/-- linger's names directory tells what a sweep did as `Names.toldIn` says. -/
@[simp]
theorem names_told : names.told = Names.toldIn := rfl

/-- linger's names directory takes the IDs of the files of the state directory as `Names.idsIn`
does. -/
@[simp]
theorem names_sessionIds : names.sessionIds = Names.idsIn := rfl

/-- linger's names directory replaces a session in a rename in the steps `Names.replaceSteps`
gives. -/
@[simp]
theorem names_replaces : names.replaces = Names.replaceSteps := rfl

/-- linger's names directory writes a session's name record with the call `Names.recordCall`
gives. -/
@[simp]
theorem names_recordCall : names.recordCall = Names.recordCall := rfl

end Linger.Session

/-! ## The names directories older lingers left

Each reference is a closed term, so the kernel evaluates how linger's names directory reads it
(`references_read`), and how each wrong directory misreads one. -/

namespace Linger.Session.Names

/-- The names directory reference at `i` is one. -/
theorem reference_mem (i : Nat) (h : i < references.length) : references[i] ∈ references :=
  List.getElem_mem h

/-- **Each names directory an older linger left reads as the table its sessions had.** -/
theorem references_read : ∀ r ∈ references, readOf names r.files = r.table := by decide +kernel

/-- **A directory that takes a file whose name begins with `-` for no entry** reads build 243's
entry of `-s243`, a key its `serve` took, as none. -/
theorem dashless_misreads
    (h : ∀ r ∈ references, readOf (Directory.dashless names) r.files = r.table) : False :=
  absurd (h _ (reference_mem 3 (by decide))) (by decide +kernel)

/-- **A directory that keeps every entry in a file that begins with `=`** reads build 189's
entries, each in the file of a key, as none. -/
theorem prefixed_misreads
    (h : ∀ r ∈ references, readOf (Directory.prefixed names) r.files = r.table) : False :=
  absurd (h _ (reference_mem 0 (by decide))) (by decide +kernel)

/-- **A directory whose entries lead to fresh IDs alone** reads build 189's entry of `q189`, which
leads to the key `p189`, as none. -/
theorem freshOnly_misreads
    (h : ∀ r ∈ references, readOf (Directory.freshOnly names) r.files = r.table) : False :=
  absurd (h _ (reference_mem 0 (by decide))) (by decide +kernel)

/-- **A directory whose entries' bytes end in a newline** reads build 189's entries, whose bytes
end in none, as none. -/
theorem newlined_misreads
    (h : ∀ r ∈ references, readOf (Directory.newlined names) r.files = r.table) : False :=
  absurd (h _ (reference_mem 0 (by decide))) (by decide +kernel)

/-- **A directory that reads an entry's bytes untrimmed** reads none in the entry `echo p1` writes,
`p1` and a newline, where `idOf` reads `p1`. -/
theorem untrimmed_misreads (h : ∀ bytes, (Directory.untrimmed names).idOf bytes = idOf bytes) :
    False := absurd (h [0x70, 0x31, 0x0A]) (by decide +kernel)

end Linger.Session.Names
