module

public import Linger.Session.CoreCode.Names
import all Linger.Session.CoreCode.Names
import Linger.Session.Proofs.Names
public import Os.WorldSpec
import Linger.Target.Proofs.Name

public section

/-! # What a sweep writes follows no listing's order and leaves nothing to write

The IDs a sweep acts on are sorted (`sortIds`), and every other part of what it reads of the files
of the state directory is a question of whether a file is there, so that two listings that found
the same files, in any order, give the same writes (`writesOf_same`). A sweep over what a sweep's
writes left writes nothing (`writesOf_after`): each orphan it re-linked has an entry, each record
it wrote carries the name that leads to its session, and every file it removed is gone. -/

namespace Linger.Session.Names

/-! ## Sorted IDs -/

/-- Two IDs placed one after the other in either order give one list. -/
theorem insertId_comm (a b : String) (l : List String) :
    insertId a (insertId b l) = insertId b (insertId a l) := by
  induction l with
  | nil =>
    simp only [insertId]
    by_cases hab : a < b
    · have hba : ¬b < a := fun h => Std.lt_irrefl (Std.lt_trans hab h)
      simp [hab, hba]
    · by_cases hba : b < a
      · simp [hab, hba]
      · have : a = b := Std.le_antisymm (Std.not_lt.mp hba) (Std.not_lt.mp hab)
        subst this
        rfl
  | cons c l ih =>
    by_cases hbc : b < c
    · by_cases hac : a < c
      · by_cases hab : a < b
        · have hba : ¬b < a := fun h => Std.lt_irrefl (Std.lt_trans hab h)
          simp [insertId, hbc, hac, hab, hba]
        · by_cases hba : b < a
          · simp [insertId, hbc, hac, hab, hba]
          · have : a = b := Std.le_antisymm (Std.not_lt.mp hba) (Std.not_lt.mp hab)
            subst this
            rfl
      · have hab : ¬a < b := fun h => hac (Std.lt_trans h hbc)
        simp [insertId, hbc, hac, hab]
    · by_cases hac : a < c
      · have hba : ¬b < a := fun h => hbc (Std.lt_trans h hac)
        simp [insertId, hbc, hac, hba]
      · simp [insertId, hbc, hac, ih]

/-- **Sorted IDs follow no order of their own**: two lists that hold each ID as often give one
sorted list. -/
theorem sortIds_perm {l l' : List String} (p : l.Perm l') : sortIds l = sortIds l' := by
  unfold sortIds
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y l => simp only [List.foldr_cons, insertId_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A list without its duplicates holds each of its members once. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons]
    have : (as.filter fun b => !b == a).length < as.length + 1 :=
      Nat.lt_add_one_of_le (List.length_filter_le _ as)
    refine List.nodup_cons.mpr ⟨fun mem => ?_, nodup_eraseDups _⟩
    have := (List.mem_filter.mp (List.mem_eraseDups.mp mem)).2
    simp at this
termination_by l => l.length

/-- **Sorted IDs are the IDs they hold**: two lists that each hold an ID once, and the same IDs,
give one sorted list. -/
theorem sortIds_ext {l l' : List String} (d : l.Nodup) (d' : l'.Nodup)
    (same : ∀ x, x ∈ l ↔ x ∈ l') : sortIds l = sortIds l' :=
  sortIds_perm ((List.perm_ext_iff_of_nodup d d').mpr same)

/-! ## What a sweep reads of the files is which are there -/

/-- Two lists with the same members hold each element alike. -/
theorem contains_eq_of_mem {α : Type} [BEq α] [LawfulBEq α] {l l' : List α}
    (same : ∀ x, x ∈ l ↔ x ∈ l') (a : α) : l.contains a = l'.contains a := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact same a

/-- What a sweep finds of a session's name record is a question of which files are there. -/
theorem carriedIn_congr {fa fb : List Migrate.File} (same : ∀ f, f ∈ fa ↔ f ∈ fb)
    (contents : Contents) : carriedIn fa contents = carriedIn fb contents := by
  funext id
  simp only [carriedIn, contains_eq_of_mem same]

/-- Whether a sweep keeps every file of an orphan is a question of which files are there. -/
theorem keptWhole_congr {fa fb : List Migrate.File} (same : ∀ f, f ∈ fa ↔ f ∈ fb)
    (contents : Contents) : keptWhole fa contents = keptWhole fb contents := by
  funext id
  simp only [keptWhole, carriedIn_congr same, there, dismissedOnly, contains_eq_of_mem same]

/-- The order of re-links is a question of which files are there. -/
theorem relinkOrder_congr {fa fb : List Migrate.File} (same : ∀ f, f ∈ fa ↔ f ∈ fb)
    (contents : Contents) : relinkOrder fa contents = relinkOrder fb contents := by
  funext ids
  simp only [relinkOrder, carriedIn_congr same]

/-- An ID of the files is the ID of one of them. -/
theorem mem_idsIn {files : List Migrate.File} {x : String} :
    x ∈ idsIn files ↔ ∃ f ∈ files, Migrate.File.id f = some x := by simp [idsIn, List.mem_filterMap]

/-- The IDs of the files hold each ID once. -/
theorem idsIn_nodup (files : List Migrate.File) : (idsIn files).Nodup := nodup_eraseDups _

/-- Files with the same members have the same IDs. -/
theorem idsIn_same {fa fb : List Migrate.File} (same : ∀ f, f ∈ fa ↔ f ∈ fb) (x : String) :
    x ∈ idsIn fa ↔ x ∈ idsIn fb := by simp only [mem_idsIn, same]

/-- Files with the same members have as many IDs. -/
theorem idsIn_length {fa fb : List Migrate.File} (same : ∀ f, f ∈ fa ↔ f ∈ fb) :
    (idsIn fa).length = (idsIn fb).length :=
  ((List.perm_ext_iff_of_nodup (idsIn_nodup fa) (idsIn_nodup fb)).mpr (idsIn_same same)).length_eq

/-- Files with the same members hold each ID alike. -/
theorem idsIn_contains {fa fb : List Migrate.File} (same : ∀ f, f ∈ fa ↔ f ∈ fb) (x : String) :
    (idsIn fa).contains x = (idsIn fb).contains x := contains_eq_of_mem (idsIn_same same) x

/-- A migration reads the IDs of the files only as how many they are and which. -/
theorem migrateFrom_congr {ids ids' : List String} (hl : ids.length = ids'.length)
    (hc : ∀ x, ids.contains x = ids'.contains x) :
    ∀ (done t : Table), migrateFrom ids done t = migrateFrom ids' done t := by
  have hu : ∀ t name, inUse ids t name = inUse ids' t name := by
    intro t name
    simp only [inUse, hc]
  intro done t
  induction t generalizing done with
  | nil => rfl
  | cons e rest ih => simp only [migrateFrom, hl, hu, ih]

/-- Whether a name is taken reads the IDs of the files only as which they are. -/
theorem taken_congr {ids ids' : List String} (hc : ∀ x, ids.contains x = ids'.contains x)
    (carried : String → Carried) (t : Table) (name : String) :
    taken ids carried t name = taken ids' carried t name := by simp only [taken, hc]

/-- The re-links' walk reads the IDs of the files only as how many they are and which. -/
theorem relinkFrom_congr {ids ids' : List String} (hl : ids.length = ids'.length)
    (hc : ∀ x, ids.contains x = ids'.contains x) (carried : String → Carried) (t : Table) :
    ∀ (done : Table) (l : List String),
      relinkFrom ids carried t done l = relinkFrom ids' carried t done l := by
  intro done l
  induction l generalizing done with
  | nil => rfl
  | cons id rest ih => simp only [relinkFrom, hl, taken_congr hc, ih]

/-- A filter of the IDs of files with the same members, sorted, is one list. -/
theorem sortIds_filter_idsIn {fa fb : List Migrate.File} (same : ∀ f, f ∈ fa ↔ f ∈ fb)
    (p : String → Bool) : sortIds ((idsIn fa).filter p) = sortIds ((idsIn fb).filter p) :=
  sortIds_ext ((idsIn_nodup fa).filter p) ((idsIn_nodup fb).filter p) fun x => by
    simp only [List.mem_filter, idsIn_same same]

/-- **The sessions a sweep re-links follow no listing's order.** -/
theorem relinkable_congr {fa fb : List Migrate.File} (same : ∀ f, f ∈ fa ↔ f ∈ fb) (t : Table)
    (replaced : List String) (contents : Contents) :
    relinkable t replaced fa contents = relinkable t replaced fb contents := by
  simp only [relinkable, relinkOrder, carriedIn_congr same, keptWhole_congr same,
    List.filter_filter]
  rw [sortIds_filter_idsIn same, sortIds_filter_idsIn same, sortIds_filter_idsIn same]

/-- **The entries a sweep's re-links place follow no listing's order.** -/
theorem relinked_congr {fa fb : List Migrate.File} (same : ∀ f, f ∈ fa ↔ f ∈ fb) (t : Table)
    (replaced : List String) (contents : Contents) :
    relinked t replaced fa contents = relinked t replaced fb contents := by
  unfold relinked
  rw [relinkable_congr same, carriedIn_congr same, migrate, migrate,
    migrateFrom_congr (idsIn_length same) (idsIn_contains same),
    relinkFrom_congr (idsIn_length same) (idsIn_contains same)]

/-- **The name records a sweep writes follow no listing's order.** -/
theorem restored_congr {fa fb : List Migrate.File} (same : ∀ f, f ∈ fa ↔ f ∈ fb) (t : Table)
    (replaced : List String) (contents : Contents) :
    restored t replaced fa contents = restored t replaced fb contents := by
  unfold restored
  rw [relinked_congr same, carriedIn_congr same, migrate, migrate,
    migrateFrom_congr (idsIn_length same) (idsIn_contains same),
    sortIds_ext (idsIn_nodup fa) (idsIn_nodup fb) (idsIn_same same)]

/-- **The IDs whose files a sweep removes follow no listing's order.** -/
theorem swept_ids_congr {fa fb : List Migrate.File} (same : ∀ f, f ∈ fa ↔ f ∈ fb) (t : Table)
    (held replaced : List String) (contents : Contents) :
    sortIds ((swept t held replaced fa contents).filterMap Migrate.File.id).eraseDups =
      sortIds ((swept t held replaced fb contents).filterMap Migrate.File.id).eraseDups := by
  unfold swept
  rw [carriedIn_congr same, keptWhole_congr same]
  refine sortIds_ext (nodup_eraseDups _) (nodup_eraseDups _) fun x => ?_
  simp only [List.mem_eraseDups, List.mem_filterMap, List.mem_filter, same]

/-- **A sweep's writes follow no listing's order**: of two listings of the state directory that
found the same files, each in an order of its own, or that were neither whole, a sweep makes the
same writes. -/
theorem writesOf_same (reads : Reads) (listing : Listing)
    (same : Listing.Same reads.listing listing) :
    writesOf names { reads with listing } = writesOf names reads := by
  simp only [writesOf, names_relinks, names_records, names_sweep, relinksOf, recordsOf, sweepOf]
  unfold Listing.Same at same
  revert same
  cases hb : (filesOf listing).toOption <;> cases ha : (filesOf reads.listing).toOption <;>
    intro same
  · rfl
  · exact same.elim
  · exact same.elim
  · rename_i fb fa
    have sm : ∀ f, f ∈ fb ↔ f ∈ fa := fun f => same.symm.mem_iff
    cases hw : (wholeOf entryName idOf reads.read).toOption
    · rfl
    · simp only [Option.bind_some, Option.map_some, Option.getD_some, relinked_congr sm,
        restored_congr sm, swept_ids_congr sm]

/-! ## The names a re-link gives -/

/-- An ASCII character is no bidirectional control. -/
theorem bidi_of_ascii {c : Char} (h : c.toNat < 128) : Target.Name.bidiControl c = false := by
  simp only [Target.Name.bidiControl, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
    Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- A character a key holds is ASCII. -/
theorem okChar_ascii {c : Char} (h : Target.Name.okChar c = true) : c.toNat < 128 := by
  have bound : ∀ d : Char, d.toNat < 128 → c ≤ d → c.toNat < 128 := fun d hd hle => by
    have : c.val.toNat ≤ d.val.toNat := UInt32.le_iff_toNat_le.1 hle
    simp only [Char.toNat] at hd ⊢
    omega
  simp only [Target.Name.okChar, Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower,
    Char.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (((((⟨_, hi⟩ | ⟨_, hi⟩) | ⟨_, hi⟩) | rfl) | rfl) | rfl) | rfl
  · exact bound 'Z' (by decide) hi
  · exact bound 'z' (by decide) hi
  · exact bound '9' (by decide) hi
  all_goals decide

/-- A character a name may hold is no bidirectional control. -/
theorem bidi_of_textChar {c : Char} (h : Target.Name.textChar c = true) :
    Target.Name.bidiControl c = false := by
  simp only [Target.Name.textChar, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.2

/-- A decimal digit is ASCII. -/
theorem digit_ascii {c : Char} (h : c.isDigit = true) : c.toNat < 128 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have : c.val.toNat ≤ ('9' : Char).val.toNat := UInt32.le_iff_toNat_le.1 h.2
  simp only [Char.toNat]
  have nine : ('9' : Char).val.toNat = 57 := rfl
  omega

/-- A number's decimal digits hold no bidirectional control. -/
theorem digits_plain (k : Nat) : ∀ c ∈ (toString k).toList, Target.Name.bidiControl c = false := by
  intro c hc
  have : (toString k).toList = Nat.toDigits 10 k := Nat.toList_repr
  rw [this] at hc
  exact bidi_of_ascii (digit_ascii (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc))

/-- A name as a title shows it holds no bidirectional control. -/
theorem shown_plain (s : String) :
    ∀ c ∈ (Target.Name.shown s).toList, Target.Name.bidiControl c = false := by
  intro c hc
  simp only [Target.Name.shown, String.toList_ofList, List.mem_map] at hc
  obtain ⟨d, -, rfl⟩ := hc
  by_cases h : (Target.Name.textChar d || d == '@') = true
  · rw [ite_eq_left h]
    rcases Bool.or_eq_true_iff.mp h with t | a
    · exact bidi_of_textChar t
    · rw [beq_iff_eq.mp a]
      decide
  · rw [ite_eq_right h]
    decide

/-- Whether a name holds a bidirectional control is whether one of its characters is one. -/
theorem holdsBidi_false {s : String} (h : ∀ c ∈ s.toList, Target.Name.bidiControl c = false) :
    holdsBidi s = false := by
  unfold holdsBidi
  exact List.any_eq_false.mpr fun c hc => by simp [h c hc]

/-- **No name a re-link may take holds a bidirectional control.** -/
theorem relinkCandidate_plain (base : String) (k : Nat) :
    holdsBidi (relinkCandidate base k) = false := by
  apply holdsBidi_false
  unfold relinkCandidate
  split
  · rename_i key
    simp only [Bool.and_eq_true, decide_eq_true_eq] at key
    intro c hc
    simp only [String.toList_append, String.toList_ofList, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact bidi_of_ascii (okChar_ascii (key.1.2.2.1 c (List.mem_of_mem_take hc)))
    · simp only [String.reduceToList, List.mem_singleton] at hc
      rw [hc]
      decide
    · exact digits_plain k c hc
  · unfold candidate
    split
    · exact shown_plain base
    · intro c hc
      simp only [String.toList_append, String.toList_ofList, List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · unfold Terminal.Vt.Ref.glyphsWithin at hc
        exact shown_plain base c (List.mem_of_mem_take hc)
      · simp only [String.reduceToList, List.mem_singleton] at hc
        rw [hc]
        decide
      · exact digits_plain k c hc

/-- An ID that may key a session's files and is no key is a fresh ID. -/
theorem fresh_of_validKey {id : String} (h : validKey id = true) (nokey : ¬Target.Name.Valid id) :
    Fresh id := by
  unfold validKey at h
  simp only [nokey, decide_false, Bool.false_or] at h
  unfold isFresh at h
  split at h
  · rename_i digits spelled
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at h
    exact ⟨digits, spelled, h.1, h.2⟩
  · cases h

/-- A lowercase hexadecimal digit is printable ASCII, and no `@`. -/
theorem hexDigit_range {c : Char} (h : hexDigit c = true) :
    0x20 ≤ c.toNat ∧ c.toNat < 0x7F ∧ c ≠ '@' := by
  simp only [hexDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have toNat_le : ∀ a b : Char, a ≤ b → a.toNat ≤ b.toNat := fun a b hab =>
    UInt32.le_iff_toNat_le.1 hab
  rcases h with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · have l := toNat_le _ _ lo
    have u := toNat_le _ _ hi
    have l' : ('0' : Char).toNat = 48 := rfl
    have u' : ('9' : Char).toNat = 57 := rfl
    refine ⟨by omega, by omega, fun e => ?_⟩
    subst e
    exact absurd u (by decide)
  · have l := toNat_le _ _ lo
    have u := toNat_le _ _ hi
    have l' : ('a' : Char).toNat = 97 := rfl
    have u' : ('f' : Char).toNat = 102 := rfl
    refine ⟨by omega, by omega, fun e => ?_⟩
    subst e
    exact absurd l (by decide)

/-- A printable ASCII character other than `@` is one a name may hold. -/
theorem textChar_of_range {c : Char} (lo : 0x20 ≤ c.toNat) (hi : c.toNat < 0x7F) (na : c ≠ '@') :
    Target.Name.textChar c = true := by
  have h1 : decide (c.toNat < 0x20) = false := decide_eq_false (by omega)
  have h2 : (c.toNat == 0x7F) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h3 : decide (0x80 ≤ c.toNat) = false := decide_eq_false (by omega)
  have h4 : (c != '@') = true := bne_iff_ne.mpr na
  unfold Target.Name.textChar
  rw [h1, h2, h3, h4, bidi_of_ascii (by omega)]
  rfl

/-- The UTF-8 of ASCII characters is one byte each. -/
theorem ascii_size {cs : List Char} (h : ∀ c ∈ cs, c.toNat < 128) :
    (String.ofList cs).toUTF8.size = cs.length := by
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.utf8Encode_cons, ByteArray.size_append]
    simp only [List.utf8Encode_singleton, List.size_toByteArray, String.length_utf8EncodeChar,
      List.length_cons]
    rw [ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    have hc : c.toNat < 128 := h c List.mem_cons_self
    have one : c.utf8Size = 1 := by
      have le : c.val ≤ UInt32.ofNatLT 127 (by decide) :=
        UInt32.le_iff_toNat_le.2
          (by
            rw [UInt32.toNat_ofNatLT]
            simp only [Char.toNat] at hc
            omega)
      unfold Char.utf8Size
      simp only [le, ite_true]
    omega

/-- **The name a re-link gives an orphan none of whose candidates is free is a key or clean
text**: the orphan's ID, a key, or its fresh ID's start, which is clean text. -/
theorem relinkLast_named {id : String} (h : validKey id = true) :
    Target.Name.Valid (relinkLast id) ∨ Target.Name.Usable (relinkLast id) := by
  unfold relinkLast
  by_cases key : Target.Name.Valid id
  · rw [ite_eq_left (decide_eq_true key)]
    exact Or.inl key
  · simp only [key, decide_false, Bool.false_eq_true, ↓reduceIte]
    right
    obtain ⟨digits, spelled, -, hex⟩ := fresh_of_validKey h key
    have chars :
      ∀ c ∈ id.toList.take Target.Name.maxBytes, 0x20 ≤ c.toNat ∧ c.toNat < 0x7F ∧ c ≠ '@' := by
      intro c hc
      have := List.mem_of_mem_take hc
      rw [spelled] at this
      rcases List.mem_cons.mp this with rfl | hd
      · exact ⟨by decide, by decide, by decide⟩
      · exact hexDigit_range (hex c hd)
    have start : id.toList.take Target.Name.maxBytes = '.' :: digits.take 119 := by
      rw [spelled]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [String.toList_ofList, start]
      simp
    · rw [ascii_size fun c hc => by
          have := chars c hc; omega,
        List.length_take]
      exact Nat.min_le_left _ _
    · intro c hc
      rw [String.toList_ofList] at hc
      obtain ⟨lo, hi, na⟩ := chars c hc
      exact textChar_of_range lo hi na
    · rw [String.toList_ofList, start]
      simp

/-- The name a re-link gives an orphan none of whose candidates is free holds no bidirectional
control. -/
theorem relinkLast_plain {id : String} (h : validKey id = true) :
    holdsBidi (relinkLast id) = false := by
  apply holdsBidi_false
  rcases relinkLast_named h with key | clean
  · exact fun c hc => bidi_of_ascii (okChar_ascii (key.2.2.1 c hc))
  · exact fun c hc => bidi_of_textChar (clean.2.2.1 c hc)

/-- **The name a re-link gives an orphan none of whose candidates is free is no other session's
key**: the orphan's own ID, or a fresh ID's start, which is no key. -/
theorem relinkLast_ne {id x : String} (h : validKey id = true) (hx : Target.Name.Valid x)
    (ne : x ≠ id) : relinkLast id ≠ x := by
  unfold relinkLast
  by_cases key : Target.Name.Valid id
  · simp only [key, decide_true, ↓reduceIte]
    exact fun e => ne e.symm
  · simp only [key, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨digits, spelled, -, -⟩ := fresh_of_validKey h key
    intro e
    have := hx.2.2.2
    rw [← e, String.toList_ofList, spelled] at this
    exact this rfl

/-- The IDs of the entries the re-links' walk places are the orphans it walks, in order. -/
theorem relinkFrom_snd (ids : List String) (carried : String → Carried) (t : Table) :
    ∀ (done : Table) (l : List String),
      (relinkFrom ids carried t done l).map (·.2) = done.map (·.2) ++ l := by
  intro done l
  induction l generalizing done with
  | nil => simp [relinkFrom]
  | cons id rest ih => simp [relinkFrom, ih]

/-- **What holds of each name the re-links' walk gives**: of each entry it places, past those it
started with, what holds of each free candidate of an orphan it walks and of the name
`relinkLast` gives it, where every orphan it walks and every entry it started with is of `S`. -/
theorem relinkFrom_new (ids : List String) (carried : String → Carried) (t : Table)
    (S : List String) (P : String → String → Prop)
    (found :
      ∀ id d k,
        id ∈ S →
          (∀ y ∈ d, y.2 ∈ S) →
          (decide (Target.Name.Accepted (relinkCandidate (relinkBase (carried id) id) k)) &&
              !taken ids carried (t ++ d) (relinkCandidate (relinkBase (carried id) id) k)) =
            true →
          P (relinkCandidate (relinkBase (carried id) id) k) id)
    (last : ∀ id ∈ S, P (relinkLast id) id) :
    ∀ (done : Table) (l : List String),
      (∀ y ∈ done, y.2 ∈ S) →
        (∀ id ∈ l, id ∈ S) → ∀ e ∈ relinkFrom ids carried t done l, e ∈ done ∨ P e.1 e.2 := by
  intro done l
  induction l generalizing done with
  | nil =>
    intro _ _ e he
    exact Or.inl he
  | cons id rest ih =>
    intro hd hl e he
    simp only [relinkFrom] at he
    have hid : id ∈ S := hl id List.mem_cons_self
    refine (ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) e he).elim (fun h => ?_) Or.inr
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hd y hy
      · rw [List.mem_singleton.mp hy]
        exact hid
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · right
        rw [List.mem_singleton.mp h]
        cases hf :
          ((List.range ((t ++ done).length + ids.length + 2)).map fun i =>
                relinkCandidate (relinkBase (carried id) id) (i + 1)).find?
            fun c => decide (Target.Name.Accepted c) && !taken ids carried (t ++ done) c with
        | none =>
          simp only [Option.getD_none]
          exact last id hid
        | some c =>
          simp only [Option.getD_some]
          have hc := List.find?_some hf
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
          exact found id done (i + 1) hid hd hc

/-- A migration of a table no name of which holds a bidirectional control leaves it as it is. -/
theorem migrateFrom_plain (ids : List String) :
    ∀ (done t : Table), (∀ e ∈ t, holdsBidi e.1 = false) → migrateFrom ids done t = done ++ t := by
  intro done t
  induction t generalizing done with
  | nil =>
    intro _
    simp [migrateFrom]
  | cons e rest ih =>
    intro h
    simp only [migrateFrom, h e List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    rw [ih _ fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp

/-! ## What a sweep's writes leave -/

/-- An ID placed in IDs is among them, with the others. -/
theorem insertId_perm (a : String) : ∀ l : List String, (insertId a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    simp only [insertId]
    split
    · exact List.Perm.refl _
    · exact ((insertId_perm a l).cons b).trans (List.Perm.swap a b l)

/-- Sorted IDs are the IDs, each as often. -/
theorem perm_sortIds : ∀ l : List String, (sortIds l).Perm l
  | [] => List.Perm.refl _
  | a :: l => by
    show (insertId a (sortIds l)).Perm (a :: l)
    exact (insertId_perm a _).trans ((perm_sortIds l).cons a)

/-- An ID is among sorted IDs exactly when it is among the IDs. -/
theorem mem_sortIds {l : List String} {x : String} : x ∈ sortIds l ↔ x ∈ l :=
  (perm_sortIds l).mem_iff

/-- The order of re-links holds exactly the IDs it orders. -/
theorem mem_relinkOrder {files : List Migrate.File} {contents : Contents} {ids : List String}
    {x : String} : x ∈ relinkOrder files contents ids ↔ x ∈ ids := by
  simp only [relinkOrder, List.mem_append, mem_sortIds, List.mem_filter]
  constructor
  · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
  · intro h
    cases (carriedIn files contents x).named <;> cases decide (Target.Name.Valid x) <;> simp [h]

/-- **The sessions a sweep re-links** are the orphans among the files' IDs whose records it may
act on and keeps whole. -/
theorem mem_relinkable {t : Table} {replaced : List String} {files : List Migrate.File}
    {contents : Contents} {x : String} :
    x ∈ relinkable t replaced files contents ↔
      x ∈ idsIn files ∧
        orphan t (carriedIn files contents) replaced x = true ∧
        (carriedIn files contents x).unreadable = false ∧ keptWhole files contents x = true := by
  simp only [relinkable, mem_relinkOrder, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    and_assoc]

/-- A walk that keeps a best value, each step taking the value it meets or keeping the one it had,
ends with the one it started with or one it met. -/
theorem foldl_pick {α : Type} (step : Option α → α → Option α)
    (pick : ∀ best a, step best a = some a ∨ step best a = best) :
    ∀ (l : List α) (init : Option α) (x : α), l.foldl step init = some x → init = some x ∨ x ∈ l
  | [], _, _, h => Or.inl h
  | a :: rest, init, x, h => by
    rcases foldl_pick step pick rest _ x h with h' | h'
    · rcases pick init a with e | e
      · rw [e] at h'
        cases h'
        exact Or.inr List.mem_cons_self
      · rw [e] at h'
        exact Or.inl h'
    · exact Or.inr (List.mem_cons_of_mem _ h')

/-- The least of some names is one of them. -/
theorem leastName_mem {names : List String} {n : String} (h : leastName names = some n) :
    n ∈ names := by
  unfold leastName at h
  refine (foldl_pick _ (fun best a => ?_) names none n h).resolve_left (by simp)
  cases best with
  | none => exact Or.inl rfl
  | some b =>
    by_cases hb : b < a
    · right
      simp [Option.filter, hb]
    · left
      simp [Option.filter, hb]

/-- The ID a file is of is a key. -/
theorem fileId_validKey {f : Migrate.File} {x : String} (h : Migrate.File.id f = some x) :
    validKey x = true := by
  unfold Migrate.File.id at h
  dsimp only at h
  have := (foldl_pick _ (fun best a => ?_) _ none x h).resolve_left (by simp)
  · exact (List.mem_filter.mp this).2
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **The name record of a key is of its session**: `<id>.name` at the top of the state directory
is of the ID `id`. -/
theorem fileId_name {x : String} (h : validKey x = true) :
    Migrate.File.id { dir := "", name := x ++ ".name" } = some x := by
  have r : (x ++ ".name").toList.reverse = 'e' :: 'm' :: 'a' :: 'n' :: '.' :: x.toList.reverse := by
    rw [String.toList_append, List.reverse_append]
    rfl
  have owners :
    Migrate.ownersRev ('e' :: 'm' :: 'a' :: 'n' :: '.' :: x.toList.reverse) =
      ['e' :: 'm' :: 'a' :: 'n' :: '.' :: x.toList.reverse] :=
    rfl
  have found :
    [".ckpt", ".end", ".final", ".name"].filterMap
        (fun s => Migrate.dropRev s ('e' :: 'm' :: 'a' :: 'n' :: '.' :: x.toList.reverse)) =
      [x.toList.reverse] :=
    rfl
  have top : ("" : String).isEmpty = true := rfl
  unfold Migrate.File.id
  simp only [r, owners, top, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    found, List.map_cons, List.map_nil, List.reverse_reverse, String.ofList_toList,
    List.filter_cons, h, List.filter_nil, List.foldl_cons, List.foldl_nil]
  rfl

/-- A name an older linger took that holds no bidirectional control is clean text. -/
theorem usable_of_kept {n : String} (kept : Target.Name.Kept n) (plain : holdsBidi n = false) :
    Target.Name.Usable n := by
  obtain ⟨nonblank, size, chars, head⟩ := kept
  refine ⟨nonblank, size, fun c hc => ?_, head⟩
  have hb : Target.Name.bidiControl c = false := by
    unfold holdsBidi at plain
    simpa using List.any_eq_false.mp plain c hc
  simpa [hb] using chars c hc

/-- A name a command takes that holds no bidirectional control is clean text or a key. -/
theorem usable_or_valid {n : String} (accepted : Target.Name.Accepted n)
    (plain : holdsBidi n = false) : Target.Name.Usable n ∨ Target.Name.Valid n :=
  accepted.elim (fun kept => .inl (usable_of_kept kept plain)) .inr

/-- Clean text and keys are names a command takes. -/
theorem accepted_of_named {n : String} (named : Target.Name.Usable n ∨ Target.Name.Valid n) :
    Target.Name.Accepted n := by
  rcases named with ⟨nonblank, size, chars, head⟩ | valid
  · exact .inl ⟨nonblank, size, fun c hc => by simp [chars c hc], head⟩
  · exact .inr valid

/-- The name an entry's file holds is one a command takes. -/
theorem entryName_accepted {file name : String} (h : entryName file = some name) :
    Target.Name.Accepted name := by
  unfold entryName at h
  split at h
  · rename_i hc
    cases h
    exact .inr ((Target.Name.check_isSome_iff _).mp hc)
  · split at h
    · obtain ⟨w, -, hw⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, accepted⟩ := (Target.Name.accept_eq_some_iff w name).mp hw
      exact accepted
    · cases h

/-- Each value a walk that can fail returned whole is of one of the elements it walked. -/
theorem mapM_ok_mem {α β ε : Type} (g : α → Except ε β) :
    ∀ (l : List α) (xs : List β), l.mapM g = .ok xs → ∀ x ∈ xs, ∃ a ∈ l, g a = .ok x
  | [], xs, h, x, hx => by
    rw [List.mapM_nil] at h
    have h' : (Except.ok [] : Except ε (List β)) = .ok xs := h
    cases h'
    cases hx
  | a :: l, xs, h, x, hx => by
    rw [List.mapM_cons] at h
    cases hg : g a with
    | error e =>
      rw [hg] at h
      cases h
    | ok b =>
      cases hl : l.mapM g with
      | error e =>
        rw [hg, hl] at h
        cases h
      | ok bs =>
        rw [hg, hl] at h
        have h' : (Except.ok (b :: bs) : Except ε (List β)) = .ok xs := h
        cases h'
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨a, List.mem_cons_self, hg⟩
        · obtain ⟨a', ha', hg'⟩ := mapM_ok_mem g l bs hl x hx
          exact ⟨a', List.mem_cons_of_mem _ ha', hg'⟩

/-- The entry a file of the names directory holds is of the name its file's name holds and the ID
its bytes hold. -/
theorem entryOf_some {eN : String → Option String} {iO : List UInt8 → Option String}
    {file : String × Os.Found (List UInt8)} {e : String × String}
    (h : entryOf eN iO file = .ok (some e)) :
    eN file.1 = some e.1 ∧ ∃ bytes, file.2 = .found bytes ∧ iO bytes = some e.2 := by
  obtain ⟨f, found⟩ := file
  unfold entryOf at h
  cases hn : eN f with
  | none =>
    simp only [hn] at h
    cases h
  | some name =>
    cases found with
    | found bytes =>
      cases hi : iO bytes with
      | none =>
        simp only [hn, hi] at h
        cases h
      | some id =>
        simp only [hn, hi] at h
        cases h
        exact ⟨rfl, bytes, rfl, hi⟩
    | missing =>
      simp only [hn] at h
      cases h
    | failed why =>
      simp only [hn] at h
      cases h

/-- **Each name of a whole read of the names directory is one a command takes.** -/
theorem wholeOf_names {read : Read} {t : Table} (whole : wholeOf entryName idOf read = .ok t) :
    ∀ e ∈ t, Target.Name.Accepted e.1 := by
  intro e he
  cases read with
  | missing =>
    have h : (Except.ok [] : Except String Table) = .ok t := whole
    cases h
    cases he
  | found
    files =>
    have h : (files.mapM (entryOf entryName idOf)).map (·.filterMap id) = .ok t := whole
    cases hm : files.mapM (entryOf entryName idOf) with
    | error why =>
      rw [hm] at h
      cases h
    | ok xs =>
      rw [hm] at h
      have ht : xs.filterMap id = t := by
        cases h
        rfl
      subst ht
      obtain ⟨o, ho, he'⟩ := List.mem_filterMap.mp he
      obtain ⟨file, -, hf⟩ := mapM_ok_mem _ files xs hm o ho
      have ho' : o = some e := he'
      subst ho'
      exact entryName_accepted (entryOf_some hf).1
  | failed why => cases whole

/-- **A placed entry reads back**: a whole read of the names directory, once an entry whose file's
name holds its name and whose bytes hold its ID was placed, holds that entry after the others. -/
theorem wholeOf_placed_one {eN : String → Option String} {iO : List UInt8 → Option String}
    {read : Read} {t : Table} {f : String} {b : List UInt8} {n i : String}
    (whole : wholeOf eN iO read = .ok t) (hn : eN f = some n) (hi : iO b = some i) :
    wholeOf eN iO (Read.placed f b read) = .ok (t ++ [(n, i)]) := by
  have one : entryOf eN iO (f, .found b) = .ok (some (n, i)) := by
    unfold entryOf
    simp only [hn, hi]
  cases read with
  | missing =>
    have h : (Except.ok [] : Except String Table) = .ok t := whole
    cases h
    show ([(f, Os.Found.found b)].mapM (entryOf eN iO)).map (·.filterMap id) = .ok ([] ++ [(n, i)])
    rw [List.mapM_cons, one, List.mapM_nil]
    rfl
  | found files =>
    have h : (files.mapM (entryOf eN iO)).map (·.filterMap id) = .ok t := whole
    cases hm : files.mapM (entryOf eN iO) with
    | error e =>
      rw [hm] at h
      cases h
    | ok xs =>
      rw [hm] at h
      have ht : xs.filterMap id = t := by
        cases h
        rfl
      show ((files ++ [(f, Os.Found.found b)]).mapM (entryOf eN iO)).map (·.filterMap id) = _
      rw [List.mapM_append, hm, List.mapM_cons, one, List.mapM_nil]
      show Except.ok ((xs ++ [some (n, i)]).filterMap id) = _
      rw [List.filterMap_append, ht]
      rfl
  | failed why => cases whole

/-- **Placed entries read back**, each after the others, in the order they were placed. -/
theorem wholeOf_placed {eN : String → Option String} {iO : List UInt8 → Option String}
    {eF : String → String} {eB : String → List UInt8} :
    ∀ (l : Table) (read : Read) (t : Table),
      wholeOf eN iO read = .ok t →
        (∀ e ∈ l, eN (eF e.1) = some e.1 ∧ iO (eB e.2) = some e.2) →
        wholeOf eN iO (l.foldl (fun r e => Read.placed (eF e.1) (eB e.2) r) read) = .ok (t ++ l)
  | [], read, t, whole, _ => by simpa using whole
  | e :: rest, read, t, whole, h => by
    rw [List.foldl_cons]
    have step :=
      wholeOf_placed_one (f := eF e.1) (b := eB e.2) whole (h e List.mem_cons_self).1
        (h e List.mem_cons_self).2
    rw [wholeOf_placed rest _ _ step fun e' he' => h e' (List.mem_cons_of_mem _ he'),
      List.append_assoc]
    rfl

/-- **A written file is listed**: the listings of the state directory, once a file was written at
its top, find the files they found and that one. -/
theorem filesOf_wrote (name : String) :
    ∀ (L : Listing) (fs : List Migrate.File),
      filesOf L = .ok fs →
        ∃ fs',
          filesOf (Listing.wrote name L) = .ok fs' ∧
            ∀ f, f ∈ fs' ↔ f ∈ fs ∨ f = { dir := "", name := name }
  | [], fs, h => by
    have h' : (Except.ok [] : Except String (List Migrate.File)) = .ok fs := h
    cases h'
    exact ⟨[{ dir := "", name := name }], rfl, fun f => by simp⟩
  | (dir, found) :: rest, fs, h => by
    by_cases hd : dir = ""
    · subst hd
      cases found with
      | missing =>
        have h' : filesOf rest = .ok fs := h
        refine ⟨{ dir := "", name := name } :: fs, ?_, fun f => ?_⟩
        · show
            (filesOf rest).map
                (fun files => [({ dir := "", name := name } : Migrate.File)] ++ files) =
              _
          rw [h']
          rfl
        · simp [or_comm]
      | found
        names =>
        have h' :
          (filesOf rest).map
              (fun files =>
                names.map (fun n => ({ dir := "", name := n } : Migrate.File)) ++ files) =
            .ok fs :=
          h
        cases hr : filesOf rest with
        | error e =>
          rw [hr] at h'
          cases h'
        | ok fr =>
          rw [hr] at h'
          have hfs : names.map (fun n => ({ dir := "", name := n } : Migrate.File)) ++ fr = fs := by
            cases h'
            rfl
          subst hfs
          refine
            ⟨(if names.contains name then names else names ++ [name]).map
                  (fun n => ({ dir := "", name := n } : Migrate.File)) ++
                fr,
              ?_, fun f => ?_⟩
          · show (filesOf rest).map _ = _
            rw [hr]
            rfl
          · split
            · rename_i hc
              constructor
              · exact Or.inl
              · rintro (h | rfl)
                · exact h
                · exact
                    List.mem_append_left _
                      (List.mem_map.mpr ⟨name, List.contains_iff_mem.mp hc, rfl⟩)
            · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
                List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro ((h | h) | h)
                · exact Or.inl (Or.inl h)
                · exact Or.inr h
                · exact Or.inl (Or.inr h)
              · rintro ((h | h) | h)
                · exact Or.inl (Or.inl h)
                · exact Or.inr h
                · exact Or.inl (Or.inr h)
      | failed why => cases h
    · have hb : (dir == "") = false := by simpa using hd
      cases found with
      | missing =>
        obtain ⟨fs', h1, h2⟩ := filesOf_wrote name rest fs h
        refine ⟨fs', ?_, h2⟩
        show
          filesOf (if dir == "" then _ else (dir, Os.Found.missing) :: Listing.wrote name rest) = _
        rw [hb]
        exact h1
      | found
        names =>
        have h' :
          (filesOf rest).map
              (fun files =>
                names.map (fun n => ({ dir := dir, name := n } : Migrate.File)) ++ files) =
            .ok fs :=
          h
        cases hr : filesOf rest with
        | error e =>
          rw [hr] at h'
          cases h'
        | ok fr =>
          rw [hr] at h'
          have hfs :
            names.map (fun n => ({ dir := dir, name := n } : Migrate.File)) ++ fr = fs := by
            cases h'
            rfl
          subst hfs
          obtain ⟨fr', h1, h2⟩ := filesOf_wrote name rest fr hr
          refine
            ⟨names.map (fun n => ({ dir := dir, name := n } : Migrate.File)) ++ fr', ?_, fun f =>
              ?_⟩
          · show
              filesOf
                  (if dir == "" then _
                  else (dir, Os.Found.found names) :: Listing.wrote name rest) =
                _
            rw [hb]
            show (filesOf (Listing.wrote name rest)).map _ = _
            rw [h1]
            rfl
          · simp only [List.mem_append, h2, or_assoc]
      | failed why => cases h

/-- **A removed ID's files are not listed**: the listings of the state directory, once every file
of an ID went, find the files they found but those of the ID. -/
theorem filesOf_removed (id : String) :
    ∀ (L : Listing) (fs : List Migrate.File),
      filesOf L = .ok fs →
        ∃ fs',
          filesOf (Listing.removed id L) = .ok fs' ∧
            ∀ f, f ∈ fs' ↔ f ∈ fs ∧ Migrate.File.id f ≠ some id
  | [], fs, h => by
    have h' : (Except.ok [] : Except String (List Migrate.File)) = .ok fs := h
    cases h'
    exact ⟨[], rfl, fun f => by simp⟩
  | (dir, found) :: rest, fs, h => by
    cases found with
    | missing =>
      obtain ⟨fs', h1, h2⟩ := filesOf_removed id rest fs h
      exact ⟨fs', h1, h2⟩
    | found
      names =>
      have h' :
        (filesOf rest).map
            (fun files =>
              names.map (fun n => ({ dir := dir, name := n } : Migrate.File)) ++ files) =
          .ok fs :=
        h
      cases hr : filesOf rest with
      | error e =>
        rw [hr] at h'
        cases h'
      | ok fr =>
        rw [hr] at h'
        have hfs : names.map (fun n => ({ dir := dir, name := n } : Migrate.File)) ++ fr = fs := by
          cases h'
          rfl
        subst hfs
        obtain ⟨fr', h1, h2⟩ := filesOf_removed id rest fr hr
        refine
          ⟨(names.filter fun n => Migrate.File.id { dir := dir, name := n } != some id).map
                (fun n => ({ dir := dir, name := n } : Migrate.File)) ++
              fr',
            ?_, fun f => ?_⟩
        · show (filesOf (Listing.removed id rest)).map _ = _
          rw [h1]
          rfl
        · simp only [List.mem_append, List.mem_map, List.mem_filter, h2]
          constructor
          · rintro (⟨n, ⟨hn, hp⟩, rfl⟩ | ⟨hf, hi⟩)
            · exact ⟨Or.inl ⟨n, hn, rfl⟩, by simpa using hp⟩
            · exact ⟨Or.inr hf, hi⟩
          · rintro ⟨⟨n, hn, rfl⟩ | hf, hi⟩
            · exact Or.inl ⟨n, ⟨hn, by simpa using hi⟩, rfl⟩
            · exact Or.inr ⟨hf, hi⟩
    | failed why => cases h

/-- **Written records are listed**: the listings of the state directory, once the name record of
each of `l` was written, find the files they found and those records. -/
theorem filesOf_wroteAll :
    ∀ (l : List (String × String)) (L : Listing) (fs : List Migrate.File),
      filesOf L = .ok fs →
        ∃ fs',
          filesOf (l.foldl (fun L r => Listing.wrote (r.1 ++ ".name") L) L) = .ok fs' ∧
            ∀ f, f ∈ fs' ↔ f ∈ fs ∨ ∃ r ∈ l, f = { dir := "", name := r.1 ++ ".name" }
  | [], L, fs, h => ⟨fs, h, fun f => by simp⟩
  | r :: rest, L, fs, h => by
    obtain ⟨fs₁, h₁, m₁⟩ := filesOf_wrote (r.1 ++ ".name") L fs h
    obtain ⟨fs₂, h₂, m₂⟩ := filesOf_wroteAll rest _ fs₁ h₁
    refine ⟨fs₂, h₂, fun f => ?_⟩
    rw [m₂, m₁]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- **Removed IDs' files are not listed**: the listings of the state directory, once every file of
each ID of `l` went, find the files they found but those. -/
theorem filesOf_removedAll :
    ∀ (l : List String) (L : Listing) (fs : List Migrate.File),
      filesOf L = .ok fs →
        ∃ fs',
          filesOf (l.foldl (fun L id => Listing.removed id L) L) = .ok fs' ∧
            ∀ f, f ∈ fs' ↔ f ∈ fs ∧ ∀ id ∈ l, Migrate.File.id f ≠ some id
  | [], L, fs, h => ⟨fs, h, fun f => by simp⟩
  | i :: rest, L, fs, h => by
    obtain ⟨fs₁, h₁, m₁⟩ := filesOf_removed i L fs h
    obtain ⟨fs₂, h₂, m₂⟩ := filesOf_removedAll rest _ fs₁ h₁
    refine ⟨fs₂, h₂, fun f => ?_⟩
    rw [m₂, m₁]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- What a sweep reads once it placed entries: the names directory holds them. -/
theorem after_relinks (N : Directory) :
    ∀ (l : Table) (reads : Reads),
      (l.map fun e => Write.relink e.1 e.2).foldl (Reads.wrote N) reads =
        { reads with
          read :=
            l.foldl (fun r e => Read.placed (N.entryFile e.1) (N.entryBytes e.2) r) reads.read }
  | [], _ => rfl
  | e :: rest, reads => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, after_relinks N rest]
    rfl

/-- What a sweep reads once it wrote name records: the top of the state directory holds them, and
their reads find their bytes. -/
theorem after_records (N : Directory) :
    ∀ (l : List (String × String)) (reads : Reads),
      (l.map fun r => Write.record r.1 r.2).foldl (Reads.wrote N) reads =
        { reads with
          listing := l.foldl (fun L r => Listing.wrote (r.1 ++ ".name") L) reads.listing
          contents :=
            l.foldl
              (fun C r =>
                (({ dir := "", name := r.1 ++ ".name" } : Migrate.File),
                    Os.Found.found (N.recordBytes r.2)) ::
                  C)
              reads.contents }
  | [], _ => rfl
  | r :: rest, reads => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, after_records N rest]
    rfl

/-- What a sweep reads once it removed IDs' files: none of them is left. -/
theorem after_removes (N : Directory) :
    ∀ (l : List String) (reads : Reads),
      (l.map Write.remove).foldl (Reads.wrote N) reads =
        { reads with listing := l.foldl (fun L id => Listing.removed id L) reads.listing }
  | [], _ => rfl
  | i :: rest, reads => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, after_removes N rest]
    rfl

/-- Two IDs' name records are one file only where the IDs are one. -/
theorem nameFile_inj {a b : String}
    (h :
      ({ dir := "", name := a ++ ".name" } : Migrate.File) = { dir := "", name := b ++ ".name" }) :
    a = b := by
  simp only [Migrate.File.mk.injEq, true_and] at h
  exact (String.append_left_inj ".name").mp h

/-- The read of a name record no write of the sweep's wrote finds what it found. -/
theorem lookup_records_other {rb : String → List UInt8} {x : String} :
    ∀ (l : List (String × String)) (C : Contents),
      (∀ r ∈ l, r.1 ≠ x) →
        (l.foldl
                (fun C r =>
                  (({ dir := "", name := r.1 ++ ".name" } : Migrate.File),
                      Os.Found.found (rb r.2)) ::
                    C)
                C).lookup
            { dir := "", name := x ++ ".name" } =
          C.lookup { dir := "", name := x ++ ".name" }
  | [], _, _ => rfl
  | r :: rest, C, h => by
    rw [List.foldl_cons,
      lookup_records_other rest _ fun r' hr' => h r' (List.mem_cons_of_mem _ hr')]
    have ne :
      (({ dir := "", name := x ++ ".name" } : Migrate.File) ==
          { dir := "", name := r.1 ++ ".name" }) =
        false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact h r List.mem_cons_self (nameFile_inj e).symm
    rw [List.lookup_cons, ne]

/-- The read of a name record the sweep wrote, each time with the same name, finds the bytes that
carry that name. -/
theorem lookup_records_found {rb : String → List UInt8} {x n : String} :
    ∀ (l : List (String × String)) (C : Contents),
      (∀ r ∈ l, r.1 = x → r.2 = n) →
        ((∃ r ∈ l, r.1 = x) ∨ C.lookup { dir := "", name := x ++ ".name" } = some (.found (rb n))) →
        (l.foldl
                (fun C r =>
                  (({ dir := "", name := r.1 ++ ".name" } : Migrate.File),
                      Os.Found.found (rb r.2)) ::
                    C)
                C).lookup
            { dir := "", name := x ++ ".name" } =
          some (.found (rb n))
  | [], _, _, h => by
    rcases h with ⟨r, hr, -⟩ | h
    · cases hr
    · exact h
  | r :: rest, C, same, h => by
    rw [List.foldl_cons]
    refine lookup_records_found rest _ (fun r' hr' => same r' (List.mem_cons_of_mem _ hr')) ?_
    by_cases hx : r.1 = x
    · right
      rw [List.lookup_cons, hx, beq_self_eq_true, same r List.mem_cons_self hx]
    · have ne :
        (({ dir := "", name := x ++ ".name" } : Migrate.File) ==
            { dir := "", name := r.1 ++ ".name" }) =
          false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact hx (nameFile_inj e).symm
      rcases h with ⟨r', hr', hx'⟩ | h
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact absurd hx' hx
        · exact Or.inl ⟨r', hr', hx'⟩
      · right
        rw [List.lookup_cons, ne]
        exact h

/-- No IDs sorted are none. -/
theorem sortIds_nil : sortIds [] = [] := rfl

/-- **What a sweep writes of whole reads**: the entries its re-links place, the records it
writes and the removals of the IDs it sweeps, of the names table and the files the reads found. -/
theorem writesOf_ok {read : Read} {listing : Listing} {contents : Contents} {t : Table}
    {files : List Migrate.File} (whole : wholeOf entryName idOf read = .ok t)
    (listed : filesOf listing = .ok files) :
    writesOf names { read, listing, contents } =
      (relinked t [] files contents).map (fun e => Write.relink e.1 e.2) ++
        (restored t [] files contents).map (fun r => Write.record r.1 r.2) ++
        (sortIds ((swept t [] [] files contents).filterMap Migrate.File.id).eraseDups).map
          Write.remove := by
  simp only [writesOf, names_relinks, names_records, names_sweep, relinksOf, recordsOf, sweepOf,
    whole, listed, Except.toOption, Option.bind_some, Option.map_some, Option.getD_some]

/-- A sweep writes nothing of reads either of which is not whole. -/
theorem writesOf_unread {read : Read} {listing : Listing} {contents : Contents}
    (h : (wholeOf entryName idOf read).toOption = none ∨ (filesOf listing).toOption = none) :
    writesOf names { read, listing, contents } = [] := by
  rcases h with h | h <;>
    simp [writesOf, names_relinks, names_records, names_sweep, relinksOf, recordsOf, sweepOf, h,
      sortIds_nil]

/-- Each entry a sweep's re-links place leads to a session it re-links, by a name a command takes
that holds no bidirectional control. -/
theorem relinked_named {t : Table} {files : List Migrate.File} {contents : Contents} :
    ∀ e ∈ relinked t [] files contents,
      e.2 ∈ relinkable t [] files contents ∧ Target.Name.Accepted e.1 ∧ holdsBidi e.1 = false := by
  intro e he
  have hid : e.2 ∈ relinkable t [] files contents := by
    have : e.2 ∈ (relinked t [] files contents).map (·.2) := List.mem_map_of_mem he
    rwa [relinked, relinkFrom_snd, List.map_nil, List.nil_append] at this
  refine ⟨hid, ?_⟩
  have key : ∀ id ∈ relinkable t [] files contents, validKey id = true := fun id h => by
    obtain ⟨f, -, hf⟩ := mem_idsIn.mp (mem_relinkable.mp h).1
    exact fileId_validKey hf
  rcases
    relinkFrom_new (idsIn files) (carriedIn files contents) (migrate (idsIn files) t)
      (relinkable t [] files contents)
      (fun name _ => Target.Name.Accepted name ∧ holdsBidi name = false)
      (fun _ _ _ _ _ h =>
        ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1, relinkCandidate_plain _ _⟩)
      (fun id h =>
        ⟨accepted_of_named (relinkLast_named (key id h)).symm, relinkLast_plain (key id h)⟩)
      [] _ (fun y hy => by cases hy) (fun _ h => h) e he with
    h | h
  · cases h
  · exact h

/-- Each session a sweep re-links has an entry its re-links place. -/
theorem relinked_of {t : Table} {files : List Migrate.File} {contents : Contents} {x : String}
    (h : x ∈ relinkable t [] files contents) : ∃ e ∈ relinked t [] files contents, e.2 = x := by
  have : x ∈ (relinked t [] files contents).map (·.2) := by
    rw [relinked, relinkFrom_snd, List.map_nil, List.nil_append]
    exact h
  exact List.mem_map.mp this

/-- **No re-link takes a key that leads to its own session**: of a key whose session's files are
there, that no entry leads to and whose record lets it lead there, no entry a sweep's re-links
place has that key as its name. -/
theorem relinked_ne {t : Table} {files : List Migrate.File} {contents : Contents} {x : String}
    (valid : Target.Name.Valid x) (hx : x ∈ idsIn files)
    (kept : keeps (carriedIn files contents x) x = true)
    (unled : (migrate (idsIn files) t).any (·.2 == x) = false)
    (unlinked : x ∉ relinkable t [] files contents) :
    ∀ e ∈ relinked t [] files contents, e.1 ≠ x := by
  intro e he
  have key : ∀ id ∈ relinkable t [] files contents, validKey id = true := fun id h => by
    obtain ⟨f, -, hf⟩ := mem_idsIn.mp (mem_relinkable.mp h).1
    exact fileId_validKey hf
  have hc : (idsIn files).contains x = true := List.contains_iff_mem.mpr hx
  rcases
    relinkFrom_new (idsIn files) (carriedIn files contents) (migrate (idsIn files) t)
      (relinkable t [] files contents) (fun name _ => name ≠ x)
      (fun _ d _ _ hd h e' => by
        rw [e'] at h
        have unled' : (migrate (idsIn files) t ++ d).any (·.2 == x) = false := by
          rw [List.any_append, unled, Bool.false_or]
          refine List.any_eq_false.mpr fun y hy hyx => unlinked ?_
          have := hd y hy
          rwa [beq_iff_eq.mp hyx] at this
        have tk :
          taken (idsIn files) (carriedIn files contents) (migrate (idsIn files) t ++ d) x =
            true := by
          unfold taken
          rw [unled', kept, hc]
          simp [valid]
        rw [tk] at h
        simp at h)
      (fun id h =>
        relinkLast_ne (key id h) valid fun e' =>
          unlinked
            (by
              rw [e']; exact h))
      [] _ (fun y hy => by cases hy) (fun _ h => h) e he with
    h | h
  · cases h
  · exact h

/-- A session none of whose files a sweep removes has a name that leads to it, or the sweep keeps
its files whole. -/
theorem kept_of_unswept {t : Table} {files : List Migrate.File} {contents : Contents} {x : String}
    (hx : x ∈ idsIn files)
    (unswept : x ∉ sortIds ((swept t [] [] files contents).filterMap Migrate.File.id).eraseDups) :
    linked t (carriedIn files contents) x = true ∨ keptWhole files contents x = true := by
  obtain ⟨f, hf, hid⟩ := mem_idsIn.mp hx
  cases hl : linked t (carriedIn files contents) x
  · cases hk : keptWhole files contents x
    · exfalso
      apply unswept
      rw [mem_sortIds, List.mem_eraseDups, List.mem_filterMap]
      refine ⟨f, List.mem_filter.mpr ⟨hf, ?_⟩, hid⟩
      rw [hid]
      simp [orphan, hl, hk]
    · exact Or.inr rfl
  · exact Or.inl rfl

/-- **The name records a sweep writes**: of each ID of the files, the least name that leads to it,
where its record carries another, none or holds none and tells what this linger may act on. -/
theorem restored_mem {t : Table} {files : List Migrate.File} {contents : Contents}
    {r : String × String} :
    r ∈ restored t [] files contents ↔
      r.1 ∈ idsIn files ∧
        leastName
            ((migrate (idsIn files) t ++ relinked t [] files contents).filterMap fun e =>
              if e.2 == r.1 then some e.1 else none) =
          some r.2 ∧
        carriedIn files contents r.1 ≠ .name r.2 ∧
        (carriedIn files contents r.1).unreadable = false := by
  unfold restored
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨name, hn, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i cond
      cases h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at cond
      exact ⟨mem_sortIds.mp hx, hn, cond.1, cond.2⟩
    · cases h
  · rintro ⟨hx, hn, hne, hu⟩
    refine ⟨r.1, mem_sortIds.mpr hx, ?_⟩
    rw [hn]
    simp [hne, hu]

/-- **A record a sweep wrote carries its name**: once a sweep wrote the name record of a session
it removes no file of, each time with one name, a read of it finds that name. -/
theorem carried_written {files files' : List Migrate.File} {contents : Contents}
    {RC : List (String × String)} {RM : List String} {x n : String}
    (mem' :
      ∀ f,
        f ∈ files' ↔
          (f ∈ files ∨ ∃ r ∈ RC, f = { dir := "", name := r.1 ++ ".name" }) ∧
            ∀ i ∈ RM, Migrate.File.id f ≠ some i)
    (key : validKey x = true) (unswept : x ∉ RM) (hr : (x, n) ∈ RC)
    (same : ∀ r ∈ RC, r.1 = x → r.2 = n) (named : Target.Name.Usable n ∨ Target.Name.Valid n) :
    carriedIn files'
        (RC.foldl
          (fun C r =>
            (({ dir := "", name := r.1 ++ ".name" } : Migrate.File),
                Os.Found.found (recordBytes r.2)) ::
              C)
          contents)
        x =
      .name n := by
  have there : files'.contains { dir := "", name := x ++ ".name" } = true := by
    rw [List.contains_iff_mem, mem']
    refine ⟨Or.inr ⟨(x, n), hr, rfl⟩, fun i hi e => ?_⟩
    rw [fileId_name key] at e
    cases e
    exact unswept hi
  unfold carriedIn
  simp only [there, ↓reduceIte]
  rw [lookup_records_found RC contents same (Or.inl ⟨(x, n), hr, rfl⟩)]
  simp only [Option.map_some, Option.getD_some, Carried.of, (decode_recordBytes n named).1]

/-- **A record no write of a sweep's touched reads as it did**: of a session none of whose files
the sweep removes and whose record it does not write. -/
theorem carried_kept {files files' : List Migrate.File} {contents : Contents}
    {RC : List (String × String)} {RM : List String} {x : String}
    (mem' :
      ∀ f,
        f ∈ files' ↔
          (f ∈ files ∨ ∃ r ∈ RC, f = { dir := "", name := r.1 ++ ".name" }) ∧
            ∀ i ∈ RM, Migrate.File.id f ≠ some i)
    (key : validKey x = true) (unswept : x ∉ RM) (unwritten : ∀ r ∈ RC, r.1 ≠ x) :
    carriedIn files'
        (RC.foldl
          (fun C r =>
            (({ dir := "", name := r.1 ++ ".name" } : Migrate.File),
                Os.Found.found (recordBytes r.2)) ::
              C)
          contents)
        x =
      carriedIn files contents x := by
  have there :
    files'.contains { dir := "", name := x ++ ".name" } =
      files.contains { dir := "", name := x ++ ".name" } := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, mem']
    constructor
    · rintro ⟨h | ⟨r, hr, e⟩, -⟩
      · exact h
      · exact absurd (nameFile_inj e).symm (unwritten r hr)
    · intro h
      refine ⟨Or.inl h, fun i hi e => ?_⟩
      rw [fileId_name key] at e
      cases e
      exact unswept hi
  unfold carriedIn
  rw [there, lookup_records_other RC contents unwritten]

/-- A sweep that re-links no session places no entry. -/
theorem relinked_nil {t : Table} {replaced : List String} {files : List Migrate.File}
    {contents : Contents} (h : relinkable t replaced files contents = []) :
    relinked t replaced files contents = [] := by
  unfold relinked
  rw [h]
  rfl

/-- A sweep re-links no session where a name leads to each, as its records carry it, or its
record tells nothing this linger may act on. -/
theorem relinkable_nil {t : Table} {files : List Migrate.File} {contents : Contents}
    (h :
      ∀ x ∈ idsIn files,
        linked t (carriedIn files contents) x = true ∨
          (carriedIn files contents x).unreadable = true) :
    relinkable t [] files contents = [] := by
  unfold relinkable
  rw [List.filter_eq_nil_iff.mpr fun x hx hp => ?_]
  · rfl
  · rcases h x hx with h' | h'
    · simp [orphan, h'] at hp
    · simp [h'] at hp

/-- A sweep removes no file where a name leads to each session, as its records carry it, or its
record tells nothing this linger may act on. -/
theorem swept_nil {t : Table} {files : List Migrate.File} {contents : Contents}
    (h :
      ∀ x ∈ idsIn files,
        linked t (carriedIn files contents) x = true ∨
          (carriedIn files contents x).unreadable = true) :
    swept t [] [] files contents = [] := by
  unfold swept
  refine List.filter_eq_nil_iff.mpr fun f hf hp => ?_
  cases hid : Migrate.File.id f with
  | none => simp [hid] at hp
  | some x =>
    rw [hid] at hp
    rcases h x (mem_idsIn.mpr ⟨f, hf, hid⟩) with h' | h'
    · simp [h'] at hp
    · cases hL : linked t (carriedIn files contents) x <;> simp [orphan, keptWhole, h', hL] at hp

/-- A sweep writes no record where, of each session, no entry leads to it, or its record carries
the least name that does, or tells nothing this linger may act on. -/
theorem restored_nil {t : Table} {files : List Migrate.File} {contents : Contents}
    (empty : relinked t [] files contents = []) (plain' : migrate (idsIn files) t = t)
    (each :
      ∀ x ∈ idsIn files,
        (leastName (t.filterMap fun e => if e.2 == x then some e.1 else none)).bind
            (fun name =>
              if
                  carriedIn files contents x != .name name &&
                    !(carriedIn files contents x).unreadable then
                some (x, name)
              else none) =
          none) :
    restored t [] files contents = [] := by
  unfold restored
  rw [empty, List.append_nil, plain']
  exact List.filterMap_eq_nil_iff.mpr fun x hx => each x (mem_sortIds.mp hx)

/-- **A sweep after a sweep writes nothing**: over the reads a sweep's writes left, of a names
table that holds no name with a bidirectional control, as a load leaves it, a sweep re-links no
session, writes no record and removes no file: each orphan it re-linked has an entry, each record
it wrote carries the name that leads to its session, and every file it removed is gone. -/
theorem writesOf_after (reads : Reads)
    (plain :
      ∀ t, wholeOf names.entryName names.idOf reads.read = .ok t → ∀ e ∈ t, holdsBidi e.1 = false) :
    writesOf names (Reads.after names reads (writesOf names reads)) = [] := by
  obtain ⟨read, listing, contents⟩ := reads
  cases hw : wholeOf entryName idOf read with
  | error
    why =>
    have nil : writesOf names ⟨read, listing, contents⟩ = [] :=
      writesOf_unread
        (.inl
          (by
            rw [hw]; rfl))
    rw [nil]
    exact nil
  | ok t =>
    cases hl : filesOf listing with
    | error
      why =>
      have nil : writesOf names ⟨read, listing, contents⟩ = [] :=
        writesOf_unread
          (.inr
            (by
              rw [hl]; rfl))
      rw [nil]
      exact nil
    | ok files =>
      have plainT : ∀ e ∈ t, holdsBidi e.1 = false := plain t hw
      have hmig :
        ∀ (ids : List String) (T : Table), (∀ e ∈ T, holdsBidi e.1 = false) → migrate ids T = T :=
        fun ids T h => by
        unfold migrate
        rw [migrateFrom_plain ids [] T h, List.nil_append]
      have keyOf : ∀ x ∈ idsIn files, validKey x = true := fun x hx => by
        obtain ⟨f, -, hf⟩ := mem_idsIn.mp hx
        exact fileId_validKey hf
      have RLnamed := relinked_named (t := t) (files := files) (contents := contents)
      have plainRL : ∀ e ∈ t ++ (relinked t [] files contents), holdsBidi e.1 = false := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact plainT e he
        · exact (RLnamed e he).2.2
      have namedRL :
        ∀ e ∈ t ++ (relinked t [] files contents),
          Target.Name.Usable e.1 ∨ Target.Name.Valid e.1 := by
        intro e he
        refine usable_or_valid ?_ (plainRL e he)
        rcases List.mem_append.mp he with he | he
        · exact wholeOf_names hw e he
        · exact (RLnamed e he).2.1
      have hR :
        wholeOf entryName idOf
            ((relinked t [] files contents).foldl
              (fun r e => Read.placed (entryFile e.1) (entryBytes e.2) r) read) =
          .ok (t ++ (relinked t [] files contents)) := by
        refine
          wholeOf_placed _ _ _ hw fun e he =>
            ⟨entryName_entryFile_accepted _ (RLnamed e he).2.1, idOf_entryBytes _ ?_⟩
        have k := keyOf _ (mem_relinkable.mp (RLnamed e he).1).1
        by_cases v : Target.Name.Valid e.2
        · exact .inr v
        · exact .inl (fresh_of_validKey k v)
      obtain ⟨fs₁, h₁, m₁⟩ := filesOf_wroteAll (restored t [] files contents) listing files hl
      obtain ⟨files', h₂, m₂⟩ :=
        filesOf_removedAll
          (sortIds ((swept t [] [] files contents).filterMap Migrate.File.id).eraseDups) _ fs₁ h₁
      have mem' :
        ∀ f,
          f ∈ files' ↔
            (f ∈ files ∨
                ∃ r ∈ (restored t [] files contents), f = { dir := "", name := r.1 ++ ".name" }) ∧
              ∀ i ∈ (sortIds ((swept t [] [] files contents).filterMap Migrate.File.id).eraseDups),
                Migrate.File.id f ≠ some i :=
        fun f => by rw [m₂, m₁]
      have hafter :
        Reads.after names ⟨read, listing, contents⟩ (writesOf names ⟨read, listing, contents⟩) =
          ⟨(relinked t [] files contents).foldl
              (fun r e => Read.placed (entryFile e.1) (entryBytes e.2) r) read,
            (sortIds ((swept t [] [] files contents).filterMap Migrate.File.id).eraseDups).foldl
              (fun L id => Listing.removed id L)
              ((restored t [] files contents).foldl (fun L r => Listing.wrote (r.1 ++ ".name") L)
                listing),
            ((restored t [] files contents).foldl
              (fun C r =>
                (({ dir := "", name := r.1 ++ ".name" } : Migrate.File),
                    Os.Found.found (recordBytes r.2)) ::
                  C)
              contents)⟩ := by
        rw [writesOf_ok hw hl]
        unfold Reads.after
        rw [List.foldl_append, List.foldl_append, after_relinks, after_records, after_removes]
        rfl
      have ids' :
        ∀ x ∈ idsIn files',
          x ∈ idsIn files ∧
            x ∉ (sortIds ((swept t [] [] files contents).filterMap Migrate.File.id).eraseDups) := by
        intro x hx
        obtain ⟨f, hf, hid⟩ := mem_idsIn.mp hx
        obtain ⟨hf | ⟨r, hr, rfl⟩, hrm⟩ := (mem' f).mp hf
        · exact ⟨mem_idsIn.mpr ⟨f, hf, hid⟩, fun h => hrm x h hid⟩
        · have hr1 := (restored_mem.mp hr).1
          rw [fileId_name (keyOf _ hr1)] at hid
          cases hid
          exact ⟨hr1, fun h => hrm r.1 h (fileId_name (keyOf _ hr1))⟩
      have K :
        ∀ x ∈ idsIn files',
          linked (t ++ (relinked t [] files contents))
                (carriedIn files'
                  ((restored t [] files contents).foldl
                    (fun C r =>
                      (({ dir := "", name := r.1 ++ ".name" } : Migrate.File),
                          Os.Found.found (recordBytes r.2)) ::
                        C)
                    contents))
                x =
              true ∨
            (carriedIn files'
                  ((restored t [] files contents).foldl
                    (fun C r =>
                      (({ dir := "", name := r.1 ++ ".name" } : Migrate.File),
                          Os.Found.found (recordBytes r.2)) ::
                        C)
                    contents)
                  x).unreadable =
              true := by
        intro x hx
        obtain ⟨hx, hrm⟩ := ids' x hx
        have key := keyOf x hx
        cases hlink : linked t (carriedIn files contents) x
        · have hkept : keptWhole files contents x = true :=
            (kept_of_unswept hx hrm).resolve_left (by simp [hlink])
          cases hu : (carriedIn files contents x).unreadable
          · have hS : x ∈ (relinkable t [] files contents) :=
              mem_relinkable.mpr ⟨hx, by simp [orphan, hlink], hu, hkept⟩
            obtain ⟨e, he, rfl⟩ := relinked_of hS
            left
            have led : (relinked t [] files contents).any (·.2 == e.2) = true :=
              List.any_eq_true.mpr ⟨e, he, by simp⟩
            unfold linked
            rw [List.any_append, led, Bool.or_true, Bool.true_or]
          · right
            have unwritten : ∀ r ∈ (restored t [] files contents), r.1 ≠ x := fun r hr h => by
              have := (restored_mem.mp hr).2.2.2
              rw [h, hu] at this
              cases this
            rw [carried_kept mem' key hrm unwritten]
            exact hu
        · left
          cases hA : t.any (·.2 == x)
          · have hB :
              (Target.Name.Valid x ∧ keeps (carriedIn files contents x) x = true) ∧
                t.any (·.1 == x) = false := by
              simpa [linked, hA] using hlink
            have notS : x ∉ (relinkable t [] files contents) := fun h => by
              have := (mem_relinkable.mp h).2.1
              simp [orphan, hlink] at this
            have ne1 : ∀ e ∈ (relinked t [] files contents), e.1 ≠ x :=
              relinked_ne hB.1.1 hx hB.1.2
                (by
                  rw [hmig _ t plainT]; exact hA)
                notS
            have ne2 : ∀ e ∈ (relinked t [] files contents), e.2 ≠ x := fun e he h =>
              notS
                (by
                  rw [← h]; exact (RLnamed e he).1)
            have unwritten : ∀ r ∈ (restored t [] files contents), r.1 ≠ x := by
              intro r hr h
              have hn := (restored_mem.mp hr).2.1
              rw [hmig _ t plainT] at hn
              obtain ⟨e, he, he'⟩ := List.mem_filterMap.mp (leastName_mem hn)
              have e2 : e.2 = r.1 := by
                split at he'
                · rename_i hb
                  exact beq_iff_eq.mp hb
                · cases he'
              rcases List.mem_append.mp he with he | he
              · have : t.any (·.2 == x) = true := List.any_eq_true.mpr ⟨e, he, by simp [e2, h]⟩
                rw [hA] at this
                cases this
              · exact ne2 e he (e2.trans h)
            have a2 : (relinked t [] files contents).any (·.2 == x) = false :=
              List.any_eq_false.mpr fun e he h => ne2 e he (by simpa using h)
            have a1 : (relinked t [] files contents).any (·.1 == x) = false :=
              List.any_eq_false.mpr fun e he h => ne1 e he (by simpa using h)
            unfold linked
            rw [carried_kept mem' key hrm unwritten, List.any_append, List.any_append, hA, a1, a2]
            simp [hB.1.1, hB.1.2, hB.2]
          · unfold linked
            rw [List.any_append, hA, Bool.true_or, Bool.true_or]
      have h1 :
        relinked (t ++ (relinked t [] files contents)) [] files'
            ((restored t [] files contents).foldl
              (fun C r =>
                (({ dir := "", name := r.1 ++ ".name" } : Migrate.File),
                    Os.Found.found (recordBytes r.2)) ::
                  C)
              contents) =
          [] :=
        relinked_nil (relinkable_nil K)
      have h3 :
        swept (t ++ (relinked t [] files contents)) [] [] files'
            ((restored t [] files contents).foldl
              (fun C r =>
                (({ dir := "", name := r.1 ++ ".name" } : Migrate.File),
                    Os.Found.found (recordBytes r.2)) ::
                  C)
              contents) =
          [] :=
        swept_nil K
      have h2 :
        restored (t ++ (relinked t [] files contents)) [] files'
            ((restored t [] files contents).foldl
              (fun C r =>
                (({ dir := "", name := r.1 ++ ".name" } : Migrate.File),
                    Os.Found.found (recordBytes r.2)) ::
                  C)
              contents) =
          [] := by
        refine restored_nil h1 (hmig _ _ plainRL) fun x hx => ?_
        obtain ⟨hx', hrm⟩ := ids' x hx
        have key := keyOf x hx'
        cases hn :
          leastName
            ((t ++ (relinked t [] files contents)).filterMap fun e =>
              if e.2 == x then some e.1 else none) with
        | none => rfl
        | some n =>
          rw [Option.bind_some]
          by_cases hw' :
            carriedIn files contents x ≠ .name n ∧ (carriedIn files contents x).unreadable = false
          · have hr : (x, n) ∈ (restored t [] files contents) :=
              restored_mem.mpr
                ⟨hx', by
                  rw [hmig _ t plainT]; exact hn, hw'.1, hw'.2⟩
            have same : ∀ r ∈ (restored t [] files contents), r.1 = x → r.2 = n := by
              intro r hr' h
              have := (restored_mem.mp hr').2.1
              rw [hmig _ t plainT, h, hn] at this
              exact (Option.some.inj this).symm
            have named : Target.Name.Usable n ∨ Target.Name.Valid n := by
              obtain ⟨e, he, he'⟩ := List.mem_filterMap.mp (leastName_mem hn)
              split at he'
              · cases he'
                exact namedRL e he
              · cases he'
            rw [carried_written mem' key hrm hr same named]
            simp
          · have unwritten : ∀ r ∈ (restored t [] files contents), r.1 ≠ x := by
              intro r hr' h
              obtain ⟨-, hn', hne, hu⟩ := restored_mem.mp hr'
              rw [hmig _ t plainT, h, hn] at hn'
              have hn'' := (Option.some.inj hn').symm
              rw [← h] at hw'
              rw [hn''] at hne
              exact hw' ⟨hne, hu⟩
            rw [carried_kept mem' key hrm unwritten]
            by_cases hc : carriedIn files contents x = .name n
            · simp [hc]
            · have hu : (carriedIn files contents x).unreadable = true := by
                cases h : (carriedIn files contents x).unreadable
                · exact absurd ⟨hc, h⟩ hw'
                · rfl
              simp [hu]
      rw [hafter, writesOf_ok hR h₂, h1, h2, h3]
      rfl

/-! ## Whole listings

A listing that reports no error holds every file its directory holds throughout it, as
`Os.Dir.Whole` says, so that a sweep or a prune of whole listings finds each record the top of the
state directory holds throughout them, and each entry the names directory holds throughout its
read (`listings_keep_names`). -/

/-- Each element a walk that can fail walked whole gave a value it returned. -/
theorem mapM_ok_of_mem {α β ε : Type} (g : α → Except ε β) :
    ∀ (l : List α) (xs : List β), l.mapM g = .ok xs → ∀ a ∈ l, ∃ x ∈ xs, g a = .ok x
  | [], _, _, _, ha => by cases ha
  | b :: l, xs, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hg : g b with
    | error e =>
      rw [hg] at h
      cases h
    | ok y =>
      cases hl : l.mapM g with
      | error e =>
        rw [hg, hl] at h
        cases h
      | ok ys =>
        rw [hg, hl] at h
        have h' : (Except.ok (y :: ys) : Except ε (List β)) = .ok xs := h
        cases h'
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨y, List.mem_cons_self, hg⟩
        · obtain ⟨x, hx, hgx⟩ := mapM_ok_of_mem g l ys hl a ha
          exact ⟨x, List.mem_cons_of_mem _ hx, hgx⟩

/-- **A whole listing lists its files**: each name the listing of a directory found is one of the
files the listings of the state directory found whole. -/
theorem mem_filesOf {dir n : String} {ns : List String} :
    ∀ (L : Listing) (fs : List Migrate.File),
      filesOf L = .ok fs →
        (dir, Os.Found.found ns) ∈ L → n ∈ ns → ({ dir := dir, name := n } : Migrate.File) ∈ fs
  | [], _, _, hm, _ => by cases hm
  | (d, found) :: rest, fs, h, hm, hn => by
    cases found with
    | missing =>
      rcases List.mem_cons.mp hm with he | hm
      · cases he
      · exact mem_filesOf rest fs h hm hn
    | found
      names =>
      have h' :
        (filesOf rest).map
            (fun files => names.map (fun n => ({ dir := d, name := n } : Migrate.File)) ++ files) =
          .ok fs :=
        h
      cases hr : filesOf rest with
      | error e =>
        rw [hr] at h'
        cases h'
      | ok fr =>
        rw [hr] at h'
        have hfs : names.map (fun n => ({ dir := d, name := n } : Migrate.File)) ++ fr = fs := by
          cases h'
          rfl
        subst hfs
        rcases List.mem_cons.mp hm with he | hm
        · cases he
          exact List.mem_append_left _ (List.mem_map_of_mem hn)
        · exact List.mem_append_right _ (mem_filesOf rest fr hr hm hn)
    | failed why => cases h

/-- **No listing of whole files failed**: the listings of the state directory found their files
whole only where none of them failed. -/
theorem filesOf_unfailed {dir why : String} :
    ∀ (L : Listing) (fs : List Migrate.File),
      filesOf L = .ok fs → (dir, Os.Found.failed why) ∈ L → False
  | [], _, _, hm => by cases hm
  | (d, found) :: rest, fs, h, hm => by
    cases found with
    | missing =>
      rcases List.mem_cons.mp hm with he | hm
      · cases he
      · exact filesOf_unfailed rest fs h hm
    | found
      names =>
      have h' :
        (filesOf rest).map
            (fun files => names.map (fun n => ({ dir := d, name := n } : Migrate.File)) ++ files) =
          .ok fs :=
        h
      cases hr : filesOf rest with
      | error e =>
        rw [hr] at h'
        cases h'
      | ok fr =>
        rcases List.mem_cons.mp hm with he | hm
        · cases he
        · exact filesOf_unfailed rest fr hr hm
    | failed w => cases h

/-- **Whole listings find what the top holds throughout them**: of a listing `Os.Dir.Whole`
constrains, the files the listings of the state directory found whole hold each file the top held
throughout them. -/
theorem listed_top {listed : List String → Os.Found (List String)} (whole : Os.Dir.Whole listed)
    {held : List (String × List String)} {top : List String} (htop : ("", top) ∈ held)
    {fs : List Migrate.File} (h : filesOf (listingOf listed held) = .ok fs) {n : String}
    (hn : n ∈ top) : ({ dir := "", name := n } : Migrate.File) ∈ fs := by
  have hm : ("", listed top) ∈ listingOf listed held :=
    List.mem_map_of_mem (f := fun d => (d.1, listed d.2)) htop
  cases hl : listed top with
  | missing =>
    have := (whole top).2 hl
    subst this
    cases hn
  | found ns =>
    rw [hl] at hm
    exact mem_filesOf _ fs h hm ((whole top).1 ns hl n hn)
  | failed why =>
    rw [hl] at hm
    exact (filesOf_unfailed _ fs h hm).elim

/-- **A whole read of a whole listing finds each entry the names directory holds throughout it**,
of a listing `Os.Dir.Whole` constrains, as the read of its bytes found. -/
theorem listed_entry {listed : List String → Os.Found (List String)} (whole : Os.Dir.Whole listed)
    {ns : List String} {bytes : String → Os.Found (List UInt8)} {file name : String}
    {b : List UInt8} {i : String} (hfile : file ∈ ns) (hname : entryName file = some name)
    (hbytes : bytes file = .found b) (hid : idOf b = some i) {t : Table}
    (hw : wholeOf entryName idOf (readOfListing listed ns bytes) = .ok t) : (name, i) ∈ t := by
  unfold readOfListing at hw
  cases hl : listed ns with
  | missing =>
    have := (whole ns).2 hl
    subst this
    cases hfile
  | found ls =>
    rw [hl] at hw
    have hw' :
      ((ls.map fun n => (n, bytes n)).mapM (entryOf entryName idOf)).map (·.filterMap id) = .ok t :=
      hw
    cases hm : (ls.map fun n => (n, bytes n)).mapM (entryOf entryName idOf) with
    | error e =>
      rw [hm] at hw'
      cases hw'
    | ok xs =>
      rw [hm] at hw'
      have ht : xs.filterMap id = t := by
        cases hw'
        rfl
      have hin : (file, bytes file) ∈ ls.map fun n => (n, bytes n) :=
        List.mem_map_of_mem (f := fun n => (n, bytes n)) ((whole ns).1 ls hl file hfile)
      obtain ⟨x, hx, hex⟩ := mapM_ok_of_mem _ _ _ hm _ hin
      have hent : entryOf entryName idOf (file, bytes file) = .ok (some (name, i)) := by
        simp only [entryOf, hname, hbytes, hid]
      rw [hent] at hex
      cases hex
      rw [← ht]
      exact List.mem_filterMap.mpr ⟨some (name, i), hx, rfl⟩
  | failed why =>
    rw [hl] at hw
    cases hw

/-- **A sweep keeps whole a session whose record the top holds**, its checkpoint, or its end record
where no read found it to be a dismissal; and the session is there. -/
theorem kept_of_record {files : List Migrate.File} {contents : Contents} {i : String}
    (h :
      ({ dir := "", name := i ++ ".ckpt" } : Migrate.File) ∈ files ∨
        ({ dir := "", name := i ++ ".end" } : Migrate.File) ∈ files ∧
          ∀ b,
            contents.lookup { dir := "", name := i ++ ".end" } = some (.found b) →
              Record.decode b ≠ some .dismissed) :
    there [] files i = true ∧ keptWhole files contents i = true := by
  have hthere : there [] files i = true := by
    rcases h with h | ⟨h, -⟩
    · simp [there, h]
    · simp [there, h]
  have hdis : dismissedOnly files contents i = false := by
    rcases h with h | ⟨-, h⟩
    · simp [dismissedOnly, h]
    · unfold dismissedOnly
      cases hl : contents.lookup { dir := "", name := i ++ ".end" } with
      | none => simp
      | some found =>
        cases found with
        | found
          b =>
          have hb : (Record.decode b == some .dismissed) = false := beq_eq_false_iff_ne.mpr (h b hl)
          simp only [hb, Bool.and_false]
        | missing => simp
        | failed w => simp
  refine ⟨hthere, ?_⟩
  unfold keptWhole
  rw [hthere, hdis]
  simp

/-- A session there for no live process is there for any. -/
theorem there_of_unheld {held : List String} {files : List Migrate.File} {i : String}
    (h : there [] files i = true) : there held files i = true := by
  unfold there at h ⊢
  rw [List.contains_nil, Bool.false_or] at h
  rw [Bool.or_assoc, h, Bool.or_true]

/-- A name leads to a session an entry leads to. -/
theorem linked_of_mem {t : Table} {carried : String → Carried} {name i : String}
    (h : (name, i) ∈ t) : linked t carried i = true := by
  have hany : t.any (·.2 == i) = true := List.any_eq_true.mpr ⟨(name, i), h, by simp⟩
  unfold linked
  rw [hany, Bool.true_or]

/-- **A sweep removes no file of a session a name leads to, or that it keeps whole.** -/
theorem swept_ne {t : Table} {held : List String} {files : List Migrate.File} {contents : Contents}
    {i : String}
    (h : linked t (carriedIn files contents) i = true ∨ keptWhole files contents i = true) :
    ∀ f ∈ swept t held [] files contents, Migrate.File.id f ≠ some i := by
  intro f hf hid
  have hp := (List.mem_filter.mp hf).2
  rw [hid, Option.any_some] at hp
  simp only [orphan, List.contains_nil, Bool.not_false, Bool.true_and, Bool.false_or] at hp
  rcases h with h | h
  · simp [h] at hp
  · cases hL : linked t (carriedIn files contents) i <;> simp [hL, h] at hp

/-- **A prune removes only entries whose session is not there.** -/
theorem pruned_gone {t : Table} {held : List String} {files : List Migrate.File}
    {e : String × String} (h : e ∈ t.removeAll (pruned t held files)) :
    there held files e.2 = false := by
  obtain ⟨he, hn⟩ := List.mem_filter.mp h
  cases ht : there held files e.2
  · rfl
  · have hp : e ∈ pruned t held files := List.mem_filter.mpr ⟨he, ht⟩
    rw [List.elem_iff.mpr hp] at hn
    simp at hn

/-- Each file a sweep removes is one `swept` says of whole reads. -/
theorem mem_sweepOf {read : Read} {held replaced : List String} {listing : Listing}
    {contents : Contents} {f : Migrate.File} (h : f ∈ sweepOf read held replaced listing contents) :
    ∃ t files,
      wholeOf entryName idOf read = .ok t ∧
        filesOf listing = .ok files ∧ f ∈ swept t held replaced files contents := by
  cases hw : wholeOf entryName idOf read with
  | error e => simp [sweepOf, hw, Except.toOption] at h
  | ok t =>
    cases hf : filesOf listing with
    | error e => simp [sweepOf, hw, hf, Except.toOption] at h
    | ok files =>
      refine ⟨t, files, rfl, rfl, ?_⟩
      simpa only [sweepOf, hw, hf, Except.toOption, Option.bind_some, Option.map_some,
        Option.getD_some] using h

/-- Each entry a prune removes is one `pruned` does not keep of whole reads. -/
theorem mem_pruneOf {read : Read} {held : List String} {listing : Listing} {e : String × String}
    (h : e ∈ pruneOf read held listing) :
    ∃ t files,
      wholeOf entryName idOf read = .ok t ∧
        filesOf listing = .ok files ∧ e ∈ t.removeAll (pruned t held files) := by
  cases hw : wholeOf entryName idOf read with
  | error e => simp [pruneOf, hw, Except.toOption] at h
  | ok t =>
    cases hf : filesOf listing with
    | error e => simp [pruneOf, hw, hf, Except.toOption] at h
    | ok files =>
      refine ⟨t, files, rfl, rfl, ?_⟩
      simpa only [pruneOf, hw, hf, Except.toOption, Option.bind_some, Option.map_some,
        Option.getD_some] using h

/-- Each entry a sweep's re-links place is one `relinked` says of whole reads. -/
theorem mem_relinksOf {read : Read} {replaced : List String} {listing : Listing}
    {contents : Contents} {e : String × String} (h : e ∈ relinksOf read replaced listing contents) :
    ∃ t files,
      wholeOf entryName idOf read = .ok t ∧
        filesOf listing = .ok files ∧ e ∈ relinked t replaced files contents := by
  cases hw : wholeOf entryName idOf read with
  | error e => simp [relinksOf, hw, Except.toOption] at h
  | ok t =>
    cases hf : filesOf listing with
    | error e => simp [relinksOf, hw, hf, Except.toOption] at h
    | ok files =>
      refine ⟨t, files, rfl, rfl, ?_⟩
      simpa only [relinksOf, hw, hf, Except.toOption, Option.bind_some, Option.map_some,
        Option.getD_some] using h

/-- **No session loses a file or its name to a listing that missed what its directory holds**, of
a listing `Os.Dir.Whole` constrains: a sweep removes no file and a prune no entry of a session whose
checkpoint, or whose end record no read found to be a dismissal, the top holds throughout; and a
sweep removes no file of a session an entry the names directory holds throughout leads to, and
re-links none to it. -/
theorem listings_keep_names {listed : List String → Os.Found (List String)}
    (whole : Os.Dir.Whole listed) : ListingsKeep names listed := by
  refine
    ⟨fun held ns bytes live contents top i htop hrec => ?_,
      fun held ns bytes live contents file name b i hfile hname hbytes hid => ?_⟩
  · have kept :
      ∀ files,
        filesOf (listingOf listed held) = .ok files →
          there [] files i = true ∧ keptWhole files contents i = true :=
      fun files hf =>
      kept_of_record
        (by
          rcases hrec with h | ⟨h, hd⟩
          · exact .inl (listed_top whole htop hf h)
          · exact .inr ⟨listed_top whole htop hf h, hd⟩)
    refine ⟨fun f hf hfi => ?_, fun e he hei => ?_⟩
    · obtain ⟨t, files, -, hfiles, hf⟩ := mem_sweepOf hf
      exact swept_ne (.inr (kept files hfiles).2) f hf hfi
    · obtain ⟨t, files, -, hfiles, he⟩ := mem_pruneOf he
      have hgone := pruned_gone he
      have hthere := there_of_unheld (held := live) (kept files hfiles).1
      rw [hei] at hgone
      exact absurd (hthere.symm.trans hgone) (by decide)
  · have hname' : entryName file = some name := hname
    have hid' : idOf b = some i := hid
    refine ⟨fun f hf hfi => ?_, fun e he hei => ?_⟩
    · obtain ⟨t, files, hw, -, hf⟩ := mem_sweepOf hf
      exact
        swept_ne (.inl (linked_of_mem (listed_entry whole hfile hname' hbytes hid' hw))) f hf hfi
    · obtain ⟨t, files, hw, -, he⟩ := mem_relinksOf he
      have horphan := (mem_relinkable.mp (relinked_named e he).1).2.1
      rw [hei] at horphan
      have hl : linked t (carriedIn files contents) i = true :=
        linked_of_mem (listed_entry whole hfile hname' hbytes hid' hw)
      simp [orphan, hl] at horphan

/-! ## Replaced sessions

A rename that replaces a session removes its end record first, so that wherever the rename stops,
the session either still has the name that led to it, or has no record a sweep sees
(`replaced_gone_names`). -/

/-- **What a sweep found of the name record of a session, of fewer files, lets a name lead to it
where what it found of all did.** -/
theorem linked_of_sub {t : Table} {left files : List Migrate.File} {contents : Contents}
    {x : String} (sub : left ⊆ files) (h : linked t (carriedIn files contents) x = true) :
    linked t (carriedIn left contents) x = true := by
  have hk :
    keeps (carriedIn files contents x) x = true → keeps (carriedIn left contents x) x = true := by
    intro hk
    by_cases hc : left.contains ({ dir := "", name := x ++ ".name" } : Migrate.File) = true
    · have hc' : files.contains ({ dir := "", name := x ++ ".name" } : Migrate.File) = true :=
        List.contains_iff_mem.mpr (sub (List.contains_iff_mem.mp hc))
      have e1 : carriedIn left contents x = carriedIn files contents x := by
        unfold carriedIn
        rw [ite_eq_left hc, ite_eq_left hc']
      rw [e1]
      exact hk
    · have e1 : carriedIn left contents x = .absent := by
        unfold carriedIn
        rw [ite_eq_right hc]
      rw [e1]
      rfl
  unfold linked at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with h | ⟨⟨hv, hkf⟩, hn⟩
  · exact .inl h
  · exact .inr ⟨⟨hv, hk hkf⟩, hn⟩

/-- The steps of a rename that replaces a session leave only files that were there. -/
theorem runAll_files_sub (old new i gone : String) :
    ∀ (steps : List Rename.Step) (state : Table × List Migrate.File),
      ∀ f ∈ (Rename.runAll old new i gone steps state).2, f ∈ state.2
  | [], _, _, hf => hf
  | s :: rest, state, f, hf => by
    have := runAll_files_sub old new i gone rest (Rename.Step.run old new i gone state s) f hf
    cases s with
    | forget => exact (List.mem_filter.mp this).1
    | unname => exact this
    | place => exact this
    | sweep => exact (List.mem_filter.mp this).1

/-- Once a rename that replaces a session removed its end record, none is left. -/
theorem runAll_forgot (old new i gone : String) (rest : List Rename.Step)
    (state : Table × List Migrate.File) :
    ∀ f ∈ (Rename.runAll old new i gone (.forget :: rest) state).2,
      f ≠ { dir := "", name := gone ++ ".end" } := by
  intro f hf
  have hs := runAll_files_sub old new i gone rest _ f hf
  exact bne_iff_ne.mp (List.mem_filter.mp hs).2

/-- **A session a rename replaced never comes back, wherever the rename stopped**: no sweep
re-links it, the files of the state directory keep none of it once every step ran, and the steps
move the entry as a rename does. -/
theorem replaced_gone_names : ReplacedGone names := by
  refine
    ⟨fun old new i gone t files left contents k hlinked hckpt hleft => ?_,
      fun old new i gone t files => ?_, fun old new i gone t files => rfl⟩
  · rw [List.all_eq_true]
    intro e he
    obtain ⟨-, horphan, hread, hkept⟩ := mem_relinkable.mp (relinked_named e he).1
    rw [bne_iff_ne]
    intro heq
    rw [heq] at horphan hread hkept
    cases k with
    | zero =>
      have sub : left ⊆ files := hleft
      have horphan' : orphan t (carriedIn left contents) [] gone = true := horphan
      simp [orphan, linked_of_sub sub hlinked] at horphan'
    | succ
      k =>
      have hsteps :
        names.replaces.take (k + 1) = .forget :: [Rename.Step.unname, .place, .sweep].take k := rfl
      rw [hsteps] at hleft
      have hend : ({ dir := "", name := gone ++ ".end" } : Migrate.File) ∉ left := fun h =>
        runAll_forgot old new i gone _ (t, files) _ (hleft h) rfl
      have hck : ({ dir := "", name := gone ++ ".ckpt" } : Migrate.File) ∉ left := fun h =>
        hckpt (runAll_files_sub old new i gone _ (t, files) _ (hleft h))
      have hthere : there [] left gone = false := by simp [there, hck, hend]
      unfold keptWhole at hkept
      rw [hread, hthere] at hkept
      simp at hkept
  · exact List.all_eq_true.mpr fun f hf => (List.mem_filter.mp hf).2

end Linger.Session.Names
