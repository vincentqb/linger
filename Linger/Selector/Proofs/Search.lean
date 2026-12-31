module

public import Linger.Selector.CoreSpec
public import Leeway.Solution
import Leeway.Solution.Text

public section

namespace Linger.Selector.Picker

open Leeway (Hit Letter Near Typos letters newline space)

private theorem typos_self : ∀ q : List Letter, Typos space q q 0
  | [] => .none
  | letter :: q => .same letter (typos_self q)

private theorem typos_plain {q s : List Letter} {n : Nat} (typos : Typos space q s n) :
    n = 0 → space ∉ q → s = q := by
  induction typos with
  | none => exact fun _ _ => rfl
  | same letter _ ih =>
    intro zero plain
    rw [ih zero fun inside => plain (List.mem_cons_of_mem _ inside)]
  | gap any _ ih => exact fun _ plain => absurd List.mem_cons_self plain
  | extra
  | missing
  | wrong
  | swapped => exact fun zero => absurd zero (Nat.succ_ne_zero _)

private theorem typos_front {q s : List Letter} {n : Nat} (typos : Typos space q s n) :
    n = 0 →
      ∀ front rest,
        q = front ++ rest → ∃ kept left, s = kept ++ left ∧ Typos space front kept 0 := by
  induction typos with
  | none =>
    intro _ front rest split
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp split.symm
    exact ⟨[], [], rfl, .none⟩
  | @same letter q s n _ ih =>
    intro zero front rest split
    cases front with
    | nil => exact ⟨[], letter :: s, rfl, .none⟩
    | cons first front =>
      obtain ⟨rfl, parts⟩ := List.cons.inj split
      obtain ⟨kept, left, rfl, typos⟩ := ih zero front rest parts
      exact ⟨letter :: kept, left, rfl, .same letter typos⟩
  | @gap any q s n _ ih =>
    intro zero front rest split
    cases front with
    | nil => exact ⟨[], any ++ s, rfl, .none⟩
    | cons first front =>
      obtain ⟨rfl, parts⟩ := List.cons.inj split
      obtain ⟨kept, left, rfl, typos⟩ := ih zero front rest parts
      exact ⟨any ++ kept, left, by simp, .gap any typos⟩
  | extra
  | missing
  | wrong
  | swapped => exact fun zero => absurd zero (Nat.succ_ne_zero _)

private theorem first_byte (c : Char) (byte : UInt8)
    (first : byte ∈ ((String.utf8EncodeChar c).map UInt8.toAsciiLower).head?) :
    Leeway.follows byte = false := by
  have plain : ∀ byte : UInt8, byte.IsUTF8FirstByte → Leeway.follows byte.toAsciiLower = false := by
    decide
  have bound : 0 < (String.utf8EncodeChar c).length := by simp [c.utf8Size_pos]
  rw [List.head?_eq_getElem?, List.getElem?_map, List.getElem?_eq_getElem bound] at first
  obtain rfl := Option.some.inj first
  exact plain _ UInt8.isUTF8FirstByte_getElem_zero_utf8EncodeChar

private theorem letters_push (query : String) (c : Char) :
    letters (query.push c).toUTF8 =
      letters query.toUTF8 ++ Leeway.cut ((String.utf8EncodeChar c).map UInt8.toAsciiLower) := by
  have bytes :
    (query.push c).toUTF8.data.toList = query.toUTF8.data.toList ++ String.utf8EncodeChar c := by
    simp [List.utf8Encode_singleton]
  rw [Leeway.letters_eq, bytes, List.map_append, Leeway.cut_append, ← Leeway.letters_eq]
  intro byte _ next first
  have := first_byte c next first
  simp_all [Leeway.joins, Leeway.follows]

theorem found_near {query text : String} {hit : Hit}
    (first : found (Leeway.search · ·) query text = some hit) :
    hit ∈ Leeway.search query.toUTF8 text.toUTF8 ∧ Near query.toUTF8 text.toUTF8 hit :=
  have listed := Array.mem_of_getElem? first
  ⟨listed, Leeway.search_sound _ _ _ hit listed⟩

theorem found_of_near {query text : String} {other : Hit}
    (near : Near query.toUTF8 text.toUTF8 other)
    (within : other.typos ≤ (letters query.toUTF8).countP (· != space) / 4) :
    ∃ hit, found (Leeway.search · ·) query text = some hit ∧ hit.typos ≤ other.typos := by
  obtain ⟨_, listed, -⟩ := Leeway.search_complete _ _ _ other near within
  have first :
    found (Leeway.search · ·) query text =
      some ((Leeway.search query.toUTF8 text.toUTF8)[0]'(Array.size_pos_of_mem listed)) :=
    Array.getElem?_eq_getElem _
  exact ⟨_, first, Leeway.search_nearest _ _ _ other near _ (found_near first).1⟩

theorem found_empty {text : String} {hit : Hit}
    (first : found (Leeway.search · ·) "" text = some hit) : hit.stop = hit.start := by
  obtain ⟨listed, _, within, _, -, -, -, -, stop, typos⟩ := found_near first
  have zero : hit.typos = 0 := Nat.le_zero.mp (Leeway.search_within _ _ _ hit listed)
  obtain rfl : within = [] := typos_plain typos zero List.not_mem_nil
  exact stop

theorem holds_iff (query text : String) :
    holds (Leeway.search · ·) query text = true ↔
      ∃ hit, Near query.toUTF8 text.toUTF8 hit ∧ hit.typos = 0 := by
  unfold holds
  constructor
  · intro held
    obtain ⟨hit, first, zero⟩ := (Option.any_eq_true _ _).mp held
    exact ⟨hit, (found_near first).2, by simpa using zero⟩
  · rintro ⟨other, near, zero⟩
    obtain ⟨hit, first, least⟩ := found_of_near near (by omega)
    rw [first]
    simpa using Nat.le_zero.mp (zero ▸ least)

theorem holds_push (query text : String) (c : Char)
    (held : holds (Leeway.search · ·) (query.push c) text = true) :
    holds (Leeway.search · ·) query text = true := by
  rw [holds_iff] at held ⊢
  obtain ⟨hit, ⟨before, within, after, split, single, line, start, stop, typos⟩, zero⟩ := held
  rw [letters_push] at typos
  obtain ⟨kept, left, rfl, front⟩ := typos_front typos zero _ _ rfl
  exact
    ⟨⟨hit.line, hit.start, hit.start + kept.flatten.length, 0⟩,
      ⟨before, kept, left ++ after, by simpa using split, fun inside => single (by simp [inside]),
        line, start, rfl, front⟩,
      rfl⟩

theorem holds_letters {query text : String} (plain : space ∉ letters query.toUTF8)
    (held : holds (Leeway.search · ·) query text = true) :
    ∀ letter ∈ letters query.toUTF8, letter ∈ letters text.toUTF8 := by
  obtain ⟨hit, ⟨before, within, after, split, -, -, -, -, typos⟩, zero⟩ :=
    (holds_iff query text).mp held
  obtain rfl := typos_plain typos zero plain
  intro letter inside
  rw [split]
  exact List.mem_append_left _ (List.mem_append_right _ inside)

@[expose]
def seen : Search := fun query text =>
  if (letters query).contains space || (letters text).contains newline then Leeway.search query text
  else
    match
      (List.range ((letters text).length + 1)).find? fun i =>
        (letters query).isPrefixOf ((letters text).drop i) with
    | some i =>
      #[⟨0, ((letters text).take i).flatten.length,
          ((letters text).take i).flatten.length + (letters query).flatten.length, 0⟩]
    | none => Leeway.search query text

theorem search_seen (query text : ByteArray) :
    (Leeway.search query text)[0]? = (seen query text)[0]? := by
  unfold seen
  split
  · rfl
  · rename_i plain
    simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at plain
    split
    · rename_i i first
      obtain ⟨starts, -, least⟩ := List.find?_range_eq_some.mp first
      obtain ⟨rest, cut⟩ := List.isPrefixOf_iff_prefix.mp starts
      have whole : letters text = (letters text).take i ++ letters query ++ rest := by
        rw [List.append_assoc, cut, List.take_append_drop]
      have near :
        Near query text
          ⟨0, ((letters text).take i).flatten.length,
            ((letters text).take i).flatten.length + (letters query).flatten.length, 0⟩ :=
        ⟨(letters text).take i, letters query, rest, whole, fun inside =>
          plain.2
            (by
              rw [whole]; simp [inside]),
          (List.count_eq_zero.mpr fun inside => plain.2 (List.mem_of_mem_take inside)).symm, rfl,
          rfl, typos_self _⟩
      obtain ⟨_, listed, -⟩ := Leeway.search_complete query text _ _ near (Nat.zero_le _)
      rw [Array.getElem?_eq_getElem (Array.size_pos_of_mem listed)]
      have listed := Array.getElem_mem (Array.size_pos_of_mem listed)
      generalize (Leeway.search query text)[0]'_ = hit at listed ⊢
      obtain ⟨before, within, after, split, -, line, start, stop, typos⟩ :=
        Leeway.search_sound _ _ _ hit listed
      have zero : hit.typos = 0 := Nat.le_zero.mp (Leeway.search_nearest _ _ _ _ near hit listed)
      obtain rfl := typos_plain typos zero plain.1
      have top : hit.line = 0 := by
        rw [line, List.count_eq_zero]
        exact fun inside =>
          plain.2
            (by
              rw [split]; simp [inside])
      have early :=
        Leeway.search_earliest _ _ _ _ near hit listed top zero
          (by
            simp only [stop]; omega)
      have late : i ≤ before.length := by
        refine Nat.le_of_not_lt fun past => ?_
        have missed := least before.length past
        rw [split, List.append_assoc, List.drop_left,
          List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)] at missed
        cases missed
      have short : ((letters text).take i).flatten.length ≤ before.flatten.length := by
        rw [split, List.append_assoc, List.take_append_of_le_length late]
        have parts := congrArg (·.flatten.length) (List.take_append_drop i before)
        simp only [List.flatten_append, List.length_append] at parts
        omega
      obtain ⟨_, _, _, _⟩ := hit
      simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq,
        Hit.mk.injEq] at *
      omega
    · rfl

theorem found_seen : found (Leeway.search · ·) = found seen := by
  funext query text
  exact search_seen _ _

theorem holds_seen : holds (Leeway.search · ·) = holds seen := by
  unfold holds
  rw [found_seen]

theorem whole_seen : whole (Leeway.search · ·) = whole seen := by
  unfold whole
  rw [found_seen]

theorem rank_seen : rank (Leeway.search · ·) = rank seen := by
  unfold rank
  rw [holds_seen, whole_seen, found_seen]

theorem ranked_seen : ranked (Leeway.search · ·) = ranked seen := by
  unfold ranked
  rw [rank_seen]

theorem matching_seen : matching (Leeway.search · ·) = matching seen := by
  unfold matching
  rw [ranked_seen]

theorem rows_seen : rows (Leeway.search · ·) = rows seen := by
  unfold rows nearest
  rw [matching_seen, ranked_seen, rank_seen]

theorem itemMarked_seen : itemMarked (Leeway.search · ·) = itemMarked seen := by
  funext query drawn item i
  cases item with
  | existing => simp only [itemMarked, found_seen]
  | create => rfl

theorem lines_seen (S : Linger.Display.Statuses) (L : Linger.Display.Listings)
    (row : Snapshot → String → List (String × String)) :
    lines S L row (Leeway.search · ·) = lines S L row seen := by
  unfold lines
  rw [rows_seen, matching_seen, itemMarked_seen]

private theorem ranked_length (ranks : String → Option Nat) (targets : List String) :
    ((List.range 4).flatMap fun r => targets.filter (ranks · == some r)).length =
      targets.countP fun target => (ranks target).any (· < 4) := by
  have four : List.range 4 = [0, 1, 2, 3] := rfl
  simp only [four, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    ← List.countP_eq_length_filter]
  induction targets with
  | nil => rfl
  | cons target rest ih =>
    simp only [List.countP_cons]
    cases ranks target with
    | none => simpa using ih
    | some r =>
      match r with
      | 0 | 1 | 2 | 3 =>
        simp at ih ⊢; omega
      | r + 4 => simpa [show ¬r + 4 < 4 by omega] using ih

private theorem rank_holds (search : Search) (s : State) (target : String) :
    (rank search s target).any (· < 4) =
      (holds search s.query target ||
        holds search s.query s!"{target}  {(s.descriptions.lookup target).getD ""}") := by
  unfold rank
  cases held : holds search s.query target with
  | true =>
    rw [ite_eq_left rfl]
    cases target == s.query <;> cases whole search s.query target <;> rfl
  | false =>
    unfold holds
    cases found search s.query s!"{target}  {(s.descriptions.lookup target).getD ""}" with
    | none => rfl
    | some hit =>
      show decide (hit.typos + 3 < 4) = (hit.typos == 0)
      rw [Bool.eq_iff_iff]
      simp
      omega

theorem matching_push (s : State) (c : Char) :
    (matching (Leeway.search · ·) { s with query := s.query.push c }).length ≤
      (matching (Leeway.search · ·) s).length := by
  unfold matching
  have counted (s : State) := ranked_length (rank (Leeway.search · ·) s) s.candidates
  unfold ranked
  rw [counted, counted]
  refine List.countP_mono_left fun target _ held => ?_
  rw [rank_holds, Bool.or_eq_true] at held ⊢
  exact held.imp (holds_push _ _ c) (holds_push _ _ c)

end Linger.Selector.Picker
