module

public import Linger.Selector.CoreCode.Picker
public import Linger.Display.CoreCode.Listing
public import Linger.Target.CoreCode.Remote
import all Linger.Selector.CoreCode.Picker
import all Linger.Display.CoreCode.Listing
import all Linger.Target.CoreCode.Remote
import Linger.Display.Proofs.Record
import ExactJSON.Lawful
import ExactJSON.Printable
import ExactJSON.Solution.FramingLaws
import ExactJSON.Solution.TypedLaws

/-! # The chooser reads what `ls --porcelain` prints

A listing's records (`Listing.records`), printed as `ls --porcelain` prints them, their JSON Lines
(`Listing.porcelain`, each record's canonical text and a line feed), read back as the chooser reads
a listing (`parseSnapshot`, `ExactJSON.ByteReader.lines`), give each record back under its name, as
a row holds its fields (`Record.fields`), the targets in their order, when each record's name is a
valid target no other record has. -/

public section

namespace Linger.Selector.Picker

open Linger.Display.Listing
open ExactJSON (toValue)

private theorem ten_mem_utf8EncodeChar {c : Char} (h : (10 : UInt8) ∈ String.utf8EncodeChar c) :
    c = '\n' := by
  have key : ∀ n : Nat, (10 : UInt8) = UInt8.ofNat n → n % 256 = 10 := by
    intro n hn
    have := congrArg UInt8.toNat hn
    simp [UInt8.toNat_ofNat] at this
    omega
  unfold String.utf8EncodeChar at h
  simp only at h
  by_cases h1 : c.val.toNat ≤ 127
  · rw [ite_eq_left h1] at h
    have h10 := key _ (List.mem_singleton.mp h)
    apply Char.ext
    apply UInt32.toNat_inj.mp
    show c.val.toNat = 10
    omega
  · rw [ite_eq_right h1] at h
    by_cases h2 : c.val.toNat ≤ 2047
    · rw [ite_eq_left h2] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> (have := key _ h; omega)
    · rw [ite_eq_right h2] at h
      by_cases h3 : c.val.toNat ≤ 65535
      · rw [ite_eq_left h3] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> (have := key _ h; omega)
      · rw [ite_eq_right h3] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> (have := key _ h; omega)

private theorem bytes_no_lf {s : String} (h : '\n' ∉ s.toList) :
    (10 : UInt8) ∉ s.toByteArray.data.toList := by
  intro h10
  rw [← String.ofList_toList (s := s), String.toByteArray_ofList] at h10
  simp only [List.utf8Encode, List.toList_toArray] at h10
  obtain ⟨c, hc, h10⟩ := List.mem_flatMap.mp h10
  exact h (ten_mem_utf8EncodeChar h10 ▸ hc)

private theorem utf8_lines (l : List String) :
    (String.join (l.map (· ++ "\n"))).toByteArray.data.toList =
      ((l.map fun s => s.toByteArray.data.toList).map (· ++ [10])).flatten := by
  induction l with
  | nil => simp
  | cons s l
    ih =>
    simp only [List.map_cons, String.join_cons, String.toByteArray_append,
      ByteArray.toList_data_append, ih, List.flatten_cons, List.append_assoc]
    rfl

private theorem splitOn_lines :
    ∀ ls : List (List UInt8),
      (∀ l ∈ ls, (10 : UInt8) ∉ l) → (ls.map (· ++ [10])).flatten.splitOn 10 = ls ++ [[]]
  | [], _ => by simp
  | l :: ls, h => by
    rw [List.map_cons, List.flatten_cons, List.append_assoc, List.singleton_append,
      List.splitOn_append_cons_self_of_not_mem (h l List.mem_cons_self),
      splitOn_lines ls fun l' member => h l' (List.mem_cons_of_mem _ member)]
    rfl

private theorem readEachLine_lines {ε β : Type} (f : ByteArray → Except ε β) (texts : List String)
    (h : ∀ t ∈ texts, '\n' ∉ t.toList) :
    ExactJSON.readEachLine f (String.join (texts.map (· ++ "\n"))).toUTF8 =
      (texts.map fun t => (f t.toUTF8).mapError ExactJSON.FrameError.refused).toArray := by
  unfold ExactJSON.readEachLine
  simp only [String.toUTF8_eq_toByteArray]
  rw [utf8_lines,
    splitOn_lines _ fun l member => by
      obtain ⟨t, inTexts, rfl⟩ := List.mem_map.mp member
      exact bytes_no_lf (h t inTexts)]
  simp [List.map_map, Function.comp_def]

private theorem mapM_ok {ε α : Type} :
    ∀ l : List α, (l.map (Except.ok : α → Except ε α)).mapM id = .ok l
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.mapM_cons, mapM_ok l]
    rfl

/-- **A listing's JSON Lines read back as its records**, each as a row holds its fields. -/
theorem listingRows_porcelain (rows : List (List (String × String))) :
    listingRows (porcelain rows) = .ok ((records rows).map Record.fields) := by
  unfold listingRows porcelain
  rw [jsonLines_eq, ExactJSON.lines_stream]
  have texts :
    String.join ((records rows).map fun record => ExactJSON.write (toValue record) ++ "\n") =
      String.join
        (((records rows).map fun record => ExactJSON.write (toValue record)).map (· ++ "\n")) := by
    simp [List.map_map, Function.comp_def]
  have each :
    ∀ record : Record,
      ((ExactJSON.Value.reader Linger.Display.Listing.depth).decode.run
              (ExactJSON.write (toValue record)).toUTF8).mapError
          ExactJSON.FrameError.refused =
        (.ok record : Except (ExactJSON.FrameError ExactJSON.DecodeError) Record) := by
    intro record
    rw [← ExactJSON.Value.render_eq_write, ExactJSON.decode_render record (depth_toValue_le record)]
    rfl
  rw [texts,
    readEachLine_lines _ _ fun t member newline => by
      obtain ⟨record, -, rfl⟩ := List.mem_map.mp member
      exact absurd (ExactJSON.write_no_control (toValue record) '\n' newline) (by decide)]
  simp only [List.map_map, Function.comp_def, each]
  rw [List.mapM_toArray, mapM_ok]
  rfl

/-- No name is not a valid target. -/
theorem targetValid_empty : Linger.Target.Remote.targetValid "" = false := by decide

/-- A record whose key is a valid target names it, as a row holds its fields. -/
theorem lookup_name {record : Record} (valid : Linger.Target.Remote.targetValid record.key = true) :
    record.fields.lookup "name" = some record.key :=
  name_field record fun empty => by
    rw [empty, targetValid_empty] at valid; cases valid

/-- **Records whose keys are valid targets, none repeated, read as their keys, in order.** -/
theorem targets_records :
    ∀ (rs : List Record) (seen : List String),
      (∀ r ∈ rs, Linger.Target.Remote.targetValid r.key = true) →
        (rs.map Record.key).Nodup →
        (∀ r ∈ rs, r.key ∉ seen) → targets seen (rs.map Record.fields) = .ok (rs.map Record.key)
  | [], _, _, _, _ => rfl
  | record :: rest, seen, valid, distinct, fresh => by
    have valid' := valid record (by simp)
    have named := lookup_name valid'
    have notSeen : seen.contains record.key = false := by simpa using fresh record (by simp)
    simp only [List.map_cons, targets, named, valid', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      notSeen]
    rw [targets_records rest (record.key :: seen) (fun r member => valid r (by simp [member]))
        (List.nodup_cons.mp distinct).2]
    · rfl
    · intro r member inSeen
      simp only [List.mem_cons] at inSeen
      rcases inSeen with same | inSeen
      · exact (List.nodup_cons.mp distinct).1 (same ▸ List.mem_map.mpr ⟨r, member, rfl⟩)
      · exact fresh r (by simp [member]) inSeen

/-- **The row a target reads is the one record that names it**, as a row holds its fields. -/
theorem find_record :
    ∀ (rs : List Record),
      (∀ r ∈ rs, Linger.Target.Remote.targetValid r.key = true) →
        (rs.map Record.key).Nodup →
        ∀ record ∈ rs,
          (rs.map Record.fields).find? (fun r => r.lookup "name" == some record.key) =
            some record.fields
  | [], _, _, _, member => by simp at member
  | first :: rest, valid, distinct, record, member => by
    by_cases same : record = first
    · subst same
      simp [lookup_name (valid record (by simp))]
    · have inRest : record ∈ rest := by simpa [same] using member
      have firstNamed := lookup_name (valid first (by simp))
      have differ : first.key ≠ record.key := fun keys =>
        (List.nodup_cons.mp distinct).1 (keys ▸ List.mem_map.mpr ⟨record, inRest, rfl⟩)
      have notFirst : (some first.key == some record.key) = false := by simpa using differ
      simp only [List.map_cons, List.find?_cons, firstNamed, notFirst]
      exact
        find_record rest (fun r m => valid r (by simp [m])) (List.nodup_cons.mp distinct).2 record
          inRest

/-- **What `ls --porcelain` prints reads back** as its records, each under its name, as a row
holds its fields, the targets in their order. -/
theorem porcelain_read (rows : List (List (String × String)))
    (named : ∀ record ∈ records rows, Linger.Target.Remote.targetValid record.key = true)
    (distinct : ((records rows).map Record.key).Nodup) :
    ∃ snapshot,
      parseSnapshot (porcelain rows) = .ok snapshot ∧
        snapshot.candidates = (records rows).map Record.key ∧
        ∀ record ∈ records rows, rowOf snapshot record.key = record.fields := by
  refine
    ⟨{ candidates := (records rows).map Record.key, records := (records rows).map Record.fields },
      ?_, rfl, ?_⟩
  · unfold parseSnapshot
    rw [listingRows_porcelain]
    simp only [bind, Except.bind]
    rw [targets_records _ [] named distinct (by simp)]
    rfl
  · intro record member
    simp only [rowOf, find_record _ named distinct record member, Option.getD_some]

end Linger.Selector.Picker
