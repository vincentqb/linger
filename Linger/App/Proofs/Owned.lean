module

import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Record
import all Linger.Session.Proofs.Session
public import Linger.App.CoreSpec.Commands
import Std.Data.DTreeMap.Internal.Operations

/-! # A listing's program fields are readings of what the program owns

Of the fields `info` reports, those the field table gives the program are the title, the
notification's text, the last command's ending and the foreground, each read from what the session
keeps of its program (`Session.Owned`) alone; the boot metadata of a session holds none of them,
and the record's fields, a description and an import's provenance, are linger's: past the metadata,
`info` reports under the record's own keys those fields alone, and under the keys of the program's
texts those texts as what the program owns gives them (`Session.Owned.texts`). -/

namespace Linger.App.Fields

open Linger.Session

/-- The program's fields a listing reports of a session whose program owns `o`, in the order
`info` reports them. -/
def programFields (o : Owned) : List (String × String) :=
  titleFields o.title ++ noticeFields o.notice ++ finishedFields o.commands.finished ++
    (match o.observed with
    | some obs =>
      (match obs.foreground with
        | some fg =>
          [("fg", String.intercalate " " fg.argv), ("fgpid", toString fg.pid), ("fgdir", fg.dir)]
        | none => []) ++
        match obs.echo with
        | some echo => [("echo", toString echo)]
        | none => []
    | none => []) ++
    notifiedFields o.ready o.status

/-- A record's own field is no program's. -/
theorem owns_recordField (key : String) (h : recordField key = true) :
    owns table .program key = false := by
  cases hk : owns table .program key
  · rfl
  · simp [owns, table] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [recordField] at h

/-- How a session ended is no program's field. -/
theorem endingFields_programs (e : Ending) :
    (endingFields e).filter (fun kv => owns table .program kv.1) = [] := by
  cases e with
  | program o => cases o <;> simp [endingFields, outcomeFields, owns, table]
  | saved n => simp [endingFields, owns, table]
  | dismissed => rfl

/-- The present `info` reports gives the program the foreground alone. -/
theorem presentFields_programs (observed : Option Observation) (lastOutMs : Option Nat) :
    (presentFields observed lastOutMs).filter (fun kv => owns table .program kv.1) =
      match observed with
      | some obs =>
        (match obs.foreground with
          | some fg =>
            [("fg", String.intercalate " " fg.argv), ("fgpid", toString fg.pid), ("fgdir", fg.dir)]
          | none => []) ++
          match obs.echo with
          | some echo => [("echo", toString echo)]
          | none => []
      | none => [] := by
  cases observed with
  | none => rfl
  | some o =>
    cases lastOutMs <;> cases hl : o.login <;> cases hf : o.foreground <;> cases he : o.echo <;>
      simp [presentFields, hl, hf, he, owns, table]

/-- The program's fields `info` reports, of a session whose boot metadata holds none, are readings
of what its program owns. -/
theorem infoFields_programs (s : State) (kept : ∀ kv ∈ s.metaKv, owns table .program kv.1 = false) :
    (infoFields s).filter (fun kv => owns table .program kv.1) = programFields s.owned := by
  have hmeta : s.metaKv.filter (fun kv => owns table .program kv.1) = [] :=
    List.filter_eq_nil_iff.mpr fun kv hkv => by simp [kept kv hkv]
  have hfields :
    (s.fields.filter (recordField ·.1)).filter (fun kv => owns table .program kv.1) = [] :=
    List.filter_eq_nil_iff.mpr fun kv hkv => by
      simp only [List.mem_filter] at hkv
      simp [owns_recordField kv.1 hkv.2]
  have htitle (t : String) :
    (titleFields t).filter (fun kv => owns table .program kv.1) = titleFields t := by
    unfold titleFields
    split <;> simp [owns, table]
  have hnotice (n : Option (List UInt8)) :
    (noticeFields n).filter (fun kv => owns table .program kv.1) = noticeFields n := by
    unfold noticeFields
    split
    · split <;> simp [owns, table]
    · rfl
  have hfinished (f : Option Finished) :
    (finishedFields f).filter (fun kv => owns table .program kv.1) = finishedFields f := by
    cases f with
    | none => rfl
    | some f =>
      cases h1 : cmdlineText f.cmdline <;> cases h2 : f.status <;>
        simp [finishedFields, h1, h2, owns, table]
  have hnotified (ready : Bool) (status : Option (List UInt8)) :
    (notifiedFields ready status).filter (fun kv => owns table .program kv.1) =
      notifiedFields ready status := by
    unfold notifiedFields
    split
    · split <;> simp [owns, table]
    · simp [owns, table]
  have htold : s.told.fields.filter (fun kv => owns table .program kv.1) = [] := by
    cases hl : s.told.landed <;> simp [Saves.fields, hl, owns, table]
  cases he : StateRec.ended s with
  | none =>
    simp only [infoFields, he, List.filter_append, hmeta, hfields, htold, htitle, hnotice,
      hfinished, hnotified, presentFields_programs, programFields, State.owned]
    simp [owns, table]
  | some
    e =>
    simp only [infoFields, he, List.filter_append, hmeta, hfields, htold, htitle, hnotice,
      hfinished, hnotified, presentFields_programs, programFields, State.owned,
      endingFields_programs]
    simp [owns, table]

/-- A session the daemon booted keeps its boot metadata through every trace. -/
theorem trace_metaKv (s : State) (evs : List Event) : (trace step s evs).1.metaKv = s.metaKv := by
  induction evs generalizing s with
  | nil => rfl
  | cons ev evs ih =>
    simp only [trace]
    rw [ih, step_metaKv]

/-- Of a list filtered to the record's own fields, a key of the record's own reads as in the
list. -/
theorem lookup_filter_recordField (l : List (String × String)) {key : String}
    (own : recordField key = true) : (l.filter (recordField ·.1)).lookup key = l.lookup key := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    obtain ⟨k, v⟩ := kv
    by_cases same : k = key
    · subst same
      simp [List.lookup, own]
    · have other : (key == k) = false := beq_eq_false_iff_ne.mpr fun e => same e.symm
      by_cases kept : recordField k = true
      · simp only [List.filter, kept, List.lookup_cons, other, ih]
      · simp only [Bool.not_eq_true] at kept
        simp only [List.filter, kept, List.lookup_cons, other, ih]

/-- The entries `info` reports under the record's own keys are the boot metadata's and then the
record's fields: what linger tells and what the program owns holds none. -/
theorem infoFields_records (s : State) :
    (infoFields s).filter (recordField ·.1) =
      s.metaKv.filter (recordField ·.1) ++ s.fields.filter (recordField ·.1) := by
  have htitle (t : String) : (titleFields t).filter (recordField ·.1) = [] := by
    unfold titleFields
    split <;> simp [recordField]
  have hnotice (n : Option (List UInt8)) : (noticeFields n).filter (recordField ·.1) = [] := by
    unfold noticeFields
    split
    · split <;> simp [recordField]
    · rfl
  have hfinished (f : Option Finished) : (finishedFields f).filter (recordField ·.1) = [] := by
    cases f with
    | none => rfl
    | some f =>
      cases h1 : cmdlineText f.cmdline <;> cases h2 : f.status <;>
        simp [finishedFields, h1, h2, recordField]
  have hpresent (o : Option Observation) (l : Option Nat) :
    (presentFields o l).filter (recordField ·.1) = [] := by
    cases o with
    | none => cases l <;> simp [presentFields, recordField]
    | some o =>
      cases l <;> cases hl : o.login <;> cases hf : o.foreground <;> cases he : o.echo <;>
        simp [presentFields, hl, hf, he, recordField]
  have hnotified (ready : Bool) (status : Option (List UInt8)) :
    (notifiedFields ready status).filter (recordField ·.1) = [] := by
    unfold notifiedFields
    split
    · split <;> simp [recordField]
    · simp [recordField]
  have hending (e : Ending) : (endingFields e).filter (recordField ·.1) = [] := by
    cases e with
    | program o => cases o <;> simp [endingFields, outcomeFields, recordField]
    | saved n => simp [endingFields, recordField]
    | dismissed => rfl
  have hfields :
    (s.fields.filter (recordField ·.1)).filter (recordField ·.1) =
      s.fields.filter (recordField ·.1) := by
    rw [List.filter_filter]
    simp only [Bool.and_self]
  have htold : s.told.fields.filter (recordField ·.1) = [] := by
    cases hl : s.told.landed <;> simp [Saves.fields, hl, recordField]
  cases he : StateRec.ended s with
  | none =>
    simp only [infoFields, he, List.filter_append, htitle, hnotice, hfinished, hpresent, hnotified,
      hfields, htold]
    simp [recordField]
  | some
    e =>
    simp only [infoFields, he, List.filter_append, htitle, hnotice, hfinished, hpresent, hnotified,
      hfields, hending, htold]
    simp [recordField]

/-- **The record's own entries are its own fields**: after the boot metadata, the entries `info`
reports under the record's own keys are the session's fields of its record. -/
theorem infoFields_own (s : State) :
    ∃ rest,
      infoFields s = s.metaKv ++ rest ∧
        rest.filter (recordField ·.1) = s.fields.filter (recordField ·.1) := by
  obtain ⟨rest, info⟩ := infoFields_metaKv s
  refine ⟨_, info, ?_⟩
  have records := infoFields_records s
  rw [info, List.filter_append] at records
  exact List.append_cancel_left records

/-- No key of the program's texts is one of the record's own fields. -/
theorem recordField_textKey {key : String} (text : Owned.textKeys.contains key = true) :
    recordField key = false := by
  simp only [Owned.textKeys, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at text
  rcases text with same | same | same | same <;> subst same <;> simp [recordField]

/-- The entries `info` reports under the keys of the program's texts are the boot metadata's and
then those texts as what the program owns gives them (`Owned.texts`). -/
theorem infoFields_texts_filter (s : State) :
    (infoFields s).filter (fun kv => Owned.textKeys.contains kv.1) =
      s.metaKv.filter (fun kv => Owned.textKeys.contains kv.1) ++ (State.owned s).texts := by
  have htitle (t : String) :
    (titleFields t).filter (fun kv => Owned.textKeys.contains kv.1) = titleFields t := by
    unfold titleFields
    split <;> simp [Owned.textKeys]
  have hnotice (n : Option (List UInt8)) :
    (noticeFields n).filter (fun kv => Owned.textKeys.contains kv.1) = noticeFields n := by
    unfold noticeFields
    split
    · split <;> simp [Owned.textKeys]
    · rfl
  have hfinished (f : Option Finished) :
    (finishedFields f).filter (fun kv => Owned.textKeys.contains kv.1) =
      ((f.bind fun f => cmdlineText f.cmdline).map (("lastcmd", ·))).toList := by
    cases f with
    | none => rfl
    | some f =>
      cases h1 : cmdlineText f.cmdline <;> cases h2 : f.status <;>
        simp [finishedFields, h1, h2, Owned.textKeys]
  have hpresent (o : Option Observation) (l : Option Nat) :
    (presentFields o l).filter (fun kv => Owned.textKeys.contains kv.1) = [] := by
    cases o with
    | none => cases l <;> simp [presentFields]
    | some o =>
      cases l <;> cases hl : o.login <;> cases hf : o.foreground <;> cases he : o.echo <;>
        simp [presentFields, hl, hf, he, Owned.textKeys]
  have hnotified (ready : Bool) (status : Option (List UInt8)) :
    (notifiedFields ready status).filter (fun kv => Owned.textKeys.contains kv.1) =
      match status.bind noticeText with
      | some text => if text.isEmpty then [] else [("status_text", text)]
      | none => [] := by
    unfold notifiedFields
    cases h : status.bind noticeText with
    | none => simp [Owned.textKeys]
    | some text => by_cases e : text.isEmpty <;> simp [e, Owned.textKeys]
  have hending (e : Ending) :
    (endingFields e).filter (fun kv => Owned.textKeys.contains kv.1) = [] := by
    cases e with
    | program o => cases o <;> simp [endingFields, outcomeFields, Owned.textKeys]
    | saved n => simp [endingFields, Owned.textKeys]
    | dismissed => rfl
  have hfields :
    (s.fields.filter (recordField ·.1)).filter (fun kv => Owned.textKeys.contains kv.1) = [] := by
    rw [List.filter_filter]
    apply List.filter_eq_nil_iff.mpr
    intro kv _
    cases text : Owned.textKeys.contains kv.1
    · simp
    · simp [recordField_textKey text]
  have htold : s.told.fields.filter (fun kv => Owned.textKeys.contains kv.1) = [] := by
    cases hl : s.told.landed <;> simp [Saves.fields, hl, Owned.textKeys]
  cases he : StateRec.ended s with
  | none =>
    simp only [infoFields, he, List.filter_append, htitle, hnotice, hfinished, hpresent, hnotified,
      hfields, htold, Owned.texts, List.append_assoc]
    simp (config := { decide := true }) only [List.filter_cons, List.filter_nil, ite_false,
      List.nil_append, List.append_nil]
    rfl
  | some
    e =>
    simp only [infoFields, he, List.filter_append, htitle, hnotice, hfinished, hpresent, hnotified,
      hfields, hending, htold, Owned.texts, List.append_assoc]
    simp (config := { decide := true }) only [List.filter_cons, List.filter_nil, ite_false,
      List.nil_append, List.append_nil]
    rfl

/-- **The record's texts are its program's**: after the boot metadata, the entries `info` reports
under the keys of the program's texts are those texts as what its program owns gives them
(`Owned.texts`), as they read. -/
theorem infoFields_texts (s : State) :
    ∃ rest,
      infoFields s = s.metaKv ++ rest ∧
        rest.filter (fun kv => Owned.textKeys.contains kv.1) = (State.owned s).texts := by
  obtain ⟨rest, info⟩ := infoFields_metaKv s
  refine ⟨_, info, ?_⟩
  have texts := infoFields_texts_filter s
  rw [info, List.filter_append] at texts
  exact List.append_cancel_left texts

end Linger.App.Fields
