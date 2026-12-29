module

import all Linger.Session.CoreCode.Checkpoint
import all Linger.Session.CoreCode.Handoff
import all Linger.Session.CoreCode.Wire
import all Linger.Session.CoreCode.Hold
import all Linger.Session.CoreSpec.Hold
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Wire
import Std.Data.String.ToNat
public import Linger.Session.CoreCode.Hold
public import Linger.Session.CoreSpec.Wrong.Hold

/-! # A session's holder and its worker

The proofs of the headlines of `Linger/Session/CoreSpec/Hold.lean`, of linger's own talk, notes,
holder and worker (`Session.talk`, `Session.eventNotes`, `Session.holder`, `Session.worker`), and of
their kills, which `Theorems/Workers.lean` states.

* `talk_exact`, `talk_frozen`, `talk_refuses`: what a position of the bytes holds (`At`), each
  reader of the format at it, a note of any events a connection's bytes brought read back, a word
  whole and a word cut short, each word's bytes and each event's, and bytes of no kind known.
* `holder_exact`: the holder's machine keeps to the ledger of what it heard (`Ledger.hear`), step by
  step (`Keeps`).
* `workers_cost_nothing`: a base and the notes since lead to the session that every round said led
  to (`Tells`).
* `no_item_sticks`: how much a worker takes, and what it steps of it. -/

namespace Linger.Session.Hold

open Linger.Session.Checkpoint

/-! ## What bytes hold from a position on -/

/-- The bytes of `b` from `i` on are `l`. -/
abbrev At (b : ByteArray) (i : Nat) (l : List UInt8) : Prop := i ≤ b.size ∧ b.data.toList.drop i = l

theorem at_start (b : ByteArray) : At b 0 b.data.toList := ⟨Nat.zero_le _, rfl⟩

theorem At.length {b : ByteArray} {i : Nat} {l : List UInt8} (h : At b i l) :
    b.size - i = l.length := by
  rw [← h.2, List.length_drop]
  rfl

theorem At.done {b : ByteArray} {i : Nat} (h : At b i []) : i = b.size := by
  have := h.length
  have := h.1
  simp only [List.length_nil] at *
  omega

theorem rNatB_at {b : ByteArray} {i n : Nat} {rest : List UInt8} (h : At b i (wNat n ++ rest)) :
    ∃ j, rNatB b i = some (n, j) ∧ i < j ∧ At b j rest := by
  have reads := rNatB_mirrors b i
  rw [h.2, rt_nat] at reads
  cases read : rNatB b i with
  | none =>
    rw [read] at reads; cases reads
  | some p =>
    obtain ⟨m, j⟩ := p
    rw [read] at reads
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at reads
    have within := Handoff.rNatB_within read
    exact ⟨j, by rw [reads.1], within.1, within.2, reads.2⟩

theorem rBoolB_at {b : ByteArray} {i : Nat} {v : Bool} {rest : List UInt8}
    (h : At b i (wBool v ++ rest)) : ∃ j, rBoolB b i = some (v, j) ∧ At b j rest := by
  have reads := rBoolB_mirrors b i
  rw [h.2, rt_bool] at reads
  have some : i < b.size := by
    have := h.length
    cases v <;> simp [wBool] at this <;> omega
  refine ⟨i + 1, ?_, by omega, ?_⟩
  · simp only [rBoolB, some, ↓reduceDIte, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at reads ⊢
    exact ⟨reads.1, trivial⟩
  · simp only [rBoolB, some, ↓reduceDIte, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at reads
    exact reads.2

theorem extract_at {b p : ByteArray} {i : Nat} {rest : List UInt8}
    (h : At b i (p.data.toList ++ rest)) :
    i + p.size ≤ b.size ∧ b.extract i (i + p.size) = p ∧ At b (i + p.size) rest := by
  have size : p.data.toList.length = p.size := rfl
  have long := h.length
  rw [List.length_append, size] at long
  have := h.1
  refine ⟨by omega, ?_, by omega, ?_⟩
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract]
    have : (b.data.toList.drop i).take p.size = p.data.toList := by rw [h.2, ← size, List.take_left]
    simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    exact this
  · rw [← List.drop_drop, h.2, ← size, List.drop_left]

theorem rBytesB_at {b p : ByteArray} {i : Nat} {rest : List UInt8}
    (h : At b i (wNat p.size ++ (p.data.toList ++ rest))) :
    ∃ j, rBytesB b i = some (p, j) ∧ At b j rest := by
  obtain ⟨j, read, -, there⟩ := rNatB_at h
  obtain ⟨fits, same, after⟩ := extract_at there
  refine ⟨j + p.size, ?_, after⟩
  simp only [rBytesB, read, Option.bind_eq_bind, Option.bind_some, fits, ↓reduceIte, same]

theorem empty_bytes : ByteArray.empty.data.toList = [] := rfl

theorem natB_bytes (n : Nat) : (natB .empty n).data.toList = wNat n := by
  rw [natB_appends, empty_bytes, List.nil_append]

theorem bytes_ext {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

theorem toByteArray_toList (l : List UInt8) : l.toByteArray.data.toList = l := by simp

/-- The number that bytes hold and nothing else. -/
theorem natOf_natB (n : Nat) : natOf (natB .empty n) = some n := by
  have h : At (natB .empty n) 0 (wNat n ++ []) := by
    have := at_start (natB .empty n)
    rwa [natB_bytes, ← List.append_nil (wNat n)] at this
  obtain ⟨j, read, -, after⟩ := rNatB_at h
  simp [natOf, read, after.done]

/-- The bytes of a byte array from a position on, as `frames` keeps them. -/
theorem At.left {b : ByteArray} {i : Nat} {l : List UInt8} (h : At b i l) :
    (if i = 0 then b else b.extract i b.size) = l.toByteArray := by
  apply bytes_ext
  rw [toByteArray_toList, ← h.2]
  split
  · rename_i first
    rw [first, List.drop_zero]
  · rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    exact List.take_of_length_le (by simp)

/-! ## Frames -/

theorem frame_bytes (t : UInt8) (p : ByteArray) :
    (frame t p).data.toList = t :: (wNat p.size ++ p.data.toList) := by
  simp [frame, head, natB_appends]

/-- A whole frame is read, and reading goes on after it. -/
theorem framesFrom_whole {b : ByteArray} {i : Nat} (acc : Array (UInt8 × ByteArray)) {t : UInt8}
    {p : ByteArray} {rest : List UInt8}
    (h : At b i (t :: (wNat p.size ++ (p.data.toList ++ rest)))) :
    ∃ j, framesFrom b i acc = framesFrom b j (acc.push (t, p)) ∧ At b j rest := by
  have within : i < b.size := by
    have := h.length
    simp only [List.length_cons] at this
    omega
  have first := h.2
  rw [drop_lt within, List.cons.injEq] at first
  obtain ⟨j, read, before, there⟩ := rNatB_at (b := b) (i := i + 1) ⟨within, first.2⟩
  obtain ⟨fits, same, after⟩ := extract_at there
  refine ⟨j + p.size, ?_, after⟩
  rw [framesFrom]
  have ok : i < j ∧ j + p.size ≤ b.size := ⟨by omega, fits⟩
  simp only [within, ↓reduceDIte, read, ok, first.1, same, and_self]

/-- Reading a number does not depend on what follows it. -/
theorem rNat_more {l rest more : List UInt8} {n : Nat} (h : rNat l = some (n, rest)) :
    rNat (l ++ more) = some (n, rest ++ more) := by
  fun_induction rNat l generalizing n rest with
  | case1 => cases h
  | case2 b l small =>
    cases h
    simp [rNat, small]
  | case3 b l large none ih => cases h
  | case4 b l large m l' read ih =>
    cases h
    simp [rNat, large, ih read]

/-- Less than a frame is read as none. -/
theorem framesFrom_part {b : ByteArray} {i : Nat} (acc : Array (UInt8 × ByteArray)) {t : UInt8}
    {p : ByteArray} {l more : List UInt8} (h : At b i l) (short : more ≠ [])
    (part : l ++ more = t :: (wNat p.size ++ p.data.toList)) : framesFrom b i acc = (acc, i) := by
  rw [framesFrom]
  split
  · rename_i within
    have first := h.2
    rw [drop_lt within] at first
    subst first
    simp only [List.cons_append, List.cons.injEq] at part
    split
    · rename_i n j read
      have reads := rNatB_mirrors b (i + 1)
      rw [read] at reads
      have whole := rNat_more (more := more) reads.symm
      rw [part.2, rt_nat] at whole
      simp only [Option.some.injEq, Prod.mk.injEq] at whole
      have ends := (Handoff.rNatB_within read).2
      have length := congrArg List.length whole.2
      rw [List.length_append, List.length_drop] at length
      have size : p.data.toList.length = p.size := rfl
      have size' : b.data.toList.length = b.size := rfl
      have := List.length_pos_iff.mpr short
      have unfit : ¬(i < j ∧ j + n ≤ b.size) := by
        intro fits
        omega
      simp only [unfit, ↓reduceDIte]
    · rfl
  · rfl

/-- Whole frames, and then `rest`, are read as those frames, from `i` on. -/
theorem framesFrom_all {b : ByteArray} (fs : List (UInt8 × ByteArray)) :
    ∀ {i : Nat} (acc : Array (UInt8 × ByteArray)) {rest : List UInt8},
      At b i (fs.flatMap (fun f => (frame f.1 f.2).data.toList) ++ rest) →
        ∃ j, framesFrom b i acc = framesFrom b j (acc ++ fs.toArray) ∧ At b j rest := by
  induction fs with
  | nil =>
    intro i acc rest h; exact ⟨i, by simp, h⟩
  | cons f fs ih =>
    intro i acc rest h
    rw [List.flatMap_cons, frame_bytes, List.append_assoc, List.cons_append, List.append_assoc] at h
    obtain ⟨j, first, there⟩ := framesFrom_whole acc h
    obtain ⟨k, others, after⟩ := ih (acc.push f) there
    exact
      ⟨k, by
        rw [first, others]; simp, after⟩

/-- **Frames are read whole or not at all**: whole ones, and less than one more, are read as the
whole ones, and leave the rest. -/
theorem frames_heard {b : ByteArray} (fs : List (UInt8 × ByteArray)) {rest : List UInt8}
    (h : b.data.toList = fs.flatMap (fun f => (frame f.1 f.2).data.toList) ++ rest)
    (part :
      ∃ (t : UInt8) (p : ByteArray) (more : List UInt8),
        more ≠ [] ∧ rest ++ more = (frame t p).data.toList) :
    frames b = (fs, rest.toByteArray) := by
  obtain ⟨j, read, after⟩ := framesFrom_all fs #[] (h ▸ at_start b)
  obtain ⟨t, p, more, short, whole⟩ := part
  rw [frame_bytes] at whole
  rw [framesFrom_part _ after short whole] at read
  simp only [frames, read, after.left]
  simp

/-- The last bytes of two byte arrays, when they are the same, hold the same frames. -/
theorem framesFrom_alike {b c : ByteArray} {l : List UInt8} {i k : Nat}
    (acc more : Array (UInt8 × ByteArray)) (hb : At b i l) (hc : At c k l) :
    ∃ fs j m rest,
      framesFrom b i acc = (acc ++ fs, j) ∧
        framesFrom c k more = (more ++ fs, m) ∧ At b j rest ∧ At c m rest := by
  induction len : l.length using Nat.strongRecOn generalizing l i k acc more with
  | _ n
    ih =>
    have stop (hb' : framesFrom b i acc = (acc, i)) (hc' : framesFrom c k more = (more, k)) :
      ∃ fs j m rest,
        framesFrom b i acc = (acc ++ fs, j) ∧
          framesFrom c k more = (more ++ fs, m) ∧ At b j rest ∧ At c m rest :=
      ⟨#[], i, k, l, by simpa using hb', by simpa using hc', hb, hc⟩
    cases l with
    | nil =>
      have ib := hb.done
      have kc := hc.done
      subst ib kc
      refine stop ?_ ?_ <;>
        · rw [framesFrom]
          simp
    | cons t
      l =>
      have ib : i < b.size := by
        have := hb.length
        simp only [List.length_cons] at this
        omega
      have kc : k < c.size := by
        have := hc.length
        simp only [List.length_cons] at this
        omega
      have firstb := hb.2
      have firstc := hc.2
      rw [drop_lt ib, List.cons.injEq] at firstb
      rw [drop_lt kc, List.cons.injEq] at firstc
      have readb := rNatB_mirrors b (i + 1)
      have readc := rNatB_mirrors c (k + 1)
      rw [firstb.2] at readb
      rw [firstc.2] at readc
      cases read : rNat l with
      | none =>
        rw [read, Option.map_eq_none_iff] at readb readc
        refine stop ?_ ?_ <;> rw [framesFrom] <;> simp [ib, kc, readb, readc]
      | some p =>
        obtain ⟨_, l'⟩ := p
        rw [read, Option.map_eq_some_iff] at readb readc
        obtain ⟨⟨_, j⟩, readb, eqb⟩ := readb
        obtain ⟨⟨size, m⟩, readc, eqc⟩ := readc
        simp only [Prod.mk.injEq] at eqb eqc
        obtain ⟨rfl, dropb⟩ := eqb
        obtain ⟨rfl, dropc⟩ := eqc
        have withinb := Handoff.rNatB_within readb
        have withinc := Handoff.rNatB_within readc
        have atb : At b j l' := ⟨withinb.2, dropb⟩
        have atc : At c m l' := ⟨withinc.2, dropc⟩
        have longb := atb.length
        have longc := atc.length
        by_cases fits : size ≤ l'.length
        · have okb : i < j ∧ j + size ≤ b.size := ⟨by omega, by omega⟩
          have okc : k < m ∧ m + size ≤ c.size := ⟨by omega, by omega⟩
          have same : b.extract j (j + size) = c.extract m (m + size) :=
            bytes_ext
              (by
                simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
                  Nat.add_sub_cancel_left, atb.2, atc.2])
          have shorter : (l'.drop size).length < n := by
            have := congrArg List.length dropb
            have := hb.length
            simp only [List.length_drop, List.length_cons] at *
            omega
          obtain ⟨fs, j', m', rest, hb', hc', atb', atc'⟩ :=
            ih _ shorter (acc.push (t, b.extract j (j + size)))
              (more.push (t, b.extract j (j + size))) (l := l'.drop size) (i := j + size) (k :=
              m + size) ⟨okb.2, by rw [← List.drop_drop, atb.2]⟩
              ⟨okc.2, by rw [← List.drop_drop, atc.2]⟩ rfl
          refine ⟨#[(t, b.extract j (j + size))] ++ fs, j', m', rest, ?_, ?_, atb', atc'⟩
          · rw [framesFrom]
            simp only [ib, ↓reduceDIte, readb, okb, and_self, firstb.1, hb']
            simp
          · rw [framesFrom]
            simp only [kc, ↓reduceDIte, readc, okc, and_self, firstc.1, ← same, hc']
            simp
        · have nob : ¬(i < j ∧ j + size ≤ b.size) := by omega
          have noc : ¬(k < m ∧ m + size ≤ c.size) := by omega
          refine stop ?_ ?_ <;> rw [framesFrom] <;> simp [ib, kc, readb, readc, nob, noc]

/-- A frame before any bytes is read first, and those bytes as alone. -/
theorem frames_cons (t : UInt8) (p : ByteArray) (rest : List UInt8) :
    frames ((frame t p).data.toList ++ rest).toByteArray =
      ((t, p) :: (frames rest.toByteArray).1, (frames rest.toByteArray).2) := by
  have start := at_start ((frame t p).data.toList ++ rest).toByteArray
  rw [toByteArray_toList] at start
  have alone := at_start rest.toByteArray
  rw [toByteArray_toList] at alone
  obtain ⟨j, first, there⟩ :=
    framesFrom_all (b := ((frame t p).data.toList ++ rest).toByteArray) [(t, p)] #[]
      (by simpa using start)
  obtain ⟨fs, m, n, left, big, small, atb, ats⟩ :=
    framesFrom_alike (#[] ++ [(t, p)].toArray) #[] there alone
  simp only [frames, first, big, small, atb.left, ats.left]
  simp

/-! ## The bytes of the talk -/

theorem bytes_length (b : ByteArray) : b.data.toList.length = b.size := rfl

theorem toByteArray_size (l : List UInt8) : l.toByteArray.size = l.length := by
  rw [← bytes_length, toByteArray_toList]

theorem toByteArray_back (b : ByteArray) : b.data.toList.toByteArray = b :=
  bytes_ext (toByteArray_toList _)

theorem natB_list (n : Nat) : natB .empty n = (wNat n).toByteArray :=
  bytes_ext (by rw [natB_bytes, toByteArray_toList])

theorem counted_bytes (l : List UInt8) : counted l = wNat l.length ++ l := by
  rw [counted, Handoff.count_eq_wNat]

/-- The bytes of a frame are those the talk's first version gives it. -/
theorem framed_bytes (kind : UInt8) (held : List UInt8) :
    framed kind held = (frame kind held.toByteArray).data.toList := by
  rw [frame_bytes, toByteArray_toList, toByteArray_size, framed, counted_bytes]

theorem flag_bytes (b : Bool) : flag b = wBool b := rfl

theorem textBytes_str (s : String) : textBytes s = wStr s := by
  rw [textBytes, Handoff.count_eq_wNat]
  simp only [Handoff.count_eq_wNat]
  rfl

theorem optionBytes_opt {α : Type} (w : α → List UInt8) (o : Option α) :
    optionBytes w o = wOpt w o := by cases o <;> rfl

theorem outcomeBytes_outcome (o : Outcome) : outcomeBytes o = Handoff.wOutcome o := by
  cases o <;> rfl

theorem observationBytes_observation (o : Observation) :
    observationBytes o = Handoff.wObservation o := by
  have program :
    (fun f : Foreground =>
        Handoff.count f.pid ++ (Handoff.count f.argv.length ++ f.argv.flatMap textBytes) ++
          textBytes f.dir) =
      Handoff.wForeground := by
    funext f
    have words : f.argv.flatMap textBytes = f.argv.flatMap wStr := by
      rw [show textBytes = wStr from funext textBytes_str]
    rw [Handoff.count_eq_wNat, Handoff.count_eq_wNat, words, textBytes_str]
    rfl
  rw [observationBytes, program, optionBytes_opt, optionBytes_opt, Handoff.count_eq_wNat,
    Handoff.count_eq_wNat]
  rfl

/-- The bytes of an event's frame are those the talk's first version gives it. -/
theorem event_bytes (e : Session.Event) :
    (frame (eventParts e).1 (eventParts e).2).data.toList = eventBytes wire e := by
  cases e with
  | msg id
    m =>
    have same :
      natB .empty id ++ (Wire.encode m).toByteArray = (wNat id ++ Wire.encode m).toByteArray :=
      bytes_ext
        (by
          rw [ByteArray.data_append, Array.toList_append, natB_bytes, toByteArray_toList,
            toByteArray_toList])
    simp only [eventParts, eventBytes, framed_bytes, Handoff.count_eq_wNat, same]
    rfl
  | signal signal =>
    simp only [eventParts, eventBytes, framed_bytes]
    rfl
  | checkpointFailed
  | checkpointLate =>
    simp only [eventParts, eventBytes, framed_bytes]
    rfl
  | _ =>
    simp only [eventParts, eventBytes, framed_bytes, Handoff.count_eq_wNat, natB_list,
      outcomeBytes_outcome, observationBytes_observation]

/-! ## The words -/

/-- **A word's frame**: the bytes that say `w` are those of the frame of `p` under `t`, which reads
back as `w`. -/
structure Framed {α : Type} (say : α → List ByteArray) (r : UInt8 → ByteArray → Option α) (w : α)
    (t : UInt8) (p : ByteArray) : Prop where
  bytes : (say w).flatMap (·.data.toList) = (frame t p).data.toList
  reads : r t p = some w

/-- Every word a frame of its own, both ways, is heard whole or not at all, of bytes that a channel
kept. -/
theorem heardWhole {α : Type} {say : α → List ByteArray} {r : UInt8 → ByteArray → Option α}
    {read : List UInt8 → List UInt8} (kept : Os.Channel.Kept read) {parts : α → UInt8 × ByteArray}
    (framed : ∀ w, Framed say r w (parts w).1 (parts w).2) : HeardWhole say read (words r) := by
  intro ws next n short
  rw [kept]
  have all :
    ∃ fs : List (UInt8 × ByteArray),
      bytesOf say ws = fs.flatMap (fun f => (frame f.1 f.2).data.toList) ∧
        fs.mapM (fun f => r f.1 f.2) = some ws := by
    clear short
    induction ws with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons w ws ih =>
      obtain ⟨fs, bytes, reads⟩ := ih
      have one := framed w
      refine ⟨parts w :: fs, ?_, ?_⟩
      · rw [bytesOf, List.flatMap_cons, List.flatMap_cons, one.bytes, ← bytes]
        rfl
      · simp [List.mapM_cons, one.reads, reads]
  obtain ⟨fs, bytes, reads⟩ := all
  have one := framed next
  have single : bytesOf say [next] = (frame (parts next).1 (parts next).2).data.toList := by
    rw [bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, one.bytes]
  have heard :=
    frames_heard (b := (bytesOf say ws ++ (bytesOf say [next]).take n).toByteArray) fs (rest :=
      (bytesOf say [next]).take n) (by rw [toByteArray_toList, bytes])
      ⟨(parts next).1, (parts next).2, (bytesOf say [next]).drop n, by
        intro none
        have := List.drop_eq_nil_iff.mp none
        omega, by rw [List.take_append_drop, single]⟩
  simp only [words, heard, reads, Option.map_some]

/-- A list of byte strings, each its count and then its bytes. -/
theorem rNotes_at {b : ByteArray} (notes : List ByteArray) :
    ∀ {i : Nat} {rest : List UInt8},
      At b i (notes.flatMap (fun n => wNat n.size ++ n.data.toList) ++ rest) →
        ∃ j, rNotes notes.length b i = some (notes, j) ∧ At b j rest := by
  induction notes with
  | nil =>
    intro i rest h; exact ⟨i, rfl, h⟩
  | cons n notes ih =>
    intro i rest h
    rw [List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨j, first, there⟩ := rBytesB_at h
    obtain ⟨k, others, after⟩ := ih there
    refine ⟨k, ?_, after⟩
    simp only [List.length_cons, rNotes, first, Option.bind_eq_bind, Option.bind_some, others]

/-- What a start's frame holds. -/
def startBytes (s : Start) : List UInt8 :=
  wNat talkVersion ++
    (wNat s.deaths ++
      (wBool s.own ++
        (wBool s.ended ++
          (wBool s.discarded ++
            (wNat s.owed ++
              (wNat s.waiting ++
                (wNat s.notes.length ++
                  (wNat s.base.size ++
                    (s.base.data.toList ++
                      (s.notes.flatMap (fun n => wNat n.size ++ n.data.toList) ++ []))))))))))

theorem startOf_bytes {s : Start} {b : ByteArray} (h : b.data.toList = startBytes s) :
    startOf b = some s := by
  have h0 := at_start b
  rw [h, startBytes] at h0
  obtain ⟨i1, r1, -, h1⟩ := rNatB_at h0
  obtain ⟨i2, r2, -, h2⟩ := rNatB_at h1
  obtain ⟨i3, r3, h3⟩ := rBoolB_at h2
  obtain ⟨i4, r4, h4⟩ := rBoolB_at h3
  obtain ⟨i5, r5, h5⟩ := rBoolB_at h4
  obtain ⟨i6, r6, -, h6⟩ := rNatB_at h5
  obtain ⟨i7, r7, -, h7⟩ := rNatB_at h6
  obtain ⟨i8, r8, -, h8⟩ := rNatB_at h7
  obtain ⟨i9, r9, h9⟩ := rBytesB_at h8
  obtain ⟨i10, r10, h10⟩ := rNotes_at s.notes h9
  simp only [startOf, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, h10.done, Option.bind_eq_bind,
    Option.bind_some, guard, ↓reduceIte]
  rfl

theorem startB_bytes (s : Start) :
    (startB s).data.toList =
      wNat talkVersion ++
        (wNat s.deaths ++
          (wBool s.own ++
            (wBool s.ended ++
              (wBool s.discarded ++
                (wNat s.owed ++ (wNat s.waiting ++ wNat s.notes.length)))))) := by
  simp [startB, natB_appends, boolB_appends]

theorem natB_size (n : Nat) : (natB .empty n).size = (wNat n).length := by
  rw [← bytes_length, natB_bytes]

/-- What a word a holder tells is a frame of. -/
def toldParts : Told → UInt8 × ByteArray
  | .start s => (0, (startBytes s).toByteArray)
  | .item note => (1, note)
  | .took bytes => (2, natB .empty bytes)
  | .mark => (3, .empty)

theorem told_framed (w : Told) : Framed tell toldOf w (toldParts w).1 (toldParts w).2 := by
  cases w with
  | start s =>
    refine ⟨?_, ?_⟩
    · have notes (l : List ByteArray) :
        (l.map fun n => [natB .empty n.size, n]).flatten.flatMap (·.data.toList) =
            l.flatMap (fun n => wNat n.size ++ n.data.toList) ∧
          ((l.map fun n => [natB .empty n.size, n]).flatten.map (·.size)).sum =
            (l.flatMap (fun n => wNat n.size ++ n.data.toList)).length := by
        induction l with
        | nil => exact ⟨rfl, rfl⟩
        | cons n l ih =>
          constructor
          · simp only [List.map_cons, List.flatten_cons, List.flatMap_append, ih.1,
              List.flatMap_cons, List.flatMap_nil, natB_bytes, List.append_nil]
          · simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, ih.2,
              List.flatMap_cons, List.length_append, List.map_nil, List.sum_cons, List.sum_nil,
              bytes_length, natB_size]
            omega
      have fields :
        (natB (startB s) s.base.size).data.toList =
          wNat talkVersion ++
            (wNat s.deaths ++
              (wBool s.own ++
                (wBool s.ended ++
                  (wBool s.discarded ++
                    (wNat s.owed ++
                      (wNat s.waiting ++ (wNat s.notes.length ++ wNat s.base.size))))))) := by
        rw [natB_appends, startB_bytes]
        simp only [List.append_assoc]
      have size :
        (natB (startB s) s.base.size).size + s.base.size +
            ((s.notes.map fun n => [natB .empty n.size, n]).flatten.map (·.size)).sum =
          (startBytes s).toByteArray.size := by
        rw [(notes s.notes).2, ← bytes_length (natB _ _), fields, ←
          bytes_length (List.toByteArray _), toByteArray_toList, startBytes]
        simp only [List.length_append, List.length_nil, bytes_length]
        omega
      simp only [tell, tell.bytesHead, List.flatMap_cons, size, fields, (notes s.notes).1,
        toldParts]
      rw [frame_bytes, toByteArray_toList, head, natB_appends]
      simp only [startBytes, List.append_assoc, List.append_nil, ByteArray.data_push,
        Array.toList_push, empty_bytes, List.nil_append, List.cons_append]
    · simp only [toldOf, toldParts, startOf_bytes (toByteArray_toList _), Option.map_some]
  | item note => exact ⟨by simp [tell, frame, toldParts], rfl⟩
  | took bytes =>
    exact ⟨by simp [tell, toldParts], by simp only [toldOf, toldParts, natOf_natB, Option.map_some]⟩
  | mark => exact ⟨by simp [tell, toldParts], rfl⟩

/-- The bytes of a word a holder tells are those the talk's first version gives it. -/
theorem told_bytes (w : Told) : (frame (toldParts w).1 (toldParts w).2).data.toList = w.bytes := by
  cases w with
  | start s =>
    have version : wNat 1 = wNat talkVersion := rfl
    simp only [toldParts, Told.bytes, ← framed_bytes, startBytes, Handoff.count_eq_wNat, flag_bytes,
      counted_bytes, bytes_length, version, List.append_assoc, List.append_nil]
  | item note => simp only [toldParts, Told.bytes, framed_bytes, toByteArray_back]
  | took bytes => simp only [toldParts, Told.bytes, framed_bytes, Handoff.count_eq_wNat, natB_list]
  | mark =>
    simp only [toldParts, Told.bytes, framed_bytes]
    rfl

theorem askOf_askByte (a : Ask) : askOf (askByte a) = some a := by cases a <;> rfl

theorem asks_back (asks : List Ask) : (asks.map askByte).mapM askOf = some asks := by
  induction asks with
  | nil => rfl
  | cons a asks ih => simp [List.mapM_cons, askOf_askByte, ih]

theorem bytesB_bytes (acc p : ByteArray) :
    (bytesB acc p).data.toList = acc.data.toList ++ (wNat p.size ++ p.data.toList) := by
  simp [bytesB, natB_appends]

/-- What a round's frame holds. -/
def roundBytes (r : Round) : List UInt8 :=
  wNat r.took ++
    (wNat (r.asks.map askByte).toByteArray.size ++
      ((r.asks.map askByte).toByteArray.data.toList ++
        (wNat r.input.size ++
          (r.input.data.toList ++ (wBool r.discards ++ (r.note.data.toList ++ []))))))

theorem roundB_bytes (r : Round) : (roundB r ++ r.note).data.toList = roundBytes r := by
  rw [ByteArray.data_append, Array.toList_append, roundB, boolB_appends, bytesB_bytes, bytesB_bytes,
    natB_bytes]
  simp only [roundBytes, List.append_assoc, List.append_nil]

theorem roundOf_bytes {r : Round} {b : ByteArray} (h : b.data.toList = roundBytes r) :
    roundOf b = some r := by
  have h0 := at_start b
  rw [h, roundBytes] at h0
  obtain ⟨i1, r1, -, h1⟩ := rNatB_at h0
  obtain ⟨i2, r2, h2⟩ := rBytesB_at h1
  obtain ⟨i3, r3, h3⟩ := rBytesB_at h2
  obtain ⟨i4, r4, h4⟩ := rBoolB_at h3
  have note : b.extract i4 b.size = r.note := by
    obtain ⟨-, same, last⟩ := extract_at h4
    rwa [last.done] at same
  simp only [roundOf, r1, r2, r3, r4, Option.bind_eq_bind, Option.bind_some, toByteArray_toList,
    asks_back, note]

/-- What a word a worker says is a frame of. -/
def saidParts : Said → UInt8 × ByteArray
  | .here exe => (0, exe.toUTF8)
  | .alone => (1, .empty)
  | .round r => (2, roundB r ++ r.note)
  | .base after packed => (3, natB .empty after ++ packed)
  | .pause => (4, .empty)
  | .over => (5, .empty)

theorem said_framed (w : Said) : Framed say saidOf w (saidParts w).1 (saidParts w).2 := by
  cases w with
  | here exe =>
    refine ⟨by simp [say, saidParts], ?_⟩
    have text := Wire.fromUTF8_toUTF8 exe
    rw [Wire.toList_eq] at text
    simp only [saidOf, saidParts]
    rw [show exe.toUTF8 = ⟨exe.toUTF8.data.toList.toArray⟩ from rfl, text]
    rfl
  | round r =>
    exact
      ⟨by simp [say, frame, saidParts], by
        rw [saidParts, saidOf, roundOf_bytes (roundB_bytes r), Option.map_some]⟩
  | base after packed =>
    refine ⟨by simp [say, frame, saidParts], ?_⟩
    have h0 := at_start (natB .empty after ++ packed)
    simp only [saidParts]
    generalize whole : natB .empty after ++ packed = b at h0 ⊢
    have bytes : b.data.toList = wNat after ++ packed.data.toList := by
      rw [← whole, ByteArray.data_append, Array.toList_append, natB_bytes]
    rw [bytes] at h0
    obtain ⟨i1, r1, -, h1⟩ := rNatB_at h0
    have rest : b.extract i1 b.size = packed := by
      obtain ⟨-, same, end1⟩ := extract_at (rest := []) (by rwa [List.append_nil])
      rwa [end1.done] at same
    simp only [saidOf, r1, Option.map_some, rest]
  | alone
  | pause
  | over => exact ⟨by simp [say, saidParts], rfl⟩

theorem askByte_byte : askByte = Ask.byte := by
  funext a
  cases a <;> rfl

/-- The bytes of a word a worker says are those the talk's first version gives it. -/
theorem said_bytes (w : Said) : (frame (saidParts w).1 (saidParts w).2).data.toList = w.bytes := by
  cases w with
  | here exe => simp only [saidParts, Said.bytes, framed_bytes, toByteArray_back]
  | round
    r =>
    have whole : roundB r ++ r.note = (roundBytes r).toByteArray :=
      bytes_ext (by rw [roundB_bytes, toByteArray_toList])
    simp only [saidParts, Said.bytes, whole, ← framed_bytes, roundBytes, toByteArray_toList,
      toByteArray_size, Handoff.count_eq_wNat, flag_bytes, counted_bytes, bytes_length,
      askByte_byte, List.append_assoc, List.append_nil]
  | base after
    packed =>
    have whole : natB .empty after ++ packed = (wNat after ++ packed.data.toList).toByteArray :=
      bytes_ext (by rw [ByteArray.data_append, Array.toList_append, natB_bytes, toByteArray_toList])
    simp only [saidParts, Said.bytes, whole, framed_bytes, Handoff.count_eq_wNat]
  | alone
  | pause
  | over =>
    simp only [saidParts, Said.bytes, framed_bytes]
    rfl

/-! ## The notes -/

/-- A message is one its peer reads whole when its payload fits and, one of an unknown tag, it is
as `Wire.Msg.WF` asks. -/
theorem wf_of {m : Wire.Msg} (short : m.payload.length ≤ Wire.maxPayload)
    (unknown : ∀ t p, m = .unknown t p → Wire.knownTag t = false ∨ t = 0 ∧ p ≠ []) : m.WF := by
  cases m with
  | unknown t p => exact ⟨short, unknown t p rfl⟩
  | _ => exact ⟨short, True.intro⟩

/-- A message that a decoder read reads again from its own bytes. -/
theorem decodeMsg_again {t : UInt8} {p : List UInt8} (short : p.length ≤ Wire.maxPayload) :
    Wire.decodeMsg (Wire.decodeMsg t p).tag (Wire.decodeMsg t p).payload = Wire.decodeMsg t p := by
  have long := Wire.decodeMsg_payload_le t p short
  by_cases own : (Wire.decodeMsg t p).tag = t ∧ (Wire.decodeMsg t p).payload = p
  · rw [own.1, own.2]
  · refine Wire.decodeMsg_roundtrip _ (wf_of long ?_)
    intro t' p' unknown
    rw [unknown] at own
    exfalso
    apply own
    revert unknown
    fun_cases Wire.decodeMsg t p <;> intro unknown <;>
      first
      | cases unknown
      | skip
    · rename_i is _
      exact ⟨is.symm, rfl⟩
    · rename_i is
      unfold Wire.decodeAttach at unknown
      split at unknown <;> cases unknown
      exact ⟨is.symm, rfl⟩
    · rename_i is
      unfold Wire.decodeMissed at unknown
      split at unknown
      · split at unknown
        · split at unknown <;> cases unknown
          exact ⟨is.symm, rfl⟩
        · cases unknown
          exact ⟨is.symm, rfl⟩
      · cases unknown
        exact ⟨is.symm, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- Each message a connection's bytes brought is what some frame of at most a payload reads as. -/
theorem fed_decoded (d : Wire.Decoder) (chunk : List UInt8) :
    ∀ m ∈ (d.feed chunk).2,
      ∃ (t : UInt8) (p : List UInt8), p.length ≤ Wire.maxPayload ∧ m = Wire.decodeMsg t p := by
  unfold Wire.Decoder.feed
  split
  · intro m mem; cases mem
  · generalize d.buf ++ chunk = bytes
    fun_induction Wire.takeFrames bytes with
    | case1 =>
      intro m mem; cases mem
    | case2 =>
      intro m mem; cases mem
    | case3 t _ _ _ _ rest len _ payload _ _ _ _ heq
      ih =>
      rw [heq] at ih
      intro m mem
      rcases List.mem_cons.mp mem with h | h
      · refine ⟨t, payload, ?_, h⟩
        have : payload.length ≤ len := List.length_take_le len rest
        omega
      · exact ih m h
    | case4 =>
      intro m mem; cases mem

/-- A message that a connection's bytes brought reads back from the bytes that say it. -/
theorem messageOf_encode {m : Wire.Msg}
    (fed : ∃ (d : Wire.Decoder) (chunk : List UInt8), m ∈ (d.feed chunk).2) :
    messageOf (Wire.encode m) = some m := by
  obtain ⟨d, chunk, mem⟩ := fed
  obtain ⟨t, p, short, rfl⟩ := fed_decoded d chunk m mem
  have long := Wire.decodeMsg_payload_le t p short
  have hlt : (Wire.decodeMsg t p).payload.length < 4294967296 := by
    have he : Wire.maxPayload = 262144 := by rfl
    omega
  obtain ⟨b0, b1, b2, b3, hw⟩ :
    ∃ b0 b1 b2 b3,
      Wire.writeU32 (UInt32.ofNat (Wire.decodeMsg t p).payload.length) = [b0, b1, b2, b3] :=
    ⟨_, _, _, _, rfl⟩
  have hb : (Wire.readU32 [b0, b1, b2, b3]).toNat = (Wire.decodeMsg t p).payload.length := by
    rw [← hw, Wire.readU32_writeU32, UInt32.toNat_ofNat']
    omega
  have one :=
    Wire.takeFrames_header (Wire.decodeMsg t p).tag b0 b1 b2 b3 (Wire.decodeMsg t p).payload [] hb
      long
  rw [decodeMsg_again short, List.append_nil, Wire.takeFrames_nil] at one
  have shape :
    Wire.encode (Wire.decodeMsg t p) =
      (Wire.decodeMsg t p).tag :: b0 :: b1 :: b2 :: b3 :: (Wire.decodeMsg t p).payload := by
    simp [Wire.encode, hw]
  simp [messageOf, Wire.Decoder.feed, shape, one]

theorem wholeOf_bytes {α : Type} {w : α → List UInt8} {r : R α} (rt : RT w r) (a : α) :
    wholeOf r (w a).toByteArray = some a := by
  have reads := rt a []
  rw [List.append_nil] at reads
  simp [wholeOf, reads]

/-- What the bytes of a byte array hold from `i` on, where a number and then `rest` begin them. -/
theorem after_nat {n : Nat} {b : ByteArray} {rest : List UInt8}
    (h : b.data.toList = wNat n ++ rest) :
    ∃ i, rNatB b 0 = some (n, i) ∧ (b.extract i b.size).data.toList = rest := by
  obtain ⟨i, read, -, there⟩ := rNatB_at (h ▸ at_start b)
  refine ⟨i, read, ?_⟩
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, there.2]
  exact
    List.take_of_length_le
      (by
        rw [there.length]; exact Nat.le_refl _)

/-- **An event reads back from its frame**, a message as long as a connection's bytes brought it. -/
theorem eventOf_parts (e : Session.Event)
    (fed :
      ∀ id m, e = .msg id m → ∃ (d : Wire.Decoder) (chunk : List UInt8), m ∈ (d.feed chunk).2) :
    eventOf (eventParts e).1 (eventParts e).2 = some e := by
  cases e with
  | connected id => simp only [eventParts, eventOf, natOf_natB, Option.map_some]
  | msg id
    m =>
    obtain ⟨i, read, rest⟩ :=
      after_nat (n := id) (b := natB .empty id ++ (Wire.encode m).toByteArray) (rest :=
        Wire.encode m)
        (by rw [ByteArray.data_append, Array.toList_append, natB_bytes, toByteArray_toList])
    simp only [eventParts, eventOf, read, Option.bind_eq_bind, Option.bind_some, rest,
      messageOf_encode (fed id m rfl)]
  | malformed id => simp only [eventParts, eventOf, natOf_natB, Option.map_some]
  | closed id => simp only [eventParts, eventOf, natOf_natB, Option.map_some]
  | ptyOut chunk => simp only [eventParts, eventOf, toByteArray_toList]
  | childExited outcome =>
    simp only [eventParts, eventOf, wholeOf_bytes Handoff.rt_outcome, Option.map_some]
  | stopped outcome =>
    simp only [eventParts, eventOf, wholeOf_bytes Handoff.rt_outcome, Option.map_some]
  | signal signal => rfl
  | tick nowMs => simp only [eventParts, eventOf, natOf_natB, Option.map_some]
  | observed observation =>
    simp only [eventParts, eventOf, wholeOf_bytes Handoff.rt_observation, Option.map_some]
  | checkpointFailed => rfl
  | checkpointSaved wallS => simp only [eventParts, eventOf, natOf_natB, Option.map_some]
  | checkpointLate => rfl
  | notified datagram => simp only [eventParts, eventOf, toByteArray_toList]

/-- The bytes of a note: its events' frames, one after another. -/
theorem note_bytes (events : List Session.Event) :
    (note events).data.toList =
      (events.map eventParts).flatMap (fun f => (frame f.1 f.2).data.toList) := by
  have go (acc : ByteArray) :
    (events.foldl (fun acc e => acc ++ frame (eventParts e).1 (eventParts e).2) acc).data.toList =
      acc.data.toList ++
        (events.map eventParts).flatMap (fun f => (frame f.1 f.2).data.toList) := by
    induction events generalizing acc with
    | nil => simp
    | cons e events ih => simp [ih]
  rw [note, go, empty_bytes, List.nil_append]

/-- No event's frame is of the kind that no session has any more. -/
theorem eventParts_kept (events : List Session.Event) :
    (events.map eventParts).filter (·.1 != 14) = events.map eventParts :=
  List.filter_eq_self.mpr fun f mem => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp mem
    cases e <;> rfl

/-- **A note gives its events back.** -/
theorem eventsOf_note (events : List Session.Event)
    (fed :
      ∀ id m,
        .msg id m ∈ events → ∃ (d : Wire.Decoder) (chunk : List UInt8), m ∈ (d.feed chunk).2) :
    eventsOf (note events) = some events := by
  have heard :=
    frames_heard (events.map eventParts) (rest := []) (by rw [note_bytes, List.append_nil])
      ⟨0, .empty, (frame 0 .empty).data.toList, by simp [frame_bytes], rfl⟩
  have back : (events.map eventParts).mapM (fun f => eventOf f.1 f.2) = some events := by
    clear heard
    induction events with
    | nil => rfl
    | cons e events
      ih =>
      have first := eventOf_parts e fun id m is => fed id m (by simp [is])
      have others := ih fun id m mem => fed id m (List.mem_cons_of_mem _ mem)
      simp [List.mapM_cons, first, others]
  simp only [eventsOf, heard, eventParts_kept, back]
  rfl

/-- A note of one event is larger than what the event's frame holds. -/
theorem note_size (e : Session.Event) : (eventParts e).2.size < (note [e]).size := by
  rw [← bytes_length (note [e]), note_bytes]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    frame_bytes, List.length_cons, List.length_append, bytes_length]
  omega

/-! ## The talk -/

theorem begun_begins (id : String) (chan : Nat) (held : Bool) :
    begun (begins id chan held) = some (id, chan, held) := by cases held <;> simp [begins, begun]

theorem answer_bytes (typed : Nat) : (answer typed).data.toList = wNat typed := natB_bytes typed

theorem answered_answer (typed : Nat) : answered (answer typed) = some typed := by
  have h : At (answer typed) 0 (wNat typed ++ []) := by
    have := at_start (answer typed)
    rwa [answer_bytes, ← List.append_nil (wNat typed)] at this
  obtain ⟨j, read, -⟩ := rNatB_at h
  simp [answered, read]

/-- Less than a number is read as none. -/
theorem answered_part {typed n : Nat} (short : n < (answer typed).size) :
    answered ((answer typed).data.toList.take n).toByteArray = none := by
  cases read : rNatB ((answer typed).data.toList.take n).toByteArray 0 with
  | none => simp [answered, read]
  | some p =>
    exfalso
    have reads := rNatB_mirrors ((answer typed).data.toList.take n).toByteArray 0
    rw [read, toByteArray_toList, List.drop_zero, answer_bytes] at reads
    have whole := rNat_more (more := (wNat typed).drop n) reads.symm
    have all := rt_nat typed []
    rw [List.append_nil] at all
    rw [List.take_append_drop, all] at whole
    simp only [Option.some.injEq, Prod.mk.injEq] at whole
    have none := (List.append_eq_nil_iff.mp whole.2.symm).2
    have long := List.drop_eq_nil_iff.mp none
    rw [← bytes_length, answer_bytes] at short
    omega

/-- **A holder and its worker hear each other exactly.** -/
theorem talk_exact_holds (read : List UInt8 → List UInt8) (kept : Os.Channel.Kept read) :
    TalkExact talk eventNotes wire read :=
  ⟨heardWhole kept told_framed, heardWhole kept said_framed, fun typed =>
    ⟨by
      rw [kept]
      exact (congrArg answered (toByteArray_back (answer typed))).trans (answered_answer typed),
      fun n short => by
      rw [kept]; exact answered_part short⟩,
    begun_begins, fun events fed => eventsOf_note events fed⟩

/-- What the bytes that say one word are. -/
theorem bytesOf_one {α : Type} (say : α → List ByteArray) (w : α) :
    bytesOf say [w] = (say w).flatMap (·.data.toList) := by
  rw [bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- A message of a client's is one that its connection's bytes bring. -/
theorem fed_of {m : Wire.Msg} (wf : m.WF) :
    ∃ (d : Wire.Decoder) (chunk : List UInt8), m ∈ (d.feed chunk).2 := by
  refine ⟨{}, Wire.encode m, ?_⟩
  have one := Wire.takeFrames_encode_prefix m wf []
  rw [List.append_nil] at one
  change m ∈ (Wire.takeFrames (Wire.encode m)).2.2
  rw [one]
  exact List.mem_cons_self

theorem asked1_fed (id : Nat) (m : Wire.Msg) (mem : .msg id m ∈ asked1) :
    ∃ (d : Wire.Decoder) (chunk : List UInt8), m ∈ (d.feed chunk).2 := by
  simp only [asked1, List.mem_cons, List.not_mem_nil, or_false, Session.Event.msg.injEq] at mem
  rcases mem with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  all_goals
    exact
      fed_of
        ⟨by decide +kernel, by
          first
          | exact True.intro
          | decide⟩

/-- The note of the first version is what this build writes. -/
theorem note1_bytes : note asked1 = Frozen.note1.toByteArray := by decide +kernel

/-- An event of the kind no session has any more reads as none. -/
theorem eventsOf_dropped (id bytes : Nat) (rest : List UInt8) :
    eventsOf (droppedBytes id bytes ++ rest).toByteArray = eventsOf rest.toByteArray := by
  rw [droppedBytes, framed_bytes]
  simp only [eventsOf, frames_cons]
  rfl

/-- **The talk of a holder and its worker never changes.** -/
theorem talk_frozen_holds : TalkFrozen talk eventNotes wire := by
  refine
    ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun word => ?_, fun word => ?_, fun typed => ?_,
      fun events => ?_, ?_, eventsOf_dropped⟩
  · change bytesOf tell [word] = word.bytes
    rw [bytesOf_one, (told_framed word).bytes, told_bytes]
  · change bytesOf say [word] = word.bytes
    rw [bytesOf_one, (said_framed word).bytes, said_bytes]
  · change (answer typed).data.toList = _
    rw [answer_bytes, Handoff.count_eq_wNat]
  · change (note events).data.toList = _
    rw [note_bytes, List.flatMap_map]
    simp only [event_bytes]
  · change eventsOf Frozen.note1.toByteArray = some asked1
    rw [← note1_bytes]
    exact eventsOf_note asked1 asked1_fed

/-- One frame, whole. -/
theorem frames_one (kind : UInt8) (held : List UInt8) :
    frames (framed kind held).toByteArray = ([(kind, held.toByteArray)], .empty) :=
  frames_heard [(kind, held.toByteArray)] (rest := [])
    (by
      rw [toByteArray_toList, framed_bytes]; simp)
    ⟨0, .empty, (frame 0 .empty).data.toList, by simp [frame_bytes], rfl⟩

/-- A frame of no word known holds no words. -/
theorem words_unknown {α : Type} {r : UInt8 → ByteArray → Option α} {kind : UInt8}
    {held : List UInt8} (unknown : r kind held.toByteArray = none) :
    words r (framed kind held).toByteArray = none := by
  simp [words, frames_one, List.mapM_cons, unknown]

theorem toldOf_unknown {kind : UInt8} (past : 3 < kind) (b : ByteArray) : toldOf kind b = none := by
  unfold toldOf
  split <;>
    first
    | rfl
    | exact absurd past (by decide)

theorem saidOf_unknown {kind : UInt8} (past : 5 < kind) (b : ByteArray) : saidOf kind b = none := by
  unfold saidOf
  split <;>
    first
    | rfl
    | exact absurd past (by decide)

theorem eventOf_unknown {kind : UInt8} (past : 14 < kind) (b : ByteArray) :
    eventOf kind b = none := by
  unfold eventOf
  split <;>
    first
    | rfl
    | exact absurd past (by decide)

/-- A start of another version is none. -/
theorem startOf_version {version : Nat} (other : version ≠ 1) (rest : List UInt8) :
    startOf (Handoff.count version ++ rest).toByteArray = none := by
  have h := at_start (Handoff.count version ++ rest).toByteArray
  rw [toByteArray_toList, Handoff.count_eq_wNat] at h
  obtain ⟨i, read, -, -⟩ := rNatB_at h
  rw [Handoff.count_eq_wNat]
  simp only [startOf, read, talkVersion, other, guard, Option.bind_eq_bind, Option.bind_some,
    ↓reduceIte]
  rfl

theorem mapM_unread {α β : Type} (f : α → Option β) {l : List α} (h : ∃ a ∈ l, f a = none) :
    l.mapM f = none := by
  induction l with
  | nil =>
    obtain ⟨_, mem, _⟩ := h
    cases mem
  | cons a l ih =>
    obtain ⟨b, mem, none⟩ := h
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [List.mapM_cons, none]
    · simp [List.mapM_cons, ih ⟨b, mem, none⟩]

/-- **What an end of the talk does not know it refuses.** -/
theorem talk_refuses_holds : TalkRefuses talk eventNotes worker := by
  refine
    ⟨fun kind held past => words_unknown (toldOf_unknown past _), fun version rest other =>
      words_unknown
        (by
          rw [toldOf, startOf_version other]; rfl),
      fun kind held past => words_unknown (saidOf_unknown past _), fun kind held past => ?_,
      fun M s unread => ?_⟩
  · change eventsOf (framed kind held).toByteArray = none
    have other : (kind != 14) = true := bne_iff_ne.mpr fun is => absurd past (by simp [is])
    simp only [eventsOf, frames_one, List.filter_cons, other, ↓reduceIte, List.filter_nil]
    simp [List.mapM_cons, eventOf_unknown past]
  · change resume M s = none
    simp only [resume, mapM_unread eventsOf unread]
    cases M.unpack s.base <;> rfl

/-! ## The holder -/

/-- The bytes that runs stand for: of each, whether it was typed. -/
def spread (runs : List (Bool × Nat)) : List Bool :=
  runs.flatMap fun run => List.replicate run.2 run.1

theorem spread_cons (run : Bool × Nat) (runs : List (Bool × Nat)) :
    spread (run :: runs) = List.replicate run.2 run.1 ++ spread runs := rfl

theorem spread_queued (typed : Bool) (n : Nat) (runs : List (Bool × Nat)) :
    spread (queued typed n runs) = spread runs ++ List.replicate n typed := by
  induction runs with
  | nil =>
    simp only [queued]
    split
    · rename_i none
      simp [none, spread]
    · simp [spread]
  | cons run rest ih =>
    obtain ⟨kind, m⟩ := run
    cases rest with
    | nil =>
      simp only [queued]
      split
      · rename_i same
        simp [spread, same, List.replicate_append_replicate]
      · split
        · rename_i none
          simp [none]
        · simp [spread]
    | cons next
      rest =>
      have on :
        queued typed n ((kind, m) :: next :: rest) = (kind, m) :: queued typed n (next :: rest) :=
        rfl
      rw [on, spread_cons, ih, ← List.append_assoc, ← spread_cons]

theorem spread_readOf (n : Nat) (runs : List (Bool × Nat)) :
    spread (readOf n runs).1 = (spread runs).drop n ∧
      (readOf n runs).2 = ((spread runs).take n).count false := by
  induction runs generalizing n with
  | nil => simp [readOf, spread]
  | cons run rest ih =>
    obtain ⟨typed, m⟩ := run
    simp only [readOf]
    split
    · rename_i part
      rw [spread_cons, spread_cons]
      refine ⟨?_, ?_⟩
      · rw [List.drop_append_of_le_length
            (by
              simp; omega)]
        simp
      · rw [List.take_append_of_le_length
            (by
              simp; omega),
          List.take_replicate, show min n m = n by omega]
        cases typed <;> simp [List.count_replicate]
    · rename_i whole
      obtain ⟨left, others⟩ := ih (n - m)
      rw [spread_cons, List.drop_append, List.take_append]
      refine ⟨?_, ?_⟩
      · simp only [List.length_replicate, List.drop_replicate, left]
        simp [show m - n = 0 by omega]
      · simp only [others, List.length_replicate, List.take_replicate, List.count_append,
          show min n m = m by omega]
        cases typed <;> simp [List.count_replicate]

theorem countOf_spread (typed : Bool) (runs : List (Bool × Nat)) :
    countOf typed runs = (spread runs).count typed := by
  have from_ (n : Nat) :
    runs.foldl (fun n run => if run.1 = typed then n + run.2 else n) n =
      n + (spread runs).count typed := by
    induction runs generalizing n with
    | nil => rfl
    | cons run rest
      ih =>
      rw [List.foldl_cons, ih, spread_cons, List.count_append, List.count_replicate]
      by_cases same : run.1 = typed
      · simp [same, Nat.add_assoc]
      · simp [same]
  rw [countOf, from_, Nat.zero_add]

theorem Waiting.toList_eq (w : Waiting) : w.toList = w.all.toList.drop w.gone := by
  have within := w.within
  rw [Waiting.toList, Waiting.first, Array.toList_extract, List.extract_eq_take_drop]
  exact List.take_of_length_le (by simp [Waiting.size])

theorem Waiting.first_eq (w : Waiting) (n : Nat) : w.first n = w.toList.take n := by
  rw [Waiting.toList_eq, Waiting.first, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left]

theorem Waiting.size_eq (w : Waiting) : w.size = w.toList.length := by
  rw [Waiting.toList_eq, List.length_drop, Array.length_toList]
  rfl

theorem Waiting.toList_push (w : Waiting) (item : ByteArray) :
    (w.push item).toList = w.toList ++ [item] := by
  have within := w.within
  rw [Waiting.toList_eq, Waiting.toList_eq, Waiting.push, Array.toList_push,
    List.drop_append_of_le_length (by simpa using within)]

theorem Waiting.toList_drop (w : Waiting) (n : Nat) : (w.drop n).toList = w.toList.drop n := by
  rw [Waiting.toList_eq, Waiting.toList_eq, List.drop_drop, Waiting.drop]
  split
  · rfl
  · simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero]
    exact List.take_of_length_le (by simp)

theorem Waiting.toList_pushed (items : List ByteArray) (w : Waiting) :
    (items.foldl .push w).toList = w.toList ++ items := by
  induction items generalizing w with
  | nil => simp
  | cons item items ih =>
    rw [List.foldl_cons, ih, Waiting.toList_push, List.append_assoc, List.singleton_append]

/-- The item of one event begins with the event's tag. -/
theorem item_tag (e : Session.Event) : (note [e]).data.toList.head? = some (eventParts e).1 := by
  rw [note_bytes]
  simp [frame_bytes]

theorem item_first (e : Session.Event) : (note [e]).data[0]? = some (eventParts e).1 := by
  rw [← item_tag, List.head?_eq_getElem?, Array.getElem?_toList]

/-- **An item is one a session can lose** exactly when its event is. -/
theorem lost_item (e : Session.Event) : lost (note [e]) = losable e := by
  rw [lost, item_first]
  cases e <;> rfl

/-- **An item is one whose loss a session shows** exactly when its event is. -/
theorem gaps_item (e : Session.Event) :
    gapOf e = if gaps (note [e]) then [.ptyOut gapLine] else [] := by
  rw [gaps, item_first]
  cases e <;> rfl

/-- What a holder that sheds drops of these items, with what weighs `more` after them
(`Ledger.sheds`). -/
def dropped (more : Nat) : List ByteArray → List ByteArray
  | [] => []
  | item :: rest =>
    if lateAhead ≤ ((item :: rest).map weight).sum + more then
      if lost item then item :: dropped more rest else dropped more rest
    else []

/-- What a holder that sheds keeps of these items, with what weighs `more` after them
(`Ledger.spares`). -/
def spared (more : Nat) : List ByteArray → List ByteArray
  | [] => []
  | item :: rest =>
    if lateAhead ≤ ((item :: rest).map weight).sum + more then
      if lost item then spared more rest else item :: spared more rest
    else item :: rest

theorem weighs_item : Ledger.weighs eventNotes = fun e => weight (note [e]) := rfl

theorem sheds_items (events : List Session.Event) :
    (Ledger.sheds eventNotes events).map (fun e => note [e]) =
      dropped 0 (events.map fun e => note [e]) := by
  induction events with
  | nil => rfl
  | cons e rest
    ih =>
    simp only [Ledger.sheds, dropped, weighs_item, List.map_cons, List.map_map, Function.comp_def,
      Nat.add_zero, lost_item]
    split
    · cases losable e <;> simp [← ih]
    · rfl

theorem spares_items (events : List Session.Event) :
    (Ledger.spares eventNotes events).map (fun e => note [e]) =
      spared 0 (events.map fun e => note [e]) := by
  induction events with
  | nil => rfl
  | cons e rest
    ih =>
    simp only [Ledger.spares, spared, weighs_item, List.map_cons, List.map_map, Function.comp_def,
      Nat.add_zero, lost_item]
    split
    · cases losable e <;> simp [← ih]
    · rfl

theorem gap_shown (events : List Session.Event) :
    ((events.flatMap gapOf).take 1).map (fun e => note [e]) =
      if (events.map fun e => note [e]).any gaps then [gapItem] else [] := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    rw [List.flatMap_cons, gaps_item, List.map_cons, List.any_cons]
    cases gaps (note [e])
    · simpa using ih
    · rfl

theorem dropped_under {more : Nat} {items : List ByteArray}
    (under : (items.map weight).sum + more < lateAhead) :
    dropped more items = [] ∧ spared more items = items := by
  cases items with
  | nil => exact ⟨rfl, rfl⟩
  | cons item rest => simp only [dropped, spared, Nat.not_le.mpr under, ↓reduceIte, and_self]

theorem dropped_kept {more : Nat} {items : List ByteArray}
    (kept : ∀ item ∈ items, lost item = false) :
    dropped more items = [] ∧ spared more items = items := by
  induction items with
  | nil => exact ⟨rfl, rfl⟩
  | cons item rest
    ih =>
    have ⟨nothing, whole⟩ := ih fun item mem => kept item (List.mem_cons_of_mem _ mem)
    simp only [dropped, spared, kept item List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      nothing, whole, ite_self, and_self]

theorem dropped_append (more : Nat) (first rest : List ByteArray) :
    dropped more (first ++ rest) =
        dropped ((rest.map weight).sum + more) first ++ dropped more rest ∧
      spared more (first ++ rest) =
        spared ((rest.map weight).sum + more) first ++ spared more rest := by
  induction first with
  | nil => exact ⟨rfl, rfl⟩
  | cons item first
    ih =>
    have sums :
      ((item :: (first ++ rest)).map weight).sum + more =
        ((item :: first).map weight).sum + ((rest.map weight).sum + more) := by
      simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
      omega
    simp only [List.cons_append, dropped, spared, sums]
    split
    · cases lost item <;> simp [ih.1, ih.2]
    · rename_i under
      have ⟨nothing, whole⟩ :=
        dropped_under (more := more) (items := rest)
          (by
            simp only [List.map_cons, List.sum_cons] at under
            omega)
      simp [nothing, whole]

theorem gap_size (gapped : Bool) :
    ((if gapped then [gapItem] else []).map (·.size)).sum = if gapped then gapItem.size else 0 := by
  cases gapped <;> rfl

theorem Untold.toList_push (u : Untold) (item : ByteArray) :
    (u.push item).toList = u.toList ++ [item] := by
  cases gapped : u.gapped <;> simp [Untold.push, Untold.toList, gapped]

theorem Untold.toList_after (told : List ByteArray) (u : Untold) :
    (Untold.after told u).toList = told ++ u.toList := by simp [Untold.after, Untold.toList]

theorem Untold.isEmpty_eq (u : Untold) : u.isEmpty = u.toList.isEmpty := by
  rw [Bool.eq_iff_iff]
  cases gapped : u.gapped <;> simp [Untold.isEmpty, Untold.toList, gapped, and_assoc]

/-- What shedding leaves (`Untold.shedOf`), of what a holder had yet to tell, of `items`, the oldest
of the rest of that, and of what follows them, which weighs `more`. -/
structure Shed (u : Untold) (held : Nat) (items : List ByteArray) (more : Nat)
    (out : Untold × Nat) : Prop where
  gapped : out.1.gapped = (u.gapped || (dropped more items).any gaps)
  kept : out.1.stuck.toList ++ out.1.front = u.stuck.toList ++ spared more items
  back : out.1.back = u.back
  ahead : out.1.ahead = (out.1.front.map weight).sum + more
  under : out.1.front ≠ [] → out.1.ahead < lateAhead
  stuck :
    (∀ item ∈ u.stuck.toList, lost item = false) → ∀ item ∈ out.1.stuck.toList, lost item = false
  held :
    ∀ rest : Nat,
      held =
          rest + (if u.gapped then gapItem.size else 0) + (u.stuck.toList.map (·.size)).sum +
            (items.map (·.size)).sum →
        out.2 =
          rest + (if out.1.gapped then gapItem.size else 0) +
            (out.1.stuck.toList.map (·.size)).sum +
            (out.1.front.map (·.size)).sum

theorem Untold.shedOf_shed (u : Untold) (held : Nat) (items : List ByteArray) (more : Nat)
    (ahead : u.ahead = (items.map weight).sum + more) :
    Shed u held items more (u.shedOf held items) := by
  induction items generalizing u held with
  | nil =>
    exact
      { gapped := by simp [Untold.shedOf, dropped]
        kept := by simp [Untold.shedOf, spared]
        back := rfl
        ahead := by simpa [Untold.shedOf] using ahead
        under := fun some => absurd rfl some
        stuck := fun kept => kept
        held := fun rest total => total }
  | cons item items
    ih =>
    have sum : u.ahead = weight item + (items.map weight).sum + more := by
      simpa only [List.map_cons, List.sum_cons] using ahead
    by_cases over : lateAhead ≤ u.ahead
    · have over' : lateAhead ≤ weight item + (items.map weight).sum + more := sum ▸ over
      by_cases lose : lost item = true
      · have next :=
          ih
            { u with
              gapped := u.gapped || gaps item, ahead := u.ahead - weight item }
            (held - item.size + if gaps item && !u.gapped then gapItem.size else 0)
            (by
              simp only; omega)
        have unfolded :
          u.shedOf held (item :: items) =
            Untold.shedOf
              { u with
                gapped := u.gapped || gaps item, ahead := u.ahead - weight item }
              (held - item.size + if gaps item && !u.gapped then gapItem.size else 0) items := by
          simp only [Untold.shedOf, over, lose, ↓reduceIte]
        rw [unfolded]
        exact
          { gapped := by
              rw [next.gapped]
              simp [dropped, over', lose, Bool.or_assoc]
            kept := by
              rw [next.kept]
              simp [spared, over', lose]
            back := next.back
            ahead := next.ahead
            under := next.under
            stuck := next.stuck
            held := fun rest total =>
              next.held rest
                (by
                  simp only [List.map_cons, List.sum_cons] at total
                  cases gapped : u.gapped <;> cases gaps item <;>
                    simp only [gapped, Bool.false_eq_true, ↓reduceIte, Bool.or_self, Bool.or_true,
                      Bool.or_false, Bool.and_self, Bool.not_false, Bool.not_true, Bool.and_false,
                      Bool.and_true] at total ⊢ <;>
                    omega) }
      · have next :=
          ih
            { u with
              stuck := u.stuck.push item, ahead := u.ahead - weight item }
            held
            (by
              simp only; omega)
        have unfolded :
          u.shedOf held (item :: items) =
            Untold.shedOf
              { u with
                stuck := u.stuck.push item, ahead := u.ahead - weight item }
              held items := by
          simp only [Untold.shedOf, over, lose, ↓reduceIte, Bool.false_eq_true]
        rw [unfolded]
        exact
          { gapped := by
              rw [next.gapped]
              simp [dropped, over', lose]
            kept := by
              rw [next.kept]
              simp [spared, over', lose]
            back := next.back
            ahead := next.ahead
            under := next.under
            stuck := fun kept =>
              next.stuck fun other mem => by
                rcases (by simpa using mem : other ∈ u.stuck.toList ∨ other = item) with old | new
                · exact kept other old
                · rw [new]
                  simpa using lose
            held := fun rest total =>
              next.held rest
                (by
                  simp only [List.map_cons, List.sum_cons] at total
                  simp only [Array.toList_push, List.map_append, List.sum_append, List.map_cons,
                    List.map_nil, List.sum_cons, List.sum_nil]
                  omega) }
    · have under : ¬lateAhead ≤ weight item + (items.map weight).sum + more := sum ▸ over
      have unfolded :
        u.shedOf held (item :: items) = ({ u with front := item :: items }, held) := by
        simp only [Untold.shedOf, over, ↓reduceIte]
      rw [unfolded]
      exact
        { gapped := by simp [dropped, under]
          kept := by simp [spared, under]
          back := rfl
          ahead := ahead
          under := fun _ => Nat.not_le.mp over
          stuck := fun kept => kept
          held := fun rest total => total }

/-- What a holder has yet to tell once it shed (`Untold.shed`), of what it had, and how many bytes
then wait. -/
structure Sheds (u : Untold) (held : Nat) (out : Untold × Nat) : Prop where
  list :
    out.1.toList =
      (if u.gapped || (dropped 0 (u.front ++ u.back.reverse)).any gaps then [gapItem] else []) ++
        u.stuck.toList ++
        spared 0 (u.front ++ u.back.reverse)
  ahead : out.1.ahead = ((out.1.front ++ out.1.back.reverse).map weight).sum
  stuck : ∀ item ∈ out.1.stuck.toList, lost item = false
  held :
    ∀ rest : Nat,
      held = rest + (u.toList.map (·.size)).sum → out.2 = rest + (out.1.toList.map (·.size)).sum

theorem Untold.shed_sheds (u : Untold) (held : Nat)
    (ahead : u.ahead = ((u.front ++ u.back.reverse).map weight).sum)
    (stuck : ∀ item ∈ u.stuck.toList, lost item = false) : Sheds u held (u.shed held) := by
  have first :=
    u.shedOf_shed held u.front ((u.back.reverse.map weight).sum)
      (by simpa only [List.map_append, List.sum_append] using ahead)
  have ⟨drops, spares⟩ := dropped_append 0 u.front u.back.reverse
  simp only [Nat.add_zero] at drops spares
  simp only [Untold.shed]
  generalize u.shedOf held u.front = one at first ⊢
  by_cases again : (one.1.front.isEmpty && decide (lateAhead ≤ one.1.ahead)) = true
  · simp only [again, ↓reduceIte]
    have none : one.1.front = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp again).1
    have ahead1 := first.ahead
    simp only [none, List.map_nil, List.sum_nil, Nat.zero_add] at ahead1
    have second :=
      Untold.shedOf_shed { one.1 with back := [] } one.2 one.1.back.reverse 0
        (by simp only [ahead1, first.back, Nat.add_zero])
    generalize Untold.shedOf { one.1 with back := [] } one.2 one.1.back.reverse = two at second ⊢
    have kept1 :
      one.1.stuck.toList = u.stuck.toList ++ spared ((u.back.reverse.map weight).sum) u.front := by
      simpa only [none, List.append_nil] using first.kept
    have back2 : two.1.back = [] := second.back
    exact
      { list := by
          rw [Untold.toList, back2, List.reverse_nil, List.append_nil, List.append_assoc,
            second.kept, second.gapped, first.gapped]
          simp only [kept1, first.back, drops, spares, List.any_append, Bool.or_assoc,
            List.append_assoc]
        ahead := by
          rw [second.ahead, back2]
          simp
        stuck := second.stuck (first.stuck stuck)
        held := fun rest total => by
          have h1 :=
            first.held (rest + (u.back.reverse.map (·.size)).sum)
              (by
                simp only [Untold.toList, List.map_append, List.sum_append, gap_size] at total ⊢
                omega)
          have h2 :=
            second.held rest
              (by
                simp only [none, first.back, List.map_nil, List.sum_nil] at h1 ⊢
                omega)
          simp only [Untold.toList, back2, List.map_append, List.sum_append, List.reverse_nil,
            List.map_nil, List.sum_nil, gap_size]
          omega }
  · simp only [again, Bool.false_eq_true, ↓reduceIte]
    have under : (u.back.reverse.map weight).sum + 0 < lateAhead := by
      have ahead1 := first.ahead
      by_cases none : one.1.front = []
      · simp only [none, List.isEmpty_nil, Bool.true_and, decide_eq_true_eq] at again
        simp only [none, List.map_nil, List.sum_nil, Nat.zero_add] at ahead1
        omega
      · have := first.under none
        omega
    have ⟨nothing, whole⟩ := dropped_under under
    exact
      { list := by
          rw [Untold.toList, first.gapped, first.back, drops, spares, nothing, whole,
            List.append_nil]
          simp only [List.append_assoc]
          rw [← List.append_assoc one.1.stuck.toList, first.kept, List.append_assoc]
        ahead := by
          rw [first.ahead, first.back]
          simp only [List.map_append, List.sum_append]
        stuck := first.stuck stuck
        held := fun rest total => by
          have h1 :=
            first.held (rest + (u.back.reverse.map (·.size)).sum)
              (by
                simp only [Untold.toList, List.map_append, List.sum_append, gap_size] at total ⊢
                omega)
          simp only [Untold.toList, first.back, List.map_append, List.sum_append, gap_size]
          omega }

theorem lost_gap : lost gapItem = true := by
  rw [gapItem, lost_item]
  rfl

theorem gaps_gap : gaps gapItem = true := by
  rw [gapItem, gaps, item_first]
  rfl

/-- **What a holder has yet to tell once it shed is what its ledger keeps of it**, item for item:
the item that says output was lost, once, then what it spares. -/
theorem Sheds.keeps {u : Untold} {held : Nat} {out : Untold × Nat} (h : Sheds u held out)
    {events : List Session.Event} (list : u.toList = events.map fun e => note [e])
    (stuck : ∀ item ∈ u.stuck.toList, lost item = false) :
    out.1.toList =
      (((Ledger.sheds eventNotes events).flatMap gapOf).take 1 ++
            Ledger.spares eventNotes events).map
        fun e => note [e] := by
  rw [List.map_append, gap_shown, sheds_items, spares_items, ← list, h.list]
  have ⟨drops, spares⟩ := dropped_append 0 u.stuck.toList (u.front ++ u.back.reverse)
  have ⟨nothing, whole⟩ :=
    dropped_kept (more := ((u.front ++ u.back.reverse).map weight).sum + 0) stuck
  rw [nothing, List.nil_append] at drops
  rw [whole] at spares
  cases gapped : u.gapped
  · simp only [Untold.toList, gapped, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      Bool.false_or, List.append_assoc, drops, spares]
  · simp only [Untold.toList, gapped, ↓reduceIte, Bool.true_or, List.append_assoc, List.cons_append,
      List.nil_append, dropped, spared, lost_gap]
    split
    · simp only [List.any_cons, gaps_gap, Bool.true_or, ↓reduceIte, List.cons_append,
        List.nil_append, spares]
    · rename_i under
      have ⟨_, rest⟩ :=
        dropped_under (more := 0) (items := u.front ++ u.back.reverse)
          (by
            simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at under ⊢
            omega)
      simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte, List.nil_append, rest]

/-- **What a holder keeps is what its history comes to.** -/
structure Keeps (s : State) (l : Ledger) : Prop where
  base : s.base = l.base
  short : l.since ≤ l.noted.length
  notes : s.notes.toList = l.noted.drop (l.noted.length - l.since)
  told : s.told.toList = (l.waiting.take l.told).map fun e => note [e]
  untold : s.untold.toList = l.untold.map fun e => note [e]
  ahead : s.untold.ahead = ((s.untold.front ++ s.untold.back.reverse).map weight).sum
  stuck : ∀ item ∈ s.untold.stuck.toList, lost item = false
  within : l.told ≤ l.waiting.length
  fresh : l.talking = true → l.late = false → l.told = l.waiting.length
  held : s.held = l.held eventNotes
  own : s.own = l.own
  ended : s.ended = l.ended
  discarded : s.discarded = l.discarded
  queue : spread s.queue = l.queue
  lines : s.lines = l.lines
  talking : s.talking = l.talking
  served : s.served = l.served
  alone : s.alone = l.alone
  deaths : s.deaths = l.deaths
  late : s.late = l.late
  failed : s.failed = l.failed
  here : s.here = l.here
  exe : s.exe = l.exe
  over : s.over = l.over
  asked : s.asked = l.asked
  stalls : s.stalls = l.stalls
  waits : s.waits = l.waits

theorem Keeps.since {s : State} {l : Ledger} (h : Keeps s l) : s.notes.size = l.since := by
  have := congrArg List.length h.notes
  have := h.short
  simp only [Array.length_toList, List.length_drop] at *
  omega

theorem Keeps.full {s : State} {l : Ledger} (h : Keeps s l) : s.full = l.full eventNotes := by
  simp only [State.full, Ledger.full, h.held]

theorem Keeps.items {s : State} {l : Ledger} (h : Keeps s l) :
    s.items = l.waiting.map fun e => note [e] := by
  rw [State.items, h.told, h.untold, Ledger.untold, ← List.map_append, List.take_append_drop]

theorem Keeps.size {s : State} {l : Ledger} (h : Keeps s l) : s.told.size = l.told := by
  rw [Waiting.size_eq, h.told, List.length_map, List.length_take, Nat.min_eq_left h.within]

theorem Keeps.idle {s : State} {l : Ledger} (h : Keeps s l) : s.idle = l.waiting.isEmpty := by
  have items : l.waiting.isEmpty = (s.told.toList ++ s.untold.toList).isEmpty := by
    rw [← State.items, h.items]
    cases l.waiting <;> rfl
  rw [items, State.idle, Untold.isEmpty_eq, Waiting.size_eq]
  cases s.told.toList <;> cases s.untold.toList <;> rfl

theorem Keeps.awaits {s : State} {l : Ledger} (h : Keeps s l) : s.awaits = l.awaits := by
  simp only [State.awaits, Ledger.awaits, h.talking, h.asked, h.idle]

theorem Keeps.wait {s : State} {l : Ledger} (h : Keeps s l) : s.wait = l.wait := by
  simp only [State.wait, Ledger.wait, h.awaits, h.over, h.waits, h.stalls]

theorem Keeps.next {s : State} {l : Ledger} (h : Keeps s l) : s.next = l.next := by
  simp only [State.next, Ledger.next, h.failed, h.exe]

theorem Keeps.owed {s : State} {l : Ledger} (h : Keeps s l) : countOf false s.queue = l.owed := by
  rw [countOf_spread, h.queue, Ledger.owed]

theorem Keeps.hears {s : State} {l : Ledger} (h : Keeps s l) : s.hears = l.hears := by
  simp only [State.hears, Ledger.hears, countOf_spread, h.queue, h.lines]

theorem Keeps.start {s : State} {l : Ledger} (h : Keeps s l) : s.start = l.start := by
  have waiting : s.items.length = l.waiting.length := by rw [h.items, List.length_map]
  simp only [State.start, Ledger.start, h.deaths, h.own, h.ended, h.discarded, h.owed, waiting,
    h.base, h.notes]

theorem Keeps.begin (exe : String) (own : Bool) (base : ByteArray) :
    Keeps (State.begin exe own base) (Ledger.begin exe own base) := by
  constructor <;>
    first
    | rfl
    | exact Nat.le_refl _
    | exact fun (talking : _ = true) _ => absurd talking (by simp [Ledger.begin])
    | exact fun _ mem => absurd mem (by simp [State.begin])

theorem sizes_folded (l : List ByteArray) (n : Nat) :
    l.foldl (fun n item => n + item.size) n = n + (l.map (·.size)).sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_assoc]

theorem weights_folded (l : List ByteArray) (n : Nat) :
    l.foldl (fun n item => n + weight item) n = n + (l.map weight).sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_assoc]

theorem sizes_noted (events : List Session.Event) :
    ((events.map fun e => note [e]).map (·.size)).sum =
      (events.map fun e => (eventNotes.note [e]).size).sum := by
  rw [List.map_map]
  rfl

theorem Keeps.sizes {s : State} {l : Ledger} (h : Keeps s l) :
    s.held =
      ((l.waiting.take l.told).map fun e => (eventNotes.note [e]).size).sum +
        (s.untold.toList.map (·.size)).sum := by
  rw [h.held, h.untold, sizes_noted, Ledger.held, Ledger.untold, ← List.sum_append, ←
    List.map_append, List.take_append_drop]

theorem Keeps.read {s : State} {l : Ledger} (h : Keeps s l) (e : Session.Event) :
    Keeps (s.read (note [e]))
      { l with
        waiting := l.waiting.take l.told ++ l.keeps eventNotes e,
        told := if l.talking && !l.late then l.told + 1 else l.told } := by
  have taken : (l.waiting.take l.told).length = l.told := by
    rw [List.length_take]
    exact Nat.min_eq_left h.within
  by_cases late : l.late = true
  · have shed := s.untold.shed_sheds s.held h.ahead h.stuck
    have kept := shed.keeps h.untold h.stuck
    have state :
      s.read (note [e]) =
        { s with
          untold := (s.untold.shed s.held).1.push (note [e]),
          held := (s.untold.shed s.held).2 + (note [e]).size } := by
      simp only [State.read, h.late, late, ↓reduceIte]
    have keeps :
      l.keeps eventNotes e =
        ((Ledger.sheds eventNotes l.untold).flatMap gapOf).take 1 ++
          Ledger.spares eventNotes l.untold ++
          [e] := by
      simp only [Ledger.keeps, late, ↓reduceIte]
    have same : (if l.talking && !l.late then l.told + 1 else l.told) = l.told := by simp [late]
    rw [state, keeps, same]
    exact
      { h with
        told := by
          show s.told.toList = ((l.waiting.take l.told ++ _).take l.told).map _
          rw [List.take_left' taken]
          exact h.told
        untold := by
          show
            ((s.untold.shed s.held).1.push (note [e])).toList =
              ((l.waiting.take l.told ++ _).drop l.told).map _
          rw [List.drop_left' taken, Untold.toList_push, kept]
          simp only [List.map_append, List.map_cons, List.map_nil]
        ahead := by
          show (s.untold.shed s.held).1.ahead + weight (note [e]) = _
          rw [shed.ahead]
          simp only [Untold.push, List.map_append, List.sum_append, List.reverse_cons,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          omega
        stuck := shed.stuck
        within := by
          show l.told ≤ (l.waiting.take l.told ++ _).length
          rw [List.length_append, taken]
          omega
        fresh := fun _ early => absurd late (by simp [show l.late = false from early])
        held := by
          show (s.untold.shed s.held).2 + (note [e]).size = Ledger.held eventNotes _
          rw [shed.held _ h.sizes, kept, sizes_noted]
          simp only [Ledger.held, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, eventNotes]
          omega }
  · have early : l.late = false := by simpa using late
    have keeps : l.keeps eventNotes e = l.untold ++ [e] := by
      simp only [Ledger.keeps, early, Bool.false_eq_true, ↓reduceIte]
    have waiting : l.waiting.take l.told ++ l.keeps eventNotes e = l.waiting ++ [e] := by
      rw [keeps, ← List.append_assoc, Ledger.untold, List.take_append_drop]
    have weighs :
      s.held + (note [e]).size = Ledger.held eventNotes { l with waiting := l.waiting ++ [e] } := by
      rw [h.held]
      simp [Ledger.held, List.sum_append, eventNotes]
    rw [waiting]
    by_cases talking : l.talking = true
    · have all := h.fresh talking early
      have none : s.untold.toList = [] := by
        rw [h.untold, Ledger.untold, all, List.drop_length]
        rfl
      have state :
        s.read (note [e]) =
          { s with
            told := s.told.push (note [e]), held := s.held + (note [e]).size } := by
        simp only [State.read, h.late, early, h.talking, talking, Bool.false_eq_true, ↓reduceIte]
      have more : (if l.talking && !l.late then l.told + 1 else l.told) = l.told + 1 := by
        simp [talking, early]
      rw [state, more]
      exact
        { h with
          told := by
            show (s.told.push (note [e])).toList = ((l.waiting ++ [e]).take (l.told + 1)).map _
            rw [Waiting.toList_push, h.told, all, List.take_length,
              List.take_of_length_le (by simp), List.map_append]
            rfl
          untold := by
            show s.untold.toList = ((l.waiting ++ [e]).drop (l.told + 1)).map _
            rw [none, List.drop_of_length_le (by simp [all])]
            rfl
          within := by
            show l.told + 1 ≤ (l.waiting ++ [e]).length
            simp [all]
          fresh := fun _ _ => by
            show l.told + 1 = (l.waiting ++ [e]).length
            simp [all]
          held := weighs }
    · have quiet : l.talking = false := by simpa using talking
      have state :
        s.read (note [e]) =
          { s with
            untold := s.untold.push (note [e]), held := s.held + (note [e]).size } := by
        simp only [State.read, h.late, early, h.talking, quiet, Bool.false_eq_true, ↓reduceIte]
      have same : (if l.talking && !l.late then l.told + 1 else l.told) = l.told := by simp [quiet]
      rw [state, same]
      exact
        { h with
          told := by
            show s.told.toList = ((l.waiting ++ [e]).take l.told).map _
            rw [List.take_append_of_le_length h.within]
            exact h.told
          untold := by
            show (s.untold.push (note [e])).toList = ((l.waiting ++ [e]).drop l.told).map _
            rw [Untold.toList_push, h.untold, List.drop_append_of_le_length h.within,
              List.map_append]
            rfl
          ahead := by
            show s.untold.ahead + weight (note [e]) = _
            rw [h.ahead]
            simp only [Untold.push, List.map_append, List.sum_append, List.reverse_cons,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            omega
          within := by
            show l.told ≤ (l.waiting ++ [e]).length
            have := h.within
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          fresh := fun talks _ => absurd talks (by simp [quiet])
          held := weighs }

theorem take_drop_min {α : Type} (w : List α) (n : Nat) {t : Nat} (within : t ≤ w.length) :
    (w.take t).drop n ++ w.drop t = w.drop (min n t) := by
  by_cases le : n ≤ t
  · rw [Nat.min_eq_left le, ←
      List.drop_append_of_le_length
        (by
          rw [List.length_take]; omega),
      List.take_append_drop]
  · rw [Nat.min_eq_right (by omega),
      List.drop_of_length_le
        (by
          rw [List.length_take]; omega),
      List.nil_append]

theorem take_drop_took {α : Type} (w : List α) (n : Nat) {t : Nat} (within : t ≤ w.length) :
    (w.take t).drop n = (w.drop (min n t)).take (t - min n t) := by
  rw [← List.drop_take]
  by_cases le : n ≤ t
  · rw [Nat.min_eq_left le]
  · rw [Nat.min_eq_right (by omega),
      List.drop_of_length_le
        (by
          rw [List.length_take]; omega),
      List.drop_of_length_le
        (by
          rw [List.length_take]; omega)]

theorem Keeps.left {s : State} {l : Ledger} (h : Keeps s l) (r : Round) :
    s.left r = { l with waiting := l.waiting.drop (l.takes r) }.held eventNotes := by
  have split :
    (l.waiting.map fun e => (note [e]).size).sum =
      ((l.waiting.take (l.takes r)).map fun e => (note [e]).size).sum +
        ((l.waiting.drop (l.takes r)).map fun e => (note [e]).size).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have taken :
    (s.told.first r.took).foldl (fun n item => n + item.size) 0 =
      ((l.waiting.take (l.takes r)).map fun e => (note [e]).size).sum := by
    rw [sizes_folded, Waiting.first_eq, h.told, ← List.map_take, List.take_take, List.map_map,
      Nat.zero_add]
    rfl
  have whole := h.held
  simp only [Ledger.held, eventNotes] at whole
  simp only [State.left, Ledger.held, eventNotes, taken, whole, split]
  omega

theorem Keeps.stays {s : State} {l : Ledger} (h : Keeps s l) (r : Round) :
    s.stays r = l.stays eventNotes r := by
  simp only [State.stays, Ledger.stays, Ledger.full, h.late, h.left]

theorem Keeps.flushes {s : State} {l : Ledger} (h : Keeps s l) (r : Round) :
    s.flushes r = l.flushes eventNotes r := by
  simp only [State.flushes, Ledger.flushes, h.talking, h.size, h.stays]

theorem Keeps.round {s : State} {l : Ledger} (h : Keeps s l) (r : Round) :
    Keeps (s.round r) (l.hear eventNotes (.said (.round r))) := by
  have within := h.within
  have flushes := h.flushes r
  have advances : (r.took != 0 || s.idle) = l.advances r := by
    rw [h.idle]
    rfl
  have short := h.short
  refine
    { base := h.base
      short := ?_
      notes := ?_
      told := ?_
      untold := ?_
      ahead := ?_
      stuck := ?_
      within := ?_
      fresh := ?_
      held := h.left r
      own := rfl
      ended := h.ended
      discarded := by simp only [State.round, Ledger.hear, h.discarded]
      queue := by simp only [State.round, Ledger.hear, spread_queued, h.queue]
      lines := h.lines
      talking := h.talking
      served := rfl
      alone := rfl
      deaths := by simp only [State.round, Ledger.hear, advances, h.deaths]
      late := h.stays r
      failed := h.failed
      here := h.here
      exe := by simp only [State.round, Ledger.hear, h.here, h.exe]
      over := h.over
      asked := by simp only [State.round, Ledger.hear, advances, h.asked]
      stalls := by simp only [State.round, Ledger.hear, advances, h.talking, h.stalls]
      waits := by simp only [State.round, Ledger.hear, advances, h.talking, h.waits] }
  · simp only [Ledger.hear]
    split
    · exact short
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · simp only [State.round, Ledger.hear]
    split
    · exact h.notes
    · rw [List.length_append, List.length_singleton,
        show l.noted.length + 1 - (l.since + 1) = l.noted.length - l.since by omega,
        List.drop_append_of_le_length (by omega), ← h.notes, Array.toList_push]
  · by_cases flush : l.flushes eventNotes r = true
    · simp only [State.round, Ledger.hear, flushes, flush, ↓reduceIte, Waiting.toList_pushed,
        Waiting.toList_drop, h.told, h.untold, Ledger.untold, List.take_length]
      rw [← List.map_drop, ← List.map_append, take_drop_min _ _ within]
      rfl
    · simp only [State.round, Ledger.hear, flushes, flush, Bool.false_eq_true, ↓reduceIte,
        Waiting.toList_drop, h.told]
      rw [← List.map_drop, take_drop_took _ _ within]
      rfl
  · by_cases flush : l.flushes eventNotes r = true
    · simp only [State.round, Ledger.hear, Ledger.untold, flushes, flush, ↓reduceIte,
        List.drop_length]
      rfl
    · simp only [State.round, Ledger.hear, Ledger.untold, flushes, flush, Bool.false_eq_true,
        ↓reduceIte, h.untold, List.drop_drop]
      rw [show l.takes r + (l.told - l.takes r) = l.told by
          simp only [Ledger.takes]; omega]
  · by_cases flush : l.flushes eventNotes r = true
    · simp only [State.round, flushes, flush, ↓reduceIte]
      rfl
    · simp only [State.round, flushes, flush, Bool.false_eq_true, ↓reduceIte]
      exact h.ahead
  · by_cases flush : l.flushes eventNotes r = true
    · simp only [State.round, flushes, flush, ↓reduceIte]
      exact fun _ mem => absurd mem (by simp)
    · simp only [State.round, flushes, flush, Bool.false_eq_true, ↓reduceIte]
      exact h.stuck
  · by_cases flush : l.flushes eventNotes r = true
    · simp only [Ledger.hear, flush, ↓reduceIte]
      exact Nat.le_refl _
    · simp only [Ledger.hear, flush, Bool.false_eq_true, ↓reduceIte, List.length_drop, Ledger.takes]
      omega
  · intro talking early
    have flush : l.flushes eventNotes r = true := by
      have talks : l.talking = true := talking
      have leaves : l.stays eventNotes r = false := early
      simp [Ledger.flushes, talks, leaves]
    simp only [Ledger.hear, flush, ↓reduceIte]

theorem Keeps.unheard {s : State} {l : Ledger} (h : Keeps s l) :
    Keeps s.unheard
      { l with
        talking := false, asked := false, waits := l.waits + 1, told := 0 } :=
  { h with
    told := rfl
    untold := by
      show (Untold.after s.told.toList s.untold).toList = (l.waiting.drop 0).map _
      rw [Untold.toList_after, ← State.items, h.items]
      rfl
    ahead := by
      show
        (s.told.toList ++ (if s.untold.gapped then [gapItem] else []) ++
                s.untold.stuck.toList).foldl
            (fun n item => n + weight item) s.untold.ahead =
          ((s.told.toList ++ (if s.untold.gapped then [gapItem] else []) ++ s.untold.stuck.toList ++
                  s.untold.front ++
                  s.untold.back.reverse).map
              weight).sum
      rw [weights_folded, h.ahead]
      simp only [List.map_append, List.sum_append]
      omega
    stuck := fun _ mem => absurd mem (by simp [State.unheard, Untold.after])
    within := Nat.zero_le _
    fresh := fun (talking : false = true) _ => absurd talking (by simp)
    talking := rfl
    asked := rfl
    waits := congrArg (· + 1) h.waits }

theorem Keeps.died {s : State} {l : Ledger} (h : Keeps s l) (soon : Bool) :
    Keeps (s.died soon) (l.hear eventNotes (.died soon)) :=
  { h.unheard with
    served := rfl
    alone := rfl
    here := rfl
    deaths := by simp only [State.died, Ledger.hear, h.alone, h.deaths]
    failed := by simp only [State.died, Ledger.hear, h.served, h.failed] }

theorem Keeps.step {s : State} {l : Ledger} (h : Keeps s l) (e : Event) :
    Keeps (Hold.step s e).1 (l.hear eventNotes e) := by
  cases e with
  | read item =>
    exact
      { h.read item with
        ended := by simp only [Hold.step, Ledger.hear, h.ended]
        lines := by simp only [Hold.step, Ledger.hear, h.lines]
        waits := by simp only [Hold.step, Ledger.hear, h.awaits, h.waits] }
  | said word =>
    cases word with
    | here exe =>
      exact
        { h with
          told := by
            show s.all.toList = (l.waiting.take l.waiting.length).map _
            rw [State.all, Waiting.toList_pushed, ← State.items, h.items, List.take_length]
          untold := by
            show ({} : Untold).toList = (l.waiting.drop l.waiting.length).map _
            rw [List.drop_length]
            rfl
          ahead := rfl
          stuck := fun _ mem => absurd mem (by simp [Hold.step])
          within := Nat.le_refl _
          fresh := fun _ _ => rfl
          talking := rfl
          served := rfl
          alone := rfl
          here := rfl
          waits := congrArg (· + 1) h.waits }
    | alone => exact { h with alone := rfl }
    | round r => exact h.round r
    | base after packed =>
      have short := h.short
      have since := h.since
      refine
        { h with
          base := rfl
          short := by
            simp only [Ledger.hear]; omega
          notes := ?_ }
      simp only [Hold.step, Ledger.hear, Array.toList_extract, List.extract_eq_take_drop, since]
      rw [List.take_of_length_le
          (by
            simp; omega),
        h.notes, List.drop_drop]
      congr 1
      omega
    | pause => exact h.unheard
    | over => exact { h with over := rfl }
  | took bytes =>
    exact
      { h with
        queue := by simp only [Hold.step, Ledger.hear, (spread_readOf bytes s.queue).1, h.queue] }
  | died soon => exact h.died soon
  | opened line =>
    exact
      { h with
        lines := by simp only [Hold.step, Ledger.hear, h.ended, h.lines]
        asked := by simp only [Hold.step, Ledger.hear, Ledger.nudges, h.asked, h.awaits, h.over]
        waits := by simp only [Hold.step, Ledger.hear, h.awaits, h.waits] }
  | typed line input =>
    exact
      { h with
        queue := by simp only [Hold.step, Ledger.hear, spread_queued, h.queue]
        lines := by simp only [Hold.step, Ledger.hear, h.lines] }
  | left line => exact { h with lines := by simp only [Hold.step, Ledger.hear, h.lines] }
  | late =>
    exact
      { h with
        late := by simp only [Hold.step, Ledger.hear, h.late, h.full]
        fresh := fun talking early => h.fresh talking (Bool.or_eq_false_iff.mp early).1 }
  | silent =>
    exact
      { h with
        stalls := by simp only [Hold.step, Ledger.hear, h.awaits, h.over, h.stalls]
        waits := congrArg (· + 1) h.waits }

theorem Keeps.trace {s : State} {l : Ledger} (h : Keeps s l) (heard : List Event) :
    Keeps (Session.trace Hold.step s heard).1 (heard.foldl (Ledger.hear eventNotes) l) := by
  induction heard generalizing s l with
  | nil => exact h
  | cons e heard ih => exact ih (h.step e)

/-- **A holder keeps what its history comes to**, whatever it heard. -/
theorem keeps_after (exe : String) (own : Bool) (base : ByteArray) (heard : List Event) :
    Keeps (holder.after exe own base heard) (Ledger.after eventNotes exe own base heard) :=
  (Keeps.begin exe own base).trace heard

/-! ## A holder does what its ledger says -/

theorem Keeps.reads {s : State} {l : Ledger} (h : Keeps s l) : s.reads = l.reads eventNotes := by
  simp only [State.reads, Ledger.reads, h.full, h.late]

/-- **What a holder that keeps what its history comes to does as it hears a thing is what its ledger
says**, in the same order. -/
theorem step_does {s : State} {l : Ledger} (kept : Keeps s l) (e : Event) :
    (step s e).2 = l.does eventNotes e := by
  have some_ (l : List Bool) : (l.count false != 0) = l.contains false := by
    rw [Bool.eq_iff_iff]
    simp [List.count_eq_zero]
  cases e with
  | read item =>
    cases talking : l.talking <;> cases late : l.late <;>
      simp [step, Ledger.does, Ledger.tells, Ledger.gives, Ledger.answers, Ledger.staffs,
        kept.talking, kept.late, kept.lines, talking, late, eventNotes]
  | said word =>
    cases word with
    | here exe =>
      simp [step, Ledger.does, Ledger.tells, Ledger.gives, Ledger.answers, Ledger.staffs,
        kept.start, kept.items, eventNotes]
    | round
      r =>
      simp only [step, Ledger.does, Ledger.tells, Ledger.gives, Ledger.answers, Ledger.staffs,
        kept.flushes, kept.untold, List.map_nil, List.append_nil]
      cases l.flushes eventNotes r <;> simp [eventNotes]
    | alone
    | base _ _
    | pause
    | over => rfl
  | took
    bytes =>
    simp only [step, Ledger.does, Ledger.tells, Ledger.gives, Ledger.answers, Ledger.staffs,
      kept.talking, (spread_readOf bytes s.queue).2, kept.queue, some_]
    split <;> rfl
  | died soon =>
    have after := kept.died soon
    simp only [step, Ledger.does, Ledger.tells, Ledger.gives, Ledger.answers, Ledger.staffs,
      List.map_nil, List.nil_append, after.next, after.failed, after.over]
    rfl
  | opened line =>
    cases awaits : l.awaits <;> cases over : l.over <;> cases ended : l.ended <;>
      simp [step, Ledger.does, Ledger.tells, Ledger.gives, Ledger.answers, Ledger.staffs,
        Ledger.nudges, kept.ended, kept.awaits, kept.over, awaits, over, ended]
  | typed line input =>
    simp [step, Ledger.does, Ledger.tells, Ledger.gives, Ledger.answers, Ledger.staffs]
  | left line =>
    simp [step, Ledger.does, Ledger.tells, Ledger.gives, Ledger.answers, Ledger.staffs, kept.lines]
  | late => rfl
  | silent =>
    simp [step, Ledger.does, Ledger.tells, Ledger.gives, Ledger.answers, Ledger.staffs, kept.awaits,
      kept.over]

theorem holder_exact_holds : HolderExact eventNotes holder :=
  ⟨rfl, fun _ _ _ _ => rfl, fun exe own base heard =>
    have kept := keeps_after exe own base heard
    ⟨kept.hears, kept.reads, kept.wait, step_does kept⟩⟩

/-! ## No item sticks -/

theorem go_length (sizes : List Nat) (room : Nat) : takes.go room sizes ≤ sizes.length := by
  induction sizes generalizing room with
  | nil => exact Nat.le_refl _
  | cons n rest ih =>
    simp only [takes.go, List.length_cons]
    split
    · have := ih (room - n); omega
    · omega

theorem go_one (sizes : List Nat) (room : Nat) (some : sizes ≠ []) : 1 ≤ takes.go room sizes := by
  cases sizes with
  | nil => exact absurd rfl some
  | cons n rest =>
    simp only [takes.go]
    split <;> omega

theorem go_room (sizes : List Nat) (room : Nat) (space : 0 < room) :
    (sizes.take (takes.go room sizes - 1)).sum < room := by
  induction sizes generalizing room with
  | nil => simpa [takes.go] using space
  | cons n rest ih =>
    simp only [takes.go]
    split
    · rename_i fits
      have others := ih (room - n) (by omega)
      cases rest with
      | nil => simpa [takes.go] using space
      | cons m rest =>
        have one := go_one (m :: rest) (room - n) (by simp)
        obtain ⟨k, count⟩ : ∃ k, takes.go (room - n) (m :: rest) = k + 1 :=
          ⟨takes.go (room - n) (m :: rest) - 1, by omega⟩
        rw [count] at others ⊢
        simp only [Nat.add_sub_cancel] at others
        rw [show 1 + (k + 1) - 1 = k + 1 by omega, List.take_succ_cons, List.sum_cons]
        omega
    · simpa using space

theorem no_item_sticks_holds : NoItemSticks worker := by
  refine ⟨fun waited taken sizes => ?_, fun deaths taken e => rfl⟩
  change
    takes waited taken sizes ≤ sizes.length ∧
      (sizes ≠ [] → 1 ≤ takes waited taken sizes) ∧
      (taken < waited → takes waited taken sizes ≤ 1) ∧
      (sizes.take (takes waited taken sizes - 1)).sum < readAhead
  have room : 0 < readAhead := by decide
  unfold takes
  split
  · refine ⟨Nat.min_le_right _ _, fun some => ?_, fun _ => Nat.min_le_left _ _, ?_⟩
    · have := List.length_pos_iff.mpr some
      omega
    · rw [show min 1 sizes.length - 1 = 0 by omega]
      exact room
  · rename_i none
    exact
      ⟨go_length sizes readAhead, go_one sizes readAhead, fun some => absurd some none,
        go_room sizes readAhead room⟩

/-! ## The end of a worker costs nothing -/

section CostsNothing

variable {V Plan : Type} (M : Machine V Plan)

theorem trace_state_append (s : M.State) (pre post : List Session.Event) :
    (Session.trace M.step s (pre ++ post)).1 =
      (Session.trace M.step (Session.trace M.step s pre).1 post).1 := by
  induction pre generalizing s with
  | nil => rfl
  | cons e pre ih => exact ih (M.step s e).1

/-- What a session asked as it ended, over a history in two parts: what the later says, when it says
anything. -/
theorem endingOf_append (s : M.State) (pre post : List Session.Event) :
    endingOf M s (pre ++ post) =
      if (endingOf M (Session.trace M.step s pre).1 post).isEmpty then endingOf M s pre
      else endingOf M (Session.trace M.step s pre).1 post := by
  induction pre generalizing s with
  | nil =>
    change endingOf M s post = if (endingOf M s post).isEmpty = true then [] else endingOf M s post
    by_cases none : (endingOf M s post).isEmpty = true
    · rw [ite_eq_left none]
      exact List.isEmpty_iff.mp none
    · rw [ite_eq_right none]
  | cons e pre ih =>
    simp only [List.cons_append, endingOf, ih, Session.trace]
    by_cases none : (endingOf M (Session.trace M.step (M.step s e).1 pre).1 post).isEmpty = true
    · simp only [none, ↓reduceIte]
    · simp only [none, ↓reduceIte, Bool.false_eq_true]

/-- What a worker's start comes to, over the events of the notes. -/
theorem resume_folded (events : List Session.Event) (s : M.State)
    (ending : List (Session.Effect Plan)) :
    events.foldl
        (fun (st, ending) e =>
          let (st, effects) := M.step st e
          (st, if effects.any (·.exits) then effects else ending))
        (s, ending) =
      ((Session.trace M.step s events).1,
        if (endingOf M s events).isEmpty then ending else endingOf M s events) := by
  induction events generalizing s ending with
  | nil => rfl
  | cons e events ih =>
    simp only [List.foldl_cons, ih, Session.trace, endingOf]
    split
    · split
      · rename_i exits
        have some : (M.step s e).2 ≠ [] := by
          intro none
          rw [none] at exits
          cases exits
        simp [some]
      · rfl
    · simp

/-- **What a holder's workers said is true of the session**, which began at `s₀`: each round's note
is one, and the base is the session as every round but the noted ones left it, running. -/
structure Tells (s₀ : M.State) (l : Ledger) : Prop where
  short : l.since ≤ l.noted.length
  reads : ∀ n ∈ l.noted, (eventsOf n).isSome = true
  base :
    (M.unpack l.base).map Prod.fst = some (Session.trace M.step s₀ (l.before eventNotes l.since)).1
  running : endingOf M s₀ (l.before eventNotes l.since) = []

variable {M}

theorem Tells.step {s₀ : M.State} {l : Ledger} (h : Tells M s₀ l) {e : Event}
    (honest : l.Honest M eventNotes s₀ e) : Tells M s₀ (l.hear eventNotes e) := by
  cases e with
  | read item => exact ⟨h.short, h.reads, h.base, h.running⟩
  | said word =>
    cases word with
    | round r =>
      have short := h.short
      have before :
        (l.hear eventNotes (.said (.round r))).before eventNotes
            (l.hear eventNotes (.said (.round r))).since =
          l.before eventNotes l.since := by
        simp only [Ledger.before, Ledger.hear]
        split
        · rfl
        · rw [List.length_append, List.length_singleton,
            show l.noted.length + 1 - (l.since + 1) = l.noted.length - l.since by omega,
            List.take_append_of_le_length (by omega)]
      refine
        ⟨?_, ?_, by
          rw [before]; exact h.base, by
          rw [before]; exact h.running⟩
      · simp only [Ledger.hear]
        split
        · exact short
        · simp only [List.length_append, List.length_cons, List.length_nil]
          omega
      · simp only [Ledger.hear]
        split
        · exact h.reads
        · intro n mem
          rw [List.mem_append, List.mem_singleton] at mem
          rcases mem with mem | rfl
          · exact h.reads n mem
          · exact honest
    | base after packed =>
      obtain ⟨le, unpacked, running⟩ := honest
      have since : min after l.since = after := by omega
      have short := h.short
      refine ⟨?_, h.reads, ?_, ?_⟩
      · simp only [Ledger.hear, since]
        omega
      · simp only [Ledger.hear, since]
        exact unpacked
      · simp only [Ledger.hear, since]
        exact running
    | _ => exact ⟨h.short, h.reads, h.base, h.running⟩
  | took bytes => exact ⟨h.short, h.reads, h.base, h.running⟩
  | died soon => exact ⟨h.short, h.reads, h.base, h.running⟩
  | opened line => exact ⟨h.short, h.reads, h.base, h.running⟩
  | typed line input => exact ⟨h.short, h.reads, h.base, h.running⟩
  | left line => exact ⟨h.short, h.reads, h.base, h.running⟩
  | late => exact ⟨h.short, h.reads, h.base, h.running⟩
  | silent => exact ⟨h.short, h.reads, h.base, h.running⟩

theorem Tells.trace {s₀ : M.State} {l : Ledger} (h : Tells M s₀ l) (heard : List Event)
    (honest : AllHonest M eventNotes s₀ l heard) :
    Tells M s₀ (heard.foldl (Ledger.hear eventNotes) l) := by
  induction heard generalizing l with
  | nil => exact h
  | cons e heard ih => exact ih (h.step honest.1) honest.2

theorem notes_read {notes : List ByteArray} (reads : ∀ n ∈ notes, (eventsOf n).isSome = true) :
    notes.mapM eventsOf = some (notes.map fun n => (eventsOf n).getD []) := by
  induction notes with
  | nil => rfl
  | cons n notes
    ih =>
    obtain ⟨events, read⟩ := Option.isSome_iff_exists.mp (reads n List.mem_cons_self)
    simp [List.mapM_cons, read, ih fun m mem => reads m (List.mem_cons_of_mem _ mem)]

/-- **A worker takes up the session that every round led to.** -/
theorem resume_start {s₀ : M.State} {l : Ledger} (h : Tells M s₀ l) :
    resume M l.start =
      (M.unpack l.base).map fun r =>
        { st := (Session.trace M.step s₀ (l.before eventNotes 0)).1, world := r.2,
          ending :=
            endingOf M s₀ (l.before eventNotes 0) ++ if l.discarded then discard else [] } := by
  have whole :
    l.before eventNotes 0 =
      l.before eventNotes l.since ++ (l.start.notes.map fun n => (eventsOf n).getD []).flatten := by
    simp only [Ledger.before, Nat.sub_zero, List.take_length, Ledger.start, eventNotes]
    rw [← List.flatMap_def, ← List.flatMap_append, List.take_append_drop]
  have reads : ∀ n ∈ l.start.notes, (eventsOf n).isSome = true := fun n mem =>
    h.reads n (List.mem_of_mem_drop mem)
  have base := h.base
  simp only [resume]
  cases unpacked : M.unpack l.base with
  | none => simp [Ledger.start, unpacked]
  | some r =>
    obtain ⟨st, world⟩ := r
    rw [unpacked] at base
    simp only [Option.map_some, Option.some.injEq] at base
    subst base
    have again : M.unpack l.start.base = M.unpack l.base := rfl
    simp only [again, unpacked, Option.bind_eq_bind, Option.bind_some, notes_read reads,
      Option.map_some]
    rw [resume_folded, whole, trace_state_append, endingOf_append, h.running]
    rfl

end CostsNothing

/-- **The end of a worker costs the session nothing.** -/
theorem workers_cost_nothing_holds {V Plan : Type} (M : Machine V Plan) (exe : String) (own : Bool)
    (base : ByteArray) (s₀ : M.State) (heard : List Event)
    (began : (M.unpack base).map Prod.fst = some s₀)
    (honest : AllHonest M eventNotes s₀ (Ledger.begin exe own base) heard) :
    WorkersCostNothing eventNotes worker M exe own base s₀ heard :=
  resume_start (Tells.trace ⟨Nat.le_refl _, fun n mem => (by cases mem), began, rfl⟩ heard honest)

/-! ## The wrong talks -/

/-- A headline of what a channel gives is of one that keeps all, among others. -/
theorem of_kept {P : (List UInt8 → List UInt8) → Prop}
    (h : ∀ read : List UInt8 → List UInt8, Os.Channel.Kept read → P read) : P id :=
  h id fun _ => rfl

theorem talk_exact_rejects_unheld_holds :
    ¬∀ read : List UInt8 → List UInt8,
        Os.Channel.Kept read → TalkExact (Talk.forgetsHeld talk) eventNotes wire read := by
  intro h
  have := ((of_kept h).2.2.2.1 "" 0 true).symm.trans (begun_begins "" 0 false)
  simp at this

theorem talk_exact_rejects_told_cut_holds :
    ¬∀ read : List UInt8 → List UInt8,
        Os.Channel.Kept read → TalkExact (Talk.losesTold talk) eventNotes wire read := by
  intro h
  have cut := (of_kept h).1 [] .mark 1 (by decide +kernel)
  have whole := heardWhole (read := id) (fun _ => rfl) told_framed [] .mark 1 (by decide +kernel)
  simp only [Talk.losesTold, talk] at cut
  rw [whole] at cut
  revert cut
  decide +kernel

theorem talk_exact_rejects_said_cut_holds :
    ¬∀ read : List UInt8 → List UInt8,
        Os.Channel.Kept read → TalkExact (Talk.losesSaid talk) eventNotes wire read := by
  intro h
  have cut := (of_kept h).2.1 [] .pause 1 (by decide +kernel)
  have whole := heardWhole (read := id) (fun _ => rfl) said_framed [] .pause 1 (by decide +kernel)
  simp only [Talk.losesSaid, talk] at cut
  rw [whole] at cut
  revert cut
  decide +kernel

theorem talk_exact_rejects_answer_cut_holds :
    ¬∀ read : List UInt8 → List UInt8,
        Os.Channel.Kept read → TalkExact (Talk.readsCut talk) eventNotes wire read := by
  intro h
  exact absurd (((of_kept h).2.2.1 0).2 0 (by decide +kernel)) (by simp [Talk.readsCut])

theorem talk_exact_rejects_events_lost_holds :
    ¬∀ read : List UInt8 → List UInt8,
        Os.Channel.Kept read → TalkExact talk (Notes.losesLast eventNotes) wire read := by
  intro h
  have noted := (of_kept h).2.2.2.2 [.checkpointLate] (by simp)
  simp only [Notes.losesLast, eventNotes, eventsOf_note [.checkpointLate] (by simp)] at noted
  simp at noted

theorem talk_frozen_rejects_undirected_holds :
    ¬TalkFrozen (Talk.forgetsDirs talk) eventNotes wire := by
  intro h
  exact absurd (h.2.1 "" "") (by decide +kernel)

theorem talk_frozen_rejects_renamed_holds : ¬TalkFrozen (Talk.renames talk) eventNotes wire := by
  intro h
  exact absurd (h.2.2.1 "" 0 false) (by decide +kernel)

theorem talk_frozen_rejects_told_renumbered_holds :
    ¬TalkFrozen (Talk.renumbersTold talk) eventNotes wire := by
  intro h
  exact absurd (h.2.2.2.1 .mark) (by decide +kernel)

theorem talk_frozen_rejects_said_renumbered_holds :
    ¬TalkFrozen (Talk.renumbersSaid talk) eventNotes wire := by
  intro h
  exact absurd (h.2.2.2.2.1 .pause) (by decide +kernel)

theorem talk_frozen_rejects_recounted_holds : ¬TalkFrozen (Talk.recounts talk) eventNotes wire := by
  intro h
  exact absurd (h.2.2.2.2.2.1 0) (by decide +kernel)

theorem talk_frozen_rejects_events_renumbered_holds :
    ¬TalkFrozen talk (Notes.renumbered eventNotes) wire := by
  intro h
  exact absurd (h.2.2.2.2.2.2.1 [.checkpointLate]) (by decide +kernel)

theorem talk_frozen_rejects_asks_renumbered_holds :
    ¬TalkFrozen talk (Notes.renumbersAsks eventNotes) (Wire.Codec.renumbersAsks wire) := by
  intro h
  have noted := h.2.2.2.2.2.2.2.1
  simp only [Notes.renumbersAsks, talk_frozen_holds.2.2.2.2.2.2.2.1] at noted
  simp [asked1, Notes.swapAsks, Wire.Codec.swapAsks] at noted

/-- The bytes of one frame of no word and no event known. -/
theorem talk_refuses_rejects_told_guess_holds :
    ¬TalkRefuses (Talk.guesses talk) eventNotes worker := by
  intro h
  have none := h.1 255 [] (by decide)
  simp [Talk.guesses] at none

theorem talk_refuses_rejects_said_guess_holds :
    ¬TalkRefuses (Talk.guessesSaid talk) eventNotes worker := by
  intro h
  have none := h.2.2.1 255 [] (by decide)
  simp [Talk.guessesSaid] at none

theorem talk_refuses_rejects_events_guess_holds :
    ¬TalkRefuses talk (Notes.guesses eventNotes) worker := by
  intro h
  have none := h.2.2.2.1 255 [] (by decide)
  simp [Notes.guesses] at none

/-! ## The wrong holders and workers -/

/-- What a holder held to its ledger does as it hears `e` after `heard`, from an empty base. -/
theorem HolderExact.does {H : Holder} (h : HolderExact eventNotes H) (heard : List Event)
    (e : Event) :
    (H.step (H.after "" false .empty heard) e).2 =
      (Ledger.after eventNotes "" false .empty heard).does eventNotes e :=
  (h.2.2 "" false .empty heard).2.2.2 e

/-- The lines a holder held to its ledger reads after `heard`. -/
theorem HolderExact.hears {H : Holder} (h : HolderExact eventNotes H) (heard : List Event) :
    H.hears (H.after "" false .empty heard) =
      (Ledger.after eventNotes "" false .empty heard).hears := (h.2.2 "" false .empty heard).1

/-- Whether a holder held to its ledger reads the program's output after `heard`. -/
theorem HolderExact.reads {H : Holder} (h : HolderExact eventNotes H) (heard : List Event) :
    H.reads (H.after "" false .empty heard) =
      (Ledger.after eventNotes "" false .empty heard).reads eventNotes :=
  (h.2.2 "" false .empty heard).2.1

/-- The wait of a holder held to its ledger for its worker after `heard`. -/
theorem HolderExact.awaits {H : Holder} (h : HolderExact eventNotes H) (heard : List Event) :
    H.awaits (H.after "" false .empty heard) =
      (Ledger.after eventNotes "" false .empty heard).wait := (h.2.2 "" false .empty heard).2.2.1

theorem holder_exact_rejects_repeating_holds : ¬HolderExact eventNotes (Holder.repeats holder) :=
  fun h => absurd (h.does [] (.died false)) (by decide +kernel)

theorem holder_exact_rejects_hanging_up_holds : ¬HolderExact eventNotes (Holder.hangsUp holder) :=
  fun h => absurd (h.does [] (.died false)) (by decide +kernel)

theorem holder_exact_rejects_asking_nothing_holds :
    ¬HolderExact eventNotes (Holder.asksNothing holder) := fun h =>
  absurd (h.does [] (.said (.round { asks := [.stop] }))) (by decide +kernel)

theorem holder_exact_rejects_giving_nothing_holds :
    ¬HolderExact eventNotes (Holder.givesNothing holder) := fun h =>
  absurd (h.does [] (.said (.round { input := ⟨#[13]⟩ }))) (by decide +kernel)

theorem holder_exact_rejects_typing_nothing_holds :
    ¬HolderExact eventNotes (Holder.typesNothing holder) := fun h =>
  absurd (h.does [] (.typed 0 ⟨#[13]⟩)) (by decide +kernel)

theorem holder_exact_rejects_typing_through_workers_holds :
    ¬HolderExact eventNotes (Holder.typesThroughWorkers holder) := fun h =>
  absurd (h.does [] (.typed 0 ⟨#[13]⟩)) (by decide +kernel)

theorem holder_exact_rejects_unturned_holds : ¬HolderExact eventNotes (Holder.keepsTurns holder) :=
  fun h => absurd (h.hears [.opened 0, .opened 1, .typed 0 ⟨#[13]⟩]) (by decide +kernel)

/-- A byte array of as many bytes as a holder keeps typed for its program. -/
theorem typed_much : ∃ input : ByteArray, typeAhead ≤ input.size :=
  ⟨⟨Array.replicate typeAhead 0⟩, by simp [ByteArray.size]⟩

theorem holder_exact_rejects_unbounded_holds :
    ¬HolderExact eventNotes (Holder.hearsAlways holder) := by
  intro h
  obtain ⟨input, much⟩ := typed_much
  have held := h.hears [.opened 0, .typed 0 input]
  have full : (Ledger.after eventNotes "" false .empty [.opened 0, .typed 0 input]).hears = [] := by
    simp [Ledger.after, Ledger.begin, Ledger.hear, Ledger.hears, much]
  rw [full] at held
  have one :
    (Holder.hearsAlways holder).hears
        ((Holder.hearsAlways holder).after "" false .empty [.opened 0, .typed 0 input]) =
      [0] := by
    simp [Holder.hearsAlways, Holder.after, trace, holder, State.begin, step]
  rw [one] at held
  cases held

theorem holder_exact_rejects_answering_none_holds :
    ¬HolderExact eventNotes (Holder.answersNone holder) := fun h =>
  absurd (h.does [.opened 0] (.left 0)) (by decide +kernel)

theorem holder_exact_rejects_uncounted_holds :
    ¬HolderExact eventNotes (Holder.countsNothing holder) := fun h =>
  absurd (h.does [.opened 0, .typed 0 ⟨#[13]⟩] (.left 0)) (by decide +kernel)

theorem holder_exact_rejects_left_open_holds : ¬HolderExact eventNotes (Holder.leavesOpen holder) :=
  fun h => absurd (h.does [.opened 0] (.read (.childExited (.exited 0)))) (by decide +kernel)

theorem holder_exact_rejects_forgetting_notes_holds :
    ¬HolderExact eventNotes (Holder.forgetsNotes holder) := fun h =>
  absurd (h.does [.said (.round { note := note [.checkpointLate] })] (.said (.here "")))
    (by decide +kernel)

theorem holder_exact_rejects_forgetting_items_holds :
    ¬HolderExact eventNotes (Holder.forgetsItems holder) := fun h =>
  absurd (h.does [.read .checkpointLate] (.said (.here ""))) (by decide +kernel)

theorem holder_exact_rejects_telling_taken_holds :
    ¬HolderExact eventNotes (Holder.tellsTaken holder) := fun h =>
  absurd
    (h.does [.said (.here ""), .read .checkpointLate, .said (.round { took := 1 })]
      (.said (.here "")))
    (by decide +kernel)

theorem holder_exact_rejects_telling_typed_holds :
    ¬HolderExact eventNotes (Holder.tellsTyped holder) := fun h =>
  absurd (h.does [.said (.here ""), .typed 0 ⟨#[13]⟩] (.took 1)) (by decide +kernel)

theorem holder_exact_rejects_talking_on_holds : ¬HolderExact eventNotes (Holder.talksOn holder) :=
  fun h =>
  absurd (h.does [.said (.here ""), .said (.round { input := ⟨#[13]⟩ }), .said .pause] (.took 1))
    (by decide +kernel)

theorem holder_exact_rejects_forgetting_deaths_holds :
    ¬HolderExact eventNotes (Holder.forgetsDeaths holder) := fun h =>
  absurd (h.does [.said .alone, .died false] (.said (.here ""))) (by decide +kernel)

theorem holder_exact_rejects_blaming_items_holds :
    ¬HolderExact eventNotes (Holder.blamesItems holder) := fun h =>
  absurd (h.does [.died false] (.said (.here ""))) (by decide +kernel)

/-- An item of output is larger than the output. -/
theorem output_size (chunk : List UInt8) : chunk.length < (note [.ptyOut chunk]).size := by
  have large := note_size (.ptyOut chunk)
  rw [← bytes_length] at large
  simpa only [eventParts, toByteArray_toList] using large

/-- One read may come to as much as a holder reads ahead, or keeps for a worker that is late, and
is not the line that stands in place of output lost. -/
theorem large_item (n : Nat) : ∃ e, n < (note [e]).size ∧ isGap e = false := by
  refine ⟨.ptyOut (List.replicate n 0), ?_, beq_eq_false_iff_ne.mpr fun same => ?_⟩
  · have large := output_size (List.replicate n 0)
    rwa [List.length_replicate] at large
  · have can : (0x18 : UInt8) ∈ List.replicate n (0 : UInt8) := by
      rw [same]
      exact List.mem_cons_self
    exact absurd (List.eq_of_mem_replicate can) (by decide)

/-- Output may come to as much as a holder keeps for a worker that is late. -/
theorem large_output (n : Nat) : ∃ chunk : List UInt8, n < (note [.ptyOut chunk]).size :=
  ⟨List.replicate n 0, by simpa using output_size (List.replicate n 0)⟩

/-- What a holder tells a worker that comes once it lost output, of which as much waited as it keeps
for a worker that is late: the line that stands in its place, before what it read since. -/
theorem lost_told {chunk : List UInt8} (large : lateAhead < (note [.ptyOut chunk]).size) :
    Effect.tell (.item (note [.ptyOut gapLine])) ∈
      (Ledger.after eventNotes "" false .empty
            [.read (.ptyOut chunk), .late, .read (.ptyOut [])]).does
        eventNotes (.said (.here "")) := by
  have ahead : readAhead ≤ lateAhead := by decide
  have full : readAhead ≤ (note [.ptyOut chunk]).size := by omega
  have most : lateAhead ≤ max leastItem (note [.ptyOut chunk]).size := by omega
  have waiting :
    (Ledger.after eventNotes "" false .empty
          [.read (.ptyOut chunk), .late, .read (.ptyOut [])]).waiting =
      [.ptyOut gapLine, .ptyOut []] := by
    simp [Ledger.after, Ledger.begin, Ledger.hear, Ledger.keeps, Ledger.untold, Ledger.sheds,
      Ledger.spares, Ledger.weighs, Ledger.full, Ledger.held, losable, gapOf, eventNotes, full,
      most]
  simp only [Ledger.does, Ledger.tells, waiting]
  simp [eventNotes]

theorem holder_exact_rejects_losing_untold_holds :
    ¬HolderExact eventNotes (Holder.losesUntold eventNotes holder) := by
  intro h
  obtain ⟨chunk, large⟩ := large_output lateAhead
  have told := h.does [.read (.ptyOut chunk), .late, .read (.ptyOut [])] (.said (.here ""))
  have among := lost_told large
  rw [← told] at among
  exact absurd (List.mem_filter.mp among).2 (by simp [eventNotes])

/-- An item of output is its tag, its length and its bytes. -/
theorem output_bytes (chunk : List UInt8) :
    (note [.ptyOut chunk]).size = 1 + (wNat chunk.length).length + chunk.length := by
  rw [← bytes_length (note [.ptyOut chunk]), note_bytes]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    frame_bytes, List.length_cons, List.length_append, bytes_length, eventParts, toByteArray_size]
  omega

/-- Two outputs whose items are one item are one output. -/
theorem output_noted {a b : List UInt8} (same : note [.ptyOut a] = note [.ptyOut b]) : a = b := by
  have read (chunk : List UInt8) : eventsOf (note [.ptyOut chunk]) = some [.ptyOut chunk] :=
    eventsOf_note _ fun id m mem => by simp at mem
  have one := read a
  rw [same, read b] at one
  simpa using one.symm

/-- Output may weigh as much with one item more as a holder keeps for a worker that is late, be
fewer bytes than that with two, and is not the line that stands in place of output lost. -/
theorem heavy_output :
    ∃ chunk : List UInt8,
      lateAhead ≤ (note [.ptyOut chunk]).size + leastItem ∧
        (note [.ptyOut chunk]).size + 2 * (note [.ptyOut []]).size < lateAhead ∧
        chunk ≠ gapLine := by
  refine ⟨List.replicate (lateAhead - leastItem) 0, ?_, ?_, fun same => ?_⟩
  · have large := output_size (List.replicate (lateAhead - leastItem) 0)
    rw [List.length_replicate] at large
    have : leastItem ≤ lateAhead := by decide
    omega
  · have size := output_bytes (List.replicate (lateAhead - leastItem) 0)
    have short := wNat_length_le (lateAhead - leastItem) 4 (by omega) (by decide)
    have small := output_bytes []
    have one := wNat_length_le 0 1 (by omega) (by decide)
    rw [List.length_replicate] at size
    rw [List.length_nil] at small
    have : lateAhead - leastItem + 9 < lateAhead := by decide
    omega
  · have can : (0x18 : UInt8) ∈ List.replicate (lateAhead - leastItem) (0 : UInt8) := by
      rw [same]
      exact List.mem_cons_self
    exact absurd (List.eq_of_mem_replicate can) (by decide)

/-- What a holder tells a worker that comes once its workers were late and it read two items after
output that weighs as much with one item more as it keeps for such a worker: the line that stands in
place of that output, though all it read is fewer bytes. -/
theorem heavy_told {chunk : List UInt8}
    (heavy : lateAhead ≤ (note [.ptyOut chunk]).size + leastItem)
    (few : (note [.ptyOut chunk]).size + 2 * (note [.ptyOut []]).size < lateAhead) :
    Effect.tell (.item (note [.ptyOut gapLine])) ∈
      (Ledger.after eventNotes "" false .empty
            [.read (.ptyOut chunk), .late, .read (.ptyOut []), .read (.ptyOut [])]).does
        eventNotes (.said (.here "")) := by
  have ahead : readAhead + leastItem ≤ lateAhead := by decide
  have tiny : ¬lateAhead ≤ leastItem := by decide
  have full : readAhead ≤ (note [.ptyOut chunk]).size := by omega
  have small : max leastItem (note [.ptyOut []]).size = leastItem := by
    have size := output_bytes []
    have one := wNat_length_le 0 1 (by omega) (by decide)
    rw [List.length_nil] at size
    have : 2 ≤ leastItem := by decide
    omega
  have under : ¬lateAhead ≤ max leastItem (note [.ptyOut chunk]).size := by omega
  have over : lateAhead ≤ max leastItem (note [.ptyOut chunk]).size + leastItem := by omega
  have waiting :
    (Ledger.after eventNotes "" false .empty
          [.read (.ptyOut chunk), .late, .read (.ptyOut []), .read (.ptyOut [])]).waiting =
      [.ptyOut gapLine, .ptyOut [], .ptyOut []] := by
    simp [Ledger.after, Ledger.begin, Ledger.hear, Ledger.keeps, Ledger.untold, Ledger.sheds,
      Ledger.spares, Ledger.weighs, Ledger.full, Ledger.held, losable, gapOf, eventNotes, full,
      small, under, over, tiny]
  simp only [Ledger.does, Ledger.tells, waiting]
  simp [eventNotes]

theorem holder_exact_rejects_counting_bytes_holds :
    ¬HolderExact eventNotes (Holder.countsBytes eventNotes holder) := by
  intro h
  obtain ⟨chunk, heavy, few, other⟩ := heavy_output
  have told :=
    h.does [.read (.ptyOut chunk), .late, .read (.ptyOut []), .read (.ptyOut [])] (.said (.here ""))
  have among := heavy_told heavy few
  rw [← told] at among
  have kept :
    ((Holder.countsBytes eventNotes holder).after "" false .empty
          [.read (.ptyOut chunk), .late, .read (.ptyOut []), .read (.ptyOut [])]).1 =
      [note [.ptyOut chunk], note [.ptyOut []], note [.ptyOut []]] :=
    rfl
  generalize
    (Holder.countsBytes eventNotes holder).after "" false .empty
      [.read (.ptyOut chunk), .late, .read (.ptyOut []), .read (.ptyOut [])] =
    st at among kept
  change
    Effect.tell (.item (note [.ptyOut gapLine])) ∈
      (if (st.1.map (·.size)).sum < lateAhead then
        (Effect.tell (.start st.2.start) :: st.2.items.map fun item => .tell (.item item)).take 1 ++
          st.1.map fun item => .tell (.item item)
      else
        Effect.tell (.start st.2.start) :: st.2.items.map fun item => .tell (.item item)) at among
  have under :
    ([note [.ptyOut chunk], note [.ptyOut []], note [.ptyOut []]].map (·.size)).sum <
      lateAhead := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  rw [kept] at among
  simp only [under, ↓reduceIte] at among
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    Effect.tell.injEq, Told.item.injEq] at among
  rcases among with same | same | same
  · exact other (output_noted same).symm
  · exact absurd (output_noted same) (by simp [gapLine])
  · exact absurd (output_noted same) (by simp [gapLine])

theorem holder_exact_rejects_counting_on_holds : ¬HolderExact eventNotes (Holder.countsOn holder) :=
  fun h => absurd (h.2.1 { wait := some ⟨0, 1000⟩, ms := 500 } 0 true (some ⟨1, 1000⟩)) (by decide)

theorem holder_exact_rejects_counting_frozen_holds :
    ¬HolderExact eventNotes (Holder.countsFrozen holder) := fun h =>
  absurd (h.2.1 { wait := some ⟨0, 10000⟩ } 5000 true (some ⟨0, 10000⟩)) (by decide)

theorem holder_exact_rejects_counting_starts_holds :
    ¬HolderExact eventNotes (Holder.countsStarts holder) := fun h =>
  absurd (h.2.1 { wait := some ⟨0, 10000⟩ } 500 false (some ⟨0, 10000⟩)) (by decide)

theorem holder_exact_rejects_forgetting_discard_holds :
    ¬HolderExact eventNotes (Holder.forgetsDiscard holder) := fun h =>
  absurd (h.does [.said (.round { discards := true })] (.said (.here ""))) (by decide +kernel)

theorem holder_exact_rejects_starting_none_holds :
    ¬HolderExact eventNotes (Holder.startsNone holder) := fun h =>
  absurd (h.does [] (.died false)) (by decide +kernel)

theorem holder_exact_rejects_starting_same_holds :
    ¬HolderExact eventNotes (Holder.startsSame holder) := fun h =>
  absurd (h.does [.died true] (.died true)) (by decide +kernel)

theorem holder_exact_rejects_trusting_holds : ¬HolderExact eventNotes (Holder.trusts holder) :=
  fun h => absurd (h.does [.died false] (.died false)) (by decide +kernel)

theorem holder_exact_rejects_no_nap_holds : ¬HolderExact eventNotes (Holder.napsNever holder) :=
  fun h => absurd (h.does [] (.died true)) (by decide +kernel)

theorem holder_exact_rejects_ending_too_holds : ¬HolderExact eventNotes (Holder.endsToo holder) :=
  fun h => absurd (h.does [] (.died false)) (by decide +kernel)

theorem holder_exact_rejects_reading_never_holds :
    ¬HolderExact eventNotes (Holder.readsNever holder) := fun h =>
  absurd (h.reads []) (by decide +kernel)

/-- What a holder reads while more waits for its worker than it reads ahead, before the worker is
late: nothing. -/
theorem held_up {e : Session.Event} (large : readAhead < (note [e]).size) :
    (Ledger.after eventNotes "" false .empty [.read e]).reads eventNotes = false := by
  have full : readAhead ≤ (note [e]).size := by omega
  simp [Ledger.after, Ledger.begin, Ledger.hear, Ledger.reads, Ledger.keeps, Ledger.untold,
    Ledger.full, Ledger.held, eventNotes, full]

theorem holder_exact_rejects_reading_always_holds :
    ¬HolderExact eventNotes (Holder.readsAlways holder) := by
  intro h
  obtain ⟨e, large, -⟩ := large_item readAhead
  have reads := h.reads [.read e]
  rw [held_up large] at reads
  cases reads

theorem holder_exact_rejects_waiting_for_good_holds :
    ¬HolderExact eventNotes (Holder.waitsForGood holder) := by
  intro h
  obtain ⟨e, large, -⟩ := large_item readAhead
  have reads := h.reads [.read e, .late]
  have still :
    (Holder.waitsForGood holder).reads
        ((Holder.waitsForGood holder).after "" false .empty [.read e, .late]) =
      holder.reads (holder.after "" false .empty [.read e]) :=
    rfl
  have late : (Ledger.after eventNotes "" false .empty [.read e, .late]).reads eventNotes = true :=
    Bool.not_or_self ((Ledger.after eventNotes "" false .empty [.read e]).full eventNotes)
  rw [still, holder_exact_holds.reads, held_up large, late] at reads
  cases reads

theorem holder_exact_rejects_waiting_long_holds :
    ¬HolderExact eventNotes (Holder.waitsLong holder) := fun h => absurd h.1 (by decide)

theorem holder_exact_rejects_late_for_good_holds :
    ¬HolderExact eventNotes (Holder.lateForGood holder) := by
  intro h
  obtain ⟨e, large, -⟩ := large_item readAhead
  have full : readAhead ≤ (note [e]).size := by omega
  have reads := h.reads [.said (.here ""), .read e, .late, .said (.round { took := 1 }), .read e]
  have caught :
    (Ledger.after eventNotes "" false .empty
            [.said (.here ""), .read e, .late, .said (.round { took := 1 }), .read e]).reads
        eventNotes =
      false := by
    have none : ¬readAhead ≤ 0 := by decide
    simp [Ledger.after, Ledger.begin, Ledger.hear, Ledger.reads, Ledger.keeps, Ledger.untold,
      Ledger.takes, Ledger.stays, Ledger.flushes, Ledger.full, Ledger.held, eventNotes, full, none]
  rw [caught] at reads
  cases reads

/-- What a daemon keeps for a session that keeps nothing. -/
def noWorld : Handoff.World :=
  { listenFd := 0, ptyFd := 0, childPid := 1, signals := (0, 0), locks := [], conns := [],
    ptyIn := [], login := false, asker := 0 }

/-- A session that counts the events it steps, and asks its daemon to exit as a stop ends it: all
that a holder's kills need of one. -/
def counting : Machine Unit Unit where
  State := Nat
  boot _ _ _ := 0
  load _ := none
  step n e :=
    (n + 1,
      match e with
      | .stopped _ => [.exit]
      | _ => [])
  peers _ := []
  snapshot _ := { vt := (), cwd := "", fields := [] }
  scan _ := .ground
  status _ := { progress := none, running := false, unseen := false, asks := false }
  owned _ :=
    { title := "", asks := false, notice := none, commands := {}, observed := none, ready := false,
      status := none, progress := none }
  saves _ := {}
  wake _ := none
  record _ := []
  metadata _ := []
  infoText _ := []
  outcomeFields _ := []
  endingFields _ := []
  bootVt _ := ()
  save _ _ := none
  pack _ _ := none
  unpack _ := some (0, noWorld)

/-- What the kills read of a session taken up: how many events it stepped, and whether its ending
asked anything. -/
def shown (r : Option (Resumed Nat Unit)) : Option (Nat × Bool) :=
  r.map fun r => (r.st, r.ending.isEmpty)

/-- A note reads as its event. -/
theorem one_noted (e : Session.Event) (quiet : ∀ id m, e ≠ .msg id m) :
    eventsOf (note [e]) = some [e] :=
  eventsOf_note [e] fun id m mem => absurd (List.mem_singleton.mp mem).symm (quiet id m)

/-- What a worker said of one event it stepped. -/
def stepped (e : Session.Event) : Event := .said (.round { note := note [e] })

theorem stepped_honest (e : Session.Event) (quiet : ∀ id m, e ≠ .msg id m) :
    AllHonest counting eventNotes (0 : Nat) (Ledger.begin "" false .empty) [stepped e] :=
  ⟨by simp only [stepped, Ledger.Honest, eventNotes, one_noted e quiet, Option.isSome_some],
    trivial⟩

/-- A note of an event is not empty. -/
theorem note_full (e : Session.Event) : (note [e]).isEmpty = false := by
  have := note_size e
  simp only [ByteArray.isEmpty, beq_eq_false_iff_ne, ne_eq]
  omega

/-- What a holder of a session that counts tells a worker once the session stepped one event. -/
theorem stepped_start (e : Session.Event) :
    (Ledger.after eventNotes "" false .empty [stepped e]).start =
      { deaths := 0, own := true, ended := false, discarded := false, owed := 0, waiting := 0,
        base := .empty, notes := [note [e]] } := by
  simp [Ledger.after, Ledger.begin, Ledger.hear, Ledger.start, Ledger.owed, stepped, note_full e,
    Ledger.advances]

/-- A session that counts steps events that move it, whose note reads back and is not empty. -/
theorem counting_moves :
    ∃ events : List Session.Event,
      eventNotes.events (eventNotes.note events) = some events ∧
        (eventNotes.note events).isEmpty = false ∧
        (trace counting.step (0 : Nat) events).1 ≠ (0 : Nat) :=
  ⟨[.checkpointLate], one_noted .checkpointLate nofun, note_full _, Nat.succ_ne_zero 0⟩

/-- The kill of a worker that takes a session up otherwise than linger's: one shows it in a session
that counts, of some history. -/
theorem kills_counting {W : Worker} (heard : List Event)
    (honest : AllHonest counting eventNotes (0 : Nat) (Ledger.begin "" false .empty) heard)
    (broken :
      shown (W.resume counting (Ledger.after eventNotes "" false .empty heard).start) ≠
        shown (worker.resume counting (Ledger.after eventNotes "" false .empty heard).start)) :
    ¬∀ {V Plan : Type} (M : Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Event),
        (M.unpack base).map Prod.fst = some s₀ →
          AllHonest M eventNotes s₀ (Ledger.begin exe own base) heard →
          WorkersCostNothing eventNotes W M exe own base s₀ heard := by
  intro h
  have wrong := h counting "" false .empty (0 : Nat) heard rfl honest
  have right := workers_cost_nothing_holds counting "" false .empty (0 : Nat) heard rfl honest
  exact broken (congrArg shown (wrong.trans right.symm))

/-- A session that counts, taken up once it stepped one event: it stepped one, and asks what that
asked. -/
theorem stepped_shown (e : Session.Event) (quiet : ∀ id m, e ≠ .msg id m) :
    shown (worker.resume counting (Ledger.after eventNotes "" false .empty [stepped e]).start) =
      some (1, (counting.step (0 : Nat) e).2.isEmpty) := by
  rw [stepped_start]
  change shown (resume counting _) = _
  cases e <;> simp [resume, one_noted _ quiet, counting, shown, Session.Effect.exits]

theorem workers_cost_nothing_rejects_skipping_notes_holds :
    ¬∀ {V Plan : Type} (M : Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Event),
        (M.unpack base).map Prod.fst = some s₀ →
          AllHonest M eventNotes s₀ (Ledger.begin exe own base) heard →
          WorkersCostNothing eventNotes (Worker.skipsNotes worker) M exe own base s₀ heard := by
  have quiet : ∀ id m, Session.Event.checkpointLate ≠ .msg id m := by
    intro _ _ is
    cases is
  refine kills_counting [stepped .checkpointLate] (stepped_honest .checkpointLate quiet) ?_
  rw [stepped_shown .checkpointLate quiet]
  simp [Worker.skipsNotes, worker, resume, counting, shown]

theorem workers_cost_nothing_rejects_untold_ending_holds :
    ¬∀ {V Plan : Type} (M : Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Event),
        (M.unpack base).map Prod.fst = some s₀ →
          AllHonest M eventNotes s₀ (Ledger.begin exe own base) heard →
          WorkersCostNothing eventNotes (Worker.endsUntold worker) M exe own base s₀ heard := by
  have quiet : ∀ id m, Session.Event.stopped .unknown ≠ .msg id m := by
    intro _ _ is
    cases is
  refine kills_counting [stepped (.stopped .unknown)] (stepped_honest (.stopped .unknown) quiet) ?_
  have asks : (counting.step (0 : Nat) (.stopped .unknown)).2.isEmpty = false := rfl
  rw [stepped_shown (.stopped .unknown) quiet, stepped_start, asks]
  intro same
  cases taken : (Worker.endsUntold worker).resume counting _ with
  | none =>
    rw [taken] at same
    cases same
  | some
    r =>
    have bare : r.ending = [] := by
      simp only [Worker.endsUntold, Option.map_eq_some_iff] at taken
      obtain ⟨_, -, rfl⟩ := taken
      rfl
    rw [taken] at same
    have some : r.ending.isEmpty = false := by
      injection same with pair
      exact (Prod.mk.inj pair).2
    rw [bare] at some
    cases some

theorem workers_cost_nothing_rejects_kept_discarded_holds :
    ¬∀ {V Plan : Type} (M : Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Event),
        (M.unpack base).map Prod.fst = some s₀ →
          AllHonest M eventNotes s₀ (Ledger.begin exe own base) heard →
          WorkersCostNothing eventNotes (Worker.keepsDiscarded worker) M exe own base s₀ heard := by
  refine
    kills_counting [.said (.round { discards := true })]
      ⟨(by decide +kernel : (eventsOf .empty).isSome = true), trivial⟩ ?_
  simp [Ledger.after, Ledger.begin, Ledger.hear, Ledger.start, Worker.keepsDiscarded, worker,
    resume, counting, shown, discard, ByteArray.isEmpty]

theorem talk_refuses_rejects_unread_note_holds :
    ¬TalkRefuses talk eventNotes (Worker.skipsUnread eventNotes worker) := by
  intro h
  have unread : eventsOf (framed 255 []).toByteArray = none := by decide +kernel
  have none :=
    h.2.2.2.2 counting
      { deaths := 0, own := true, ended := false, discarded := false, owed := 0, waiting := 0,
        base := .empty, notes := [(framed 255 []).toByteArray] }
      ⟨_, List.mem_cons_self, unread⟩
  simp [Worker.skipsUnread, worker, eventNotes, unread, resume, counting] at none

/-- A holder may begin with a session of any machine. -/
theorem workers_cost_nothing_applies_holds :
    ∃ (V Plan : Type) (M : Machine V Plan) (exe : String) (own : Bool) (base : ByteArray) (s₀ :
      M.State) (heard : List Event) (_ : (M.unpack base).map Prod.fst = some s₀),
      AllHonest M eventNotes s₀ (Ledger.begin exe own base) heard :=
  ⟨Unit, Unit, counting, "", false, .empty, (0 : Nat), [stepped .checkpointLate], rfl,
    stepped_honest .checkpointLate
      (by
        intro _ _ is; cases is)⟩

theorem no_item_sticks_rejects_taking_none_holds : ¬NoItemSticks (Worker.takesNone worker) := by
  intro h
  exact absurd ((h.1 1 0 [1]).2.1 (by decide)) (by decide +kernel)

theorem no_item_sticks_rejects_taking_all_holds : ¬NoItemSticks (Worker.takesAll worker) := by
  intro h
  exact absurd ((h.1 1 0 [1, 1]).2.2.1 (by decide)) (by decide +kernel)

theorem no_item_sticks_rejects_taking_all_soon_holds :
    ¬NoItemSticks (Worker.takesAllSoon worker) := by
  intro h
  exact absurd ((h.1 3 1 [1, 1]).2.2.1 (by decide)) (by decide +kernel)

theorem no_item_sticks_rejects_passing_nothing_holds :
    ¬NoItemSticks (Worker.passesNothing worker) := by
  intro h
  exact absurd (congrArg (List.any · isGap) (h.2 3 0 (.ptyOut []))) (by decide +kernel)

theorem no_item_sticks_rejects_passing_ends_holds : ¬NoItemSticks (Worker.passesEnds worker) := by
  intro h
  exact absurd (congrArg List.length (h.2 3 0 (.stopped .unknown))) (by decide +kernel)

theorem no_item_sticks_rejects_passing_on_holds : ¬NoItemSticks (Worker.passesOn worker) := by
  intro h
  exact absurd (congrArg (List.any · isGap) (h.2 3 1 (.ptyOut []))) (by decide +kernel)

theorem no_item_sticks_rejects_passing_untold_holds :
    ¬NoItemSticks (Worker.passesUntold worker) := by
  intro h
  exact absurd (congrArg List.length (h.2 3 0 (.ptyOut []))) (by decide +kernel)

end Linger.Session.Hold

namespace Linger.Session

/-! ## The bundles, field by field -/

/-- linger's talk names the directories of a command line as `Hold.within` does. -/
theorem talk_within : talk.within = Hold.within := rfl

/-- linger's talk begins a word's frame as `Hold.begins` does. -/
theorem talk_begins : talk.begins = Hold.begins := rfl

/-- linger's talk reads how a word's frame begins as `Hold.begun` does. -/
theorem talk_begun : talk.begun = Hold.begun := rfl

/-- linger's holder tells its worker a word in the chunks `Hold.tell` gives. -/
theorem talk_tell : talk.tell = Hold.tell := rfl

/-- linger's worker says its holder a word in the chunks `Hold.say` gives. -/
theorem talk_say : talk.say = Hold.say := rfl

/-- linger's worker reads its holder's words as `Hold.toldOf` reads each frame. -/
theorem talk_told : talk.told = Hold.words Hold.toldOf := rfl

/-- linger's holder reads its worker's words as `Hold.saidOf` reads each frame. -/
theorem talk_said : talk.said = Hold.words Hold.saidOf := rfl

/-- What linger's holder says on a line as it closes it is `Hold.answer`. -/
theorem talk_answer : talk.answer = Hold.answer := rfl

/-- What a line's client reads of it is `Hold.answered`. -/
theorem talk_answered : talk.answered = Hold.answered := rfl

/-- linger's notes hold events as `Hold.note` writes them. -/
theorem eventNotes_note : eventNotes.note = Hold.note := rfl

/-- linger's notes read as `Hold.eventsOf` reads them. -/
theorem eventNotes_events : eventNotes.events = Hold.eventsOf := rfl

/-- linger's holder's states are `Hold.State`'s. -/
theorem holder_State : holder.State = Hold.State := rfl

/-- linger's holder starts as `Hold.State.begin`. -/
theorem holder_begin : holder.begin = Hold.State.begin := rfl

/-- linger's holder steps as `Hold.step` does. -/
theorem holder_step : holder.step = Hold.step := rfl

/-- linger's holder reads its program as `Hold.State.reads` says. -/
theorem holder_reads : holder.reads = Hold.State.reads := rfl

/-- linger's holder leaves its program's output unread for `Hold.heldMs` at once. -/
theorem holder_patience : holder.patience = Hold.heldMs := rfl

/-- linger's holder reads the lines `Hold.State.hears` lists. -/
theorem holder_hears : holder.hears = Hold.State.hears := rfl

/-- linger's holder waits for its worker as `Hold.State.wait` says. -/
theorem holder_awaits : holder.awaits = Hold.State.wait := rfl

/-- linger's worker takes a session up as `Hold.resume` does. -/
theorem worker_resume {V Plan : Type} (M : Machine V Plan) : worker.resume M = Hold.resume M := rfl

/-- linger's worker takes as many items a round as `Hold.takes` says. -/
theorem worker_takes : worker.takes = Hold.takes := rfl

/-- linger's worker steps for an item what `Hold.steps` says. -/
theorem worker_steps : worker.steps = Hold.steps := rfl

end Linger.Session
