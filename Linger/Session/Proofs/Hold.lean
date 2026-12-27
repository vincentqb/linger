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
* `asked_done_once`, `typing_waits_for_program`, `lines_answered`, `holder_tells`, `worker_follows`,
  `program_never_held`: the holder's machine keeps to the ledger of what it heard (`Ledger.hear`),
  step by step (`Keeps`).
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
  have left : (if j = 0 then b else b.extract j b.size) = rest.toByteArray := by
    split
    · rename_i first
      subst first
      exact
        bytes_ext
          (by
            rw [toByteArray_toList]; exact after.2)
    · apply bytes_ext
      rw [toByteArray_toList, ← after.2, ByteArray.data_extract, Array.toList_extract,
        List.extract_eq_take_drop]
      exact List.take_of_length_le (by simp)
  simp only [frames, read, left]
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
  | dropped id
    bytes =>
    have same : natB (natB .empty id) bytes = (wNat id ++ wNat bytes).toByteArray :=
      bytes_ext (by rw [natB_appends, natB_bytes, toByteArray_toList])
    simp only [eventParts, eventBytes, framed_bytes, Handoff.count_eq_wNat, same]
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

/-- A message is one its peer reads whole when its payload fits and, one of an unknown tag or of
keys, it is as `Wire.Msg.WF` asks. -/
theorem wf_of {m : Wire.Msg} (short : m.payload.length ≤ Wire.maxPayload)
    (unknown : ∀ t p, m = .unknown t p → Wire.knownTag t = false)
    (keys : ∀ ks, m = .keys ks → (ks.map Wire.Key.weight).sum ≤ Wire.maxPayload) : m.WF := by
  cases m with
  | unknown t p => exact ⟨short, unknown t p rfl⟩
  | keys ks => exact ⟨short, keys ks rfl⟩
  | _ => exact ⟨short, True.intro⟩

/-- A message that a decoder read reads again from its own bytes. -/
theorem decodeMsg_again {t : UInt8} {p : List UInt8} (short : p.length ≤ Wire.maxPayload) :
    Wire.decodeMsg (Wire.decodeMsg t p).tag (Wire.decodeMsg t p).payload = Wire.decodeMsg t p := by
  have long := Wire.decodeMsg_payload_le t p short
  by_cases own : (Wire.decodeMsg t p).tag = t ∧ (Wire.decodeMsg t p).payload = p
  · rw [own.1, own.2]
  · refine Wire.decodeMsg_roundtrip _ (wf_of long ?_ ?_)
    · intro t' p' unknown
      rw [unknown] at own
      exfalso
      apply own
      revert unknown
      fun_cases Wire.decodeMsg t p <;> intro unknown <;>
        first
        | cases unknown
        | skip
      · rename_i is
        unfold Wire.decodeAttach at unknown
        split at unknown <;> cases unknown
        exact ⟨is.symm, rfl⟩
      · rename_i is
        unfold Wire.decodeKeys at unknown
        split at unknown
        · split at unknown <;> cases unknown
          exact ⟨is.symm, rfl⟩
        · cases unknown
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
    · intro ks
      fun_cases Wire.decodeMsg t p <;> intro keys <;>
        first
        | cases keys
        | skip
      · unfold Wire.decodeAttach at keys
        split at keys <;> cases keys
      · unfold Wire.decodeKeys at keys
        split at keys
        · split at keys
          · cases keys
            assumption
          · cases keys
        · cases keys
      · unfold Wire.decodeMissed at keys
        split at keys
        · split at keys
          · split at keys <;> cases keys
          · cases keys
        · cases keys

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
  | dropped id
    bytes =>
    obtain ⟨i, read, rest⟩ :=
      after_nat (n := id) (b := natB (natB .empty id) bytes) (rest := wNat bytes)
        (by rw [natB_appends, natB_bytes])
    have same :
      (natB (natB .empty id) bytes).extract i (natB (natB .empty id) bytes).size =
        natB .empty bytes :=
      bytes_ext (by rw [rest, natB_bytes])
    simp only [eventParts, eventOf, read, Option.bind_eq_bind, Option.bind_some, same, natOf_natB]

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
  simp only [eventsOf, heard, back]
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
          | change (List.map Wire.Key.weight _).sum ≤ Wire.maxPayload
            simp [Wire.Key.weight, Wire.weight, Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base,
              Wire.maxPayload, show "a\nb".utf8ByteSize = 3 by decide +kernel,
              show "c".utf8ByteSize = 1 by decide +kernel]⟩

/-- The note of the first version is what this build writes. -/
theorem note1_bytes : note asked1 = Frozen.note1.toByteArray := by decide +kernel

/-- **The talk of a holder and its worker never changes.** -/
theorem talk_frozen_holds : TalkFrozen talk eventNotes wire := by
  refine
    ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun word => ?_, fun word => ?_, fun typed => ?_,
      fun events => ?_, ?_⟩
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
    simp only [eventsOf, frames_one]
    simp [List.mapM_cons, eventOf_unknown past]
  · change resume M s = none
    simp only [resume, mapM_unread eventsOf unread]
    cases M.unpack s.base <;> rfl

/-! ## The holder -/

/-- What closes lines does nothing to the program. -/
theorem answers_deeds (lines : List (Nat × Nat)) :
    (lines.map fun line => Effect.answer line.1 line.2).flatMap Effect.deeds = [] := by
  induction lines with
  | nil => rfl
  | cons line lines ih => simpa [Effect.deeds] using ih

/-- Bytes that are none give no byte. -/
theorem empty_list {b : ByteArray} (none : b.isEmpty = true) : b.data.toList = [] := by
  rw [← List.length_eq_zero_iff, bytes_length]
  simpa [ByteArray.isEmpty] using none

/-- What closes lines tells no worker anything. -/
theorem answers_told (lines : List (Nat × Nat)) :
    (lines.map fun line => Effect.answer line.1 line.2).filterMap Effect.told? = [] := by
  induction lines with
  | nil => rfl
  | cons line lines ih =>
    rw [List.map_cons, List.filterMap_cons]
    exact ih

/-- What closes lines starts no worker and does not end the holder. -/
theorem answers_staffs (lines : List (Nat × Nat)) :
    (lines.map fun line => Effect.answer line.1 line.2).filter Effect.staffs = [] := by
  induction lines with
  | nil => rfl
  | cons line lines ih => simpa [Effect.staffs] using ih

/-- What closes lines answers each of them. -/
theorem answers_answered (lines : List (Nat × Nat)) :
    (lines.map fun line => Effect.answer line.1 line.2).filterMap Effect.answer? = lines := by
  induction lines with
  | nil => rfl
  | cons line lines ih => simpa [Effect.answer?] using ih

/-- What tells a worker items does nothing to the program. -/
theorem items_deeds (items : List ByteArray) :
    (items.map fun item => Effect.tell (.item item)).flatMap Effect.deeds = [] := by
  simp [Effect.deeds]

/-- What tells a worker items tells it each of them. -/
theorem items_told (items : List ByteArray) :
    (items.map fun item => Effect.tell (.item item)).filterMap Effect.told? =
      items.map Told.item := by
  induction items with
  | nil => rfl
  | cons item items ih => simpa [Effect.told?] using ih

/-- What tells a worker items starts no worker and does not end the holder. -/
theorem items_staffs (items : List ByteArray) :
    (items.map fun item => Effect.tell (.item item)).filter Effect.staffs = [] := by
  simp [Effect.staffs]

/-- What tells a worker items answers no line. -/
theorem items_answered (items : List ByteArray) :
    (items.map fun item => Effect.tell (.item item)).filterMap Effect.answer? = [] := by
  simp [Effect.answer?]

/-- **What is asked of the program is done as it is heard, once**, whatever state the holder is in.
-/
theorem step_deeds (s : State) (e : Event) : (step s e).2.flatMap Effect.deeds = e.deeds := by
  cases e with
  | read item =>
    simp only [step]
    rw [List.flatMap_append, answers_deeds, List.append_nil]
    split
    · exact items_deeds _
    · rfl
  | said word =>
    cases word with
    | here
      exe =>
      simp only [step, List.flatMap_cons, Effect.deeds, List.nil_append, List.flatMap_map]
      simp [Event.deeds]
    | alone => rfl
    | round
      r =>
      have asks : (r.asks.map Effect.ask).flatMap Effect.deeds = r.asks.map Sum.inl := by
        induction r.asks with
        | nil => rfl
        | cons a asks ih => simp [Effect.deeds, ih]
      simp only [step, List.flatMap_append, asks]
      split
      · rename_i none
        simp [Event.deeds, Round.deeds, empty_list none]
      · simp [Event.deeds, Round.deeds, Effect.deeds]
    | base after packed => rfl
    | pause => rfl
    | over => rfl
  | took bytes =>
    simp only [step]
    split <;> rfl
  | died soon =>
    simp only [step]
    split <;> rfl
  | opened line =>
    simp only [step]
    split <;> rfl
  | typed line input =>
    simp only [step]
    split
    · rename_i none
      simp [Event.deeds, empty_list none]
    · simp [Event.deeds, Effect.deeds]
  | left line =>
    simp only [step]
    rw [answers_deeds]
    rfl
  | late => rfl

theorem asked_done_once_holds : AskedDoneOnce holder := by
  intro exe own base heard
  change (trace step (State.begin exe own base) heard).2.flatMap Effect.deeds = _
  generalize State.begin exe own base = s
  induction heard generalizing s with
  | nil => rfl
  | cons e heard ih =>
    rw [List.flatMap_cons, ← ih (step s e).1, ← step_deeds s e]
    simp only [trace, List.flatMap_append]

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

theorem Waiting.last?_eq (w : Waiting) : w.last? = w.toList.getLast? := by
  rw [Waiting.toList_eq, List.getLast?_drop, Array.length_toList, Array.getLast?_toList]
  rfl

/-- The item of one event begins with the event's tag. -/
theorem item_tag (e : Session.Event) : (note [e]).data.toList.head? = some (eventParts e).1 := by
  rw [note_bytes]
  simp [frame_bytes]

/-- **An item is the one that stands in place of output lost** exactly when its event is. -/
theorem gap_item (e : Session.Event) : (note [e] == gapItem) = isGap e := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  refine ⟨fun same => ?_, fun gap => ?_⟩
  · have tag := congrArg (fun b : ByteArray => b.data.toList.head?) same
    simp only [gapItem, item_tag, Option.some.injEq] at tag
    cases e with
    | ptyOut chunk =>
      have events := congrArg eventsOf same
      rw [gapItem, eventsOf_note [.ptyOut chunk] (by simp),
        eventsOf_note [.ptyOut gapLine] (by simp)] at events
      simp only [Option.some.injEq, List.cons.injEq, Session.Event.ptyOut.injEq, and_true] at events
      simp [isGap, events]
    | _ => exact absurd tag (by simp [eventParts])
  · cases e with
    | ptyOut chunk =>
      rw [show chunk = gapLine from beq_iff_eq.mp gap]
      rfl
    | _ => cases gap

/-- **What a holder keeps is what its history comes to.** -/
structure Keeps (s : State) (l : Ledger) : Prop where
  base : s.base = l.base
  short : l.since ≤ l.noted.length
  notes : s.notes.toList = l.noted.drop (l.noted.length - l.since)
  items : s.items.toList = l.waiting.map fun e => note [e]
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

theorem Keeps.since {s : State} {l : Ledger} (h : Keeps s l) : s.notes.size = l.since := by
  have := congrArg List.length h.notes
  have := h.short
  simp only [Array.length_toList, List.length_drop] at *
  omega

theorem Keeps.full {s : State} {l : Ledger} (h : Keeps s l) : s.full = l.full eventNotes := by
  simp only [State.full, Ledger.full, h.held]

theorem Keeps.keeps {s : State} {l : Ledger} (h : Keeps s l) (e : Session.Event) :
    s.keeps e = (l.keeps eventNotes e).map fun e => note [e] := by
  have last : s.items.last?.any (· == gapItem) = l.waiting.getLast?.any isGap := by
    rw [Waiting.last?_eq, h.items, List.getLast?_map]
    cases l.waiting.getLast? with
    | none => rfl
    | some e => exact gap_item e
  have loses : (losable e && s.late && decide (lateAhead ≤ s.held)) = l.loses eventNotes e := by
    simp only [Ledger.loses, h.late, h.held]
  simp only [State.keeps, Ledger.keeps, loses, last]
  by_cases lost : l.loses eventNotes e = true <;>
    by_cases told : l.waiting.getLast?.any isGap = true <;>
    simp [lost, told]

theorem Keeps.next {s : State} {l : Ledger} (h : Keeps s l) : s.next = l.next := by
  simp only [State.next, Ledger.next, h.failed, h.exe]

theorem Keeps.owed {s : State} {l : Ledger} (h : Keeps s l) : countOf false s.queue = l.owed := by
  rw [countOf_spread, h.queue, Ledger.owed]

theorem Keeps.hears {s : State} {l : Ledger} (h : Keeps s l) : s.hears = l.hears := by
  simp only [State.hears, Ledger.hears, countOf_spread, h.queue, h.lines]

theorem Keeps.start {s : State} {l : Ledger} (h : Keeps s l) : s.start = l.start := by
  have waiting : s.items.size = l.waiting.length := by
    rw [Waiting.size_eq, h.items, List.length_map]
  simp only [State.start, Ledger.start, h.deaths, h.own, h.ended, h.discarded, h.owed, waiting,
    h.base, h.notes]

theorem Keeps.begin (exe : String) (own : Bool) (base : ByteArray) :
    Keeps (State.begin exe own base) (Ledger.begin exe own base) := by
  constructor <;>
    first
    | rfl
    | exact Nat.le_refl _

theorem sizes_folded (l : List ByteArray) (n : Nat) :
    l.foldl (fun n item => n + item.size) n = n + (l.map (·.size)).sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_assoc]

theorem Keeps.round {s : State} {l : Ledger} (h : Keeps s l) (r : Round) :
    Keeps (s.round r) (l.hear eventNotes (.said (.round r))) := by
  have waiting : (s.items.size == 0) = l.waiting.isEmpty := by
    rw [Waiting.size_eq, h.items, List.length_map]
    cases l.waiting <;> rfl
  have split :
    (l.waiting.map fun e => (note [e]).size).sum =
      ((l.waiting.take r.took).map fun e => (note [e]).size).sum +
        ((l.waiting.drop r.took).map fun e => (note [e]).size).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have taken :
    (s.items.first r.took).foldl (fun n item => n + item.size) 0 =
      ((l.waiting.take r.took).map fun e => (note [e]).size).sum := by
    rw [sizes_folded, Waiting.first_eq, h.items]
    simp [← List.map_take, Function.comp_def]
  have left : (s.round r).held = { l with waiting := l.waiting.drop r.took }.held eventNotes := by
    have whole := h.held
    simp only [Ledger.held, eventNotes] at whole
    simp only [State.round, Ledger.held, eventNotes, taken, whole, split]
    omega
  have short := h.short
  refine
    { base := h.base
      short := ?_
      notes := ?_
      items := ?_
      held := left
      own := rfl
      ended := h.ended
      discarded := by simp only [State.round, Ledger.hear, h.discarded]
      queue := by simp only [State.round, Ledger.hear, spread_queued, h.queue]
      lines := h.lines
      talking := h.talking
      served := rfl
      alone := rfl
      deaths := by
        simp only [State.round, Ledger.hear, Ledger.advances, h.deaths, waiting]; rfl
      late := by
        simp only [Ledger.hear, Ledger.full]
        rw [← left, ← h.late]
        rfl
      failed := h.failed
      here := h.here
      exe := by simp only [State.round, Ledger.hear, h.here, h.exe]
      over := h.over }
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
  · simp only [State.round, Ledger.hear, Waiting.toList_drop, h.items, List.map_drop]

theorem Keeps.died {s : State} {l : Ledger} (h : Keeps s l) (soon : Bool) :
    Keeps (s.died soon) (l.hear eventNotes (.died soon)) :=
  { h with
    talking := rfl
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
      { h with
        items := by
          simp only [Hold.step, Ledger.hear, Waiting.toList_pushed, h.items, h.keeps,
            List.map_append]
        held := by
          simp only [Hold.step, Ledger.hear, sizes_folded, h.keeps, h.held, Ledger.held, eventNotes,
            List.map_append, List.sum_append, List.map_map, Function.comp_def]
        ended := by simp only [Hold.step, Ledger.hear, h.ended]
        lines := by simp only [Hold.step, Ledger.hear, h.lines] }
  | said word =>
    cases word with
    | here exe =>
      exact
        { h with
          talking := rfl
          served := rfl
          alone := rfl
          here := rfl }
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
    | pause => exact { h with talking := rfl }
    | over => exact { h with over := rfl }
  | took bytes =>
    exact
      { h with
        queue := by simp only [Hold.step, Ledger.hear, (spread_readOf bytes s.queue).1, h.queue] }
  | died soon => exact h.died soon
  | opened line =>
    by_cases over : l.ended = true
    · have same : (Hold.step s (.opened line)).1 = s := by simp [Hold.step, h.ended, over]
      have still : l.hear eventNotes (.opened line) = l := by simp [Ledger.hear, over]
      rw [same, still]
      exact h
    · have more : (Hold.step s (.opened line)).1 = { s with lines := s.lines ++ [(line, 0)] } := by
        simp only [Hold.step]
        rw [ite_eq_right
            (by
              rw [h.ended]; exact over)]
      have heard :
        l.hear eventNotes (.opened line) = { l with lines := l.lines ++ [(line, 0)] } := by
        simp only [Ledger.hear]
        rw [ite_eq_right over]
      rw [more, heard]
      exact { h with lines := congrArg (· ++ [(line, 0)]) h.lines }
  | typed line input =>
    exact
      { h with
        queue := by simp only [Hold.step, Ledger.hear, spread_queued, h.queue]
        lines := by simp only [Hold.step, Ledger.hear, h.lines] }
  | left line => exact { h with lines := by simp only [Hold.step, Ledger.hear, h.lines] }
  | late => exact { h with late := h.full }

theorem Keeps.trace {s : State} {l : Ledger} (h : Keeps s l) (heard : List Event) :
    Keeps (Session.trace Hold.step s heard).1 (heard.foldl (Ledger.hear eventNotes) l) := by
  induction heard generalizing s l with
  | nil => exact h
  | cons e heard ih => exact ih (h.step e)

/-- **A holder keeps what its history comes to**, whatever it heard. -/
theorem keeps_after (exe : String) (own : Bool) (base : ByteArray) (heard : List Event) :
    Keeps (holder.after exe own base heard) (Ledger.after eventNotes exe own base heard) :=
  (Keeps.begin exe own base).trace heard

/-! ## A holder tells its next worker all that none before it finished -/

theorem holder_tells_holds : HolderTells eventNotes holder := by
  intro exe own base heard e
  have kept := keeps_after exe own base heard
  generalize holder.after exe own base heard = s at kept ⊢
  generalize Ledger.after eventNotes exe own base heard = l at kept ⊢
  change (step s e).2.filterMap Effect.told? = _
  cases e with
  | read
    item =>
    simp only [step, Ledger.tells, kept.keeps, kept.talking, List.filterMap_append, answers_told,
      List.append_nil]
    split
    · rw [items_told, List.map_map]
      rfl
    · rfl
  | said word =>
    cases word with
    | here
      exe =>
      simp only [step, Ledger.tells, List.filterMap_cons, Effect.told?, kept.items, List.map_map,
        List.filterMap_map, Function.comp_def, kept.start]
      rw [← List.filterMap_eq_map]
      rfl
    | round r =>
      simp only [step, Ledger.tells, List.filterMap_eq_nil_iff, List.mem_append]
      intro x mem
      rcases mem with mem | mem
      · obtain ⟨item, -, rfl⟩ := List.mem_map.mp mem
        rfl
      · split at mem
        · cases mem
        · rw [List.mem_singleton] at mem
          subst mem
          rfl
    | alone
    | base _ _
    | pause
    | over => rfl
  | took
    bytes =>
    have some_ (l : List Bool) : (l.count false != 0) = l.contains false := by
      rw [Bool.eq_iff_iff]
      simp [List.count_eq_zero]
    simp only [step, Ledger.tells, kept.talking, (spread_readOf bytes s.queue).2, kept.queue, some_]
    split <;> rfl
  | died soon =>
    simp only [step, Ledger.tells]
    split <;> rfl
  | opened line =>
    simp only [step, Ledger.tells]
    split <;> rfl
  | typed line input =>
    simp only [step, Ledger.tells]
    split <;> rfl
  | left line => exact answers_told _
  | late => rfl

/-! ## A worker follows each that ends -/

theorem worker_follows_holds : WorkerFollows eventNotes holder := by
  intro exe own base heard e
  have kept := keeps_after exe own base heard
  generalize holder.after exe own base heard = s at kept ⊢
  generalize Ledger.after eventNotes exe own base heard = l at kept ⊢
  change (step s e).2.filter Effect.staffs = _
  cases e with
  | read
    item =>
    simp only [step, Ledger.staffs, List.filter_append, answers_staffs, List.append_nil]
    split
    · exact items_staffs _
    · rfl
  | said word =>
    cases word with
    | here
      exe =>
      simp only [step, Ledger.staffs, List.filter_cons, Effect.staffs, Bool.false_eq_true,
        ↓reduceIte, List.filter_eq_nil_iff]
      intro x mem
      obtain ⟨item, -, rfl⟩ := List.mem_map.mp mem
      simp
    | round r =>
      simp only [step, Ledger.staffs, List.filter_eq_nil_iff, List.mem_append]
      intro x mem
      rcases mem with mem | mem
      · obtain ⟨item, -, rfl⟩ := List.mem_map.mp mem
        simp [Effect.staffs]
      · split at mem
        · cases mem
        · rw [List.mem_singleton] at mem
          subst mem
          simp [Effect.staffs]
    | alone
    | base _ _
    | pause
    | over => rfl
  | took bytes =>
    simp only [step, Ledger.staffs]
    split <;> rfl
  | died soon =>
    have after := kept.died soon
    change
      (if (s.died soon).over then []
            else [Effect.run (s.died soon).next (s.died soon).failed]).filter
          Effect.staffs =
        if l.over then []
        else [.run (l.hear eventNotes (.died soon)).next (l.hear eventNotes (.died soon)).failed]
    rw [after.next, after.failed, after.over]
    change
      (if l.over then [] else [Effect.run _ _]).filter Effect.staffs =
        if l.over then [] else [.run _ _]
    split <;> rfl
  | opened line =>
    simp only [step, Ledger.staffs]
    split <;> rfl
  | typed line input =>
    simp only [step, Ledger.staffs]
    split <;> rfl
  | left line => exact answers_staffs _
  | late => rfl

/-! ## What is typed -/

theorem typing_waits_for_program_holds : TypingWaitsForProgram eventNotes holder :=
  fun exe own base heard => (keeps_after exe own base heard).hears

theorem lines_answered_holds : LinesAnswered eventNotes holder := by
  intro exe own base heard e
  have kept := keeps_after exe own base heard
  generalize holder.after exe own base heard = s at kept ⊢
  generalize Ledger.after eventNotes exe own base heard = l at kept ⊢
  change (step s e).2.filterMap Effect.answer? = _
  cases e with
  | read
    item =>
    simp only [step, Ledger.answers, List.filterMap_append, answers_answered, kept.lines]
    split
    · rw [items_answered, List.nil_append]
    · rfl
  | said word =>
    cases word with
    | here
      exe =>
      simp only [step, Ledger.answers, List.filterMap_cons, Effect.answer?,
        List.filterMap_eq_nil_iff]
      intro x mem
      obtain ⟨item, -, rfl⟩ := List.mem_map.mp mem
      rfl
    | round r =>
      simp only [step, Ledger.answers, List.filterMap_eq_nil_iff, List.mem_append]
      intro x mem
      rcases mem with mem | mem
      · obtain ⟨item, -, rfl⟩ := List.mem_map.mp mem
        rfl
      · split at mem
        · cases mem
        · rw [List.mem_singleton] at mem
          subst mem
          rfl
    | alone
    | base _ _
    | pause
    | over => rfl
  | took bytes =>
    simp only [step, Ledger.answers]
    split <;> rfl
  | died soon =>
    simp only [step, Ledger.answers]
    split <;> rfl
  | opened line =>
    simp only [step, Ledger.answers, kept.ended]
    split <;> rfl
  | typed line input =>
    simp only [step, Ledger.answers]
    split <;> rfl
  | left line => simp only [step, Ledger.answers, answers_answered, kept.lines]
  | late => rfl

/-! ## No worker holds the program up -/

/-- **A holder reads all but what a worker that is not late has yet to take.** -/
theorem reads_after (exe : String) (own : Bool) (base : ByteArray) (heard : List Event) :
    holder.reads (holder.after exe own base heard) =
      (!(Ledger.after eventNotes exe own base heard).full eventNotes ||
        (Ledger.after eventNotes exe own base heard).late) := by
  have kept := keeps_after exe own base heard
  rw [← kept.full, ← kept.late]
  rfl

theorem program_never_held_holds : ProgramNeverHeld eventNotes holder := by
  refine ⟨rfl, fun exe own base heard => ⟨reads_after exe own base heard, ?_⟩⟩
  rw [reads_after, Ledger.after, List.foldl_append]
  exact Bool.not_or_self ((Ledger.after eventNotes exe own base heard).full eventNotes)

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
  | opened line =>
    simp only [Ledger.hear]
    split
    · exact h
    · exact ⟨h.short, h.reads, h.base, h.running⟩
  | typed line input => exact ⟨h.short, h.reads, h.base, h.running⟩
  | left line => exact ⟨h.short, h.reads, h.base, h.running⟩
  | late => exact ⟨h.short, h.reads, h.base, h.running⟩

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
  have noted := h.2.2.2.2.2.2.2
  simp only [Notes.renumbersAsks, talk_frozen_holds.2.2.2.2.2.2.2] at noted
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

theorem asked_done_once_rejects_repeating_holds : ¬AskedDoneOnce (Holder.repeats holder) := by
  intro h
  exact absurd (h "" false .empty [.said (.round { asks := [.stop] })]) (by decide +kernel)

theorem asked_done_once_rejects_hanging_up_holds : ¬AskedDoneOnce (Holder.hangsUp holder) := by
  intro h
  exact absurd (h "" false .empty [.died false]) (by decide +kernel)

theorem asked_done_once_rejects_asking_nothing_holds :
    ¬AskedDoneOnce (Holder.asksNothing holder) := by
  intro h
  exact absurd (h "" false .empty [.said (.round { asks := [.stop] })]) (by decide +kernel)

theorem asked_done_once_rejects_giving_nothing_holds :
    ¬AskedDoneOnce (Holder.givesNothing holder) := by
  intro h
  exact absurd (h "" false .empty [.said (.round { input := ⟨#[13]⟩ })]) (by decide +kernel)

theorem asked_done_once_rejects_typing_nothing_holds :
    ¬AskedDoneOnce (Holder.typesNothing holder) := by
  intro h
  exact absurd (h "" false .empty [.typed 0 ⟨#[13]⟩]) (by decide +kernel)

theorem asked_done_once_rejects_typing_through_workers_holds :
    ¬AskedDoneOnce (Holder.typesThroughWorkers holder) := by
  intro h
  exact absurd (h "" false .empty [.typed 0 ⟨#[13]⟩]) (by decide +kernel)

theorem typing_waits_for_program_rejects_through_workers_holds :
    ¬TypingWaitsForProgram eventNotes (Holder.typesThroughWorkers holder) := by
  intro h
  exact absurd (h "" false .empty [.opened 0]) (by decide +kernel)

theorem typing_waits_for_program_rejects_unturned_holds :
    ¬TypingWaitsForProgram eventNotes (Holder.keepsTurns holder) := by
  intro h
  exact absurd (h "" false .empty [.opened 0, .opened 1, .typed 0 ⟨#[13]⟩]) (by decide +kernel)

/-- A byte array of as many bytes as a holder keeps typed for its program. -/
theorem typed_much : ∃ input : ByteArray, typeAhead ≤ input.size :=
  ⟨⟨Array.replicate typeAhead 0⟩, by simp [ByteArray.size]⟩

theorem typing_waits_for_program_rejects_unbounded_holds :
    ¬TypingWaitsForProgram eventNotes (Holder.hearsAlways holder) := by
  intro h
  obtain ⟨input, much⟩ := typed_much
  have held := h "" false .empty [.opened 0, .typed 0 input]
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

theorem lines_answered_rejects_none_holds :
    ¬LinesAnswered eventNotes (Holder.answersNone holder) := by
  intro h
  exact absurd (h "" false .empty [.opened 0] (.left 0)) (by decide +kernel)

theorem lines_answered_rejects_uncounted_holds :
    ¬LinesAnswered eventNotes (Holder.countsNothing holder) := by
  intro h
  exact absurd (h "" false .empty [.opened 0, .typed 0 ⟨#[13]⟩] (.left 0)) (by decide +kernel)

theorem lines_answered_rejects_left_open_holds :
    ¬LinesAnswered eventNotes (Holder.leavesOpen holder) := by
  intro h
  exact
    absurd (h "" false .empty [.opened 0] (.read (.childExited (.exited 0)))) (by decide +kernel)

/-- A round that noted an event. -/
def noted : Event := .said (.round { note := note [.checkpointLate] })

theorem holder_tells_rejects_forgetting_notes_holds :
    ¬HolderTells eventNotes (Holder.forgetsNotes holder) := by
  intro h
  exact absurd (h "" false .empty [noted] (.said (.here ""))) (by decide +kernel)

theorem holder_tells_rejects_forgetting_items_holds :
    ¬HolderTells eventNotes (Holder.forgetsItems holder) := by
  intro h
  exact absurd (h "" false .empty [.read .checkpointLate] (.said (.here ""))) (by decide +kernel)

theorem holder_tells_rejects_telling_taken_holds :
    ¬HolderTells eventNotes (Holder.tellsTaken holder) := by
  intro h
  exact
    absurd
      (h "" false .empty [.read .checkpointLate, .said (.round { took := 1 })] (.said (.here "")))
      (by decide +kernel)

theorem holder_tells_rejects_talking_on_holds :
    ¬HolderTells eventNotes (Holder.talksOn holder) := by
  intro h
  exact
    absurd
      (h "" false .empty [.said (.here ""), .said (.round { input := ⟨#[13]⟩ }), .said .pause]
        (.took 1))
      (by decide +kernel)

theorem holder_tells_rejects_forgetting_deaths_holds :
    ¬HolderTells eventNotes (Holder.forgetsDeaths holder) := by
  intro h
  exact
    absurd (h "" false .empty [.said .alone, .died false] (.said (.here ""))) (by decide +kernel)

theorem holder_tells_rejects_blaming_items_holds :
    ¬HolderTells eventNotes (Holder.blamesItems holder) := by
  intro h
  exact absurd (h "" false .empty [.died false] (.said (.here ""))) (by decide +kernel)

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

/-- What a holder tells its worker of output it loses, while an item waits for the worker that
comes to as much as it keeps for one that is late: the line that stands in its place. -/
theorem lost_told {e : Session.Event} (large : lateAhead < (note [e]).size)
    (other : isGap e = false) :
    (Ledger.after eventNotes "" false .empty [.said (.here ""), .read e, .late]).tells eventNotes
        (.read (.ptyOut [])) =
      [.item (note [.ptyOut gapLine])] := by
  have ahead : readAhead ≤ lateAhead := by decide
  have full : readAhead ≤ (note [e]).size := by omega
  have most : lateAhead ≤ (note [e]).size := by omega
  simp [Ledger.after, Ledger.begin, Ledger.hear, Ledger.tells, Ledger.keeps, Ledger.loses,
    Ledger.full, Ledger.held, losable, gapOf, eventNotes, full, most, other]

theorem holder_tells_rejects_losing_untold_holds :
    ¬HolderTells eventNotes (Holder.losesUntold eventNotes holder) := by
  intro h
  obtain ⟨e, large, other⟩ := large_item lateAhead
  have told := h "" false .empty [.said (.here ""), .read e, .late] (.read (.ptyOut []))
  rw [lost_told large other] at told
  have among := List.mem_singleton_self (Told.item (note [.ptyOut gapLine]))
  rw [← told] at among
  obtain ⟨eff, kept, is⟩ := List.mem_filterMap.mp among
  have passed := (List.mem_filter.mp kept).2
  cases eff with
  | tell word =>
    cases is
    simp [eventNotes] at passed
  | _ => cases is

theorem holder_tells_rejects_forgetting_discard_holds :
    ¬HolderTells eventNotes (Holder.forgetsDiscard holder) := by
  intro h
  exact
    absurd (h "" false .empty [.said (.round { discards := true })] (.said (.here "")))
      (by decide +kernel)

theorem holder_tells_rejects_telling_typed_holds :
    ¬HolderTells eventNotes (Holder.tellsTyped holder) := by
  intro h
  exact
    absurd (h "" false .empty [.said (.here ""), .typed 0 ⟨#[13]⟩] (.took 1)) (by decide +kernel)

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
  unheld n := n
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

/-- What a holder of a session that counts tells a worker once the session stepped one event. -/
theorem stepped_start (e : Session.Event) :
    (Ledger.after eventNotes "" false .empty [stepped e]).start =
      { deaths := 0, own := true, ended := false, discarded := false, owed := 0, waiting := 0,
        base := .empty, notes := [note [e]] } := by
  have full : (note [e]).isEmpty = false := by
    have := note_size e
    simp only [ByteArray.isEmpty, beq_eq_false_iff_ne, ne_eq]
    omega
  simp [Ledger.after, Ledger.begin, Ledger.hear, Ledger.start, Ledger.owed, stepped, full,
    Ledger.advances]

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

theorem worker_follows_rejects_none_holds :
    ¬WorkerFollows eventNotes (Holder.startsNone holder) := by
  intro h
  exact absurd (congrArg List.length (h "" false .empty [] (.died false))) (by decide +kernel)

theorem worker_follows_rejects_two_holds : ¬WorkerFollows eventNotes (Holder.repeats holder) := by
  intro h
  exact absurd (congrArg List.length (h "" false .empty [] (.died false))) (by decide +kernel)

/-- The binaries that the workers a holder starts run, each with how many failed before it. -/
def Effect.runs : Effect → Option (Option String × Nat)
  | .run exe failed => some (exe, failed)
  | _ => none

theorem worker_follows_rejects_same_holds :
    ¬WorkerFollows eventNotes (Holder.startsSame holder) := by
  intro h
  exact
    absurd (congrArg (List.filterMap Effect.runs) (h "" false .empty [.died true] (.died true)))
      (by decide +kernel)

theorem worker_follows_rejects_trusting_holds :
    ¬WorkerFollows eventNotes (Holder.trusts holder) := by
  intro h
  exact
    absurd (congrArg (List.filterMap Effect.runs) (h "" false .empty [.died false] (.died false)))
      (by decide +kernel)

theorem worker_follows_rejects_no_nap_holds :
    ¬WorkerFollows eventNotes (Holder.napsNever holder) := by
  intro h
  exact
    absurd (congrArg (List.filterMap Effect.runs) (h "" false .empty [] (.died true)))
      (by decide +kernel)

theorem worker_follows_rejects_ending_too_holds :
    ¬WorkerFollows eventNotes (Holder.endsToo holder) := by
  intro h
  exact
    absurd (congrArg (List.filterMap Effect.runs) (h "" false .empty [] (.died false)))
      (by decide +kernel)

theorem program_never_held_rejects_reading_never_holds :
    ¬ProgramNeverHeld eventNotes (Holder.readsNever holder) := by
  intro h
  exact absurd (h.2 "" false .empty []).1 (by decide +kernel)

/-- What a holder reads while more waits for its worker than it reads ahead, before the worker is
late: nothing. -/
theorem held_up {e : Session.Event} (large : readAhead < (note [e]).size) :
    (!(Ledger.after eventNotes "" false .empty [.read e]).full eventNotes ||
        (Ledger.after eventNotes "" false .empty [.read e]).late) =
      false := by
  have full : readAhead ≤ (note [e]).size := by omega
  simp [Ledger.after, Ledger.begin, Ledger.hear, Ledger.keeps, Ledger.loses, Ledger.full,
    Ledger.held, eventNotes, full]

theorem program_never_held_rejects_reading_always_holds :
    ¬ProgramNeverHeld eventNotes (Holder.readsAlways holder) := by
  intro h
  obtain ⟨e, large, -⟩ := large_item readAhead
  have reads := (h.2 "" false .empty [.read e]).1
  rw [held_up large] at reads
  cases reads

theorem program_never_held_rejects_waiting_for_good_holds :
    ¬ProgramNeverHeld eventNotes (Holder.waitsForGood holder) := by
  intro h
  obtain ⟨e, large, -⟩ := large_item readAhead
  have reads := (h.2 "" false .empty [.read e]).2
  have still :
    (Holder.waitsForGood holder).reads
        ((Holder.waitsForGood holder).after "" false .empty ([.read e] ++ [.late])) =
      holder.reads (holder.after "" false .empty [.read e]) :=
    rfl
  rw [still, reads_after, held_up large] at reads
  cases reads

theorem program_never_held_rejects_waiting_long_holds :
    ¬ProgramNeverHeld eventNotes (Holder.waitsLong holder) := by
  intro h
  exact absurd h.1 (by decide)

theorem program_never_held_rejects_late_for_good_holds :
    ¬ProgramNeverHeld eventNotes (Holder.lateForGood holder) := by
  intro h
  obtain ⟨e, large, -⟩ := large_item readAhead
  have full : readAhead ≤ (note [e]).size := by omega
  have reads := (h.2 "" false .empty [.read e, .late, .said (.round { took := 1 }), .read e]).1
  have caught :
    (!(Ledger.after eventNotes "" false .empty
                [.read e, .late, .said (.round { took := 1 }), .read e]).full
            eventNotes ||
        (Ledger.after eventNotes "" false .empty
            [.read e, .late, .said (.round { took := 1 }), .read e]).late) =
      false := by
    have none : ¬readAhead ≤ 0 := by decide
    simp [Ledger.after, Ledger.begin, Ledger.hear, Ledger.keeps, Ledger.loses, Ledger.full,
      Ledger.held, eventNotes, full, none]
  rw [caught] at reads
  cases reads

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

/-- linger's worker takes a session up as `Hold.resume` does. -/
theorem worker_resume {V Plan : Type} (M : Machine V Plan) : worker.resume M = Hold.resume M := rfl

/-- linger's worker takes as many items a round as `Hold.takes` says. -/
theorem worker_takes : worker.takes = Hold.takes := rfl

/-- linger's worker steps for an item what `Hold.steps` says. -/
theorem worker_steps : worker.steps = Hold.steps := rfl

end Linger.Session
