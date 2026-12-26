module

import all Linger.Session.CoreCode.Buf
import Linger.Session.CoreSpec
import Linger.Session.CoreSpec.Wrong
import Linger.Session.Proofs.Machine

/-! # The runtime half of the bounds — the daemon's byte queues, proved

This file is the tree's first **friend module**: `import all Linger.Session.Buf`
is what lets these statements and proofs see a representation that is sealed to
every plain importer (`Buf.bytes` is `private`; the runtime cannot read, write,
or forge it). There is deliberately no blanket
`public section` here: these theorems are leaves — `Theorems/Solution.lean` proves headlines
from them (`queue_exact`, Challenge.lean part 1), and nothing else uses them as lemmas — and being CHECKED at
build is their whole job, so module-private is their honest visibility. It also lets the `rfl`
proofs elaborate where the sealed definitions still reduce.

`Session.run_wf` bounds the *machine*: no event trace grows a client roster, a
label store or the screen. One layer below is the daemon's byte queue of its program's input, and
these are its bounds, as theorems about `Linger.Session.Buf`; what it owes a client is its
outbox's (`Linger/Session/Proofs/Outbox.lean`).

**What is proved here is the arithmetic, not the daemon.** The runtime shells are
`IO`; no theorem can see that it calls these functions rather than open-coding the
same sums. Two things carry that gap: `Buf.bytes` is `private`, so the runtime
cannot *read* the representation — nor, since the module system sealed the
constructor, **write or forge** one — and every buffer arithmetic needs to read; and
`scripts/gates.sh` greps that the runtime shells declare no byte buffer of their own — a
source-tree property, and therefore a grep. Anyone who reads this file as "the
runtime is proved" is overclaiming.

**Why each bound has a content twin.** A cap theorem alone is satisfied by a queue
that throws its contents away. So each bound is paired with a claim stated through
`writeFrom` — `owedLen_eq` first of all, without which every `≤ cap` here would be a
fact about an unrelated `Nat`. The pairing is the point; a bound without its twin
is decoration.

**Why several proofs are one word.** They are short because the representation was
chosen to make them short: the queue holds exactly what it owes, so "advancing
drops the first `n` bytes in order" and "the writer is handed the debt" are the same
statement twice. A write-cursor shape would need an `off ≤ bytes.size` invariant that
no type enforces and every content proof would have to assume — `AGENTS.md`'s rule to design
code for provability says to move the definition instead.
`bufSize_eq_owedLen` is where that shows up as a claim.
-/

namespace Linger.Session.Buf

/-! ## The bridge -/

/-- **The bridge.** The number the caps compare is the length of what is actually
owed. Nothing else in this file means anything without it. -/
theorem owedLen_eq (b : Buf) : (writeFrom b).size = owedLen b := rfl

/-- The one public door in starts with zero debt — `empty`'s anchor: an importer can begin a
queue, never forge one mid-debt (the constructor is private with the field). -/
theorem writeFrom_empty : writeFrom Buf.empty = ByteArray.empty := rfl

theorem owedLen_empty : owedLen Buf.empty = 0 := rfl

/-- **Nothing written is retained.** Memory footprint *is* the debt — an equation,
not a bound, because an inequality would also hold of a queue that kept its whole
history. This is the property a write-cursor shape could only promise; here it is
structural, so a queue that retained written bytes would need a different type. -/
theorem bufSize_eq_owedLen (b : Buf) : bufSize b = owedLen b := rfl

/-! ## Advancing over written bytes -/

/-- Advancing over `n` written bytes reduces the debt by exactly `n`, clamped — so
a short write leaves the rest owed and an over-long one owes nothing. -/
theorem bufAdvance_wf (b : Buf) (n : Nat) : owedLen (bufAdvance b n) = owedLen b - n := by
  simp [owedLen, bufAdvance]

/-- **The no-loss twin.** Advancing drops exactly the first `n` owed bytes and
keeps the rest in order — so the debt cannot be discharged by dropping the *middle*
of a paste, which a length bound alone would permit. -/
theorem bufAdvance_writeFrom (b : Buf) (n : Nat) :
    writeFrom (bufAdvance b n) = (writeFrom b).extract n (writeFrom b).size := rfl

/-! ## The cap

`bufOffer` measures before appending, so its bound is unconditional and no partial frame is
queued. -/

/-- **The child-input cap, unconditional.** A queue within the cap stays within the
cap: an offer that would breach it is refused whole. -/
theorem bufOffer_bound (cap : Nat) (b : Buf) (more : ByteArray) (h : owedLen b ≤ cap) :
    owedLen (bufOffer cap b more).1 ≤ cap := by
  unfold bufOffer admits owedLen at *
  split <;> simp_all [ByteArray.size_append]

/-- **The twin.** An accepted offer really is appended, in order — so the cap is
not met by silently discarding what it claimed to accept. -/
theorem bufOffer_writeFrom (cap : Nat) (b : Buf) (more : ByteArray)
    (h : (bufOffer cap b more).2 = false) :
    writeFrom (bufOffer cap b more).1 = writeFrom b ++ more := by
  unfold bufOffer at h ⊢
  split <;> simp_all [writeFrom]

/-- Refusing a whole input frame leaves all previously queued input unchanged.
The bound alone would also allow discarding or rearranging that input. -/
theorem bufOffer_rejected (cap : Nat) (b : Buf) (more : ByteArray)
    (h : (bufOffer cap b more).2 = true) : (bufOffer cap b more).1 = b := by
  unfold bufOffer at h ⊢
  split at h <;> simp_all

/-! ## The bound over the queue's whole life

The per-step bounds above compose into a lifetime invariant of the reachability
predicate (`Linger/Session/CoreCode/Buf.lean`), and the composition is only meaningful
because the representation is sealed: every `Buf` a plain importer can possess
is `empty` moved forward by the API, so "reachable" is not a subset of the
runtime's states — it IS them. Without the seal these theorems would be true of
a predicate that described nothing, since an importer could forge a `Buf`. -/

/-- **The pty-input queue is bounded for the daemon's whole life**: any
interleaving of capped offers and flush advances, from boot, stays within the
cap. The step facts carry it — `bufOffer_bound` (refuse-before-append) and
`bufAdvance_wf` (advancing only shrinks). -/
theorem reachableIn_bound {cap : Nat} {b : Buf} (h : ReachableIn cap b) : owedLen b ≤ cap := by
  induction h with
  | empty =>
    rw [owedLen_empty]; exact Nat.zero_le cap
  | offer b more _ ih => exact bufOffer_bound cap b more ih
  | advance b n _ ih =>
    rw [bufAdvance_wf]; omega

/-- What the queue operations owe: nothing at first; an offer drops a frame that would pass the
cap and otherwise appends it; a flush removes the bytes written. -/
theorem buf_observed (cap n : Nat) (b : Buf) (more : ByteArray) :
    owedLen Buf.empty = 0 ∧
      (bufOffer cap b more).2 = decide (owedLen b + more.size > cap) ∧
      owedLen (bufOffer cap b more).1 =
        (if owedLen b + more.size > cap then owedLen b else owedLen b + more.size) ∧
      owedLen (bufAdvance b n) = owedLen b - n := by
  refine ⟨rfl, ?_, ?_, bufAdvance_wf b n⟩
  · unfold bufOffer admits; split <;> simp_all
  · unfold bufOffer admits
    by_cases fits : owedLen b + more.size ≤ cap
    · rw [decide_eq_true fits, ite_eq_right (Nat.not_lt.mpr fits)]
      exact ByteArray.size_append
    · rw [decide_eq_false fits, ite_eq_left (Nat.lt_of_not_le fits)]
      rfl

/-! ## The program reads what the queue accepted -/

/-- The queue refuses a frame exactly when holding it would pass the cap. -/
theorem bufOffer_refuses_iff (cap : Nat) (b : Buf) (more : ByteArray) :
    (bufOffer cap b more).2 = true ↔ cap < owedLen b + more.size := by
  unfold bufOffer admits
  split <;> simp_all

/-- A byte array is its first `n` bytes followed by the rest. -/
theorem extract_append_extract (a : ByteArray) (n : Nat) :
    a.extract 0 n ++ a.extract n a.size = a := by
  apply ByteArray.ext
  simp

/-- **Nothing is lost, added or moved**: the bytes a queue handed the kernel, followed by those
it still holds, are the input it accepted. -/
theorem inputLife_exact {cap : Nat} {accepted written : ByteArray} {b : Buf}
    (life : InputLife Buf.empty bufOffer bufAdvance writeFrom cap accepted written b) :
    written ++ writeFrom b = accepted := by
  induction life with
  | empty => rfl
  | offer accepted written b more _
    ih =>
    by_cases refused : (bufOffer cap b more).2 = true
    · simp only [refused, ↓reduceIte, bufOffer_rejected cap b more refused]
      exact ih
    · have kept : (bufOffer cap b more).2 = false := by simpa using refused
      simp only [kept, Bool.false_eq_true, ↓reduceIte, bufOffer_writeFrom cap b more kept]
      rw [← ByteArray.append_assoc, ih]
  | advance accepted written b n _
    ih =>
    rw [bufAdvance_writeFrom, ByteArray.append_assoc, extract_append_extract]
    exact ih

/-- **The program reads exactly the input its queue accepted** (`QueueExact`), of the daemon's
queue (`Linger.Session.queue`), to a program that reads as the kernel delivers. -/
theorem queue_exact_holds (reads : Pty.Mode → ByteArray → ByteArray)
    (delivers : Pty.Delivers reads) : QueueExact queue reads := by
  intro cap ops frame
  refine
    ⟨?_, bufOffer_refuses_iff cap _ frame, fun _ _ => decide_eq_true_iff, rfl,
      reachableIn_bound (run_reach ops)⟩
  rw [delivers]
  exact inputLife_exact (run_life ops)

/-- A queue that offers only the part of a frame that fits under the cap (`Queue.keepsPrefix`)
accepts a frame larger than the cap and hands the program none of it. -/
theorem queue_exact_rejects_prefix_holds :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → QueueExact (Queue.keepsPrefix queue) reads := by
  intro h
  have read :=
    congrArg ByteArray.size
      (h (fun _ written => written) (fun _ => rfl) 0 [.offer ⟨#[0x61]⟩] ⟨#[]⟩).1
  exact absurd read (by decide +kernel)

/-- A queue that refuses every frame (`Queue.refusesAll`) refuses one that fits. -/
theorem queue_exact_rejects_refusing_holds :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → QueueExact (Queue.refusesAll queue) reads := by
  intro h
  have refuses := (h (fun _ written => written) (fun _ => rfl) 1 [] ⟨#[0x61]⟩).2.1
  exact absurd (refuses.mp rfl) (by decide +kernel)

/-- A queue that says it owes nothing (`Queue.uncounted`) owes nothing after it accepted a byte,
which it holds. -/
theorem queue_exact_rejects_uncounted_holds :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → QueueExact (Queue.uncounted queue) reads := by
  intro h
  have owes := (h (fun _ written => written) (fun _ => rfl) 1 [.offer ⟨#[0x61]⟩] .empty).2.2.2.1
  exact absurd owes (by decide +kernel)

/-- A queue that says that every frame fits (`Queue.admitsAll`) says so of a byte past a cap of
none. -/
theorem queue_exact_rejects_admits_all_holds :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → QueueExact (Queue.admitsAll queue) reads := by
  intro h
  have fits := (h (fun _ written => written) (fun _ => rfl) 0 [] .empty).2.2.1 0 1
  exact absurd (fits.mp rfl) (by decide)

end Linger.Session.Buf

namespace Linger.Session

/-- linger's queue's states are `Buf.Buf`'s. -/
theorem queue_B : queue.B = Buf.Buf := rfl

/-- linger's queue starts as `Buf.Buf.empty`. -/
theorem queue_empty : queue.empty = Buf.Buf.empty := rfl

/-- linger's queue offers a frame under the cap as `Buf.bufOffer` does. -/
theorem queue_offer : queue.offer = Buf.bufOffer := rfl

/-- linger's queue says whether it takes a frame as `Buf.admits` does. -/
theorem queue_admits : queue.admits = Buf.admits := rfl

/-- linger's queue drops the bytes written as `Buf.bufAdvance` does. -/
theorem queue_advance : queue.advance = Buf.bufAdvance := rfl

/-- linger's queue owes the bytes `Buf.owedLen` counts. -/
theorem queue_owed : queue.owed = Buf.owedLen := rfl

/-- linger's queue holds the bytes `Buf.writeFrom` gives. -/
theorem queue_pending : queue.pending = Buf.writeFrom := rfl

end Linger.Session
