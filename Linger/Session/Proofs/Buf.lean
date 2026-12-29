module

import all Linger.Session.CoreCode.Buf
import Linger.Session.CoreSpec
import Linger.Session.CoreSpec.Wrong
import Linger.Session.Proofs.Machine

namespace Linger.Session.Buf

theorem owedLen_eq (b : Buf) : (writeFrom b).size = owedLen b := rfl

theorem writeFrom_empty : writeFrom Buf.empty = ByteArray.empty := rfl

theorem owedLen_empty : owedLen Buf.empty = 0 := rfl

theorem bufSize_eq_owedLen (b : Buf) : bufSize b = owedLen b := rfl

theorem bufAdvance_wf (b : Buf) (n : Nat) : owedLen (bufAdvance b n) = owedLen b - n := by
  simp [owedLen, bufAdvance]

theorem bufAdvance_writeFrom (b : Buf) (n : Nat) :
    writeFrom (bufAdvance b n) = (writeFrom b).extract n (writeFrom b).size := rfl

theorem bufOffer_bound (cap : Nat) (b : Buf) (more : ByteArray) (h : owedLen b ≤ cap) :
    owedLen (bufOffer cap b more).1 ≤ cap := by
  unfold bufOffer admits owedLen at *
  split <;> simp_all [ByteArray.size_append]

theorem bufOffer_writeFrom (cap : Nat) (b : Buf) (more : ByteArray)
    (h : (bufOffer cap b more).2 = false) :
    writeFrom (bufOffer cap b more).1 = writeFrom b ++ more := by
  unfold bufOffer at h ⊢
  split <;> simp_all [writeFrom]

theorem bufOffer_rejected (cap : Nat) (b : Buf) (more : ByteArray)
    (h : (bufOffer cap b more).2 = true) : (bufOffer cap b more).1 = b := by
  unfold bufOffer at h ⊢
  split at h <;> simp_all

theorem reachableIn_bound {cap : Nat} {b : Buf} (h : ReachableIn cap b) : owedLen b ≤ cap := by
  induction h with
  | empty =>
    rw [owedLen_empty]; exact Nat.zero_le cap
  | offer b more _ ih => exact bufOffer_bound cap b more ih
  | advance b n _ ih =>
    rw [bufAdvance_wf]; omega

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

theorem bufOffer_refuses_iff (cap : Nat) (b : Buf) (more : ByteArray) :
    (bufOffer cap b more).2 = true ↔ cap < owedLen b + more.size := by
  unfold bufOffer admits
  split <;> simp_all

theorem extract_append_extract (a : ByteArray) (n : Nat) :
    a.extract 0 n ++ a.extract n a.size = a := by
  apply ByteArray.ext
  simp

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

theorem queue_exact_holds (reads : Pty.Mode → ByteArray → ByteArray)
    (delivers : Pty.Delivers reads) : QueueExact queue reads := by
  intro cap ops frame
  refine
    ⟨?_, bufOffer_refuses_iff cap _ frame, fun _ _ => decide_eq_true_iff, rfl,
      reachableIn_bound (run_reach ops)⟩
  rw [delivers]
  exact inputLife_exact (run_life ops)

theorem queue_exact_rejects_prefix_holds :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → QueueExact (Queue.keepsPrefix queue) reads := by
  intro h
  have read :=
    congrArg ByteArray.size
      (h (fun _ written => written) (fun _ => rfl) 0 [.offer ⟨#[0x61]⟩] ⟨#[]⟩).1
  exact absurd read (by decide +kernel)

theorem queue_exact_rejects_refusing_holds :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → QueueExact (Queue.refusesAll queue) reads := by
  intro h
  have refuses := (h (fun _ written => written) (fun _ => rfl) 1 [] ⟨#[0x61]⟩).2.1
  exact absurd (refuses.mp rfl) (by decide +kernel)

theorem queue_exact_rejects_uncounted_holds :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → QueueExact (Queue.uncounted queue) reads := by
  intro h
  have owes := (h (fun _ written => written) (fun _ => rfl) 1 [.offer ⟨#[0x61]⟩] .empty).2.2.2.1
  exact absurd owes (by decide +kernel)

theorem queue_exact_rejects_admits_all_holds :
    ¬∀ (reads : Pty.Mode → ByteArray → ByteArray),
        Pty.Delivers reads → QueueExact (Queue.admitsAll queue) reads := by
  intro h
  have fits := (h (fun _ written => written) (fun _ => rfl) 0 [] .empty).2.2.1 0 1
  exact absurd (fits.mp rfl) (by decide)

end Linger.Session.Buf

namespace Linger.Session

theorem queue_B : queue.B = Buf.Buf := rfl

theorem queue_empty : queue.empty = Buf.Buf.empty := rfl

theorem queue_offer : queue.offer = Buf.bufOffer := rfl

theorem queue_admits : queue.admits = Buf.admits := rfl

theorem queue_advance : queue.advance = Buf.bufAdvance := rfl

theorem queue_owed : queue.owed = Buf.owedLen := rfl

theorem queue_pending : queue.pending = Buf.writeFrom := rfl

end Linger.Session
