module

public import Linger.Session.CoreSpec.Values
import all Linger.Session.CoreCode.Record
import all Linger.Session.CoreCode.Wire
import Linger.Session.CoreSpec.Formats
import Linger.Session.WorldSpec

/-! # A name's end record

The record reads back as written, and a reader's answer is exactly what the record says: no
record means no session took the name, a session that took it always leaves an answer, and a
session a signal to its daemon saved answers as saved, never as an ending of its program. -/

namespace Linger.Session.Record

/-- The bytes of a number read back as it. -/
theorem bytesNat_natBytes (n : Nat) : bytesNat (natBytes n) = n := by
  rw [natBytes]
  split
  · simp [bytesNat]
    omega
  · have high := bytesNat_natBytes (n / 256)
    simp only [bytesNat, List.foldl_append, List.foldl_cons, List.foldl_nil] at high ⊢
    rw [high]
    simp
    omega
termination_by n
decreasing_by omega

/-- The byte of what a daemon saw reads back as what it saw, with no start. -/
theorem seenOfByte_seenByte (seen : Seen) :
    seenOfByte (seenByte seen) = some { seen with askedAt := none } := by
  obtain ⟨progress, running, unseen, asks, _⟩ := seen
  show
    seenOfByte (seenByte ⟨progress, running, unseen, asks, none⟩) =
      some ⟨progress, running, unseen, asks, none⟩
  rcases progress with _ | ⟨_ | _ | _ | _⟩ <;> cases running <;> cases unseen <;> cases asks <;> rfl

/-- A record reads back as itself. -/
theorem decode_encode (r : Record) : decode (encode r) = some r := by
  cases r with
  | running seen =>
    cases seen with
    | none => rfl
    | some seen =>
      obtain ⟨progress, running, unseen, asks, _ | began⟩ := seen
      · rcases progress with _ | ⟨_ | _ | _ | _⟩ <;> cases running <;> cases unseen <;>
          cases asks <;>
          rfl
      · have read :
          decode (encode (.running (some ⟨progress, running, unseen, asks, some began⟩))) =
            (seenOfByte (seenByte ⟨progress, running, unseen, asks, some began⟩)).map fun seen =>
              .running (some { seen with askedAt := some (bytesNat (natBytes began)) }) :=
          rfl
        rw [read, seenOfByte_seenByte, bytesNat_natBytes]
        rfl
  | ended outcome => cases outcome <;> rfl
  | saved signal => rfl
  | dismissed => rfl

/-- Each of the forty answers to what a daemon saw, of one start, has its own byte. -/
theorem seenByte_injective (a b : Seen) (h : seenByte a = seenByte b)
    (dated : a.askedAt = b.askedAt) : a = b := by
  have same := seenOfByte_seenByte a
  rw [h, seenOfByte_seenByte b] at same
  obtain ⟨_, _, _, _, _⟩ := a
  obtain ⟨_, _, _, _, _⟩ := b
  simp_all

/-- An ask keeps the start it was published with. -/
theorem askStart_keeps (start : Option Nat) (now : Nat) :
    askStart (some start) true now = some start := rfl

/-- An ask that was not published before begins at the round that sees it. -/
theorem askStart_begins (now : Nat) : askStart none true now = some (some now) := rfl

/-- An ask an image finds standing has no start. -/
theorem askStart_standing (now : Nat) : askStart (some none) true now = some none := rfl

/-- No ask has no start. -/
theorem askStart_none (before : Option (Option Nat)) (now : Nat) :
    askStart before false now = none := rfl

/-- A reader reads back what a daemon published that it saw: a summary that reads records shows
what the daemon would have answered. -/
theorem published_running (seen : Option Seen) : published (encode (.running seen)) = seen := by
  simp only [published, decode_encode]

/-- …and nothing from a record that says how its program ended… -/
theorem published_ended (outcome : Outcome) : published (encode (.ended outcome)) = none := by
  simp only [published, decode_encode]

/-- …or that a signal to its daemon saved it. -/
theorem published_saved (signal : UInt8) : published (encode (.saved signal)) = none := by
  simp only [published, decode_encode]

/-- With no record file, no session has taken the name. -/
theorem answer_none : answer none = none := rfl

/-- An ended record answers with how its program ended. -/
theorem answer_ended (outcome : Outcome) :
    answer (some (encode (.ended outcome))) = some (.program outcome) := by
  simp [answer, decode_encode]

/-- A saved record answers that a signal stopped its daemon, which saved the session: neither an
ending of its program nor an unknown one. -/
theorem answer_saved (signal : UInt8) :
    answer (some (encode (.saved signal))) = some (.saved signal) := by simp [answer, decode_encode]

/-- A running record found by a reader holding the name, whose session therefore gave the name
up without saying how it ended, answers that its program's ending is unknown. -/
theorem answer_running (seen : Option Seen) :
    answer (some (encode (.running seen))) = some (.program .unknown) := by
  simp [answer, decode_encode]

/-- The record a session leaves when it ends answers with how it ended. -/
theorem answer_record (ending : Ending) : answer (some (encode ending.record)) = some ending := by
  cases ending with
  | program outcome => exact answer_ended outcome
  | saved signal => exact answer_saved signal
  | dismissed => rfl

/-- Any record file answers, even one that is no record: once a session has taken the name, a
reader always hears something. -/
theorem answer_isSome (file : Option (List UInt8)) : (answer file).isSome = file.isSome := by
  cases file with
  | none => rfl
  | some bytes =>
    simp only [answer]
    split <;> rfl

/-- **A name's end record reads back as its answer** (`ReadsBack`) on a file system that keeps
what linger saves whole (`Kept`): an ended program's record as its outcome, a saved session's as
its signal, a running session's as an ending linger did not see, and any file as some answer. -/
theorem reads_back {afterSave : List UInt8 → Option (List UInt8)} (kept : Kept afterSave) :
    ReadsBack encode answer afterSave := fun o n seen file => by
  rw [kept, kept, kept]
  exact ⟨answer_ended o, answer_saved n, answer_running seen, answer_isSome file⟩

/-- A reader that does not hold the name hears what one that holds it would, whenever it hears
anything. -/
theorem settled_answer {file : Option (List UInt8)} {known : Option Ending}
    (h : settled file = some known) : answer file = known := by
  cases file with
  | none =>
    simp only [settled, Option.some.injEq] at h
    exact h ▸ rfl
  | some bytes =>
    simp only [settled] at h
    simp only [answer]
    cases hd : decode bytes with
    | none => simp [hd] at h
    | some r =>
      cases r with
      | running seen => simp [hd] at h
      | ended outcome => simp_all
      | saved signal => simp_all
      | dismissed => simp_all

/-- Only a running record, or bytes that are no record, needs the name held to read. -/
theorem settled_eq_none {file : Option (List UInt8)} (h : settled file = none) :
    ∃ bytes,
      file = some bytes ∧
        (∀ outcome, decode bytes ≠ some (.ended outcome)) ∧
        ∀ signal, decode bytes ≠ some (.saved signal) := by
  cases file with
  | none => cases h
  | some bytes =>
    refine ⟨bytes, rfl, fun outcome ended => ?_, fun signal saved => ?_⟩
    · simp [settled, ended] at h
    · simp [settled, saved] at h

end Linger.Session.Record
