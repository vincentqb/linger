module

public import Linger.Session.CoreSpec
import all Linger.Session.CoreSpec
import all Linger.Session.CoreSpec.Events
import all Linger.Session.CoreSpec.Values
import Linger.Session.CoreSpec.Wrong
import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Checkpoint
import all Linger.Session.CoreCode.Handoff
import all Linger.Session.CoreCode.Machine
import all Linger.Session.CoreCode.Record
import all Linger.Session.CoreCode.Wire
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Record
import all Terminal.CoreCode.Mediation
import all Terminal.CoreCode.Vt
import all Init.Data.Repr
import all Init.Data.String.Defs

/-! # What every format an earlier build wrote reads as

The headline `formats_round_trip` (`Challenge.lean`) states, beside its round trips, that this
version reads each frozen reference of `Linger.Session.Frozen` as the linger that wrote it held it
(`FormatsFrozen`): a handoff of each format as what the session machine shows of the state it
loads, a checkpoint of each format as the bytes its store saves of it, and an end record of each
format as what a reader learns from it and what a summary reads from it of what its daemon saw,
which every record this version writes publishes as it says (`writes_published`), and that the
frames of what a linger sends a daemon of another build are as every linger frames them. Each
reference is a closed term, so the kernel evaluates it: the decoders on byte arrays are first
rewritten to their list mirrors (`loadBytes_eq`, `saveBytes_eq`), which reduce structurally, and
the declarations they reach are imported whole, their bodies being otherwise hidden from the
kernel. -/

namespace Linger.Session.FormatsFrozen

open Terminal

/-- A handoff's terminal, its checkpoint read by the checkpoint's list reader. -/
def rTerminalList : Checkpoint.R Vt.Vt := fun l => do
  let (blob, l) ← Handoff.rBytes l
  let c ← Checkpoint.load blob
  let (b, l) ← Handoff.rBegun l
  let vt ← c.vt.recall b
  some (vt, l)

/-- A handoff's terminal reader is the list reader. -/
theorem rTerminal_eq : Handoff.rTerminal = rTerminalList := by
  funext l
  simp only [Handoff.rTerminal, rTerminalList, Checkpoint.loadBytes_eq]

/-- A byte of a number is the byte of its remainder by 256. -/
theorem ofNat_mod (x : Nat) : UInt8.ofNat (x % 256) = UInt8.ofNat x :=
  UInt8.toNat_inj.mp (by simp [UInt8.toNat_ofNat'])

/-- **The frames of what a linger sends a daemon whatever its level** are as every linger frames
them: `info`, `kill`, `upgrade`, with the length of its path, and `typed`. -/
theorem frames (m : Wire.Msg) (bytes : List UInt8) (fits : m.Fits)
    (frozen : Wire.frozen m = some bytes) : wire.encode m = bytes := by
  cases m with
  | kill =>
    simp only [Wire.frozen, Option.some.injEq] at frozen
    subst frozen
    decide
  | info =>
    simp only [Wire.frozen, Option.some.injEq] at frozen
    subst frozen
    decide
  | typed =>
    simp only [Wire.frozen, Option.some.injEq] at frozen
    subst frozen
    decide
  | upgrade exe =>
    simp only [Wire.frozen, Option.some.injEq] at frozen
    subst frozen
    have small : exe.length < 4294967296 := by
      have : exe.length ≤ Wire.maxPayload := fits
      unfold Wire.maxPayload at this
      omega
    simp only [wire, Wire.encode, Wire.Msg.tag, Wire.Msg.payload, Wire.writeU32, Wire.frame,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt small, ofNat_mod, List.cons_append, List.nil_append]
  | _ => simp [Wire.frozen] at frozen

/-- Every format of a handoff this version reads has a reference, headed as that format. -/
theorem handoffs_covered :
    ∀ v ∈ Handoff.formats,
      ∃ r ∈ Handoff.references, r.format = v ∧ Handoff.headed v r.bytes = true := by
  decide +kernel

/-- **Every handoff reference loads as it says**: the handoff of format 17, as a worker of the
linger that wrote it packed it. -/
theorem handoffs_load : ∀ r ∈ Handoff.references, impl.loaded store r.bytes = some r.loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- Every format of a checkpoint this version reads has a reference, headed as that format. -/
theorem checkpoints_covered :
    ∀ v ∈ Checkpoint.formats,
      ∃ r ∈ Checkpoint.references, r.format = v ∧ Checkpoint.headed v r.bytes = true := by
  decide +kernel

/-- **Every checkpoint reference loads as it says**: the checkpoint of format 13 saves as it was
written, the time its daemon asked for it included. -/
theorem checkpoints_load :
    ∀ r ∈ Checkpoint.references,
      (store.load ⟨r.bytes.toArray⟩).map (fun c => (store.save c).data.toList) = some r.saved := by
  simp only [store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- **Every checkpoint this version saves is headed as the format it writes.** -/
theorem saves_headed (c : Checkpoint.Ckpt Vt.Vt) :
    Checkpoint.headed Checkpoint.version (store.save c).data.toList = true := by
  rw [store_save, Checkpoint.saveBytes_eq]
  simp [Checkpoint.save, Checkpoint.magic, Checkpoint.headed, Checkpoint.header, Checkpoint.version]

/-- Every format of an end record this version reads has a reference, headed as that format. -/
theorem records_covered :
    ∀ v ∈ Record.formats,
      ∃ r ∈ Record.references, r.format = v ∧ Record.headed v r.bytes = true := by
  decide +kernel

/-- **Every end record reference decodes as the record it states**, and publishes what it says its
daemon saw. -/
theorem records_read :
    ∀ r ∈ Record.references,
      Record.decode r.bytes = some r.record ∧ store.published r.bytes = r.seen := by
  simp only [store_published]
  decide +kernel

/-- **Every end record this version writes is headed as a format it reads.** -/
theorem writes_headed (record : Record) :
    ∃ v ∈ Record.formats, Record.headed v (store.writeRecord record) = true := by
  rw [store_writeRecord]
  cases record with
  | running seen =>
    cases seen with
    | none => exact ⟨1, by decide, by decide⟩
    | some seen =>
      simp only [Record.encode]
      split
      · exact ⟨3, by decide, by simp [Record.headed, Record.header]⟩
      · exact ⟨4, by decide, by simp [Record.headed, Record.header]⟩
  | ended outcome => exact ⟨1, by decide, by simp [Record.encode, Record.headed, Record.header]⟩
  | saved signal => exact ⟨1, by decide, by simp [Record.encode, Record.headed, Record.header]⟩
  | dismissed => exact ⟨1, by decide, by decide⟩

/-- **Every end record this version writes publishes what it says its daemon saw**: a running
record what its daemon saw, and any other nothing. -/
theorem writes_published (record : Record) :
    store.published (store.writeRecord record) = Record.seenOf record := by
  rw [store_published, store_writeRecord]
  cases record with
  | running seen => exact Record.published_running seen
  | ended outcome => exact Record.published_ended outcome
  | saved signal => exact Record.published_saved signal
  | dismissed => simp only [Record.published, Record.decode_encode, Record.seenOf]

/-- **linger's store publishes, of any bytes, what the record `Record.decode` reads in them says
its daemon saw**, and nothing of bytes that hold none. -/
theorem publishes_decoded (bytes : List UInt8) :
    store.published bytes = (Record.decode bytes).bind Record.seenOf := by
  rw [store_published]
  unfold Record.published
  cases Record.decode bytes with
  | none => rfl
  | some record => cases record <;> rfl

/-! ## The wrong parts the frozen references reject -/

/-- **A codec that renumbers `info`** frames it with a tag no other daemon reads as one. -/
theorem rejects_renumbersInfo :
    ¬FormatsFrozen (Wire.Codec.renumbersInfo wire) (impl.loaded store) store := fun h =>
  absurd (h.1 .info (Wire.frame 6 []) trivial rfl) (by decide +kernel)

/-- **A store whose end records publish nothing** publishes nothing of a record of format 3, whose
daemon saw nothing. -/
theorem rejects_neverPublishes :
    ¬FormatsFrozen wire (impl.loaded (Checkpoint.Store.neverPublishes store))
        (Checkpoint.Store.neverPublishes store) :=
  fun h => absurd (h.2.2.2.2.2.2.2.2.2.2 [0x4C, 0x4E, 0x47, 0x45, 3, 0, 0]) (by decide +kernel)

/-- **A store that reads format 3's 1 as progress under way** publishes the record of a session
whose command runs as progress under way and no command running. -/
theorem rejects_publishesWorking :
    ¬FormatsFrozen wire (impl.loaded (Checkpoint.Store.publishesWorking store))
        (Checkpoint.Store.publishesWorking store) :=
  fun h => absurd (h.2.2.2.2.2.2.2.2.2.2 [0x4C, 0x4E, 0x47, 0x45, 3, 0, 1]) (by decide +kernel)

end Linger.Session.FormatsFrozen

namespace Linger.Session

/-- **linger reads every format an earlier build wrote**, as `formats_round_trip` states: its
frames, handoffs, checkpoints and end records, and every end record's bytes as the spec decodes
them. -/
theorem formats_frozen : FormatsFrozen wire (impl.loaded store) store :=
  ⟨FormatsFrozen.frames, FormatsFrozen.handoffs_covered, FormatsFrozen.handoffs_load,
    FormatsFrozen.checkpoints_covered, FormatsFrozen.checkpoints_load, FormatsFrozen.saves_headed,
    FormatsFrozen.records_covered, FormatsFrozen.records_read, FormatsFrozen.writes_headed,
    FormatsFrozen.writes_published, FormatsFrozen.publishes_decoded⟩

end Linger.Session
