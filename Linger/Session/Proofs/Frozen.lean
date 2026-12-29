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

namespace Linger.Session.FormatsFrozen

open Terminal

def rTerminalList : Checkpoint.R Vt.Vt := fun l => do
  let (blob, l) ← Handoff.rBytes l
  let c ← Checkpoint.load blob
  let (b, l) ← Handoff.rBegun l
  let vt ← c.vt.recall b
  some (vt, l)

theorem rTerminal_eq : Handoff.rTerminal = rTerminalList := by
  funext l
  simp only [Handoff.rTerminal, rTerminalList, Checkpoint.loadBytes_eq]

theorem ofNat_mod (x : Nat) : UInt8.ofNat (x % 256) = UInt8.ofNat x :=
  UInt8.toNat_inj.mp (by simp [UInt8.toNat_ofNat'])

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

theorem handoffs_covered :
    ∀ v ∈ Handoff.formats,
      ∃ r ∈ Handoff.references, r.format = v ∧ Handoff.headed v r.bytes = true := by
  decide +kernel

theorem handoffs_load : ∀ r ∈ Handoff.references, impl.loaded store r.bytes = some r.loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

theorem checkpoints_covered :
    ∀ v ∈ Checkpoint.formats,
      ∃ r ∈ Checkpoint.references, r.format = v ∧ Checkpoint.headed v r.bytes = true := by
  decide +kernel

theorem checkpoints_load :
    ∀ r ∈ Checkpoint.references,
      (store.load ⟨r.bytes.toArray⟩).map (fun c => (store.save c).data.toList) = some r.saved := by
  simp only [store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

theorem saves_headed (c : Checkpoint.Ckpt Vt.Vt) :
    Checkpoint.headed Checkpoint.version (store.save c).data.toList = true := by
  rw [store_save, Checkpoint.saveBytes_eq]
  simp [Checkpoint.save, Checkpoint.magic, Checkpoint.headed, Checkpoint.header, Checkpoint.version]

theorem records_covered :
    ∀ v ∈ Record.formats,
      ∃ r ∈ Record.references, r.format = v ∧ Record.headed v r.bytes = true := by
  decide +kernel

theorem records_read :
    ∀ r ∈ Record.references,
      Record.decode r.bytes = some r.record ∧ store.published r.bytes = r.seen := by
  simp only [store_published]
  decide +kernel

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

theorem writes_published (record : Record) :
    store.published (store.writeRecord record) = Record.seenOf record := by
  rw [store_published, store_writeRecord]
  cases record with
  | running seen => exact Record.published_running seen
  | ended outcome => exact Record.published_ended outcome
  | saved signal => exact Record.published_saved signal
  | dismissed => simp only [Record.published, Record.decode_encode, Record.seenOf]

theorem publishes_decoded (bytes : List UInt8) :
    store.published bytes = (Record.decode bytes).bind Record.seenOf := by
  rw [store_published]
  unfold Record.published
  cases Record.decode bytes with
  | none => rfl
  | some record => cases record <;> rfl

theorem rejects_renumbersInfo :
    ¬FormatsFrozen (Wire.Codec.renumbersInfo wire) (impl.loaded store) store := fun h =>
  absurd (h.1 .info (Wire.frame 6 []) trivial rfl) (by decide +kernel)

theorem rejects_neverPublishes :
    ¬FormatsFrozen wire (impl.loaded (Checkpoint.Store.neverPublishes store))
        (Checkpoint.Store.neverPublishes store) :=
  fun h => absurd (h.2.2.2.2.2.2.2.2.2.2 [0x4C, 0x4E, 0x47, 0x45, 3, 0, 0]) (by decide +kernel)

theorem rejects_publishesWorking :
    ¬FormatsFrozen wire (impl.loaded (Checkpoint.Store.publishesWorking store))
        (Checkpoint.Store.publishesWorking store) :=
  fun h => absurd (h.2.2.2.2.2.2.2.2.2.2 [0x4C, 0x4E, 0x47, 0x45, 3, 0, 1]) (by decide +kernel)

end Linger.Session.FormatsFrozen

namespace Linger.Session

theorem formats_frozen : FormatsFrozen wire (impl.loaded store) store :=
  ⟨FormatsFrozen.frames, FormatsFrozen.handoffs_covered, FormatsFrozen.handoffs_load,
    FormatsFrozen.checkpoints_covered, FormatsFrozen.checkpoints_load, FormatsFrozen.saves_headed,
    FormatsFrozen.records_covered, FormatsFrozen.records_read, FormatsFrozen.writes_headed,
    FormatsFrozen.writes_published, FormatsFrozen.publishes_decoded⟩

end Linger.Session
