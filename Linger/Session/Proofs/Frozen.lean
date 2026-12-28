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

/-! # What every format an older linger wrote reads as

The headline `formats_round_trip` (`Challenge.lean`) states, beside its round trips, that this
version reads each frozen reference of `Linger.Session.Frozen` as the linger that wrote it held it
(`FormatsFrozen`): a handoff of each format as what the session machine shows of the state it
loads, a checkpoint of each format as the bytes its store saves of it, and an end record of each
format as what a reader learns from it and what a summary reads from it of what its daemon saw,
which every record this version writes publishes as it says (`writes_published`), and that the
frames of what a linger sends an older daemon are as every linger frames them. Each
reference is a closed term, so the kernel evaluates it: the decoders on byte arrays are first
rewritten to their list mirrors (`loadBytes_eq`, `saveBytes_eq`), which reduce structurally, and
the declarations they reach are imported whole, their bodies being otherwise hidden from the
kernel. -/

namespace Linger.Session.FormatsFrozen

open Terminal

/-- A handoff's terminal, its checkpoint read by the checkpoint's list reader. -/
def rTerminalList (v : Nat) : Checkpoint.R Vt.Vt := fun l => do
  let (blob, l) ← Handoff.rBytes l
  let c ← Checkpoint.load blob
  let (b, l) ←
    if v < 16 then
      some ({}, l)
    else
      Handoff.rBegun l
  let vt ← c.vt.recall b
  some (vt, l)

/-- A handoff's terminal reader is the list reader. -/
theorem rTerminal_eq : Handoff.rTerminal = rTerminalList := by
  funext v l
  simp only [Handoff.rTerminal, rTerminalList, Checkpoint.loadBytes_eq]

/-- A byte of a number is the byte of its remainder by 256. -/
theorem ofNat_mod (x : Nat) : UInt8.ofNat (x % 256) = UInt8.ofNat x :=
  UInt8.toNat_inj.mp (by simp [UInt8.toNat_ofNat'])

/-- **The frames of what a linger sends an older daemon** are as every linger frames them: `info`,
`kill`, `upgrade`, with the length of its path, and `typed`. -/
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

/-- The handoff of format 1, as the daemon of linger build 179 wrote it, loads as its reference
says. -/
theorem handoff_one :
    impl.loaded store (Handoff.references[0]).bytes (Handoff.references[0]).after =
      some (Handoff.references[0]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 2 loads as its reference says. -/
theorem handoff_two :
    impl.loaded store (Handoff.references[1]).bytes (Handoff.references[1]).after =
      some (Handoff.references[1]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 3 loads as its reference says. -/
theorem handoff_three :
    impl.loaded store (Handoff.references[2]).bytes (Handoff.references[2]).after =
      some (Handoff.references[2]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 4 loads as its reference says. -/
theorem handoff_four :
    impl.loaded store (Handoff.references[3]).bytes (Handoff.references[3]).after =
      some (Handoff.references[3]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 5 loads as its reference says. -/
theorem handoff_five :
    impl.loaded store (Handoff.references[4]).bytes (Handoff.references[4]).after =
      some (Handoff.references[4]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 6 loads as its reference says. -/
theorem handoff_six :
    impl.loaded store (Handoff.references[5]).bytes (Handoff.references[5]).after =
      some (Handoff.references[5]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 7 loads as its reference says. -/
theorem handoff_seven :
    impl.loaded store (Handoff.references[6]).bytes (Handoff.references[6]).after =
      some (Handoff.references[6]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 8 loads as its reference says. -/
theorem handoff_eight :
    impl.loaded store (Handoff.references[7]).bytes (Handoff.references[7]).after =
      some (Handoff.references[7]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 9 loads as its reference says. -/
theorem handoff_nine :
    impl.loaded store (Handoff.references[8]).bytes (Handoff.references[8]).after =
      some (Handoff.references[8]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 10 loads as its reference says. -/
theorem handoff_ten :
    impl.loaded store (Handoff.references[9]).bytes (Handoff.references[9]).after =
      some (Handoff.references[9]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 11 loads as its reference says. -/
theorem handoff_eleven :
    impl.loaded store (Handoff.references[10]).bytes (Handoff.references[10]).after =
      some (Handoff.references[10]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 12 loads as its reference says. -/
theorem handoff_twelve :
    impl.loaded store (Handoff.references[11]).bytes (Handoff.references[11]).after =
      some (Handoff.references[11]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 13 loads as its reference says. -/
theorem handoff_thirteen :
    impl.loaded store (Handoff.references[12]).bytes (Handoff.references[12]).after =
      some (Handoff.references[12]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 14 loads as its reference says. -/
theorem handoff_fourteen :
    impl.loaded store (Handoff.references[13]).bytes (Handoff.references[13]).after =
      some (Handoff.references[13]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 15 loads as its reference says. -/
theorem handoff_fifteen :
    impl.loaded store (Handoff.references[14]).bytes (Handoff.references[14]).after =
      some (Handoff.references[14]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 16, as the daemon of this version wrote it within a control sequence,
loads as its reference says, its scanner within the sequence… -/
theorem handoff_sixteen :
    impl.loaded store (Handoff.references[15]).bytes (Handoff.references[15]).after =
      some (Handoff.references[15]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- …and its terminal too: the rest of the sequence ends it. -/
theorem handoff_sixteen_ended :
    impl.loaded store (Handoff.references[16]).bytes (Handoff.references[16]).after =
      some (Handoff.references[16]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- The handoff of format 17, as the worker of this version packed it, loads as its reference says.
-/
theorem handoff_seventeen :
    impl.loaded store (Handoff.references[17]).bytes (Handoff.references[17]).after =
      some (Handoff.references[17]).loaded := by
  simp only [Machine.loaded, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- **Every handoff reference loads as it says.** -/
theorem handoffs_load :
    ∀ r ∈ Handoff.references, impl.loaded store r.bytes r.after = some r.loaded := by
  intro r mem
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem mem
  have length : Handoff.references.length = 18 := rfl
  match i, h with
  | 0, _ => exact handoff_one
  | 1, _ => exact handoff_two
  | 2, _ => exact handoff_three
  | 3, _ => exact handoff_four
  | 4, _ => exact handoff_five
  | 5, _ => exact handoff_six
  | 6, _ => exact handoff_seven
  | 7, _ => exact handoff_eight
  | 8, _ => exact handoff_nine
  | 9, _ => exact handoff_ten
  | 10, _ => exact handoff_eleven
  | 11, _ => exact handoff_twelve
  | 12, _ => exact handoff_thirteen
  | 13, _ => exact handoff_fourteen
  | 14, _ => exact handoff_fifteen
  | 15, _ => exact handoff_sixteen
  | 16, _ => exact handoff_sixteen_ended
  | 17, _ => exact handoff_seventeen
  | _ + 18, h => omega

/-- Every format of a checkpoint this version reads has a reference, headed as that format. -/
theorem checkpoints_covered :
    ∀ v ∈ Checkpoint.formats,
      ∃ r ∈ Checkpoint.references, r.format = v ∧ Checkpoint.headed v r.bytes = true := by
  decide +kernel

/-- What the store saves of what a checkpoint's bytes load as. -/
abbrev Resaves (r : Checkpoint.Reference) : Prop :=
  (store.load ⟨r.bytes.toArray⟩).map (fun c => (store.save c).data.toList) = some r.saved

/-- The checkpoint of format 1 loads as its reference says. -/
theorem checkpoint_one : Resaves Checkpoint.references[0] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint of format 2 loads as its reference says. -/
theorem checkpoint_two : Resaves Checkpoint.references[1] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint of format 3 loads as its reference says. -/
theorem checkpoint_three : Resaves Checkpoint.references[2] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint of format 4 loads as its reference says. -/
theorem checkpoint_four : Resaves Checkpoint.references[3] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint of format 5 loads as its reference says. -/
theorem checkpoint_five : Resaves Checkpoint.references[4] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint of format 6 loads as its reference says. -/
theorem checkpoint_six : Resaves Checkpoint.references[5] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint of format 7 loads as its reference says. -/
theorem checkpoint_seven : Resaves Checkpoint.references[6] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint of format 8 loads as its reference says. -/
theorem checkpoint_eight : Resaves Checkpoint.references[7] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint of format 9 loads as its reference says. -/
theorem checkpoint_nine : Resaves Checkpoint.references[8] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint of format 10 loads as its reference says. -/
theorem checkpoint_ten : Resaves Checkpoint.references[9] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint of format 11 loads as its reference says. -/
theorem checkpoint_eleven : Resaves Checkpoint.references[10] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint of format 12 loads as its reference says. -/
theorem checkpoint_twelve : Resaves Checkpoint.references[11] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint of format 13, as the daemon of this version wrote it, saves as it was written,
the time its daemon asked for it included. -/
theorem checkpoint_thirteen : Resaves Checkpoint.references[12] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint build 535 wrote of characters build 537 widened loads laid out at these widths,
as its reference says. -/
theorem checkpoint_fourteen : Resaves Checkpoint.references[13] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint build 537 wrote of characters this version widens loads laid out at these
widths, as its reference says. -/
theorem checkpoint_fifteen : Resaves Checkpoint.references[14] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- The checkpoint build 541 wrote of characters this version widens loads laid out at these
widths, as its reference says. -/
theorem checkpoint_sixteen : Resaves Checkpoint.references[15] := by
  simp only [Resaves, store_load, store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  decide +kernel

/-- **Every checkpoint reference loads as it says.** -/
theorem checkpoints_load : ∀ r ∈ Checkpoint.references, Resaves r := by
  intro r mem
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem mem
  have length : Checkpoint.references.length = 16 := rfl
  match i, h with
  | 0, _ => exact checkpoint_one
  | 1, _ => exact checkpoint_two
  | 2, _ => exact checkpoint_three
  | 3, _ => exact checkpoint_four
  | 4, _ => exact checkpoint_five
  | 5, _ => exact checkpoint_six
  | 6, _ => exact checkpoint_seven
  | 7, _ => exact checkpoint_eight
  | 8, _ => exact checkpoint_nine
  | 9, _ => exact checkpoint_ten
  | 10, _ => exact checkpoint_eleven
  | 11, _ => exact checkpoint_twelve
  | 12, _ => exact checkpoint_thirteen
  | 13, _ => exact checkpoint_fourteen
  | 14, _ => exact checkpoint_fifteen
  | 15, _ => exact checkpoint_sixteen
  | _ + 16, h => omega

/-- The checkpoint of format 2 is the record of format 2 of the checkpoint it loads as: its
records of format 13 past the time of a checkpoint no daemon dated and the counts of a history with
none, with its cursor's shape 0 and 1, less the byte where they differ. -/
theorem checkpoint_two_common :
    ∃ c : Checkpoint.Ckpt Vt.Vt,
      store.load ⟨(Checkpoint.references[1]).bytes.toArray⟩ =
          some { c with fields := Checkpoint.labelsOf 2 c.fields } ∧
        (Checkpoint.references[1]).bytes =
          Checkpoint.header 2 ++
            Checkpoint.common
              ((store.save { c with vt := Vt.Vt.withShape c.vt 0 }).data.toList.drop 9)
              ((store.save { c with vt := Vt.Vt.withShape c.vt 1 }).data.toList.drop 9) := by
  have h :
    (Checkpoint.load (Checkpoint.references[1]).bytes).any
        (fun c =>
          decide (Checkpoint.labelsOf 2 c.fields = c.fields) &&
            decide
              ((Checkpoint.references[1]).bytes =
                Checkpoint.header 2 ++
                  Checkpoint.common
                    ((Checkpoint.save { c with vt := Vt.Vt.withShape c.vt 0 }).drop 9)
                    ((Checkpoint.save { c with vt := Vt.Vt.withShape c.vt 1 }).drop 9))) =
      true := by
    decide +kernel
  obtain ⟨c, hc, hp⟩ := (Option.any_eq_true _ _).1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨c, ?_, ?_⟩
  · rw [store_load, Checkpoint.loadBytes_eq]
    dsimp only
    rw [hp.1]
    exact hc
  · rw [store_save, Checkpoint.saveBytes_eq, Checkpoint.saveBytes_eq]
    dsimp only
    exact hp.2

/-- The checkpoint of format 1 is the record of format 1 of the checkpoint it loads as with the
starter it holds, whose label format 1 reads without (`Checkpoint.labelsOf`): its records of format
13 past the time of a checkpoint no daemon dated and the counts of a history with none, with its
cursor's shape 0 and its saved cursors plain with origin mode off, and with its cursor's shape 1 and
its saved cursors plain with origin mode on, less each byte where they differ. -/
theorem checkpoint_one_common :
    ∃ c : Checkpoint.Ckpt Vt.Vt,
      store.load ⟨(Checkpoint.references[0]).bytes.toArray⟩ =
          some { c with fields := Checkpoint.labelsOf 1 c.fields } ∧
        (Checkpoint.references[0]).bytes =
          Checkpoint.header 1 ++
            Checkpoint.common
              ((store.save
                    { c with
                      vt := Vt.Vt.withSavedOrigin (Vt.Vt.withShape c.vt 0) false }).data.toList.drop
                9)
              ((store.save
                    { c with
                      vt := Vt.Vt.withSavedOrigin (Vt.Vt.withShape c.vt 1) true }).data.toList.drop
                9) := by
  have h :
    (Checkpoint.load (Checkpoint.references[0]).bytes).any
        (fun d =>
          decide (Checkpoint.labelsOf 1 [("started_by", "p147")] = d.fields) &&
            decide
              ((Checkpoint.references[0]).bytes =
                Checkpoint.header 1 ++
                  Checkpoint.common
                    ((Checkpoint.save
                          { d with
                            vt := Vt.Vt.withSavedOrigin (Vt.Vt.withShape d.vt 0) false,
                            fields := [("started_by", "p147")] }).drop
                      9)
                    ((Checkpoint.save
                          { d with
                            vt := Vt.Vt.withSavedOrigin (Vt.Vt.withShape d.vt 1) true,
                            fields := [("started_by", "p147")] }).drop
                      9))) =
      true := by
    decide +kernel
  obtain ⟨d, hd, hp⟩ := (Option.any_eq_true _ _).1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨{ d with fields := [("started_by", "p147")] }, ?_, ?_⟩
  · rw [store_load, Checkpoint.loadBytes_eq]
    dsimp only
    rw [hp.1]
    exact hd
  · rw [store_save, Checkpoint.saveBytes_eq, Checkpoint.saveBytes_eq]
    dsimp only
    exact hp.2

/-- **Every checkpoint of format 2 is the record of format 2 of the checkpoint it loads as.** -/
theorem checkpoints_two :
    ∀ r ∈ Checkpoint.references,
      r.format = 2 →
        ∃ c : Checkpoint.Ckpt Vt.Vt,
          store.load ⟨r.bytes.toArray⟩ = some { c with fields := Checkpoint.labelsOf 2 c.fields } ∧
            r.bytes =
              Checkpoint.header 2 ++
                Checkpoint.common
                  ((store.save { c with vt := Vt.Vt.withShape c.vt 0 }).data.toList.drop 9)
                  ((store.save { c with vt := Vt.Vt.withShape c.vt 1 }).data.toList.drop 9) := by
  intro r mem
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem mem
  have length : Checkpoint.references.length = 16 := rfl
  match i, h with
  | 1, _ => exact fun _ => checkpoint_two_common
  | 0, _ => exact fun two => absurd two (by decide : ¬(1 : Nat) = 2)
  | 2, _ => exact fun two => absurd two (by decide : ¬(3 : Nat) = 2)
  | 3, _ => exact fun two => absurd two (by decide : ¬(4 : Nat) = 2)
  | 4, _ => exact fun two => absurd two (by decide : ¬(5 : Nat) = 2)
  | 5, _ => exact fun two => absurd two (by decide : ¬(6 : Nat) = 2)
  | 6, _ => exact fun two => absurd two (by decide : ¬(7 : Nat) = 2)
  | 7, _ => exact fun two => absurd two (by decide : ¬(8 : Nat) = 2)
  | 8, _ => exact fun two => absurd two (by decide : ¬(9 : Nat) = 2)
  | 9, _ => exact fun two => absurd two (by decide : ¬(10 : Nat) = 2)
  | 10, _ => exact fun two => absurd two (by decide : ¬(11 : Nat) = 2)
  | 11, _ => exact fun two => absurd two (by decide : ¬(12 : Nat) = 2)
  | 12, _ => exact fun two => absurd two (by decide : ¬(13 : Nat) = 2)
  | 13, _ => exact fun two => absurd two (by decide : ¬(8 : Nat) = 2)
  | 14, _ => exact fun two => absurd two (by decide : ¬(8 : Nat) = 2)
  | 15, _ => exact fun two => absurd two (by decide : ¬(9 : Nat) = 2)
  | _ + 16, h => omega

/-- **Every checkpoint of format 1 is the record of format 1 of the checkpoint it loads as.** -/
theorem checkpoints_one :
    ∀ r ∈ Checkpoint.references,
      r.format = 1 →
        ∃ c : Checkpoint.Ckpt Vt.Vt,
          store.load ⟨r.bytes.toArray⟩ = some { c with fields := Checkpoint.labelsOf 1 c.fields } ∧
            r.bytes =
              Checkpoint.header 1 ++
                Checkpoint.common
                  ((store.save
                        { c with
                          vt :=
                            Vt.Vt.withSavedOrigin (Vt.Vt.withShape c.vt 0) false }).data.toList.drop
                    9)
                  ((store.save
                        { c with
                          vt :=
                            Vt.Vt.withSavedOrigin (Vt.Vt.withShape c.vt 1) true }).data.toList.drop
                    9) := by
  intro r mem
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem mem
  have length : Checkpoint.references.length = 16 := rfl
  match i, h with
  | 0, _ => exact fun _ => checkpoint_one_common
  | 1, _ => exact fun one => absurd one (by decide : ¬(2 : Nat) = 1)
  | 2, _ => exact fun one => absurd one (by decide : ¬(3 : Nat) = 1)
  | 3, _ => exact fun one => absurd one (by decide : ¬(4 : Nat) = 1)
  | 4, _ => exact fun one => absurd one (by decide : ¬(5 : Nat) = 1)
  | 5, _ => exact fun one => absurd one (by decide : ¬(6 : Nat) = 1)
  | 6, _ => exact fun one => absurd one (by decide : ¬(7 : Nat) = 1)
  | 7, _ => exact fun one => absurd one (by decide : ¬(8 : Nat) = 1)
  | 8, _ => exact fun one => absurd one (by decide : ¬(9 : Nat) = 1)
  | 9, _ => exact fun one => absurd one (by decide : ¬(10 : Nat) = 1)
  | 10, _ => exact fun one => absurd one (by decide : ¬(11 : Nat) = 1)
  | 11, _ => exact fun one => absurd one (by decide : ¬(12 : Nat) = 1)
  | 12, _ => exact fun one => absurd one (by decide : ¬(13 : Nat) = 1)
  | 13, _ => exact fun one => absurd one (by decide : ¬(8 : Nat) = 1)
  | 14, _ => exact fun one => absurd one (by decide : ¬(8 : Nat) = 1)
  | 15, _ => exact fun one => absurd one (by decide : ¬(9 : Nat) = 1)
  | _ + 16, h => omega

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
      Record.decode r.bytes = r.record ∧ store.published r.bytes = r.seen := by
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

/-- The handoff reference at `i` is one. -/
theorem handoff_mem (i : Nat) (h : i < Handoff.references.length) :
    Handoff.references[i] ∈ Handoff.references := List.getElem_mem h

/-- The checkpoint reference at `i` is one. -/
theorem checkpoint_mem (i : Nat) (h : i < Checkpoint.references.length) :
    Checkpoint.references[i] ∈ Checkpoint.references := List.getElem_mem h

/-- The end record reference at `i` is one. -/
theorem record_mem (i : Nat) (h : i < Record.references.length) :
    Record.references[i] ∈ Record.references := List.getElem_mem h

/-- **A reader of the newest handoff format alone** refuses the handoff of format 1. -/
theorem rejects_newestOnly :
    ¬FormatsFrozen wire ((Machine.newestOnly impl).loaded store) store Vt.Vt.withShape
        Vt.Vt.withSavedOrigin :=
  fun h => absurd (h.2.2.1 _ (handoff_mem 0 (by decide))) (by decide +kernel)

/-- **A reader that skips handoff format 3** refuses its reference. -/
theorem rejects_refusesThree :
    ¬FormatsFrozen wire ((Machine.refusesThree impl).loaded store) store Vt.Vt.withShape
        Vt.Vt.withSavedOrigin :=
  fun h => absurd (h.2.2.1 _ (handoff_mem 2 (by decide))) (by decide +kernel)

/-- **A reader that boots an older handoff's session afresh** shows the handoff of format 1 with
none of the connections it carries. -/
theorem rejects_blanksOld :
    ¬FormatsFrozen wire ((Machine.blanksOld impl).loaded store) store Vt.Vt.withShape
        Vt.Vt.withSavedOrigin := by
  intro h
  have k := h.2.2.1 _ (handoff_mem 0 (by decide))
  revert k
  simp only [Machine.loaded, Machine.blanksOld, impl, store, Checkpoint.saveBytes_eq]
  unfold Handoff.load Handoff.decode Handoff.rState
  rw [rTerminal_eq]
  decide +kernel

/-- **A codec that renumbers `info`** frames it with a tag no older daemon reads as one. -/
theorem rejects_renumbersInfo :
    ¬FormatsFrozen (Wire.Codec.renumbersInfo wire) (impl.loaded store) store Vt.Vt.withShape
        Vt.Vt.withSavedOrigin :=
  fun h => absurd (h.1 .info (Wire.frame 6 []) trivial rfl) (by decide +kernel)

/-- **A store that refuses checkpoint formats 1 and 2** refuses the checkpoint of format 1. -/
theorem rejects_refusesFirst :
    ¬FormatsFrozen wire (impl.loaded (Checkpoint.Store.refusesFirst store))
        (Checkpoint.Store.refusesFirst store) Vt.Vt.withShape Vt.Vt.withSavedOrigin :=
  fun h => absurd (h.2.2.2.2.1 _ (checkpoint_mem 0 (by decide))) (by decide +kernel)

/-- **A store that loads an older checkpoint with a blank screen** saves the checkpoint of format
1 as another terminal's. -/
theorem rejects_blanksOld_checkpoint :
    ¬FormatsFrozen wire (impl.loaded (Checkpoint.Store.blanksOld store (Vt.Vt.init 80 24)))
        (Checkpoint.Store.blanksOld store (Vt.Vt.init 80 24)) Vt.Vt.withShape
        Vt.Vt.withSavedOrigin := by
  intro h
  have k := h.2.2.2.2.1 _ (checkpoint_mem 0 (by decide))
  revert k
  simp only [Checkpoint.Store.blanksOld, store_load, store_save, Checkpoint.loadBytes_eq,
    Checkpoint.saveBytes_eq]
  decide +kernel

/-- **A store that reads end record format 2's byte by the bits of format 3** publishes the running
record of format 2, which publishes nothing, as one whose command runs. -/
theorem rejects_publishesTwo :
    ¬FormatsFrozen wire (impl.loaded (Checkpoint.Store.publishesTwo store))
        (Checkpoint.Store.publishesTwo store) Vt.Vt.withShape Vt.Vt.withSavedOrigin :=
  fun h => absurd (h.2.2.2.2.2.2.2.2.2.1 _ (record_mem 1 (by decide))).2 (by decide +kernel)

/-- **A store whose end records publish nothing** publishes nothing of the record of format 3,
whose daemon saw nothing. -/
theorem rejects_neverPublishes :
    ¬FormatsFrozen wire (impl.loaded (Checkpoint.Store.neverPublishes store))
        (Checkpoint.Store.neverPublishes store) Vt.Vt.withShape Vt.Vt.withSavedOrigin :=
  fun h => absurd (h.2.2.2.2.2.2.2.2.2.1 _ (record_mem 2 (by decide))).2 (by decide +kernel)

/-- **A store that reads format 3's 1 as build 215 meant it** publishes the record build 215's
encoder wrote, of a program that declared progress under way, as progress under way and no command
running. -/
theorem rejects_publishesWorking :
    ¬FormatsFrozen wire (impl.loaded (Checkpoint.Store.publishesWorking store))
        (Checkpoint.Store.publishesWorking store) Vt.Vt.withShape Vt.Vt.withSavedOrigin :=
  fun h => absurd (h.2.2.2.2.2.2.2.2.2.1 _ (record_mem 4 (by decide))).2 (by decide +kernel)

/-- **A store that publishes an ask of format 2's quiet record** publishes one where the record
`Record.decode` reads in its bytes, none, publishes nothing. -/
theorem rejects_asksIdleTwo :
    ¬FormatsFrozen wire (impl.loaded (Checkpoint.Store.asksIdleTwo store))
        (Checkpoint.Store.asksIdleTwo store) Vt.Vt.withShape Vt.Vt.withSavedOrigin :=
  fun h => absurd (h.2.2.2.2.2.2.2.2.2.2.2.2 [0x4C, 0x4E, 0x47, 0x45, 2, 0, 0]) (by decide +kernel)

end Linger.Session.FormatsFrozen

namespace Linger.Session

/-- **linger reads every format an older linger wrote**, as `formats_round_trip` states: its
frames, handoffs, checkpoints and end records, and every end record's bytes as the spec decodes
them. -/
theorem formats_frozen :
    FormatsFrozen wire (impl.loaded store) store Terminal.Vt.Vt.withShape
      Terminal.Vt.Vt.withSavedOrigin :=
  ⟨FormatsFrozen.frames, FormatsFrozen.handoffs_covered, FormatsFrozen.handoffs_load,
    FormatsFrozen.checkpoints_covered, FormatsFrozen.checkpoints_load,
    FormatsFrozen.checkpoints_two, FormatsFrozen.checkpoints_one, FormatsFrozen.saves_headed,
    FormatsFrozen.records_covered, FormatsFrozen.records_read, FormatsFrozen.writes_headed,
    FormatsFrozen.writes_published, FormatsFrozen.publishes_decoded⟩

end Linger.Session
