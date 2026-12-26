module

public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Formats
public import Linger.Session.CoreSpec.Wrong
public import Linger.Session.WorldSpec
public import Linger.Session.CoreCode.Machine
public import Linger.Session.CoreCode.Wire
public import Terminal.CoreSpec
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Frozen
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Wire
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.HistoryLaid

/-! # Part 4 of `Challenge.lean`, interfaces: the proofs of `formats_round_trip` and its kills

`Challenge.lean` states them, last of its interfaces, whose other headlines `Theorems.Interfaces`
proves; each proof cites the component theorems it restates, and `Theorems.Solution` gathers every
part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Session Linger.Target Terminal

/-- A terminal a session can hold is its own fit, so what holds of every terminal whose fit a
session can hold holds of it. -/
private theorem live_fit {v : Vt.Vt} (h : Vt.LiveReachableVt v) : Vt.LiveReachableVt v.fit := by
  rw [Vt.fit_of_liveReachable h]
  exact h

theorem formats_round_trip (afterSave : List UInt8 → Option (List UInt8))
    (kept : Record.Kept afterSave) :
    Session.FormatsRoundTrip.of Session.wire Session.impl Session.store Vt.Vt.init Vt.Vt.feed
      Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
      Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  ⟨⟨⟨fun ms fits chunks cut =>
        ⟨(Wire.feedAll_feed _ _).trans
            (Wire.decode_encode_chunked ms (fun m hm => Wire.fits_wf m (fits m hm)) chunks cut),
          rfl⟩,
        Session.wire_held⟩,
      Wire.inputFrames_exact, Wire.keyFrames_exact, Wire.admits_iff, Wire.named_reads,
      fun _ _ s _ => ⟨(Session.infoFields_wire s).1, fun w => Handoff.save_headed s w⟩,
      Handoff.pack_eq, Handoff.unpack_eq, Handoff.load_unknown, fun _ _ _ _ known loaded =>
      Handoff.load_screen known loaded, Checkpoint.loadBytes_saveBytes_within, fun _ _ loaded =>
      ⟨Checkpoint.loadBytes_decodable loaded, Checkpoint.loadBytes_resave loaded⟩,
      Checkpoint.loadBytes_twelve, fun _ c old older undated hp ht he tagged =>
      Checkpoint.loadBytes_retagged older c undated hp ht he old tagged, Checkpoint.format2_common,
      Checkpoint.format1_common, fun _ hv old rest _ loaded =>
      Checkpoint.loadBytes_older_uncounted hv old rest loaded, fun _ hv old rest _ loaded =>
      Checkpoint.loadBytes_older_undated hv old rest loaded, Checkpoint.askedOf_saveBytes,
      fun _ _ loaded bound => Checkpoint.askedOf_loadBytes loaded bound, fun _ unheaded =>
      Checkpoint.askedOf_unheaded unheaded, Record.reads_back kept⟩,
    Session.formats_frozen⟩

private theorem formats_round_trip_rejects_silence_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.silent Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  intro h
  have read :=
    (h some (fun _ => rfl)).1.1 [.done] (by simp [Wire.Msg.Fits]) [] (by simp [Wire.Codec.silent])
  exact absurd (congrArg Prod.snd read.1) (by simp [Wire.feedAll])

theorem formats_round_trip_rejects_silence :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.silent Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_silence_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_one_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.uncut Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  intro h
  obtain ⟨_, _, _, fits⟩ := (h some (fun _ => rfl)).2.1 (List.replicate (Wire.maxPayload + 1) 0)
  have whole := fits _ (List.mem_singleton_self _)
  simp only [Wire.Msg.Fits, List.length_replicate] at whole
  omega

theorem formats_round_trip_rejects_one :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.uncut Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_one_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_keys_uncut_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.keysUncut Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  intro h
  obtain ⟨_, _, _, _, fits⟩ :=
    (h some (fun _ => rfl)).2.2.1 (List.replicate (Wire.maxPayload + 1) (.key .enter {}))
      (fun e mem =>
        .inl
          (by
            rw [List.eq_of_mem_replicate mem]; decide))
  have whole := fits _ (List.mem_singleton_self _)
  simp only [Wire.Msg.Fits, List.map_replicate, Wire.Key.weight, Wire.weight,
    List.sum_replicate_nat] at whole
  unfold Wire.maxPayload at whole
  omega

theorem formats_round_trip_rejects_keys_uncut :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.keysUncut Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_keys_uncut_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_any_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.anyLevel Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  intro h
  cases ((h some (fun _ => rfl)).2.2.2.1 none).1 rfl

theorem formats_round_trip_rejects_any :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.anyLevel Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_any_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_packs_none_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save (fun _ _ => none) Handoff.unpack
            (Session.Machine.screen Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  intro h
  have packed :=
    congrArg Option.isSome
      ((h some (fun _ => rfl)).2.2.2.2.2.2.1 (State.boot (Vt.Vt.init 1 1) [] []) Handoff.someWorld)
  rw [Handoff.save_isSome] at packed
  cases packed

theorem formats_round_trip_rejects_packs_none :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.packsNone Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_packs_none_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_unpacks_none_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack (fun _ => none)
            (Session.Machine.screen Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  intro h
  have taken :=
    (h some (fun _ => rfl)).2.2.2.2.2.2.2.1
      (Handoff.encodeB (State.boot (Vt.Vt.init 1 1) [] []) Handoff.someWorld)
  rw [Handoff.encodeB_eq] at taken
  have loaded :=
    Handoff.reach_load_encode (o := .boot (Vt.Vt.init 1 1) [] []) (pre := []) (s :=
      State.boot (Vt.Vt.init 1 1) [] [])
      (fun _ _ _ h => by
        cases h; exact .init 1 1)
      rfl rfl (fun _ mem => nomatch mem) Handoff.someWorld
  exact Option.some_ne_none _ (taken.trans loaded).symm

theorem formats_round_trip_rejects_unpacks_none :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.unpacksNone Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_unpacks_none_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_unread_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.asSent Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  intro h
  have k := ((h some (fun _ => rfl)).2.2.2.2.1 [("protocol", "4")]).1
  simp [Wire.Codec.asSent] at k

theorem formats_round_trip_rejects_unread :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.asSent Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_unread_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_dropped_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.dropsProtocol Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  intro h
  have k := ((h some (fun _ => rfl)).2.2.2.2.1 [("protocol", "4")]).2.1
  simp [Wire.Codec.dropsProtocol] at k

theorem formats_round_trip_rejects_dropped :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.dropsProtocol Session.wire) Session.impl
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_dropped_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_broken_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.broken Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  intro h
  have fresh := ((h some (fun _ => rfl)).1.1 [] (by simp) [] rfl).2
  simp [Wire.Codec.broken] at fresh

theorem formats_round_trip_rejects_broken :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.broken Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_broken_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_empty_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            (fun (_ : State) => ([] : List (String × String))) Handoff.save Handoff.pack
            Handoff.unpack (Session.Machine.screen (Session.Machine.unreported Session.impl))
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  exact
    absurd
      ((h some (fun _ => rfl)).2.2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] []) []
          (State.boot (Vt.Vt.init 1 1) [] []) rfl).1
      (by simp)

theorem formats_round_trip_rejects_empty :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.unreported Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_empty_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_unversioned_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot
            (fun (bytes : List UInt8) =>
              Handoff.load
                (Handoff.header Handoff.version ++
                  bytes.drop (Handoff.header Handoff.version).length))
            Session.step Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen (Session.Machine.unversioned Session.impl)) Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  let s := State.boot (Vt.Vt.init 1 1) [] []
  let rest := (Handoff.encode s Handoff.someWorld).drop (Handoff.header Handoff.version).length
  have refused := (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.1 200 rest (by decide) (by decide)
  have dropped :
    (Handoff.header 200 ++ rest).drop (Handoff.header Handoff.version).length = rest := by
    simp [Handoff.header]
  have whole : Handoff.header Handoff.version ++ rest = Handoff.encode s Handoff.someWorld := by
    simp [rest, Handoff.encode]
  dsimp only at refused
  rw [dropped, whole,
    Handoff.reach_load_encode (o := .boot (Vt.Vt.init 1 1) [] []) (pre := []) (s := s)
      (fun _ _ _ e => by
        cases e; exact .init 1 1)
      rfl rfl (fun _ mem => nomatch mem) Handoff.someWorld] at refused
  cases refused

theorem formats_round_trip_rejects_unversioned :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.unversioned Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_unversioned_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_refusal_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.refusing Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  cases
    ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", [], none⟩).1
      (Checkpoint.within_of_liveReachable (.init 1 1)) (live_fit (.init 1 1))

theorem formats_round_trip_rejects_refusal :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusing Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_refusal_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_fixed_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl)
            (Checkpoint.Store.savesOnly Session.store ⟨Vt.Vt.init 1 1, "x", [], none⟩) Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape
            Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases
            afterSave := by
  intro h
  have empty := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "", [], none⟩ (.init 1 1)
  have other := Checkpoint.loadBytes_saveBytes_live ⟨Vt.Vt.init 1 1, "x", [], none⟩ (.init 1 1)
  have same := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.1 _ _ empty).2.symm.trans other
  exact absurd (congrArg (Option.map Checkpoint.Ckpt.cwd) same) (by decide)

theorem formats_round_trip_rejects_fixed :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.savesOnly Session.store ⟨Vt.Vt.init 1 1, "x", [], none⟩) Vt.Vt.init
            Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape
            Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases
            afterSave := fun h =>
  formats_round_trip_rejects_fixed_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_stored_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl)
            (Checkpoint.Store.forgetsDescription Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  intro h
  have k :=
    (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 3
      ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")], none⟩
      ⟨(Checkpoint.header 3 ++
            (Checkpoint.saveBytes
                  ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")], none⟩).data.toList.drop
              9).toArray⟩
      (by decide) rfl (Checkpoint.init_uncounted 1 1).1 (Checkpoint.init_uncounted 1 1).2.1
      (Checkpoint.init_uncounted 1 1).2.2 rfl
  have real :=
    (formats_round_trip some (fun _ => rfl)).1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 3
      ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")], none⟩
      ⟨(Checkpoint.header 3 ++
            (Checkpoint.saveBytes
                  ⟨Vt.Vt.init 1 1, "", [("tmux.window-title", "w")], none⟩).data.toList.drop
              9).toArray⟩
      (by decide) rfl (Checkpoint.init_uncounted 1 1).1 (Checkpoint.init_uncounted 1 1).2.1
      (Checkpoint.init_uncounted 1 1).2.2 rfl
  simp only [Checkpoint.Store.forgetsDescription] at k
  rw [real, store_load, store_save, Checkpoint.loadBytes_saveBytes_live _ (.init 1 1)] at k
  simp [Checkpoint.labelsOf, Checkpoint.importDescription] at k

theorem formats_round_trip_rejects_stored :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.forgetsDescription Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_stored_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_current_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.versionBlind Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have loaded :
    (Checkpoint.Store.versionBlind Session.store).load
        ⟨(Checkpoint.header 10 ++
              (Checkpoint.saveBytes
                    ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x0A], "", [], none⟩).data.toList.drop
                5).toArray⟩ =
      some ⟨(Vt.Vt.feed (Vt.Vt.init 1 1) [0x0A]).quiesce, "", [], none⟩ := by
    simp only [Checkpoint.Store.versionBlind, store_load]
    rw [Checkpoint.header_retag, Checkpoint.loadBytes_saveBytes_live _ (.feed (.init 1 1) [0x0A])]
  exact
    absurd
      ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 10 (by decide) (by decide) _ _
          loaded).1
      (by decide +kernel)

theorem formats_round_trip_rejects_current :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.versionBlind Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_current_parts fun a k => (h a k).1

/-- A store that refuses each record whose tag is `t`, a tag other than today's, and reads the
others as linger's store does, refuses today's layout under the tag, though it reads today's
record of a checkpoint a session can hold. -/
private theorem refuses_tagged {t : List UInt8} (len : t.length = 5) (fresh : Checkpoint.magic ≠ t)
    (rest : List UInt8) (c : Checkpoint.Ckpt Vt.Vt) (live : Vt.LiveReachableVt c.vt)
    (g : Checkpoint.Ckpt Vt.Vt → Checkpoint.Ckpt Vt.Vt) :
    (if (t ++ rest).take 5 = t then none else Checkpoint.loadBytes ⟨(t ++ rest).toArray⟩) ≠
      (if (Checkpoint.saveBytes c).data.toList.take 5 = t then none
          else Checkpoint.loadBytes (Checkpoint.saveBytes c)).map
        g := by
  simp [List.take_left' len, Checkpoint.saveBytes_tag, fresh,
    Checkpoint.loadBytes_saveBytes_live c live]

/-- A store that refuses each record of format `n`, one whose layout today's holds past its counts,
and reads the others as linger's store does, breaks the round trip: it refuses today's record of a
blank terminal, past its counts, under that format's tag. -/
private theorem refuses_old (n : Nat) (old : n ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11])
    (fresh : Checkpoint.magic ≠ Checkpoint.header n) :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl)
            { Session.store with
              load := fun b =>
                if b.data.toList.take 5 = Checkpoint.header n then none else Session.store.load b }
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  exact
    refuses_tagged (t := Checkpoint.header n) rfl fresh
      ((Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", [], none⟩).data.toList.drop 9)
      ⟨Vt.Vt.init 1 1, "", [], none⟩ (.init 1 1) _
      ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 n ⟨Vt.Vt.init 1 1, "", [], none⟩
        ⟨(Checkpoint.header n ++
              (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", [], none⟩).data.toList.drop 9).toArray⟩
        old rfl (Checkpoint.init_uncounted 1 1).1 (Checkpoint.init_uncounted 1 1).2.1
        (Checkpoint.init_uncounted 1 1).2.2 rfl)

theorem formats_round_trip_rejects_refuses_five :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesFive Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => refuses_old 5 (by decide) (by decide) fun a k => (h a k).1

theorem formats_round_trip_rejects_refuses_six :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesSix Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => refuses_old 6 (by decide) (by decide) fun a k => (h a k).1

theorem formats_round_trip_rejects_refuses_seven :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesSeven Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => refuses_old 7 (by decide) (by decide) fun a k => (h a k).1

theorem formats_round_trip_rejects_refuses_eight :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesEight Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => refuses_old 8 (by decide) (by decide) fun a k => (h a k).1

theorem formats_round_trip_rejects_refuses_nine :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesNine Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => refuses_old 9 (by decide) (by decide) fun a k => (h a k).1

theorem formats_round_trip_rejects_refuses_ten :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesTen Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => refuses_old 10 (by decide) (by decide) fun a k => (h a k).1

theorem formats_round_trip_rejects_refuses_eleven :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesEleven Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => refuses_old 11 (by decide) (by decide) fun a k => (h a k).1

private theorem formats_round_trip_rejects_refuses_one_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.refusesOne Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have k :=
    ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", [], none⟩ _ _ rfl
        (Checkpoint.init_uncounted 1 1).1 (Checkpoint.init_uncounted 1 1).2.1
        (Checkpoint.init_uncounted 1 1).2.2 rfl rfl).2.2
  exact
    refuses_tagged (t := [0x4C, 0x4E, 0x47, 0x52, 1]) rfl (by decide)
      (Checkpoint.common
        ((Checkpoint.saveBytes
              ⟨Vt.Vt.withSavedOrigin (Vt.Vt.withShape (Vt.Vt.init 1 1) 0) false, "", [],
                none⟩).data.toList.drop
          9)
        ((Checkpoint.saveBytes
              ⟨Vt.Vt.withSavedOrigin (Vt.Vt.withShape (Vt.Vt.init 1 1) 1) true, "", [],
                none⟩).data.toList.drop
          9))
      ⟨Vt.Vt.withSavedOrigin (Vt.Vt.withShape (Vt.Vt.init 1 1) 0) false, "", [], none⟩ (.init 1 1) _
      k

theorem formats_round_trip_rejects_refuses_one :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesOne Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_refuses_one_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_refuses_two_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.refusesTwo Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have k :=
    ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", [], none⟩ _ _ rfl
        (Checkpoint.init_uncounted 1 1).1 (Checkpoint.init_uncounted 1 1).2.1
        (Checkpoint.init_uncounted 1 1).2.2 rfl rfl).2.2
  exact
    refuses_tagged (t := [0x4C, 0x4E, 0x47, 0x52, 2]) rfl (by decide)
      (Checkpoint.common
        ((Checkpoint.saveBytes ⟨Vt.Vt.withShape (Vt.Vt.init 1 1) 0, "", [], none⟩).data.toList.drop
          9)
        ((Checkpoint.saveBytes ⟨Vt.Vt.withShape (Vt.Vt.init 1 1) 1, "", [], none⟩).data.toList.drop
          9))
      ⟨Vt.Vt.withShape (Vt.Vt.init 1 1) 0, "", [], none⟩ (.init 1 1) _ k

theorem formats_round_trip_rejects_refuses_two :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesTwo Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_refuses_two_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_counted_history_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl)
            (Checkpoint.Store.countsHistory Session.store Vt.Vt.scrollback) Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape
            Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases
            afterSave := by
  intro h
  have loaded :=
    Session.countsHistory_older ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x0A], "", [], none⟩ rfl
      (.feed (.init 1 1) [0x0A]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  exact
    absurd
      ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 10 (by decide) (by decide) _ _
          loaded).1
      (by decide +kernel)

theorem formats_round_trip_rejects_counted_history :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.countsHistory Session.store Vt.Vt.scrollback) Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape
            Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases
            afterSave :=
  fun h => formats_round_trip_rejects_counted_history_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_forgets_repeat_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl)
            (Checkpoint.Store.forgetsRepeat Session.store Vt.Vt.feed) Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape
            Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases
            afterSave := by
  intro h
  have k :=
    ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.1
          ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x61], "", [], none⟩).1
      (Checkpoint.within_of_liveReachable (.feed (.init 1 1) [0x61]))
      (live_fit (.feed (.init 1 1) [0x61]))
  rw [Vt.fit_of_liveReachable (.feed (.init 1 1) [0x61])] at k
  simp only [Checkpoint.Store.forgetsRepeat, store_load, store_save] at k
  rw [Checkpoint.loadBytes_saveBytes_live _ (.feed (.feed (.init 1 1) [0x61]) [0x7F])] at k
  exact absurd (congrArg (Option.map fun c => c.vt.last) k) (by decide +kernel)

theorem formats_round_trip_rejects_forgets_repeat :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.forgetsRepeat Session.store Vt.Vt.feed) Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape
            Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases
            afterSave :=
  fun h => formats_round_trip_rejects_forgets_repeat_parts fun a k => (h a k).1

/-- A screen of one cell holding the C1 control NEL, as an emulator that drew it wrote its record,
which this emulator holds as a blank. -/
private def nelScreen : Vt.Vt := { Vt.Vt.init 1 1 with grid := #[#[{ base := '\u0085' }]] }

private theorem formats_round_trip_rejects_exacting_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.exacting Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have hw : Checkpoint.within nelScreen = true := by decide +kernel
  have live : Vt.LiveReachableVt nelScreen.fit :=
    Checkpoint.liveReachable_fit_of_ofDecoded (by decide +kernel) rfl rfl rfl rfl
      (by
        unfold Vt.Ref.Titled; decide +kernel)
      (fun h => absurd h (by decide +kernel)) (fun h => absurd h (by decide +kernel))
      (fun h => absurd h (by decide +kernel))
      (fun _ _ e => nomatch e.symm.trans (by decide +kernel : nelScreen.fit.altGrid = none))
      (fun h => absurd h (by decide +kernel))
  have k := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.1 ⟨nelScreen, "", [], none⟩).1 hw live
  simp only [Checkpoint.Store.exacting, store_load, store_save] at k
  rw [Checkpoint.loadBytes_saveBytes_fit _ hw live] at k
  have differ :
    (Checkpoint.saveBytes ⟨nelScreen.fit.quiesce, "", [], none⟩).data ≠
      (Checkpoint.saveBytes ⟨nelScreen, "", [], none⟩).data :=
    Checkpoint.saveBytes_ne_of_grid (by decide +kernel)
  simp [differ] at k

theorem formats_round_trip_rejects_exacting :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.exacting Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_exacting_parts fun a k => (h a k).1

/-- A screen of two rows whose record holds three, as an emulator that kept a row more wrote it,
which this emulator lays out at its two rows and its store holds outside its bounds. -/
private def tallScreen : Vt.Vt :=
  { Vt.Vt.init 4 2 with grid := (Vt.Vt.init 4 2).grid.push (Vt.blankRow 4 {}) }

private theorem formats_round_trip_rejects_unbounded_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.unbounded Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have outside : Checkpoint.within tallScreen = false := by decide +kernel
  have live : Vt.LiveReachableVt tallScreen.fit :=
    Checkpoint.liveReachable_fit_of_ofDecoded (by decide +kernel) rfl rfl rfl rfl
      (by
        unfold Vt.Ref.Titled; decide +kernel)
      (fun h => absurd h (by decide +kernel)) (fun h => absurd h (by decide +kernel))
      (fun h => absurd h (by decide +kernel))
      (fun _ _ e => nomatch e.symm.trans (by decide +kernel : tallScreen.fit.altGrid = none))
      (fun h => absurd h (by decide +kernel))
  have k := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.1 ⟨tallScreen, "", [], none⟩).1 rfl live
  simp only [Checkpoint.Store.unbounded, store_load, store_save] at k
  rw [Checkpoint.loadBytes_saveBytes_outside _ outside] at k
  cases k

theorem formats_round_trip_rejects_unbounded :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.unbounded Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_unbounded_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_out_of_bounds_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.outOfBounds Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have k := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", [], none⟩).2 rfl
  simp only [Checkpoint.Store.outOfBounds, store_load, store_save] at k
  rw [Checkpoint.loadBytes_saveBytes_live _ (.init 1 1)] at k
  cases k

theorem formats_round_trip_rejects_out_of_bounds :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.outOfBounds Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_out_of_bounds_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_level_only_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.levelOnly Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  intro h
  have k := ((h some (fun _ => rfl)).2.2.2.2.1 [("pid", "1")]).2.2 "pid" (by decide) (by decide)
  revert k
  decide

theorem formats_round_trip_rejects_level_only :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.levelOnly Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_level_only_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_stale_header_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields
            (fun s w =>
              (Handoff.save s w).map fun bytes =>
                Handoff.header 3 ++ bytes.drop (Handoff.header 3).length)
            Handoff.pack Handoff.unpack
            (Session.Machine.screen (Session.Machine.staleHeader Session.impl)) Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have k :=
    ((h some (fun _ => rfl)).2.2.2.2.2.1 (.boot (Vt.Vt.init 1 1) [] []) []
          (State.boot (Vt.Vt.init 1 1) [] []) rfl).2
      Handoff.someWorld
  have saved :
    Handoff.save (State.boot (Vt.Vt.init 1 1) [] []) Handoff.someWorld =
      some (Handoff.encode (State.boot (Vt.Vt.init 1 1) [] []) Handoff.someWorld) := by
    simp [Handoff.save, State.boot, Handoff.someWorld]
  dsimp only at k
  rw [saved] at k
  simp [Handoff.headed, Handoff.header, Handoff.version, Handoff.magic] at k

theorem formats_round_trip_rejects_stale_header :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.staleHeader Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_stale_header_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_falls_back_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl)
            (Checkpoint.Store.fallsBack Session.store
              ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x1B], "", [], none⟩)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have refused : Checkpoint.loadBytes ByteArray.empty = none := rfl
  have loaded :
    (Checkpoint.Store.fallsBack Session.store
            ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x1B], "", [], none⟩).load
        ByteArray.empty =
      some ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x1B], "", [], none⟩ := by
    simp [Checkpoint.Store.fallsBack, Session.store, refused]
  have again := ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.1 _ _ loaded).2
  have begun := congrArg (Option.map fun c : Checkpoint.Ckpt Vt.Vt => c.vt.atBoundary) again
  revert begun
  decide +kernel

theorem formats_round_trip_rejects_falls_back :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.fallsBack Session.store
              ⟨Vt.Vt.feed (Vt.Vt.init 1 1) [0x1B], "", [], none⟩)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_falls_back_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_unreaped_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.unreaped Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have k := (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (.ended (.exited 0))
  simp [Checkpoint.Store.unreaped, store_writeRecord, Record.decode_encode] at k

theorem formats_round_trip_rejects_unreaped :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.unreaped Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_unreaped_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_leaves_running_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.leavesRunning Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have k := (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (.saved 15)
  simp [Checkpoint.Store.leavesRunning, store_writeRecord, Record.decode_encode] at k

theorem formats_round_trip_rejects_leaves_running :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.leavesRunning Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_leaves_running_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_presumes_success_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.presumesSuccess Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have k := (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (.running none)
  simp [Checkpoint.Store.presumesSuccess, store_writeRecord, Record.decode_encode] at k

theorem formats_round_trip_rejects_presumes_success :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.presumesSuccess Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_presumes_success_parts fun a k => (h a k).1

theorem formats_round_trip_rejects_newest_only :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.newestOnly Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => Session.FormatsFrozen.rejects_newestOnly (h some (fun _ => rfl)).2

theorem formats_round_trip_rejects_refuses_three :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.refusesThree Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => Session.FormatsFrozen.rejects_refusesThree (h some (fun _ => rfl)).2

theorem formats_round_trip_rejects_blanks_old :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire (Session.Machine.blanksOld Session.impl)
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => Session.FormatsFrozen.rejects_blanksOld (h some (fun _ => rfl)).2

theorem formats_round_trip_rejects_renumbers_info :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.renumbersInfo Session.wire) Session.impl
            Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => Session.FormatsFrozen.rejects_renumbersInfo (h some (fun _ => rfl)).2

theorem formats_round_trip_rejects_refuses_first :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesFirst Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => Session.FormatsFrozen.rejects_refusesFirst (h some (fun _ => rfl)).2

theorem formats_round_trip_rejects_blanks_old_checkpoint :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.blanksOld Session.store (Vt.Vt.init 80 24)) Vt.Vt.init Vt.Vt.feed
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape
            Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases
            afterSave :=
  fun h => Session.FormatsFrozen.rejects_blanksOld_checkpoint (h some (fun _ => rfl)).2

theorem formats_round_trip_rejects_publishes_two :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.publishesTwo Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => Session.FormatsFrozen.rejects_publishesTwo (h some (fun _ => rfl)).2

theorem formats_round_trip_rejects_never_publishes :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.neverPublishes Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => Session.FormatsFrozen.rejects_neverPublishes (h some (fun _ => rfl)).2

theorem formats_round_trip_rejects_publishes_working :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.publishesWorking Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => Session.FormatsFrozen.rejects_publishesWorking (h some (fun _ => rfl)).2

private theorem formats_round_trip_rejects_hoarding_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip (Wire.Codec.hoarding Session.wire) State.boot Handoff.load
            Session.step Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) Session.store Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave := by
  intro h
  have five : Wire.held [5] = [5] := by rw [Wire.held, Wire.frames_short [5] (by simp)]
  have one : Wire.held [6, 0, 0, 0, 0, 5] = [5] := by
    rw [Wire.held, Wire.frames_cons5]
    simp [Wire.announced, Wire.frames_short [5] (by simp)]
  have kept := (h some (fun _ => rfl)).1.2 [[6, 0, 0, 0, 0, 5]]
  simp [Wire.feedAll, Wire.Codec.hoarding, one, five] at kept

theorem formats_round_trip_rejects_hoarding :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of (Wire.Codec.hoarding Session.wire) Session.impl Session.store
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_hoarding_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_pads_saved_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.padsSaved Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have k := (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (.saved 15)
  simp [Checkpoint.Store.padsSaved, store_writeRecord, Record.decode_saved_append] at k

theorem formats_round_trip_rejects_pads_saved :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.padsSaved Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_pads_saved_parts fun a k => (h a k).1

theorem formats_round_trip_rejects_asks_idle_two :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.asksIdleTwo Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => Session.FormatsFrozen.rejects_asksIdleTwo (h some (fun _ => rfl)).2

/-- A store that refuses each record whose tag is `t`, a tag other than today's, and reads the
others as linger's store does, refuses today's layout under the tag, though it reads today's record
of a checkpoint a session can hold. -/
private theorem refuses_tag {t : List UInt8} (len : t.length = 5) (fresh : Checkpoint.magic ≠ t)
    (rest : List UInt8) (c : Checkpoint.Ckpt Vt.Vt) (live : Vt.LiveReachableVt c.vt) :
    (if (t ++ rest).take 5 = t then none else Checkpoint.loadBytes ⟨(t ++ rest).toArray⟩) ≠
      if (Checkpoint.saveBytes c).data.toList.take 5 = t then none
      else Checkpoint.loadBytes (Checkpoint.saveBytes c) := by
  simp [List.take_left' len, Checkpoint.saveBytes_tag, fresh,
    Checkpoint.loadBytes_saveBytes_live c live]

private theorem formats_round_trip_rejects_refuses_twelve_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.refusesTwelve Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  exact
    refuses_tag (t := [0x4C, 0x4E, 0x47, 0x52, 12]) rfl (by decide)
      ((Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", [], none⟩).data.toList.drop 6)
      ⟨Vt.Vt.init 1 1, "", [], none⟩ (.init 1 1)
      ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", [], none⟩
        ⟨(Checkpoint.header 12 ++
              (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", [], none⟩).data.toList.drop 6).toArray⟩
        rfl rfl)

theorem formats_round_trip_rejects_refuses_twelve :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.refusesTwelve Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_refuses_twelve_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_asked_blind_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.askedBlind Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  exact
    absurd
      ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ⟨Vt.Vt.init 1 1, "", [], some 0⟩ (by decide))
      (by simp [Checkpoint.Store.askedBlind])

theorem formats_round_trip_rejects_asked_blind :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.askedBlind Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_asked_blind_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_saves_undated_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.savesUndated Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have k :=
    (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨Vt.Vt.init 1 1, "", [], some 0⟩
      (by decide)
  exact
    absurd ((Checkpoint.askedOf_saveBytes ⟨Vt.Vt.init 1 1, "", [], none⟩ rfl).symm.trans k)
      (by simp)

theorem formats_round_trip_rejects_saves_undated :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.savesUndated Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_saves_undated_parts fun a k => (h a k).1

/-- The wrong store that dates the checkpoints of older formats loads bytes that begin with the
header of an older format as linger's store does, asked at the epoch. -/
private theorem datesOlder_load (bytes : List UInt8)
    (older :
      (Checkpoint.formats.any fun v =>
          decide (v < Checkpoint.version) && Checkpoint.headed v bytes) =
        true) :
    (Checkpoint.Store.datesOlder Session.store).load ⟨bytes.toArray⟩ =
      (Checkpoint.loadBytes ⟨bytes.toArray⟩).map fun c => { c with asked := some 0 } :=
  ite_eq_left (e := Checkpoint.loadBytes ⟨bytes.toArray⟩) older

private theorem formats_round_trip_rejects_dates_older_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.datesOlder Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have older :
    (Checkpoint.formats.any fun v =>
        decide (v < Checkpoint.version) &&
          Checkpoint.headed v
            (Checkpoint.header 12 ++
              (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", [], none⟩).data.toList.drop 6)) =
      true :=
    List.any_eq_true.mpr ⟨12, by decide, by decide⟩
  have twelve :=
    Checkpoint.loadBytes_twelve ⟨Vt.Vt.init 1 1, "", [], none⟩
      ⟨(Checkpoint.header 12 ++
            (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", [], none⟩).data.toList.drop 6).toArray⟩
      rfl rfl
  have loaded :
    (Checkpoint.Store.datesOlder Session.store).load
        ⟨(Checkpoint.header 12 ++
              (Checkpoint.saveBytes ⟨Vt.Vt.init 1 1, "", [], none⟩).data.toList.drop 6).toArray⟩ =
      some ⟨(Vt.Vt.init 1 1).quiesce, "", [], some 0⟩ := by
    rw [datesOlder_load _ older, twelve, Checkpoint.loadBytes_saveBytes_live _ (.init 1 1)]
    rfl
  exact
    absurd
      ((h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 12 (by decide) (by decide) _ _
        loaded)
      (by simp)

theorem formats_round_trip_rejects_dates_older :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.datesOlder Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_dates_older_parts fun a k => (h a k).1

private theorem formats_round_trip_rejects_dates_unheaded_parts :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip Session.wire State.boot Handoff.load Session.step
            Session.infoFields Handoff.save Handoff.pack Handoff.unpack
            (Session.Machine.screen Session.impl) (Checkpoint.Store.datesUnheaded Session.store)
            Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable
            Vt.Vt.withShape Vt.Vt.withSavedOrigin Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes
            Vt.Vt.erases afterSave := by
  intro h
  have k := (h some (fun _ => rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [] rfl
  rw [show
      (Checkpoint.Store.datesUnheaded Session.store).asked [] =
        (Checkpoint.askedOf []).orElse fun _ => some 0
      from rfl,
    Checkpoint.askedOf_unheaded rfl] at k
  simp [Option.orElse] at k

theorem formats_round_trip_rejects_dates_unheaded :
    ¬∀ (afterSave : List UInt8 → Option (List UInt8)),
        Record.Kept afterSave →
          Session.FormatsRoundTrip.of Session.wire Session.impl
            (Checkpoint.Store.datesUnheaded Session.store) Vt.Vt.init Vt.Vt.feed Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.fit Vt.Vt.Decodable Vt.Vt.withShape Vt.Vt.withSavedOrigin
            Vt.Vt.stashedCursor Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases afterSave :=
  fun h => formats_round_trip_rejects_dates_unheaded_parts fun a k => (h a k).1

end Linger
