module

public import Linger.Session.CoreSpec

public section

namespace Linger.Session

@[expose, reducible]
def Record.ReadsBack (encode : Record → List UInt8)
    (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  ∀ (r : Record), (afterSave (encode r)).bind Record.decode = some r

@[expose, reducible]
def FormatsRoundTrip {V S W Plan : Type} (codec : Wire.Codec)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (infoFields : S → List (String × String))
    (handoffSave : S → W → Option (List UInt8)) (handoffPack : S → W → Option ByteArray)
    (handoffUnpack : ByteArray → Option (S × W)) (screen : S → V) (store : Checkpoint.Store V)
    (init : Nat → Nat → V) (vtFeed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (quiesce fit : V → V) (decodable : V → Prop)
    (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  ((∀ (ms : List Wire.Msg),
        (∀ m ∈ ms, m.Fits) →
          ∀ (chunks : List (List UInt8)),
            chunks.flatten = ms.flatMap codec.encode →
              Wire.feedAll codec.feed codec.start chunks = (codec.start, ms) ∧
                codec.failed codec.start = false) ∧
      ∀ (chunks : List (List UInt8)),
        (Wire.feedAll codec.feed codec.start chunks).1 =
          (codec.feed codec.start (Wire.held chunks.flatten)).1) ∧
    (∀ (level : Option Nat), codec.admits level = true ↔ level = some Wire.protocol) ∧
    (∀ (o : Origin V) (pre : List Event) (s : S),
      reach boot load step o pre = some s →
        ("wire", toString Wire.protocol) ∈ infoFields s ∧
          ∀ (w : W), (handoffSave s w).all (Handoff.headed Handoff.version) = true) ∧
    (∀ (s : S) (w : W), (handoffPack s w).map (·.data.toList) = handoffSave s w) ∧
    (∀ (b : ByteArray), handoffUnpack b = load b.data.toList) ∧
    (∀ (v : Nat) (rest : List UInt8),
      v ∉ Handoff.formats → v < 256 → load (Handoff.header v ++ rest) = none) ∧
    (∀ (v : Nat) (b rest : List UInt8) (r : S × W),
      v ∈ Handoff.formats →
        load (Handoff.header v ++ Handoff.count b.length ++ b ++ rest) = some r →
        (store.load ⟨b.toArray⟩).map (·.vt) = some (quiesce (screen r.1))) ∧
    (∀ (c : Checkpoint.Ckpt V),
      (store.within c.vt = true →
          Terminal.Vt.Live init vtFeed resize quiesce decodable (fit c.vt) →
          store.load (store.save c) = some { c with vt := quiesce (fit c.vt) }) ∧
        (store.within c.vt = false → store.load (store.save c) = none)) ∧
    (∀ (b : ByteArray) (c : Checkpoint.Ckpt V),
      store.load b = some c → decodable c.vt ∧ store.load (store.save c) = some c) ∧
    (∀ (v : Nat) (rest : List UInt8),
      v ∉ Checkpoint.formats →
        v < 256 → store.load ⟨(Checkpoint.header v ++ rest).toArray⟩ = none) ∧
    (∀ (c : Checkpoint.Ckpt V),
      c.asked.all (· < 2 ^ 64) = true →
        store.asked ((store.save c).data.toList.take Checkpoint.askedSpan) = c.asked) ∧
    (∀ (b : ByteArray) (c : Checkpoint.Ckpt V),
      store.load b = some c →
        c.asked.all (· < 2 ^ 64) = true →
        store.asked (b.data.toList.take Checkpoint.askedSpan) = c.asked) ∧
    (∀ b : List UInt8, Checkpoint.headed Checkpoint.version b = false → store.asked b = none) ∧
    Record.ReadsBack store.writeRecord afterSave

@[expose, reducible]
def FormatsFrozen {V : Type} (codec : Wire.Codec) (loaded : List UInt8 → Option Handoff.Loaded)
    (store : Checkpoint.Store V) : Prop :=
  (∀ (m : Wire.Msg) (bytes : List UInt8),
      m.Fits → Wire.frozen m = some bytes → codec.encode m = bytes) ∧
    (∀ v ∈ Handoff.formats,
      ∃ r ∈ Handoff.references, r.format = v ∧ Handoff.headed v r.bytes = true) ∧
    (∀ r ∈ Handoff.references, loaded r.bytes = some r.loaded) ∧
    (∀ v ∈ Checkpoint.formats,
      ∃ r ∈ Checkpoint.references, r.format = v ∧ Checkpoint.headed v r.bytes = true) ∧
    (∀ r ∈ Checkpoint.references,
      (store.load ⟨r.bytes.toArray⟩).map (fun c => (store.save c).data.toList) = some r.saved) ∧
    (∀ (c : Checkpoint.Ckpt V),
      Checkpoint.headed Checkpoint.version (store.save c).data.toList = true) ∧
    (∀ v ∈ Record.formats, ∃ r ∈ Record.references, r.format = v ∧ Record.headed v r.bytes = true) ∧
    (∀ r ∈ Record.references,
      Record.decode r.bytes = some r.record ∧ store.published r.bytes = r.seen) ∧
    (∀ (record : Record), ∃ v ∈ Record.formats, Record.headed v (store.writeRecord record) = true) ∧
    (∀ (record : Record), store.published (store.writeRecord record) = Record.seenOf record) ∧
    ∀ (bytes : List UInt8), store.published bytes = (Record.decode bytes).bind Record.seenOf

@[expose, reducible]
def FormatsRoundTrip.of {V Plan : Type} (codec : Wire.Codec) (M : Machine V Plan)
    (store : Checkpoint.Store V) (init : Nat → Nat → V) (vtFeed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V) (quiesce fit : V → V) (decodable : V → Prop)
    (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  FormatsRoundTrip codec M.boot M.load M.step M.record M.save M.pack M.unpack M.screen store init
      vtFeed resize quiesce fit decodable afterSave ∧
    FormatsFrozen codec (M.loaded store) store

end Linger.Session
