module

public import Linger.Session.CoreSpec

public section

/-! # What every format linger writes reads back

What `formats_round_trip` states of a session machine: every format linger writes reads back to
what it wrote and names its version (`FormatsRoundTrip`), and every format an older linger wrote,
whose bytes `Linger.Session.CoreSpec.Frozen` holds, reads as it meant then (`FormatsFrozen`), over
the values and machines of `Linger.Session.CoreSpec`, which this module imports. Bodies are exposed:
each definition here is its own specification. -/

namespace Linger.Session

/-! ## What every format linger writes reads back -/

/-- **A name's end record reads back as linger wrote it**, given how linger writes a record
(`encode`), where `afterSave` is what a reader finds once linger saved a record, as `Record.Kept`
speaks of it: every record, once saved, decodes as itself (`Record.decode`), as every reader of a
name's end record reads it: an ended program's as its outcome, a saved session's as the signal that
stopped its daemon, a running session's with what its daemon saw, and a kill's as one. -/
@[expose, reducible]
def Record.ReadsBack (encode : Record → List UInt8)
    (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  ∀ (r : Record), (afterSave (encode r)).bind Record.decode = some r

/-- **Every format linger writes reads back to what it wrote, and names its version**, given a codec
(`codec`): how a session's messages are framed (`encode`) and read from a stream (`feed`), how typed
bytes are framed (`inputFrames`) and key events (`keyFrames`), which protocol levels an attach
admits (`admits`) and how the fields of an older daemon's `info` answer read (`named`); how a
session boots, loads a handoff and steps and the fields its `info` answer lists (`infoFields`); how
a state's handoff is saved (`handoffSave`), also in a byte array (`handoffPack`), and read from one
(`handoffUnpack`), and the state's terminal (`screen`); what linger keeps on disk (`store`): how a
checkpoint is written (`save`) and read (`load`) and the terminals whose checkpoints it keeps
(`within`), given the terminal's operations, how a terminal's cells read as the emulator holds them
(`fit`), the states its decoder's door admits (`decodable`), the terminal with its cursor's shape
set (`shaped`) and with both its saved cursors plain, their origin mode set (`plain`), what DECSC
saved for a stashed main screen (`stashed`) and its history's counts, of rows pushed onto it
(`pushes`), of rows taken back (`takes`) and of erasures (`erases`), and how a name's end record is
written, where `afterSave` is what a reader finds once linger saved one. Messages that fit their
frames read back exactly, however the stream is cut into chunks, from a decoder that read nothing
(`start`), which has not failed (`failed`), and leave it as it started; a decoder that read any
chunks is the one that read only what a decoder holds of their bytes (`Wire.held`), so that it keeps
nothing of a frame it read; typed bytes go as `input` messages that fit, carrying them exactly and
in order, and key events, each of which weighs at most a payload or is a paste of at most
`Wire.pasteCap` bytes, go as `keys` messages that fit, whose keys mean them in order
(`Wire.Key.joinFrom`) and end in no piece of a paste (`Wire.Key.isPiece`); an attach admits exactly
this version's protocol; an older daemon's fields read under this version's names, its `protocol` as
`wire` and every other field as it was; at every state a daemon runs, its `info` answer lists the
wire's protocol, and a handoff it saves begins with this version's header; it packs a state in a
byte array (`handoffPack`) as it saves it, and unpacks one (`handoffUnpack`) as it loads its bytes;
a handoff of a format this version does not read loads as nothing, and one of a format it reads
loads the terminal the store reads of the checkpoint record it begins with, after the record's count
(`Handoff.count`), but for what a checkpoint forgets (`quiesce`), the sequence or character its
program had begun, which no handoff of a format before 16 holds; a checkpoint whose terminal is one
the store keeps a checkpoint of and, fitted, is one a session can hold reads back as that terminal
with its parser state forgotten, and as dated as it was (`Checkpoint.Ckpt.asked`), and one whose
terminal the store keeps no checkpoint of loads as nothing; every checkpoint that loads holds a
terminal the door admits, and saves and loads again exactly; format 13 puts when its daemon asked
for the checkpoint in front of format 12's layout, and a record of format 12 reads as the record of
format 13 of its checkpoint, undated, does; format 12 puts the three counts in front of format 11's
layout, and each older format reads as that layout of a terminal with no counts: of an undated
checkpoint of a terminal with no counts, every record of format 3 to 11, whose layouts format 12
keeps or extends past the counts, reads as the record of format 13 of that checkpoint does, with its
labels as they meant then (`Checkpoint.labelsOf`); a record of format 2, which holds no cursor
shape, or of format 1, which holds no origin mode with either saved cursor either, is the record of
format 13 of an undated checkpoint of a terminal with no counts, past the time and the counts, less
each byte where it differs from that of the record of format 13 of that checkpoint with those fields
set otherwise (`Checkpoint.common`): for format 2, its shape 0 against 1, and for format 1, also
both saved cursors plain, origin mode off against on; the two records are of one length and differ
at one byte for each such field, the shape and each saved cursor, of which a terminal holds two with
its main screen stashed and else one, and the record of format 2 or 1 reads as the record of format
13 of the first checkpoint does, with its labels as they meant then; every record of a format before
12 that loads holds a terminal with no counts, and every record of a format before 13 that loads
holds a checkpoint no daemon dated; when its daemon asked for a checkpoint, a time below `2 ^ 64`
seconds, is read from the first `Checkpoint.askedSpan` bytes of its record alone (`Store.asked`), of
every checkpoint this version saves and of every record that loads, and no time from bytes that
begin with no header of this version's format, as no bytes and the record of an older format do; so
that a record of any format loads laid out under this version's widths, as the door lays out a
terminal, whatever columns its glyphs took when it was written; and a name's end record decodes back
as the record linger wrote (`Record.ReadsBack`). -/
@[expose, reducible]
def FormatsRoundTrip {V S W Plan : Type} (codec : Wire.Codec)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (infoFields : S → List (String × String))
    (handoffSave : S → W → Option (List UInt8)) (handoffPack : S → W → Option ByteArray)
    (handoffUnpack : ByteArray → Option (S × W)) (screen : S → V) (store : Checkpoint.Store V)
    (init : Nat → Nat → V) (vtFeed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (quiesce fit : V → V) (decodable : V → Prop) (shaped : V → Fin 7 → V) (plain : V → Bool → V)
    (stashed : V → Option Terminal.Vt.Ref.Saved) (pushes takes erases : V → Nat)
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
    (∀ (bytes : List UInt8),
      ∃ chunks : List (List UInt8),
        codec.inputFrames bytes = chunks.map Wire.Msg.input ∧
          chunks.flatten = bytes ∧ ∀ m ∈ codec.inputFrames bytes, m.Fits) ∧
    (∀ (events : List Input.Event),
      (∀ e ∈ events,
          Wire.weight e ≤ Wire.maxPayload ∨
            ∃ text, e = .paste text ∧ text.utf8ByteSize ≤ Wire.pasteCap) →
        ∃ groups : List (List Wire.Key),
          codec.keyFrames events = groups.map Wire.Msg.keys ∧
            Wire.Key.joinFrom "" groups.flatten = events ∧
            groups.flatten.getLast?.all (!·.isPiece) = true ∧
            ∀ m ∈ codec.keyFrames events, m.Fits) ∧
    (∀ (level : Option Nat), codec.admits level = true ↔ level = some Wire.protocol) ∧
    (∀ (fields : List (String × String)),
      (codec.named fields).lookup "protocol" = none ∧
        (codec.named fields).lookup "wire" = (fields.lookup "wire").or (fields.lookup "protocol") ∧
        ∀ key,
          key ≠ "wire" → key ≠ "protocol" → (codec.named fields).lookup key = fields.lookup key) ∧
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
        (store.load ⟨b.toArray⟩).map (·.vt) = some (quiesce (screen r.1)) ∧
          (v < 16 → quiesce (screen r.1) = screen r.1)) ∧
    (∀ (c : Checkpoint.Ckpt V),
      (store.within c.vt = true →
          Terminal.Vt.Live init vtFeed resize quiesce decodable (fit c.vt) →
          store.load (store.save c) = some { c with vt := quiesce (fit c.vt) }) ∧
        (store.within c.vt = false → store.load (store.save c) = none)) ∧
    (∀ (b : ByteArray) (c : Checkpoint.Ckpt V),
      store.load b = some c → decodable c.vt ∧ store.load (store.save c) = some c) ∧
    (∀ (c : Checkpoint.Ckpt V) (old : ByteArray),
      c.asked = none →
        old.data.toList = Checkpoint.header 12 ++ (store.save c).data.toList.drop 6 →
        store.load old = store.load (store.save c)) ∧
    (∀ (v : Nat) (c : Checkpoint.Ckpt V) (old : ByteArray),
      v ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11] →
        c.asked = none →
        pushes c.vt = 0 →
        takes c.vt = 0 →
        erases c.vt = 0 →
        old.data.toList = Checkpoint.header v ++ (store.save c).data.toList.drop 9 →
        store.load old =
          (store.load (store.save c)).map fun d =>
            { d with fields := Checkpoint.labelsOf v d.fields }) ∧
    (∀ (c : Checkpoint.Ckpt V) (a b : List UInt8),
      c.asked = none →
        pushes c.vt = 0 →
        takes c.vt = 0 →
        erases c.vt = 0 →
        a = (store.save { c with vt := shaped c.vt 0 }).data.toList.drop 9 →
        b = (store.save { c with vt := shaped c.vt 1 }).data.toList.drop 9 →
        a.length = b.length ∧
          (Checkpoint.common a b).length + 1 = a.length ∧
          store.load ⟨(Checkpoint.header 2 ++ Checkpoint.common a b).toArray⟩ =
            (store.load (store.save { c with vt := shaped c.vt 0 })).map fun d =>
              { d with fields := Checkpoint.labelsOf 2 d.fields }) ∧
    (∀ (c : Checkpoint.Ckpt V) (a b : List UInt8),
      c.asked = none →
        pushes c.vt = 0 →
        takes c.vt = 0 →
        erases c.vt = 0 →
        a = (store.save { c with vt := plain (shaped c.vt 0) false }).data.toList.drop 9 →
        b = (store.save { c with vt := plain (shaped c.vt 1) true }).data.toList.drop 9 →
        a.length = b.length ∧
          (Checkpoint.common a b).length + (if (stashed c.vt).isSome then 3 else 2) = a.length ∧
          store.load ⟨(Checkpoint.header 1 ++ Checkpoint.common a b).toArray⟩ =
            (store.load (store.save { c with vt := plain (shaped c.vt 0) false })).map fun d =>
              { d with fields := Checkpoint.labelsOf 1 d.fields }) ∧
    (∀ v ∈ Checkpoint.formats,
      v < 12 →
        ∀ (rest : List UInt8) (c : Checkpoint.Ckpt V),
          store.load ⟨(Checkpoint.header v ++ rest).toArray⟩ = some c →
            pushes c.vt = 0 ∧ takes c.vt = 0 ∧ erases c.vt = 0) ∧
    (∀ v ∈ Checkpoint.formats,
      v < Checkpoint.version →
        ∀ (rest : List UInt8) (c : Checkpoint.Ckpt V),
          store.load ⟨(Checkpoint.header v ++ rest).toArray⟩ = some c → c.asked = none) ∧
    (∀ (c : Checkpoint.Ckpt V),
      c.asked.all (· < 2 ^ 64) = true →
        store.asked ((store.save c).data.toList.take Checkpoint.askedSpan) = c.asked) ∧
    (∀ (b : ByteArray) (c : Checkpoint.Ckpt V),
      store.load b = some c →
        c.asked.all (· < 2 ^ 64) = true →
        store.asked (b.data.toList.take Checkpoint.askedSpan) = c.asked) ∧
    (∀ b : List UInt8, Checkpoint.headed Checkpoint.version b = false → store.asked b = none) ∧
    Record.ReadsBack store.writeRecord afterSave

/-- **Every format an older linger wrote reads as it meant then**, given a codec (`codec`), what a
session machine shows of the state a handoff's bytes load (`loaded`, `Machine.loaded`), what linger
keeps on disk (`store`), and the terminal with its cursor's shape set (`shaped`) and with both its
saved cursors plain, their origin mode set (`plain`): the frames of the requests a linger sends an
older daemon are those every linger that has them sends (`Wire.frozen`); every format of a handoff,
from the first to this version's, has a frozen handoff (`Handoff.references`), and each loads as
what its reference states, once what the reference says comes after the load came
(`Handoff.Reference.after`), which is the end of a sequence it was written within; every format of a
checkpoint, from the first to this version's, has a frozen checkpoint (`Checkpoint.references`),
each loads as the checkpoint its reference saves as, each of format 2 or 1 is the record the round
trip builds of that format (`FormatsRoundTrip`) of the checkpoint it loads as, with its labels as
they were written: the records of format 13 of the checkpoint past the time of a checkpoint no
daemon dated and the counts of a history with none, with the fields the format lacks set otherwise,
less each byte where they differ (`Checkpoint.common`), so that the layout the round trip states of
those formats is the one their writers wrote, and every checkpoint this version saves names this
version's format; every format of an end record, from the first to the newest this version writes,
has a frozen record (`Record.references`), each decodes as the record its reference states
(`Record.decode`) and publishes what its reference says its daemon saw, every record this version
writes names one of them, and each publishes what it says its daemon saw (`Record.seenOf`); and any
bytes publish what the record `Record.decode` reads in them says its daemon saw, nothing of bytes
that hold none, so that the bytes of a format no reference holds read as it meant too. A
checkpoint's bytes are held to the references alone: this version's format is what its save and load
agree on, as the round trip states (`FormatsRoundTrip`), and a later version's reference of it is
taken from this version, so a save that differs from linger's away from the references changes no
output. An end record's are held wherever they are read, since lingers of different builds read each
other's records while their daemons run. A format added later adds its reference and raises its
kind's `version`, and changes nothing here. -/
@[expose, reducible]
def FormatsFrozen {V : Type} (codec : Wire.Codec)
    (loaded : List UInt8 → List Event → Option Handoff.Loaded) (store : Checkpoint.Store V)
    (shaped : V → Fin 7 → V) (plain : V → Bool → V) : Prop :=
  (∀ (m : Wire.Msg) (bytes : List UInt8),
      m.Fits → Wire.frozen m = some bytes → codec.encode m = bytes) ∧
    (∀ v ∈ Handoff.formats,
      ∃ r ∈ Handoff.references, r.format = v ∧ Handoff.headed v r.bytes = true) ∧
    (∀ r ∈ Handoff.references, loaded r.bytes r.after = some r.loaded) ∧
    (∀ v ∈ Checkpoint.formats,
      ∃ r ∈ Checkpoint.references, r.format = v ∧ Checkpoint.headed v r.bytes = true) ∧
    (∀ r ∈ Checkpoint.references,
      (store.load ⟨r.bytes.toArray⟩).map (fun c => (store.save c).data.toList) = some r.saved) ∧
    (∀ r ∈ Checkpoint.references,
      r.format = 2 →
        ∃ c : Checkpoint.Ckpt V,
          store.load ⟨r.bytes.toArray⟩ = some { c with fields := Checkpoint.labelsOf 2 c.fields } ∧
            r.bytes =
              Checkpoint.header 2 ++
                Checkpoint.common ((store.save { c with vt := shaped c.vt 0 }).data.toList.drop 9)
                  ((store.save { c with vt := shaped c.vt 1 }).data.toList.drop 9)) ∧
    (∀ r ∈ Checkpoint.references,
      r.format = 1 →
        ∃ c : Checkpoint.Ckpt V,
          store.load ⟨r.bytes.toArray⟩ = some { c with fields := Checkpoint.labelsOf 1 c.fields } ∧
            r.bytes =
              Checkpoint.header 1 ++
                Checkpoint.common
                  ((store.save { c with vt := plain (shaped c.vt 0) false }).data.toList.drop 9)
                  ((store.save { c with vt := plain (shaped c.vt 1) true }).data.toList.drop 9)) ∧
    (∀ (c : Checkpoint.Ckpt V),
      Checkpoint.headed Checkpoint.version (store.save c).data.toList = true) ∧
    (∀ v ∈ Record.formats, ∃ r ∈ Record.references, r.format = v ∧ Record.headed v r.bytes = true) ∧
    (∀ r ∈ Record.references,
      Record.decode r.bytes = r.record ∧ store.published r.bytes = r.seen) ∧
    (∀ (record : Record), ∃ v ∈ Record.formats, Record.headed v (store.writeRecord record) = true) ∧
    (∀ (record : Record), store.published (store.writeRecord record) = Record.seenOf record) ∧
    ∀ (bytes : List UInt8), store.published bytes = (Record.decode bytes).bind Record.seenOf

/-- **Every format linger writes reads back to what it wrote, and names its version, and every
format an older linger wrote reads as it meant then** (`FormatsRoundTrip`, `FormatsFrozen`), of a
session machine `M`: its record, which its `info` answer lists, how it saves, packs and unpacks a
state's handoff, its screen, and what it shows of the state a handoff loads (`Machine.loaded`). -/
@[expose, reducible]
def FormatsRoundTrip.of {V Plan : Type} (codec : Wire.Codec) (M : Machine V Plan)
    (store : Checkpoint.Store V) (init : Nat → Nat → V) (vtFeed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V) (quiesce fit : V → V) (decodable : V → Prop)
    (shaped : V → Fin 7 → V) (plain : V → Bool → V) (stashed : V → Option Terminal.Vt.Ref.Saved)
    (pushes takes erases : V → Nat) (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  FormatsRoundTrip codec M.boot M.load M.step M.record M.save M.pack M.unpack M.screen store init
      vtFeed resize quiesce fit decodable shaped plain stashed pushes takes erases afterSave ∧
    FormatsFrozen codec (M.loaded store) store shaped plain

end Linger.Session
