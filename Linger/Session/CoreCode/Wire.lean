module

public import Linger.Session.CoreSpec

public section

/-! # Linger.Session.Wire — the client ↔ daemon protocol

One frame = 1 tag byte + 4 length bytes (LE u32) + payload. The codec
works on `List UInt8` so the theorems in `Linger/Session/Proofs/Wire.lean` are
schema-level inductions, not fixtures; the runtime converts to/from
`ByteArray` at the socket boundary only.

What the codec keeps:
* The round trip — a well-formed message decodes as itself, and unknown tags are *values*,
  not errors.
* Re-chunking invariance — `Decoder.feed` is invariant under re-chunking; with the round
  trip, re-chunked well-formed messages decode exactly (`decode_encode_chunked`, which
  `formats_round_trip`, `Challenge.lean` part 4, states).
* The decoder bound — a decoder never holds more than `4 + maxPayload` bytes; an
  oversize frame flips it into a sticky error state instead of growing.
* Protocol levels — a client attaches only to a daemon that reports this version's protocol
  level, which a daemon an earlier linger started names `protocol` and this one reads as `wire`
  (`formats_round_trip`).
-/

namespace Linger.Session.Wire

/-! ## u32 ↔ 4 LE bytes, via Nat so `omega` can chew the round-trip -/

/-- Four bytes, least significant first; `readU32` inverts it (`readU32_writeU32`). -/
def writeU32 (n : UInt32) : List UInt8 :=
  let v := n.toNat
  [UInt8.ofNat (v % 256), UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v / 65536 % 256),
    UInt8.ofNat (v / 16777216 % 256)]

/-- Total: missing bytes read as zero (a short structured payload is a
peer bug; reading zeros beats crashing, and keeps decoding total). -/
private def readU32 (l : List UInt8) : UInt32 :=
  let b := fun i => (l[i]?.getD 0).toNat
  UInt32.ofNat (b 0 + 256 * (b 1 + 256 * (b 2 + 256 * b 3)))

/-! ## Tag assignment (frozen; new tags append, old values never reused)

Tag 3 was the attach of levels 1 and 2, which carried only a size and made a client that gave
none read-only. It is retired, so this version reads it as a message it does not know, and
refuses it, as an older daemon refuses tag 18, the attach that carries a mode. Tags 11 to 13 set,
removed and cleared labels before the session record had fields of its own, and tag 21 described
the session before its name said what it is; they are retired too. Tag 22, of protocol level 5,
counts the bytes of a connection's input the daemon dropped, tag 23, of protocol level 6,
carries a client's key events, tag 24, of protocol level 7, tells a connection that fell behind
what it missed of the history, tag 25, of protocol level 8, tells a connection the size of the
terminal the repaint after it shows, tag 26, of protocol level 9, tells an attached client whether
the session's last save failed and whether the one that runs is late, tag 27, of protocol level 10,
tells it that a command detached it, and tag 28, of protocol level 11, offers it the line of the
command that ran before a resume. -/

/-- A message's frame tag: 0 to 20 and 22 to 28 for the assigned messages, but 3 and 11 to 13,
which are retired, and an `unknown` message's own tag. -/
private def Msg.tag : Msg → UInt8
  | .input _ => 0
  | .output _ => 1
  | .resize _ _ => 2
  | .attach _ _ _ => 18
  | .detachAll => 4
  | .kill => 5
  | .info => 6
  | .infoReply _ => 7
  | .history => 8
  | .exited _ => 9
  | .wait => 10
  | .done => 14
  | .err _ => 15
  | .screen => 16
  | .ended _ => 17
  | .saved _ => 19
  | .upgrade _ => 20
  | .dropped _ => 22
  | .keys _ => 23
  | .missed _ _ => 24
  | .sized _ _ => 25
  | .saving _ _ => 26
  | .detached => 27
  | .offer _ => 28
  | .unknown t _ => t

/-- Tags with an assigned meaning in this version. -/
private def knownTag (t : UInt8) : Bool :=
  (t ≤ 20 || 22 ≤ t && t ≤ 28) && t != 3 && (t < 11 || 13 < t)

/-- A mode as one byte: 0 writable, 1 read-only. `readMode` inverts it (`readMode_modeByte`). -/
def modeByte : Mode → UInt8
  | .writable => 0
  | .readOnly => 1

/-- The mode a byte names, if this version knows it. An attach whose mode it does not know, as a
newer client's could be, is a message it cannot serve, so it is refused rather than read as
another mode. -/
def readMode (b : UInt8) : Option Mode :=
  if b = 0 then some .writable else if b = 1 then some .readOnly else none

/-- An ending as two bytes: its kind (0 exited, 1 signalled, 2 unknown) and its code or signal
number. `readOutcome` inverts it (`readOutcome_outcomeBytes`). -/
def outcomeBytes : Outcome → List UInt8
  | .exited code => [0, code]
  | .signaled signal => [1, signal]
  | .unknown => [2, 0]

/-! ## Key events

A `keys` payload holds its keys one after another, each a kind byte, 0 for a key, 1 for a paste, 2
for a mouse event and 3 for a piece of a paste, then its fields. A number is written in seven-bit
groups, least significant first, each group but the last with its high bit set, and a text as its
length in bytes, then its UTF-8. The decoder reads each number with a loop, so a payload of any
bytes takes no deeper recursion than its keys. -/

/-- A number in seven-bit groups, least significant first, each group but the last with its high
bit set. -/
private def natBytes (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (128 + n % 128) :: natBytes (n / 128)
termination_by n
decreasing_by omega

/-- The number the bytes begin with as `natBytes` writes it, times `scale` and after `acc`, and the
bytes after it, or `none` when they end first. -/
private def readNatFrom (scale acc : Nat) : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b < 128 then some (acc + scale * b.toNat, rest)
    else readNatFrom (128 * scale) (acc + scale * (b.toNat - 128)) rest

/-- The number the bytes begin with as `natBytes` writes it, and the bytes after it. -/
private def readNat (l : List UInt8) : Option (Nat × List UInt8) := readNatFrom 1 0 l

/-- Modifiers as one byte: 1 for Shift, 2 for Alt and 4 for Ctrl. -/
private def modsByte (m : Input.Mods) : UInt8 :=
  (if m.shift then 1 else 0) + (if m.alt then 2 else 0) + (if m.ctrl then 4 else 0)

/-- The modifiers a byte below 8 names, as `modsByte` writes them. -/
private def readMods (b : UInt8) : Option Input.Mods :=
  if b < 8 then some { shift := b % 2 == 1, alt := b / 2 % 2 == 1, ctrl := b / 4 % 2 == 1 }
  else none

/-- A key's name: 0 and the code point of a character it types, 1 to 14 for Enter to Delete, and
15 to 26 for F1 to F12. -/
private def namedBytes : Input.Named → List UInt8
  | .char c => 0 :: natBytes c.toNat
  | .enter => [1]
  | .tab => [2]
  | .backspace => [3]
  | .escape => [4]
  | .up => [5]
  | .down => [6]
  | .right => [7]
  | .left => [8]
  | .home => [9]
  | .end_ => [10]
  | .pageUp => [11]
  | .pageDown => [12]
  | .insert => [13]
  | .delete => [14]
  | .f n => [UInt8.ofNat (15 + n.val)]

/-- The key a byte from 1 to 26 names, as `namedBytes` writes it. -/
private def namedOf (b : UInt8) : Option Input.Named :=
  if b = 1 then some .enter
  else
    if b = 2 then some .tab
    else
      if b = 3 then some .backspace
      else
        if b = 4 then some .escape
        else
          if b = 5 then some .up
          else
            if b = 6 then some .down
            else
              if b = 7 then some .right
              else
                if b = 8 then some .left
                else
                  if b = 9 then some .home
                  else
                    if b = 10 then some .end_
                    else
                      if b = 11 then some .pageUp
                      else
                        if b = 12 then some .pageDown
                        else
                          if b = 13 then some .insert
                          else
                            if b = 14 then some .delete
                            else
                              if h : 15 ≤ b.toNat ∧ b.toNat < 27 then
                                some (.f ⟨b.toNat - 15, by omega⟩)
                              else none

/-- The key name the bytes begin with, as `namedBytes` writes it, and the bytes after it. -/
private def readNamed : List UInt8 → Option (Input.Named × List UInt8)
  | [] => none
  | b :: rest =>
    if b = 0 then
      (readNat rest).bind fun r =>
        if h : r.1.isValidChar then some (.char (Char.ofNatAux r.1 h), r.2) else none
    else (namedOf b).map (·, rest)

/-- A mouse event's action as one byte: 0 a press, 1 a release, 2 motion. -/
private def actionByte : Input.Action → UInt8
  | .press => 0
  | .release => 1
  | .motion => 2

/-- The action a byte names, as `actionByte` writes it. -/
private def actionOf (b : UInt8) : Option Input.Action :=
  if b = 0 then some .press
  else if b = 1 then some .release else if b = 2 then some .motion else none

/-- A mouse event's button as one byte: 0 left, 1 middle, 2 right, 3 none, 4 the wheel up and 5
the wheel down. -/
private def buttonByte : Input.Button → UInt8
  | .left => 0
  | .middle => 1
  | .right => 2
  | .none => 3
  | .wheelUp => 4
  | .wheelDown => 5

/-- The button a byte names, as `buttonByte` writes it. -/
private def buttonOf (b : UInt8) : Option Input.Button :=
  if b = 0 then some .left
  else
    if b = 1 then some .middle
    else
      if b = 2 then some .right
      else
        if b = 3 then some .none
        else if b = 4 then some .wheelUp else if b = 5 then some .wheelDown else none

/-- A text: its length in bytes, as `natBytes` writes it, then its UTF-8. -/
private def textBytes (text : String) : List UInt8 :=
  natBytes text.utf8ByteSize ++ text.toUTF8.toList

/-- The text the bytes begin with, as `textBytes` writes it, and the bytes after it, or `none` when
they end first or its bytes are not UTF-8. -/
private def readText (l : List UInt8) : Option (String × List UInt8) :=
  (readNat l).bind fun r =>
    if (r.2.take r.1).length = r.1 then
      (String.fromUTF8? ⟨(r.2.take r.1).toArray⟩).map (·, r.2.drop r.1)
    else none

/-- A mouse event's position in pixels: 0 for none, or 1 and its column and row. -/
private def pixelsBytes : Option (Nat × Nat) → List UInt8
  | none => [0]
  | some p => 1 :: (natBytes p.1 ++ natBytes p.2)

/-- The position in pixels the bytes begin with, as `pixelsBytes` writes it, and the bytes after
it. -/
private def readPixels : List UInt8 → Option (Option (Nat × Nat) × List UInt8)
  | [] => none
  | b :: rest =>
    if b = 0 then some (none, rest)
    else
      if b = 1 then (readNat rest).bind fun x => (readNat x.2).map fun y => (some (x.1, y.1), y.2)
      else none

/-- A mouse event: its action, button and modifiers as a byte each, then its column, its row and
its position in pixels. -/
private def mouseBytes (e : Input.Mouse) : List UInt8 :=
  actionByte e.action ::
    buttonByte e.button ::
    modsByte e.mods :: (natBytes e.column ++ natBytes e.row ++ pixelsBytes e.pixels)

/-- The mouse event the bytes begin with, as `mouseBytes` writes it, and the bytes after it. -/
private def readMouse : List UInt8 → Option (Input.Mouse × List UInt8)
  | a :: b :: m :: rest =>
    (actionOf a).bind fun action =>
      (buttonOf b).bind fun button =>
        (readMods m).bind fun mods =>
          (readNat rest).bind fun column =>
            (readNat column.2).bind fun row =>
              (readPixels row.2).map fun pixels =>
                ({ action, button, column := column.1, row := row.1, mods, pixels := pixels.1 },
                  pixels.2)
  | _ => none

/-- A key of a `keys` message: its kind byte, then a key's name and modifiers, a paste's text, a
mouse event, or a piece's text. -/
private def keyBytes : Key → List UInt8
  | .event (.key k mods) => 0 :: (namedBytes k ++ [modsByte mods])
  | .event (.paste text) => 1 :: textBytes text
  | .event (.mouse e) => 2 :: mouseBytes e
  | .piece text => 3 :: textBytes text

/-- The key the bytes begin with, as `keyBytes` writes it, and the bytes after it. -/
private def readKey : List UInt8 → Option (Key × List UInt8)
  | [] => none
  | kind :: rest =>
    if kind = 0 then
      (readNamed rest).bind fun r =>
        match r.2 with
        | [] => none
        | m :: rest => (readMods m).map fun mods => (.event (.key r.1 mods), rest)
    else
      if kind = 1 then (readText rest).map fun r => (.event (.paste r.1), r.2)
      else
        if kind = 2 then (readMouse rest).map fun r => (.event (.mouse r.1), r.2)
        else if kind = 3 then (readText rest).map fun r => (.piece r.1, r.2) else none

private theorem readNatFrom_shorter {scale acc : Nat} {l : List UInt8} {r : Nat × List UInt8}
    (h : readNatFrom scale acc l = some r) : r.2.length < l.length := by
  induction l generalizing scale acc with
  | nil => simp [readNatFrom] at h
  | cons b rest ih =>
    simp only [readNatFrom] at h
    split at h
    · cases h
      simp
    · have := ih h
      simp only [List.length_cons]
      omega

private theorem readText_shorter {l : List UInt8} {r : String × List UInt8}
    (h : readText l = some r) : r.2.length < l.length := by
  simp only [readText, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, h⟩ := h
  have := readNatFrom_shorter hv
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, -, rfl⟩ := h
    simp only [List.length_drop]
    omega
  · cases h

private theorem readPixels_shorter {l : List UInt8} {r : Option (Nat × Nat) × List UInt8}
    (h : readPixels l = some r) : r.2.length < l.length := by
  cases l with
  | nil => cases h
  | cons b rest =>
    simp only [readPixels] at h
    split at h
    · cases h
      simp
    · split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨x, hx, y, hy, rfl⟩ := h
        have := readNatFrom_shorter hx
        have := readNatFrom_shorter hy
        simp only [List.length_cons]
        omega
      · cases h

private theorem readNamed_shorter {l : List UInt8} {r : Input.Named × List UInt8}
    (h : readNamed l = some r) : r.2.length < l.length := by
  cases l with
  | nil => cases h
  | cons b rest =>
    simp only [readNamed] at h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      have := readNatFrom_shorter hx
      split at h
      · cases h
        simp only [List.length_cons]
        omega
      · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨k, -, rfl⟩ := h
      simp

private theorem readMouse_shorter {l : List UInt8} {r : Input.Mouse × List UInt8}
    (h : readMouse l = some r) : r.2.length < l.length := by
  match l, h with
  | a :: b :: m :: rest,
    h =>
    simp only [readMouse, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, c, hc, w, hw, p, hp, rfl⟩ := h
    have := readNatFrom_shorter hc
    have := readNatFrom_shorter hw
    have := readPixels_shorter hp
    simp only [List.length_cons]
    omega

private theorem readKey_shorter {l : List UInt8} {r : Key × List UInt8} (h : readKey l = some r) :
    r.2.length < l.length := by
  cases l with
  | nil => cases h
  | cons kind rest =>
    simp only [readKey] at h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      have := readNamed_shorter hx
      split at h
      · cases h
      · rename_i m rest' hm
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨mods, -, rfl⟩ := h
        rw [hm] at this
        simp only [List.length_cons] at this ⊢
        omega
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨x, hx, rfl⟩ := h
        have := readText_shorter hx
        simp only [List.length_cons]
        omega
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨x, hx, rfl⟩ := h
          have := readMouse_shorter hx
          simp only [List.length_cons]
          omega
        · split at h
          · simp only [Option.map_eq_some_iff] at h
            obtain ⟨x, hx, rfl⟩ := h
            have := readText_shorter hx
            simp only [List.length_cons]
            omega
          · cases h

/-- The keys the bytes hold, as `keyBytes` writes each, after `acc`, the keys read before them in
reverse, or `none` when the bytes are not keys this version reads. -/
private def readKeysFrom (acc : List Key) (l : List UInt8) : Option (List Key) :=
  if l.isEmpty then some acc.reverse
  else
    match e : readKey l with
    | none => none
    | some r =>
      have : r.2.length < l.length := readKey_shorter e
      readKeysFrom (r.1 :: acc) r.2
termination_by l.length

/-- The keys the bytes hold, as `keysBytes` writes them. -/
private def readKeys (l : List UInt8) : Option (List Key) := readKeysFrom [] l

/-- A `keys` message's payload: its keys, one after another. -/
private def keysBytes (ks : List Key) : List UInt8 := ks.flatMap keyBytes

/-- A flag as one byte: 1 for true, 0 for false. `readFlag` inverts it (`readFlag_flagByte`). -/
private def flagByte (b : Bool) : UInt8 := if b then 1 else 0

/-- The flag the first of the bytes holds: true for any byte but 0, and false where there is none,
as `readU32` reads a missing byte as zero, so that a short payload is read rather than refused. -/
private def readFlag (l : List UInt8) : Bool := l.headD 0 != 0

/-- A message's frame payload: the raw bytes it carries, its sizes, exit status or count through
`writeU32`, after an attach's mode byte, an ending's two bytes, a signal's number, its keys
(`keysBytes`), the two counts of a `missed` message (`natBytes`), a `saving` message's two flags
(`flagByte`), or nothing. `decodeMsg` recovers a well-formed message from its tag and payload
(`decodeMsg_roundtrip`). -/
private def Msg.payload : Msg → List UInt8
  | .input b | .output b | .infoReply b | .err b | .upgrade b | .offer b => b
  | .resize c r | .sized c r => writeU32 c ++ writeU32 r
  | .attach m c r => modeByte m :: (writeU32 c ++ writeU32 r)
  | .exited s | .dropped s => writeU32 s
  | .ended o => outcomeBytes o
  | .saved signal => [signal]
  | .keys ks => keysBytes ks
  | .missed entered kept => natBytes entered ++ natBytes kept
  | .saving failed late => [flagByte failed, flagByte late]
  | .detachAll | .kill | .info | .history | .wait | .done | .screen | .detached => []
  | .unknown _ p => p

/-- The attach a tag-18 payload carries: its mode byte, then the size, or `unknown` when the
payload names no mode this version knows. -/
private def decodeAttach (p : List UInt8) : Msg :=
  match p.head?.bind readMode with
  | some mode => .attach mode (readU32 (p.drop 1)) (readU32 (p.drop 5))
  | none => .unknown 18 p

/-- The `keys` message a tag-23 payload carries: its keys, when it holds keys this version reads
that weigh at most a payload (`Key.weight`), or `unknown` otherwise, so that the session hears no
more keys in a message than a payload's weight allows. -/
private def decodeKeys (p : List UInt8) : Msg :=
  match readKeys p with
  | some ks => if (ks.map Key.weight).sum ≤ maxPayload then .keys ks else .unknown 23 p
  | none => .unknown 23 p

/-- The `missed` message a tag-24 payload carries: its two counts, one after the other, as
`natBytes` writes each, or `unknown` when the payload holds anything else, so that what it reads
carries the payload it read. -/
private def decodeMissed (p : List UInt8) : Msg :=
  match readNat p with
  | some (entered, rest) =>
    match readNat rest with
    | some (kept, []) =>
      if natBytes entered ++ natBytes kept = p then .missed entered kept else .unknown 24 p
    | _ => .unknown 24 p
  | none => .unknown 24 p

/-- Interpret one frame. Total: every (tag, payload) is some `Msg`; a saved session's payload
reads its first byte as the signal, 0 when there is none, and a `saving` message's its first two
as its flags (`readFlag`), a missing one false and any more ignored, as a size's. An if-chain
rather than a literal match so fall-through to `unknown` is provable by `t ≠ 0, …, t ≠ 19`
instead of match-compilation facts. -/
private def decodeMsg (tag : UInt8) (p : List UInt8) : Msg :=
  if tag = 0 then .input p
  else
    if tag = 1 then .output p
    else
      if tag = 2 then .resize (readU32 p) (readU32 (p.drop 4))
      else
        if tag = 4 then .detachAll
        else
          if tag = 5 then .kill
          else
            if tag = 6 then .info
            else
              if tag = 7 then .infoReply p
              else
                if tag = 8 then .history
                else
                  if tag = 9 then .exited (readU32 p)
                  else
                    if tag = 10 then .wait
                    else
                      if tag = 14 then .done
                      else
                        if tag = 15 then .err p
                        else
                          if tag = 16 then .screen
                          else
                            if tag = 17 then .ended (readOutcome p)
                            else
                              if tag = 18 then decodeAttach p
                              else
                                if tag = 19 then .saved (p.headD 0)
                                else
                                  if tag = 20 then .upgrade p
                                  else
                                    if tag = 22 then .dropped (readU32 p)
                                    else
                                      if tag = 23 then decodeKeys p
                                      else
                                        if tag = 24 then decodeMissed p
                                        else
                                          if tag = 25 then .sized (readU32 p) (readU32 (p.drop 4))
                                          else
                                            if tag = 26 then
                                              .saving (readFlag p) (readFlag (p.drop 1))
                                            else
                                              if tag = 27 then .detached
                                              else if tag = 28 then .offer p else .unknown tag p

/-- A message the encoder may legally emit: payload within `maxPayload`, the keys of a `keys`
message weighing at most a payload, and `unknown` only for genuinely unassigned tags (an `unknown`
wearing a known tag would decode as the known message — nothing may build one). -/
def Msg.WF (m : Msg) : Prop :=
  m.payload.length ≤ maxPayload ∧
    match m with
    | .unknown t _ => knownTag t = false
    | .keys ks => (ks.map Key.weight).sum ≤ maxPayload
    | _ => True

/-- One frame: tag byte, LE length, payload. -/
def encode (m : Msg) : List UInt8 := m.tag :: writeU32 (UInt32.ofNat m.payload.length) ++ m.payload

/-! ## Incremental decoder -/

/-- **linger's decoder** of a connection's frames (`wire`'s `D`): the bytes of the frame its chunks
began and have not completed, and whether a frame past the cap failed it. Both ends drop a
connection whose decoder errored, rather than buffer its input without bound. -/
structure Decoder where
  /-- Bytes of the incomplete frame; decoding keeps them within `4 + maxPayload`. -/
  buf : List UInt8 := []
  /-- An oversize frame arrived. The flag never clears, and no later chunk is decoded. -/
  errored : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Greedily peel complete frames off `bytes`. Returns
(remaining-partial-bytes, errored, messages in arrival order). -/
private def takeFrames (bytes : List UInt8) : List UInt8 × Bool × List Msg :=
  match bytes with
  | t :: l0 :: l1 :: l2 :: l3 :: rest =>
    let len := (readU32 [l0, l1, l2, l3]).toNat
    if len > maxPayload then ([], true, [])
    else
      let payload := rest.take len
      if payload.length < len then (bytes, false, [])
      else
        let (buf, err, msgs) := takeFrames (rest.drop len)
        (buf, err, decodeMsg t payload :: msgs)
  | _ => (bytes, false, [])
termination_by bytes.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- Feed a chunk. Emits every message completed by it. No-op once errored. -/
def Decoder.feed (d : Decoder) (chunk : List UInt8) : Decoder × List Msg :=
  if d.errored then (d, [])
  else
    let (buf, err, msgs) := takeFrames (d.buf ++ chunk)
    ({ buf, errored := err }, msgs)

/-- Decode a whole stream from scratch (specification form of `feed`). -/
private def decode (bytes : List UInt8) : Decoder × List Msg := Decoder.feed {} bytes

/-- Feed many chunks in sequence, concatenating the decoded messages —
the specification of the runtime's read loop (each poll round feeds one
chunk). Structural recursion rather than a `foldl` so the induction of
`Decoder.feedAll_flatten` steps through it directly. -/
private def Decoder.feedAll (d : Decoder) : List (List UInt8) → Decoder × List Msg
  | [] => (d, [])
  | c :: cs =>
    let r := d.feed c
    let rest := r.1.feedAll cs
    (rest.1, r.2 ++ rest.2)

/-! ## Input frames

`send` hands a session's program text of any length: the daemon refuses a frame whose payload
passes `maxPayload` and drops its connection, so the text travels in frames of `inputChunk`
bytes, as `send -` reads its standard input. -/

/-- The most bytes one `.input` frame of `send` carries: one read of `send -`'s standard input,
a quarter of `maxPayload`. -/
def inputChunk : Nat := 65536

/-- `bytes` in runs of `inputChunk` bytes, in order, the last one shorter, and none for no
bytes. -/
def inputChunks (bytes : List UInt8) : List (List UInt8) :=
  match bytes with
  | [] => []
  | b :: rest => (b :: rest).take inputChunk :: inputChunks ((b :: rest).drop inputChunk)
termination_by bytes.length
decreasing_by simp only [List.length_drop, List.length_cons, inputChunk]; omega

/-- The `.input` frames that carry `bytes` to a session's program, in order, each within the
decoder's cap (`inputFrames_exact`): `send` sends its text and each read of its standard input
this way. -/
def inputFrames (bytes : List UInt8) : List Msg := (inputChunks bytes).map .input

/-! ## Key frames

A client sends key events in `keys` frames, as many in each as its keys' weight allows: a paste
longer than one frame carries travels as pieces of its text, then a paste of the rest, which the
daemon writes as one paste. -/

/-- The most characters of a paste's text a key carries: with 16 and up to 4 bytes a character, a
key of this many weighs at most a payload. -/
def pieceChars : Nat := 65532

/-- The keys that carry a paste of the characters `cs`: pieces of `pieceChars` characters, in
order, then a paste of the rest, which is all of them when they fit one key. -/
def pasteKeys (cs : List Char) : List Key :=
  if cs.length ≤ pieceChars then [.event (.paste (String.ofList cs))]
  else .piece (String.ofList (cs.take pieceChars)) :: pasteKeys (cs.drop pieceChars)
termination_by cs.length
decreasing_by
  simp only [List.length_drop]
  simp only [pieceChars] at *
  omega

/-- The keys that carry an event: a paste's (`pasteKeys`), or the event alone. -/
def eventKeys : Input.Event → List Key
  | .paste text => pasteKeys text.toList
  | e => [.event e]

/-- Keys in runs, in order, each with its weight, which is at most a payload when the run holds
more than one key: each run is as long as the runs after it allow. -/
def packKeys : List Key → List (Nat × List Key)
  | [] => []
  | k :: rest =>
    match packKeys rest with
    | [] => [(k.weight, [k])]
    | (w, g) :: gs =>
      if k.weight + w ≤ maxPayload then (k.weight + w, k :: g) :: gs
      else (k.weight, [k]) :: (w, g) :: gs

/-- The `keys` frames that carry key events to a session's program, in order, each within a
payload's weight (`keyFrames_exact`). -/
def keyFrames (events : List Input.Event) : List Msg :=
  (packKeys (events.flatMap eventKeys)).map fun g => .keys g.2

/-! ## Protocol levels

A daemon's `info` answer reports the protocol level it speaks. An attach goes only to a daemon
at this version's level, and refuses one of any earlier level: a daemon of level 1 or 2 refuses
this version's attach as a message it does not know, one of level 3 never says that a signal
stopped it, and one from before the level was reported drops the attach without a reply, so an
attach sent without asking would end in a bare refusal, a lost connection or a wait for the
detach key. -/

/-- Whether a client attaches to a daemon whose `info` answer reports protocol `level`, `none`
for an answer that reports no level, or for no answer: exactly when `level` is this version's,
`protocol` (`admits_iff`). -/
def admits (level : Option Nat) : Bool := level == some protocol

/-- A daemon's `info` answer as this linger reads it: its protocol level under `wire`. A daemon an
earlier linger started names that level `protocol`, which reads as its `wire`, so that this
linger gives the older field the meaning it had; no field `protocol` is left, and every other
field is as the daemon gave it (`formats_round_trip`). -/
def named (fields : List (String × String)) : List (String × String) :=
  match fields.lookup "wire" with
  | some _ => fields.filter (·.1 != "protocol")
  | none => fields.map fun field => if field.1 == "protocol" then ("wire", field.2) else field

end Linger.Session.Wire

namespace Linger.Session

/-- **linger's codec**, which every client and daemon frames and reads its messages with: a frame
of `Wire.encode`, read back by `Wire.Decoder.feed` from the empty decoder, which fails as it errs
(`Wire.Decoder.errored`), typed bytes in `Wire.inputFrames`, key events in `Wire.keyFrames`, an
attach only to a daemon of this version's protocol level (`Wire.admits`), and an `info` answer read
under this version's names (`Wire.named`). -/
@[expose]
def wire : Wire.Codec where
  encode := Wire.encode
  D := Wire.Decoder
  start := {}
  failed := Wire.Decoder.errored
  feed := Wire.Decoder.feed
  inputFrames := Wire.inputFrames
  keyFrames := Wire.keyFrames
  admits := Wire.admits
  named := Wire.named

/-- Whether a message is input to the session's program, bytes a person typed or sent. -/
def Wire.Msg.isInput : Wire.Msg → Bool
  | .input _ => true
  | _ => false

/-- **A connection's framer**, in front of the driver, the state of linger's framing (`framer`):
linger's codec's decoder (`wire`), which holds the part of a frame the connection's reads have
sent, and the messages those reads completed that the session has not stepped yet, in the order
they came. The daemon reads from a connection only while its framer holds nothing
(`Framer.holds`), feeds each read to it (`Framer.take`), and steps one release of it a round
(`Framer.release`), which carries at most one request, so that a connection's work in a round is
that of one request, however many its read carried; its releases give the session exactly the
messages its bytes decode, in order (`Framer.run_stream`), and what it holds never exceeds a fifth
of one read's bytes, and one message more (`Framer.paced_held_le`), as `framing_exact` states of
linger's framing. At the session's ending the daemon reads it once more and steps the fences it then
holds ahead of any other message (`Framer.fences`), at most a fifth of two reads' bytes, and two
more (`Framer.paced_fences_le`). A connection that closes, or that the daemon cuts at its output
cap, drops what its framer holds, as it drops the bytes its socket holds unread. -/
structure Framer where
  /-- The decoder, which holds the part of a frame the connection's reads have sent. -/
  decoder : Wire.Decoder := {}
  /-- The messages the connection's reads completed that the session has not stepped, in the
  order they came. -/
  held : List Wire.Msg := []
  /-- Whether the framer has released `.malformed`, which it does once, after every message its
  decoder read before it failed. -/
  told : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A read's bytes, `chunk`, fed to the framer's decoder through linger's codec: the messages they
complete join those the framer holds, after them. -/
def Framer.take (f : Framer) (chunk : List UInt8) : Framer :=
  let fed := wire.feed f.decoder chunk
  { f with
    decoder := fed.1, held := f.held ++ fed.2 }

/-- The events the framer holds for the connection `id`, in the order its releases give them:
each message it holds, as a `.msg`, then `.malformed` once its decoder has failed, until it has
released that (`Framer.release_pending`). -/
def Framer.pending (f : Framer) (id : Nat) : List Event :=
  f.held.map (.msg id) ++ if f.decoder.errored && !f.told then [.malformed id] else []

/-- Whether the framer holds an event to release (`Framer.holds_iff`): the daemon reads nothing
from its connection while it does, and its poll does not wait. -/
def Framer.holds (f : Framer) : Bool := !f.held.isEmpty || f.decoder.errored && !f.told

/-- **One release**, a round's for the connection `id`: the messages the framer holds up to and
including its first that is not input, each as a `.msg`, in order, and the framer that holds the
rest; when all it holds is input, all of it, then `.malformed` once its decoder has failed. A
release gives input and at most one other event (`Framer.release_shape`), what the releases give
is what the framer held, in order (`Framer.release_pending`), and a release gives an event while
the framer holds one (`Framer.release_ne_nil`). -/
def Framer.release (f : Framer) (id : Nat) : Framer × List Event :=
  match f.held.dropWhile (·.isInput) with
  | m :: rest => ({ f with held := rest }, (f.held.takeWhile (·.isInput) ++ [m]).map (.msg id))
  | [] =>
    if f.decoder.errored && !f.told then
      ({ f with
          held := [], told := true },
        f.held.map (.msg id) ++ [.malformed id])
    else ({ f with held := [] }, f.held.map (.msg id))

/-- **The session's ending**, for the connection `id`: the framer takes the first of `reads`, the
reads its connection's socket would give, and no other, then releases the fences it holds ahead of
any other message, the `info` requests before its first message of another kind, each as a
`.msg`, and holds the rest, which the connection's close drops: a fence behind input the session
did not step, or behind any other request, goes unanswered (`Framer.fences_takeWhile`). -/
def Framer.fences (f : Framer) (id : Nat) (reads : List (List UInt8)) : Framer × List Event :=
  let g := f.take (reads.headD [])
  ({ g with held := g.held.dropWhile (· == .info) }, (g.held.takeWhile (· == .info)).map (.msg id))

/-- **linger's framing**, which the daemon keeps for each connection: a `Framer`, which starts with
nothing, takes a read's bytes as `Framer.take` does, releases as `Framer.release` does, holds what
`Framer.pending` lists, says that it holds an event as `Framer.holds` does and gives the session's
ending its fences as `Framer.fences` does, so that the session hears a connection's messages as
its bytes carry them, a request a round (`framing_exact`). -/
@[expose]
def framer : Framing where
  F := Framer
  start := {}
  take := Framer.take
  release := Framer.release
  pending := Framer.pending
  holds := Framer.holds
  fences := Framer.fences

end Linger.Session
