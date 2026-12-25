module

public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
import all Linger.Session.CoreCode.Wire

/-! # The wire protocol theorems

Proved here: the round trip (unknown tags are data), re-chunking
invariance (re-chunking cannot change what a peer sees), and the decoder bound (a decoder
holds at most `4 + maxPayload` bytes whatever a peer sends — the bound
at the wire layer). Composed, the first two give `decode_encode_chunked`, which
`Challenge.lean` states in part 4.

All statements are schema-level (∀ messages, ∀ chunkings), not
fixtures: the codec is `List UInt8`-based precisely so these inductions
go through by kernel reduction alone (no proof in this directory uses
the compiled-evaluation escape hatch; the verifier enforces it).
-/

namespace Linger.Session.Wire

/-! ## u32 codec -/

@[simp]
theorem writeU32_length (n : UInt32) : (writeU32 n).length = 4 := by simp [writeU32]

/-- Reading a u32 sees only the first 4 bytes. -/
@[simp]
theorem readU32_writeU32_append (n : UInt32) (rest : List UInt8) :
    readU32 (writeU32 n ++ rest) = n := by
  have h := n.toNat_lt
  apply UInt32.toNat_inj.mp
  simp [readU32, writeU32, UInt8.toNat_ofNat', UInt32.toNat_ofNat']
  omega

@[simp]
theorem readU32_writeU32 (n : UInt32) : readU32 (writeU32 n) = n := by
  simpa only [List.append_nil] using readU32_writeU32_append n []

/-! ## Single-message round-trip -/

/-- An unassigned tag decodes to `unknown`, carrying its bytes forward untouched:
the skip-don't-fail half of the round trip, naming the predicate that defines it. The retired tag 3
is one: the attach of levels 1 and 2 reads as a message this version does not know, as do the
retired label requests, tags 11 to 13. -/
theorem decodeMsg_unknown_of_not_knownTag (t : UInt8) (p : List UInt8) (h : knownTag t = false) :
    decodeMsg t p = .unknown t p := by
  fun_cases decodeMsg t p <;>
    first
    | rfl
    | (exfalso; subst_vars; revert h; decide)

/-- A mode's byte reads back as the same mode. -/
@[simp]
theorem readMode_modeByte (m : Mode) : readMode (modeByte m) = some m := by cases m <;> decide

/-- An attach's payload reads back as the same attach. -/
@[simp]
theorem decodeAttach_payload (m : Mode) (cols rows : UInt32) :
    decodeAttach (modeByte m :: (writeU32 cols ++ writeU32 rows)) = .attach m cols rows := by
  simp [decodeAttach, List.drop_append_of_le_length]

/-- A tag-18 payload that names no mode this version knows is a message it does not know, so a
newer client's mode is refused rather than read as another. -/
theorem decodeAttach_unknown (p : List UInt8) (h : p.head?.bind readMode = none) :
    decodeAttach p = .unknown 18 p := by simp [decodeAttach, h]

/-- A flag's byte reads back as the same flag, whatever follows it. -/
@[simp]
theorem readFlag_flagByte (b : Bool) (rest : List UInt8) : readFlag (flagByte b :: rest) = b := by
  cases b <;> rfl

/-- An ending's two bytes read back as the same ending. -/
@[simp]
theorem readOutcome_outcomeBytes (o : Outcome) : readOutcome (outcomeBytes o) = o := by
  cases o <;> rfl

/-- An ending's payload is two bytes. -/
@[simp]
theorem outcomeBytes_length (o : Outcome) : (outcomeBytes o).length = 2 := by cases o <;> rfl

/-! ## Key events -/

/-- A text's bytes count its UTF-8 encoding: `ByteArray.toList` keeps every byte. -/
theorem toUTF8_length (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := by
  have loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    (ByteArray.toList.loop bs i r).length = r.length + (bs.size - i) := by
    fun_induction ByteArray.toList.loop bs i r with simp_all <;> omega
  simpa [ByteArray.toList] using loop s.toUTF8 0 []

/-- `ByteArray.toList`'s loop lists the bytes from `i` on after the ones it holds. -/
theorem toList_loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  fun_induction ByteArray.toList.loop bs i r with
  | case1 i r lt
    ih =>
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    have lt' : i < bs.data.toList.length := by simpa using lt
    rw [List.drop_eq_getElem_cons lt']
    congr 1
    show bs.data[i]! = bs.data.toList[i]
    simp [getElem!_pos bs.data i (by simpa using lt)]
  | case2 i r ge =>
    have : bs.data.toList.length ≤ i := by simpa using ge
    simp [List.drop_eq_nil_of_le this]

theorem toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  simp [ByteArray.toList, toList_loop]

theorem fromUTF8_toUTF8 (s : String) : String.fromUTF8? ⟨s.toUTF8.toList.toArray⟩ = some s := by
  rw [toList_eq, Array.toArray_toList]
  have e : ({ data := s.toUTF8.data } : ByteArray) = s.toByteArray := rfl
  rw [e]
  unfold String.fromUTF8?
  rw [dite_eq_left s.isValidUTF8]
  rfl

theorem readNatFrom_natBytes (n scale acc : Nat) (rest : List UInt8) :
    readNatFrom scale acc (natBytes n ++ rest) = some (acc + scale * n, rest) := by
  induction n using natBytes.induct generalizing scale acc with
  | case1 n h =>
    rw [natBytes, ite_eq_left h]
    have hb : (UInt8.ofNat n) < 128 := by
      simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat', show (128 : UInt8).toNat = 128 from rfl]
      omega
    have hn : (UInt8.ofNat n).toNat = n := by
      simp only [UInt8.toNat_ofNat']
      omega
    simp only [List.cons_append, List.nil_append, readNatFrom, hb, ↓reduceIte, hn]
  | case2 n h ih =>
    rw [natBytes, ite_eq_right h]
    have hb : ¬(UInt8.ofNat (128 + n % 128)) < 128 := by
      simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat', show (128 : UInt8).toNat = 128 from rfl]
      omega
    have hn : (UInt8.ofNat (128 + n % 128)).toNat - 128 = n % 128 := by
      simp only [UInt8.toNat_ofNat']
      omega
    have sum : acc + scale * (n % 128) + 128 * scale * (n / 128) = acc + scale * n := by
      rw [Nat.add_assoc, Nat.mul_comm 128 scale, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
    simp only [List.cons_append, readNatFrom, hb, ite_false, hn, ih, sum]

theorem readNat_natBytes (n : Nat) (rest : List UInt8) :
    readNat (natBytes n ++ rest) = some (n, rest) := by simp [readNat, readNatFrom_natBytes]

theorem readMods_modsByte (m : Input.Mods) : readMods (modsByte m) = some m := by
  cases m with
  | mk s a c => cases s <;> cases a <;> cases c <;> rfl

theorem namedOf_f : ∀ n : Fin 12, namedOf (UInt8.ofNat (15 + n.val)) = some (.f n)
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => rfl
  | ⟨n + 12, h⟩ => absurd h (by omega)

theorem f_code_ne_zero : ∀ n : Fin 12, UInt8.ofNat (15 + n.val) ≠ 0 := by decide

theorem readNamed_namedBytes (k : Input.Named) (rest : List UInt8) :
    readNamed (namedBytes k ++ rest) = some (k, rest) := by
  cases k with
  | char
    c =>
    simp only [namedBytes, List.cons_append, readNamed, ↓reduceIte, readNat_natBytes,
      Option.bind_some]
    have hv : c.toNat.isValidChar := c.valid
    rw [dite_eq_left hv]
    exact congrArg (fun x => some (Input.Named.char x, rest)) (Char.ext rfl)
  | f n =>
    simp only [namedBytes, List.cons_append, List.nil_append, readNamed]
    rw [ite_eq_right (f_code_ne_zero n), namedOf_f]
    rfl
  | _ => rfl

theorem actionOf_actionByte (a : Input.Action) : actionOf (actionByte a) = some a := by
  cases a <;> rfl

theorem buttonOf_buttonByte (b : Input.Button) : buttonOf (buttonByte b) = some b := by
  cases b <;> rfl

theorem readText_textBytes (text : String) (rest : List UInt8) :
    readText (textBytes text ++ rest) = some (text, rest) := by
  have hl := toUTF8_length text
  simp only [readText, textBytes, List.append_assoc, readNat_natBytes, Option.bind_some]
  rw [← hl, List.take_left, List.drop_left, fromUTF8_toUTF8]
  simp

theorem readPixels_pixelsBytes (p : Option (Nat × Nat)) (rest : List UInt8) :
    readPixels (pixelsBytes p ++ rest) = some (p, rest) := by
  cases p with
  | none => rfl
  | some
    p =>
    simp only [pixelsBytes, List.cons_append, readPixels, List.append_assoc, readNat_natBytes,
      Option.bind_some, Option.map_some]
    rfl

theorem readMouse_mouseBytes (e : Input.Mouse) (rest : List UInt8) :
    readMouse (mouseBytes e ++ rest) = some (e, rest) := by
  simp only [mouseBytes, List.cons_append, readMouse, actionOf_actionByte, buttonOf_buttonByte,
    readMods_modsByte, List.append_assoc, readNat_natBytes, readPixels_pixelsBytes,
    Option.bind_some, Option.map_some]

theorem readKey_keyBytes (k : Key) (rest : List UInt8) :
    readKey (keyBytes k ++ rest) = some (k, rest) := by
  cases k with
  | event e =>
    cases e with
    | key k mods =>
      simp only [keyBytes, List.cons_append, readKey, ↓reduceIte, List.append_assoc,
        readNamed_namedBytes, Option.bind_some, List.nil_append, readMods_modsByte, Option.map_some]
    | paste
      text =>
      simp only [keyBytes, List.cons_append, readKey, readText_textBytes, Option.map_some]
      rfl
    | mouse
      e =>
      simp only [keyBytes, List.cons_append, readKey, readMouse_mouseBytes, Option.map_some]
      rfl
  | piece
    text =>
    simp only [keyBytes, List.cons_append, readKey, readText_textBytes, Option.map_some]
    rfl

theorem keyBytes_ne_nil (k : Key) : keyBytes k ≠ [] := by
  cases k with
  | event e => cases e <;> simp [keyBytes]
  | piece => simp [keyBytes]

theorem readKeysFrom_keysBytes (acc ks : List Key) :
    readKeysFrom acc (keysBytes ks) = some (acc.reverse ++ ks) := by
  induction ks generalizing acc with
  | nil =>
    rw [readKeysFrom]
    simp [keysBytes]
  | cons k ks
    ih =>
    have e : readKey (keysBytes (k :: ks)) = some (k, keysBytes ks) := by
      simpa [keysBytes] using readKey_keyBytes k (keysBytes ks)
    rw [readKeysFrom]
    split
    · rename_i h
      simp [keysBytes, keyBytes_ne_nil] at h
    · split
      · rename_i h
        rw [e] at h
        cases h
      · rename_i r h
        rw [e] at h
        cases h
        simp [ih]

theorem readKeys_keysBytes (ks : List Key) : readKeys (keysBytes ks) = some ks := by
  simp [readKeys, readKeysFrom_keysBytes]

theorem toDigits_mono {a b : Nat} (h : a ≤ b) :
    (Nat.toDigits 10 a).length ≤ (Nat.toDigits 10 b).length := by
  have hb :=
    (Nat.length_toDigits_le_iff (b := 10) (n := b) (k := (Nat.toDigits 10 b).length) (by omega)
          Nat.length_toDigits_pos).mp
      (Nat.le_refl _)
  exact
    (Nat.length_toDigits_le_iff (by omega) Nat.length_toDigits_pos).mpr (Nat.lt_of_le_of_lt h hb)

theorem natBytes_length_le (n : Nat) : (natBytes n).length ≤ (Nat.toDigits 10 n).length := by
  induction n using natBytes.induct with
  | case1 n h =>
    rw [natBytes, ite_eq_left h]
    exact Nat.length_toDigits_pos
  | case2 n h
    ih =>
    rw [natBytes, ite_eq_right h, List.length_cons, Nat.toDigits_eq_ite (by omega : 1 < 10),
      ite_eq_right (by omega : ¬n < 10), List.length_append, List.length_singleton]
    have := toDigits_mono (by omega : n / 128 ≤ n / 10)
    omega

theorem natBytes_length_small {n k : Nat} (h : n < 10 ^ k) (hk : 0 < k) : (natBytes n).length ≤ k :=
  Nat.le_trans (natBytes_length_le n) ((Nat.length_toDigits_le_iff (by omega) hk).mpr h)

theorem namedBytes_length (k : Input.Named) : (namedBytes k).length ≤ 8 := by
  cases k with
  | char
    c =>
    have : c.toNat < 10 ^ 7 := by
      have hv : c.toNat.isValidChar := c.valid
      unfold Nat.isValidChar at hv
      omega
    simp only [namedBytes, List.length_cons]
    have := natBytes_length_small this (by omega)
    omega
  | _ => simp [namedBytes]

theorem pixelsBytes_length (p : Option (Nat × Nat)) :
    (pixelsBytes p).length ≤
      1 + p.elim 0 fun p => (Nat.toDigits 10 p.1).length + (Nat.toDigits 10 p.2).length := by
  cases p with
  | none => simp [pixelsBytes]
  | some p =>
    simp only [pixelsBytes, List.length_cons, List.length_append, Option.elim_some]
    have := natBytes_length_le p.1
    have := natBytes_length_le p.2
    omega

theorem textBytes_length (text : String) (h : text.utf8ByteSize < 10 ^ 6) :
    (textBytes text).length ≤ 6 + text.utf8ByteSize := by
  simp only [textBytes, List.length_append, toUTF8_length]
  have := natBytes_length_small h (by omega)
  omega

theorem keyBytes_length (k : Key) (h : k.weight ≤ maxPayload) : (keyBytes k).length ≤ k.weight := by
  cases k with
  | event e =>
    cases e with
    | key n
      m =>
      simp only [keyBytes, List.length_cons, List.length_append, List.length_nil, Key.weight,
        weight]
      have := namedBytes_length n
      omega
    | paste text =>
      simp only [Key.weight, weight, maxPayload] at h
      simp only [keyBytes, List.length_cons, Key.weight, weight]
      have := textBytes_length text (by omega)
      omega
    | mouse
      e =>
      simp only [keyBytes, mouseBytes, List.length_cons, List.length_append, Key.weight, weight]
      have := natBytes_length_le e.column
      have := natBytes_length_le e.row
      have := pixelsBytes_length e.pixels
      omega
  | piece text =>
    simp only [Key.weight, maxPayload] at h
    simp only [keyBytes, List.length_cons, Key.weight]
    have := textBytes_length text (by omega)
    omega

/-- A `keys` message's payload is no longer than its keys weigh, when they weigh at most a
payload. -/
theorem keysBytes_length (ks : List Key) (h : (ks.map Key.weight).sum ≤ maxPayload) :
    (keysBytes ks).length ≤ (ks.map Key.weight).sum := by
  induction ks with
  | nil => simp [keysBytes]
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons] at h ⊢
    simp only [keysBytes, List.flatMap_cons, List.length_append] at ih ⊢
    have := keyBytes_length k (by omega)
    have := ih (by omega)
    omega

/-- A `keys` message whose keys weigh at most a payload reads back from its payload. -/
theorem decodeKeys_keysBytes (ks : List Key) (h : (ks.map Key.weight).sum ≤ maxPayload) :
    decodeKeys (keysBytes ks) = .keys ks := by simp [decodeKeys, readKeys_keysBytes, h]

/-- What a tag-23 payload reads as carries at most a payload. -/
theorem decodeKeys_payload_le (p : List UInt8) (hp : p.length ≤ maxPayload) :
    (decodeKeys p).payload.length ≤ maxPayload := by
  unfold decodeKeys
  split
  · rename_i ks _
    split
    · rename_i w
      exact Nat.le_trans (keysBytes_length ks w) w
    · exact hp
  · exact hp

/-- A `missed` message reads back from its payload. -/
theorem decodeMissed_natBytes (entered kept : Nat) :
    decodeMissed (natBytes entered ++ natBytes kept) = .missed entered kept := by
  have h := readNat_natBytes kept []
  rw [List.append_nil] at h
  simp [decodeMissed, readNat_natBytes, h]

/-- What a tag-24 payload reads as carries the payload it read. -/
theorem decodeMissed_payload (p : List UInt8) : (decodeMissed p).payload = p := by
  unfold decodeMissed
  split
  · split
    · split
      · rename_i same
        exact same
      · rfl
    · rfl
  · rfl

/-- Re-interpreting a well-formed message's own tag and payload yields
the message back. `WF` is load-bearing in the `unknown` case: an
`unknown` wearing a known tag would decode as the known message, which
is why `WF` forbids constructing one. -/
theorem decodeMsg_roundtrip (m : Msg) (hm : m.WF) : decodeMsg m.tag m.payload = m := by
  cases m with
  | unknown t p => exact decodeMsg_unknown_of_not_knownTag t p hm.2
  | keys ks => simp [decodeMsg, Msg.tag, Msg.payload, decodeKeys_keysBytes ks hm.2]
  | missed entered kept => simp [decodeMsg, Msg.tag, Msg.payload, decodeMissed_natBytes]
  | saving failed late =>
    cases failed <;> cases late <;> simp [decodeMsg, Msg.tag, Msg.payload, readFlag, flagByte]
  | _ => simp [decodeMsg, Msg.tag, Msg.payload]

/-! ## takeFrames, frame by frame -/

/-- A syntactically explicit header peels off in one step. -/
theorem takeFrames_header (t b0 b1 b2 b3 : UInt8) (payload rest : List UInt8)
    (hb : (readU32 [b0, b1, b2, b3]).toNat = payload.length) (hp : payload.length ≤ maxPayload) :
    takeFrames (t :: b0 :: b1 :: b2 :: b3 :: (payload ++ rest)) =
      ((takeFrames rest).1, (takeFrames rest).2.1,
        decodeMsg t payload :: (takeFrames rest).2.2) := by
  have hle : payload.length ≤ payload.length := Nat.le_refl _
  rcases hres : takeFrames rest with ⟨buf, err, msgs⟩
  rw [takeFrames.eq_def]
  dsimp only
  rw [hb, ite_eq_right (by omega), List.take_append_of_le_length hle,
    List.take_of_length_le (Nat.le_refl _), ite_eq_right (Nat.lt_irrefl _),
    List.drop_append_of_le_length hle, List.drop_of_length_le (Nat.le_refl _), List.nil_append,
    hres]

/-- A well-formed encoded frame peels off `takeFrames`, whatever
follows it. The workhorse for the round trip and re-chunking alike. -/
theorem takeFrames_encode_prefix (m : Msg) (hm : m.WF) (rest : List UInt8) :
    takeFrames (encode m ++ rest) =
      ((takeFrames rest).1, (takeFrames rest).2.1, m :: (takeFrames rest).2.2) := by
  have hp : m.payload.length ≤ maxPayload := hm.1
  have hlt : m.payload.length < 4294967296 := by
    have he : maxPayload = 262144 := by rfl
    omega
  obtain ⟨b0, b1, b2, b3, hw⟩ :
    ∃ b0 b1 b2 b3, writeU32 (UInt32.ofNat m.payload.length) = [b0, b1, b2, b3] := ⟨_, _, _, _, rfl⟩
  have hb : (readU32 [b0, b1, b2, b3]).toNat = m.payload.length := by
    rw [← hw, readU32_writeU32, UInt32.toNat_ofNat']
    omega
  have hshape : encode m ++ rest = m.tag :: b0 :: b1 :: b2 :: b3 :: (m.payload ++ rest) := by
    simp [encode, hw]
  rw [hshape, takeFrames_header m.tag b0 b1 b2 b3 m.payload rest hb hp, decodeMsg_roundtrip m hm]

@[simp]
theorem takeFrames_nil : takeFrames [] = ([], false, []) := by rw [takeFrames.eq_def]

/-- Fewer than five bytes hold no header, so they are kept whole. -/
theorem takeFrames_short (xs : List UInt8)
    (hno : ∀ t l0 l1 l2 l3 rest, xs = t :: l0 :: l1 :: l2 :: l3 :: rest → False) :
    takeFrames xs = (xs, false, []) ∧ xs.length ≤ 4 := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons => exact (hno a b c d e tail rfl).elim
  all_goals simp [takeFrames]

/-- The round trip, stream form: a sequence of well-formed messages decodes
back to itself exactly, with nothing retained. -/
theorem decode_encode_stream (ms : List Msg) (h : ∀ m ∈ ms, m.WF) :
    decode (ms.flatMap encode) = ({ buf := [], errored := false }, ms) := by
  suffices hs : takeFrames (ms.flatMap encode) = ([], false, ms) by simp [decode, Decoder.feed, hs]
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have hm := h m (by simp)
    have hms := ih (fun x hx => h x (by simp [hx]))
    simp only [List.flatMap_cons]
    rw [takeFrames_encode_prefix m hm, hms]

/-! ## Re-chunking invariance -/

/-- Parsing a concatenation = parsing the first part, then parsing its
leftover glued to the second part. Errors and messages both carry. -/
theorem takeFrames_append (xs ys : List UInt8) :
    takeFrames (xs ++ ys) =
      (if (takeFrames xs).2.1 then ([], true, (takeFrames xs).2.2)
      else
        ((takeFrames ((takeFrames xs).1 ++ ys)).1, (takeFrames ((takeFrames xs).1 ++ ys)).2.1,
          (takeFrames xs).2.2 ++ (takeFrames ((takeFrames xs).1 ++ ys)).2.2)) := by
  fun_induction takeFrames xs with
  | case1 _ _ _ _ _ _
    len =>
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
      takeFrames.eq_def]
    simp_all [len]
  | case2 => simp
  | case3 _ _ _ _ _ rest len _ payload hshort _ err _ heq
    ih =>
    have hp : payload.length = len := by
      simp only [payload, List.length_take] at hshort ⊢
      omega
    have hsplit : rest ++ ys = payload ++ (rest.drop len ++ ys) := by
      rw [← List.append_assoc, List.take_append_drop]
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
      hsplit, takeFrames_header _ _ _ _ _ _ _ hp.symm (by omega), ih, heq]
    cases err <;> simp
  | case4 => simp

/-- An errored parse retains nothing: the poisoned buffer is dropped,
not kept around. (Also what makes `feed_append` hold through errors.) -/
theorem takeFrames_errored_buf (bytes : List UInt8) (h : (takeFrames bytes).2.1 = true) :
    (takeFrames bytes).1 = [] := by fun_induction takeFrames bytes <;> simp_all

/-- Re-chunking invariance at the decoder interface: feeding `a ++ b` is feeding `a`
then feeding `b` — same final state, same messages in order. No
chunking of the byte stream can change what the peer sees. -/
theorem Decoder.feed_append (d : Decoder) (a b : List UInt8) :
    d.feed (a ++ b) = (((d.feed a).1.feed b).1, (d.feed a).2 ++ ((d.feed a).1.feed b).2) := by
  by_cases hd : d.errored
  · simp [Decoder.feed, hd]
  · rcases h1 : takeFrames (d.buf ++ a) with ⟨buf1, err1, msgs1⟩
    have hsplit := takeFrames_append (d.buf ++ a) b
    rw [h1] at hsplit
    by_cases he1 : err1
    · have hb1 : buf1 = [] := by
        have h' := takeFrames_errored_buf (d.buf ++ a)
        rw [h1] at h'
        exact h' (by simp [he1])
      subst hb1
      simp only [he1, ite_true] at hsplit
      simp [Decoder.feed, hd, h1, he1, ← List.append_assoc, hsplit]
    · simp only [he1] at hsplit
      rcases h2 : takeFrames (buf1 ++ b) with ⟨buf2, err2, msgs2⟩
      rw [h2] at hsplit
      simp [Decoder.feed, hd, h1, he1, h2, ← List.append_assoc, hsplit]

/-- Once errored, a decoder stays errored and emits nothing — the
runtime's cue to close the connection, and the reason a malformed peer
cannot make us buffer. -/
theorem Decoder.feed_errored (d : Decoder) (chunk : List UInt8) (hd : d.errored) :
    d.feed chunk = (d, []) := by simp [Decoder.feed, hd]

/-! ## The decoder bound — the decoder cannot be grown -/

/-- Whatever bytes arrive, the parser's retained buffer stays under
`5 + maxPayload` bytes: complete frames leave, a partial frame is by
definition smaller than one max-size frame, and an oversize claim
empties the buffer (error) rather than filling it. -/
theorem takeFrames_buf_le (bytes : List UInt8) : (takeFrames bytes).1.length ≤ 4 + maxPayload := by
  fun_induction takeFrames bytes with
  | case1 => simp
  | case2 _ _ _ _ _ _ len _ payload
    hshort =>
    simp only [payload, List.length_take] at hshort
    simp only [List.length_cons]
    omega
  | case3 _ _ _ _ _ _ _ _ _ _ _ _ _ heq ih => simpa [heq] using ih
  | case4 xs hno =>
    have := (takeFrames_short xs hno).2
    simp
    omega

/-- The bound at the decoder interface: after any feed to a live decoder,
the retained buffer is under `4 + maxPayload` bytes — regardless of the
decoder's prior state or the chunk's size or content. -/
theorem Decoder.feed_buf_le (d : Decoder) (chunk : List UInt8) (hd : ¬d.errored) :
    ((d.feed chunk).1).buf.length ≤ 4 + maxPayload := by
  have h := takeFrames_buf_le (d.buf ++ chunk)
  rcases hres : takeFrames (d.buf ++ chunk) with ⟨buf, err, msgs⟩
  rw [hres] at h
  simpa [Decoder.feed, hd, hres] using h

/-- The bound, message side: no decoded message carries a payload above
`maxPayload` — the state machines downstream never see an unbounded
allocation. -/
theorem decodeMsg_payload_le (t : UInt8) (p : List UInt8) (hp : p.length ≤ maxPayload) :
    (decodeMsg t p).payload.length ≤ maxPayload := by
  have h9 : (9 : Nat) ≤ maxPayload := by simp [maxPayload]
  have attach : (decodeAttach p).payload.length ≤ maxPayload := by
    unfold decodeAttach
    split <;> simp only [Msg.payload, List.length_cons, List.length_append, writeU32_length] <;>
      omega
  have keys := decodeKeys_payload_le p hp
  have missed : (decodeMissed p).payload.length ≤ maxPayload := by
    rw [decodeMissed_payload]
    exact hp
  fun_cases decodeMsg t p <;>
    first
    | exact attach
    | exact keys
    | exact missed
    |
      (simp only [Msg.payload, List.length_append, writeU32_length, outcomeBytes_length,
         List.length_nil, List.length_cons];
       omega)

theorem takeFrames_msgs_payload_le (bytes : List UInt8) :
    ∀ m ∈ (takeFrames bytes).2.2, m.payload.length ≤ maxPayload := by
  fun_induction takeFrames bytes with
  | case1 => simp
  | case2 => simp
  | case3 _ _ _ _ _ rest len _ payload _ _ _ _ heq
    ih =>
    rw [heq] at ih
    intro m hmem
    rcases List.mem_cons.mp hmem with h | h
    · subst h
      apply decodeMsg_payload_le
      have : payload.length ≤ len := List.length_take_le len rest
      omega
    · exact ih m h
  | case4 => simp

/-- Each frame `takeFrames` peels off holds at least its header, five bytes, so the messages it
decodes from `bytes` number at most a fifth of them. -/
theorem takeFrames_msgs_le (bytes : List UInt8) :
    (takeFrames bytes).2.2.length * 5 ≤ bytes.length := by
  fun_induction takeFrames bytes with
  | case1 => simp
  | case2 => simp
  | case3 _ _ _ _ _ rest len _ payload _ _ _ _ heq
    ih =>
    rw [heq] at ih
    simp only [List.length_cons, List.length_drop] at ih ⊢
    omega
  | case4 => simp

/-- **A read decodes at most a fifth of its bytes in messages**, with the bytes the decoder held:
the smallest frame is its header, five bytes, and a decoder that failed decodes none. -/
theorem Decoder.feed_msgs_le (d : Decoder) (chunk : List UInt8) :
    (d.feed chunk).2.length * 5 ≤ d.buf.length + chunk.length := by
  unfold Decoder.feed
  split
  · simp
  · have h := takeFrames_msgs_le (d.buf ++ chunk)
    rcases hres : takeFrames (d.buf ++ chunk) with ⟨buf, err, msgs⟩
    rw [hres] at h
    simpa using h

/-! ## Chunking is invisible: the round trip and re-chunking invariance, composed

The operational statement a reader actually wants, in one theorem:
however the transport fragments a well-formed encoded stream, the
receiver decodes exactly that stream. `decode_encode_stream` is its one-chunk
special case.
-/

/-- A `takeFrames` leftover is quiescent: re-parsing it yields itself —
no messages, no error. (By construction it is less than one complete
frame.) -/
theorem takeFrames_leftover_stable (bytes : List UInt8) :
    takeFrames (takeFrames bytes).1 = ((takeFrames bytes).1, false, []) := by
  fun_induction takeFrames bytes with
  | case1 => simp
  | case2 _ _ _ _ _ _ len _ payload =>
    rw [takeFrames.eq_def]
    simp_all [len, payload]
  | case3 _ _ _ _ _ _ _ _ _ _ _ _ _ heq ih => simpa [heq] using ih
  | case4 xs hno => simpa using (takeFrames_short xs hno).1

/-- Feeding chunks one at a time equals feeding their concatenation —
for any decoder whose buffer is quiescent, which every decoder the feed
path produces is (and a fresh one trivially is). -/
theorem Decoder.feedAll_flatten (d : Decoder) (chunks : List (List UInt8))
    (hq : takeFrames d.buf = (d.buf, false, [])) : d.feedAll chunks = d.feed chunks.flatten := by
  induction chunks generalizing d with
  | nil =>
    by_cases he : d.errored
    · simp [Decoder.feedAll, Decoder.feed_errored d [] he]
    · rcases d with ⟨buf, err⟩
      simp only [Bool.not_eq_true] at he
      subst he
      simp [Decoder.feedAll, Decoder.feed, hq]
  | cons c cs
    ih =>
    have hq' : takeFrames (d.feed c).1.buf = ((d.feed c).1.buf, false, []) := by
      by_cases he : d.errored
      · rw [Decoder.feed_errored d c he]
        exact hq
      · rcases hres : takeFrames (d.buf ++ c) with ⟨buf1, err1, msgs1⟩
        have hb : (d.feed c).1.buf = buf1 := by simp [Decoder.feed, he, hres]
        rw [hb]
        have hst := takeFrames_leftover_stable (d.buf ++ c)
        rw [hres] at hst
        simpa using hst
    show
      (((d.feed c).1.feedAll cs).1, (d.feed c).2 ++ ((d.feed c).1.feedAll cs).2) =
        d.feed ((c :: cs).flatten)
    rw [List.flatten_cons, Decoder.feed_append, ih _ hq']

/-- **Chunking is invisible.** ANY well-formed message sequence, encoded and re-chunked
ARBITRARILY (per byte, per frame, any TCP segmentation), feeds back to
exactly that sequence — same messages, same order, nothing retained,
no error. -/
theorem decode_encode_chunked (ms : List Msg) (hms : ∀ m ∈ ms, m.WF) (chunks : List (List UInt8))
    (hc : chunks.flatten = ms.flatMap encode) :
    Decoder.feedAll {} chunks = ({ buf := [], errored := false }, ms) := by
  rw [Decoder.feedAll_flatten _ _ (by simp), hc]
  simpa [decode] using decode_encode_stream ms hms

/-! ## A quiet buffer: what one read completes

A decoder's buffer is quiet when it holds no whole frame and no failure: a new decoder's is, and
every feed leaves one (`Decoder.feed_quiet`). After a quiet buffer, the first frame a read
completes is longer than the buffer, so a read completes at most a fifth of its own bytes in
frames, and one frame more (`Decoder.feed_quiet_msgs_le`). -/

/-- Every feed leaves a quiet buffer quiet. -/
theorem Decoder.feed_quiet (d : Decoder) (chunk : List UInt8)
    (hq : takeFrames d.buf = (d.buf, false, [])) :
    takeFrames (d.feed chunk).1.buf = ((d.feed chunk).1.buf, false, []) := by
  by_cases he : d.errored
  · rw [Decoder.feed_errored d chunk he]
    exact hq
  · rcases hres : takeFrames (d.buf ++ chunk) with ⟨buf1, err1, msgs1⟩
    have hb : (d.feed chunk).1.buf = buf1 := by simp [Decoder.feed, he, hres]
    rw [hb]
    have hst := takeFrames_leftover_stable (d.buf ++ chunk)
    rw [hres] at hst
    simpa using hst

/-- A quiet buffer holds no whole frame: when its first five bytes are a header, the rest is
shorter than the payload the header names. -/
theorem takeFrames_quiet_short (t l0 l1 l2 l3 : UInt8) (rb : List UInt8)
    (quiet :
      takeFrames (t :: l0 :: l1 :: l2 :: l3 :: rb) = (t :: l0 :: l1 :: l2 :: l3 :: rb, false, [])) :
    rb.length < (readU32 [l0, l1, l2, l3]).toNat := by
  rw [takeFrames.eq_def] at quiet
  dsimp only at quiet
  split at quiet
  · simp at quiet
  · split at quiet
    · next h =>
        simp only [List.length_take] at h
        omega
    · rcases takeFrames (List.drop (readU32 [l0, l1, l2, l3]).toNat rb) with ⟨b', e', m'⟩
      simp at quiet

/-- **After a quiet buffer, a read completes at most a fifth of its bytes in frames, and one
more**: the first frame it completes is longer than the buffer (`takeFrames_quiet_short`), so it
takes at least one of the read's bytes, and each frame after it at least five. -/
theorem takeFrames_quiet_msgs_le (buf chunk : List UInt8)
    (quiet : takeFrames buf = (buf, false, [])) :
    (takeFrames (buf ++ chunk)).2.2.length * 5 ≤ chunk.length + 4 := by
  rcases hb : buf ++ chunk with _ | ⟨t, _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, rest⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons =>
    have hlen := congrArg List.length hb
    simp only [List.length_append, List.length_cons] at hlen
    have hbuf :
      ∀ len, (readU32 [l0, l1, l2, l3]).toNat = len → len ≤ maxPayload → buf.length ≤ 4 + len := by
      intro len hl _
      rcases buf with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rb⟩⟩⟩⟩⟩
      case cons.cons.cons.cons.cons =>
        simp only [List.cons_append, List.cons.injEq] at hb
        obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hb
        have := takeFrames_quiet_short _ _ _ _ _ rb quiet
        simp only [List.length_cons]
        omega
      all_goals simp only [List.length_cons, List.length_nil]; omega
    rw [takeFrames.eq_def]
    dsimp only
    split
    · simp
    · next hmax =>
        split
        · simp
        · next hfull =>
            have hb' := hbuf _ rfl (by omega)
            simp only [List.length_take] at hfull
            have hrec := takeFrames_msgs_le (List.drop (readU32 [l0, l1, l2, l3]).toNat rest)
            rcases hres : takeFrames (List.drop (readU32 [l0, l1, l2, l3]).toNat rest) with
              ⟨b', e', m'⟩
            rw [hres] at hrec
            simp only [List.length_drop] at hrec
            simp only [List.length_cons]
            omega
  all_goals rw [takeFrames.eq_def]; simp

/-- **A read completes at most a fifth of its bytes in messages, and one more**, at a decoder whose
buffer is quiet, as every decoder a feed leaves is (`Decoder.feed_quiet`), however many bytes the
decoder held before it. -/
theorem Decoder.feed_quiet_msgs_le (d : Decoder) (chunk : List UInt8)
    (hq : takeFrames d.buf = (d.buf, false, [])) :
    (d.feed chunk).2.length * 5 ≤ chunk.length + 4 := by
  unfold Decoder.feed
  split
  · simp
  · have h := takeFrames_quiet_msgs_le d.buf chunk hq
    rcases hres : takeFrames (d.buf ++ chunk) with ⟨buf, err, msgs⟩
    rw [hres] at h
    simpa using h

/-- **`knownTag` is exactly the encoder's own tag range.** Every assigned constructor carries
a known tag, so `Msg.WF`'s side condition on `.unknown` is the only thing standing between a
forged `unknown` and a collision with a real message — which is what `decodeMsg_roundtrip`
leans on. Stated over the constructors so a new one with an out-of-range tag fails here. -/
theorem knownTag_tag_of_assigned (m : Msg) (h : ∀ t p, m ≠ .unknown t p) :
    knownTag m.tag = true := by
  cases m with
  | unknown t p => exact absurd rfl (h t p)
  | _ => rfl

/-- A message that fits by the spec's reading (`Msg.Fits`) is one the encoder may send. -/
theorem fits_wf (m : Msg) (h : m.Fits) : m.WF := by
  cases m with
  | unknown t p =>
    obtain ⟨short, unassigned⟩ := h
    refine ⟨short, ?_⟩
    rcases unassigned with rfl | ⟨low, high⟩ | retired | above
    · exact (by decide : knownTag 3 = false)
    · have inside : ¬(t < 11 ∨ 13 < t) := by
        simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat, not_or, Nat.not_lt]
        omega
      simp only [knownTag, Bool.and_eq_false_iff]
      right
      simpa using inside
    · have twentyOne : t.toNat = (21 : UInt8).toNat := by
        rw [retired]
        rfl
      obtain rfl : t = 21 := UInt8.toNat_inj.mp twentyOne
      exact (by decide : knownTag 21 = false)
    · have high : ¬t ≤ 20 := by
        simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
        omega
      have other : t ≠ 22 := by
        intro same
        subst same
        simp at above
      have keys : t ≠ 23 := by
        intro same
        subst same
        simp at above
      have missed : t ≠ 24 := by
        intro same
        subst same
        simp at above
      have sized : t ≠ 25 := by
        intro same
        subst same
        simp at above
      have saving : t ≠ 26 := by
        intro same
        subst same
        simp at above
      simp [knownTag, high, other, keys, missed, sized, saving]
  | keys ks => exact ⟨Nat.le_trans (keysBytes_length ks h) h, h⟩
  | missed entered kept =>
    refine ⟨?_, trivial⟩
    have e := natBytes_length_le entered
    have k := natBytes_length_le kept
    simp only [Msg.Fits] at h
    simp only [Msg.payload, List.length_append]
    omega
  | input
  | output
  | infoReply
  | err
  | upgrade => exact ⟨h, trivial⟩
  | resize
  | attach
  | exited
  | dropped => exact ⟨by simp [Msg.payload, writeU32, maxPayload], trivial⟩
  | ended o => exact ⟨by cases o <;> simp [Msg.payload, outcomeBytes, maxPayload], trivial⟩
  | _ => exact ⟨by simp [Msg.payload, maxPayload], trivial⟩

/-- The spec's fold over chunks (`Wire.feedAll`) is the decoder's own. -/
theorem feedAll_feed (d : Decoder) (chunks : List (List UInt8)) :
    feedAll Decoder.feed d chunks = d.feedAll chunks := by
  induction chunks generalizing d with
  | nil => rfl
  | cons c cs ih => simp [feedAll, Decoder.feedAll, ih]

/-! ## Input frames -/

/-- The runs `inputChunks` cuts are the bytes, in order. -/
theorem inputChunks_flatten (bytes : List UInt8) : (inputChunks bytes).flatten = bytes := by
  induction bytes using inputChunks.induct with
  | case1 => simp [inputChunks]
  | case2 b rest ih => rw [inputChunks, List.flatten_cons, ih, List.take_append_drop]

/-- No run is longer than `inputChunk`. -/
theorem inputChunks_length_le (bytes : List UInt8) :
    ∀ chunk ∈ inputChunks bytes, chunk.length ≤ inputChunk := by
  induction bytes using inputChunks.induct with
  | case1 => simp [inputChunks]
  | case2 b rest ih =>
    intro chunk member
    rw [inputChunks, List.mem_cons] at member
    rcases member with rfl | later
    · exact List.length_take_le _ _
    · exact ih chunk later

/-- **`send` of any length.** The frames that carry `bytes` are `.input` frames whose payloads,
in order, are the bytes, and each fits the decoder's cap. -/
theorem inputFrames_exact (bytes : List UInt8) :
    ∃ chunks : List (List UInt8),
      inputFrames bytes = chunks.map Msg.input ∧
        chunks.flatten = bytes ∧ ∀ m ∈ inputFrames bytes, m.Fits := by
  refine ⟨inputChunks bytes, rfl, inputChunks_flatten bytes, ?_⟩
  intro m member
  simp only [inputFrames, List.mem_map] at member
  obtain ⟨chunk, inChunks, rfl⟩ := member
  have short := inputChunks_length_le bytes chunk inChunks
  simp only [Msg.Fits, maxPayload]
  simp only [inputChunk] at short
  omega

/-! ## Key frames -/

theorem packKeys_flatten (ks : List Key) : ((packKeys ks).map Prod.snd).flatten = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [packKeys]
    split
    · rename_i h
      rw [h] at ih
      simp only [List.map_nil, List.flatten_nil] at ih
      simp [ih]
    · rename_i w g gs h
      rw [h] at ih
      split <;> simp_all

theorem packKeys_weights (ks : List Key) : ∀ g ∈ packKeys ks, g.1 = (g.2.map Key.weight).sum := by
  induction ks with
  | nil => simp [packKeys]
  | cons k ks ih =>
    rw [packKeys]
    split
    · simp
    · rename_i w g gs h
      rw [h] at ih
      have hg := ih (w, g) (by simp)
      split
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp only [List.map_cons, List.sum_cons]
          simp only at hg
          omega
        · exact ih x (List.mem_cons_of_mem _ hx)
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp
        · exact ih x (List.mem_cons.mpr hx)

theorem packKeys_fits (ks : List Key) (hk : ∀ k ∈ ks, k.weight ≤ maxPayload) :
    ∀ g ∈ packKeys ks, g.1 ≤ maxPayload := by
  induction ks with
  | nil => simp [packKeys]
  | cons k ks ih =>
    have ih := ih fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')
    have hk0 := hk k (by simp)
    rw [packKeys]
    split
    · simp [hk0]
    · rename_i w g gs h
      rw [h] at ih
      split
      · rename_i le
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le
        · exact ih x (List.mem_cons_of_mem _ hx)
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hk0
        · exact ih x (List.mem_cons.mpr hx)

theorem joinFrom_pasteKeys (held : String) (cs : List Char) (rest : List Key) :
    Key.joinFrom held (pasteKeys cs ++ rest) =
      .paste (held ++ String.ofList cs) :: Key.joinFrom "" rest := by
  induction cs using pasteKeys.induct generalizing held with
  | case1 cs h =>
    rw [pasteKeys, ite_eq_left h]
    rfl
  | case2 cs h ih =>
    rw [pasteKeys, ite_eq_right h, List.cons_append, Key.joinFrom, ih, String.append_assoc, ←
      String.ofList_append, List.take_append_drop]

theorem joinFrom_eventKeys (e : Input.Event) (rest : List Key) :
    Key.joinFrom "" (eventKeys e ++ rest) = e :: Key.joinFrom "" rest := by
  cases e with
  | paste text => rw [eventKeys, joinFrom_pasteKeys, String.ofList_toList, String.empty_append]
  | key k m => rfl
  | mouse m => rfl

theorem joinFrom_flatMap (events : List Input.Event) :
    Key.joinFrom "" (events.flatMap eventKeys) = events := by
  induction events with
  | nil => rfl
  | cons e es ih => rw [List.flatMap_cons, joinFrom_eventKeys, ih]

theorem pasteKeys_ne_nil (cs : List Char) : pasteKeys cs ≠ [] := by
  rw [pasteKeys]
  split <;> simp

theorem pasteKeys_last (cs : List Char) : (pasteKeys cs).getLast?.all (!·.isPiece) = true := by
  induction cs using pasteKeys.induct with
  | case1 cs h =>
    rw [pasteKeys, ite_eq_left h]
    rfl
  | case2 cs h ih =>
    rw [pasteKeys, ite_eq_right h, List.getLast?_cons]
    cases e : (pasteKeys (cs.drop pieceChars)).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp e) (pasteKeys_ne_nil _)
    | some k =>
      rw [e] at ih
      simpa using ih

theorem eventKeys_last (e : Input.Event) : (eventKeys e).getLast?.all (!·.isPiece) = true := by
  cases e with
  | paste text => exact pasteKeys_last text.toList
  | key => rfl
  | mouse => rfl

theorem flatMap_eventKeys_last (events : List Input.Event) :
    (events.flatMap eventKeys).getLast?.all (!·.isPiece) = true := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.getLast?_append]
    cases h : (es.flatMap eventKeys).getLast? with
    | none => simpa using eventKeys_last e
    | some k =>
      rw [h] at ih
      simpa using ih

theorem utf8ByteSize_ofList (cs : List Char) : (String.ofList cs).utf8ByteSize ≤ 4 * cs.length := by
  rw [← String.size_toByteArray, String.toByteArray_ofList]
  induction cs with
  | nil => simp
  | cons c cs
    ih =>
    rw [List.utf8Encode_cons, ByteArray.size_append, List.utf8Encode_singleton,
      List.size_toByteArray, String.length_utf8EncodeChar, List.length_cons]
    have := c.utf8Size_le_four
    omega

theorem pasteKeys_weight (cs : List Char) : ∀ k ∈ pasteKeys cs, k.weight ≤ maxPayload := by
  induction cs using pasteKeys.induct with
  | case1 cs h =>
    rw [pasteKeys, ite_eq_left h]
    intro k hk
    simp only [List.mem_singleton] at hk
    subst hk
    have := utf8ByteSize_ofList cs
    simp only [Key.weight, weight, maxPayload]
    simp only [pieceChars] at h
    omega
  | case2 cs h ih =>
    rw [pasteKeys, ite_eq_right h]
    intro k hk
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · have := utf8ByteSize_ofList (cs.take pieceChars)
      have := List.length_take_le pieceChars cs
      simp only [Key.weight, maxPayload]
      simp only [pieceChars] at *
      omega
    · exact ih k hk

theorem eventKeys_weight (e : Input.Event) (fit : weight e ≤ maxPayload ∨ ∃ text, e = .paste text) :
    ∀ k ∈ eventKeys e, k.weight ≤ maxPayload := by
  cases e with
  | paste text => exact pasteKeys_weight text.toList
  | key n m =>
    intro k hk
    rw [show eventKeys (.key n m) = [.event (.key n m)] from rfl, List.mem_singleton] at hk
    subst hk
    rcases fit with fit | ⟨_, no⟩
    · exact fit
    · cases no
  | mouse m =>
    intro k hk
    rw [show eventKeys (.mouse m) = [.event (.mouse m)] from rfl, List.mem_singleton] at hk
    subst hk
    rcases fit with fit | ⟨_, no⟩
    · exact fit
    · cases no

/-- **Key events of any length.** The frames that carry events, each of which weighs at most a
payload or is a paste of any length, are `keys` frames that fit, whose keys mean the events in
order and end in no piece of a paste. -/
theorem keyFrames_fit (events : List Input.Event)
    (fit : ∀ e ∈ events, weight e ≤ maxPayload ∨ ∃ text, e = .paste text) :
    ∃ groups : List (List Key),
      keyFrames events = groups.map Msg.keys ∧
        Key.joinFrom "" groups.flatten = events ∧
        groups.flatten.getLast?.all (!·.isPiece) = true ∧ ∀ m ∈ keyFrames events, m.Fits := by
  have weights : ∀ k ∈ events.flatMap eventKeys, k.weight ≤ maxPayload := by
    intro k hk
    obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp hk
    exact eventKeys_weight e (fit e he) k hk
  refine ⟨(packKeys (events.flatMap eventKeys)).map Prod.snd, ?_, ?_, ?_, ?_⟩
  · rw [keyFrames, List.map_map]
    rfl
  · rw [packKeys_flatten]
    exact joinFrom_flatMap events
  · rw [packKeys_flatten]
    exact flatMap_eventKeys_last events
  · intro m hm
    simp only [keyFrames, List.mem_map] at hm
    obtain ⟨g, hg, rfl⟩ := hm
    show (g.2.map Key.weight).sum ≤ maxPayload
    rw [← packKeys_weights _ g hg]
    exact packKeys_fits _ weights g hg

/-- **Key events of any length.** The frames that carry events, each of which weighs at most a
payload or is a paste of at most `pasteCap` bytes, are `keys` frames that fit, whose keys mean the
events in order and end in no piece of a paste. -/
theorem keyFrames_exact (events : List Input.Event)
    (fit :
      ∀ e ∈ events,
        weight e ≤ maxPayload ∨ ∃ text, e = .paste text ∧ text.utf8ByteSize ≤ pasteCap) :
    ∃ groups : List (List Key),
      keyFrames events = groups.map Msg.keys ∧
        Key.joinFrom "" groups.flatten = events ∧
        groups.flatten.getLast?.all (!·.isPiece) = true ∧ ∀ m ∈ keyFrames events, m.Fits :=
  keyFrames_fit events fun e he => (fit e he).imp id fun ⟨text, paste, _⟩ => ⟨text, paste⟩

theorem packKeys_eq_nil (ks : List Key) : packKeys ks = [] ↔ ks = [] := by
  cases ks with
  | nil => exact iff_of_true rfl rfl
  | cons k rest =>
    refine iff_of_false ?_ (List.cons_ne_nil k rest)
    rw [packKeys]
    split
    · exact List.cons_ne_nil _ _
    · split
      · exact List.cons_ne_nil _ _
      · exact List.cons_ne_nil _ _

theorem eventKeys_ne_nil (e : Input.Event) : eventKeys e ≠ [] := by
  cases e with
  | paste text => exact pasteKeys_ne_nil text.toList
  | key n m => exact List.cons_ne_nil _ _
  | mouse m => exact List.cons_ne_nil _ _

/-- Key events go in no frame exactly when they are none. -/
theorem keyFrames_eq_nil (events : List Input.Event) : keyFrames events = [] ↔ events = [] := by
  rw [keyFrames, List.map_eq_nil_iff, packKeys_eq_nil, List.flatMap_eq_nil_iff]
  constructor
  · intro h
    cases events with
    | nil => rfl
    | cons e rest => exact absurd (h e List.mem_cons_self) (eventKeys_ne_nil e)
  · rintro rfl x hx
    cases hx

/-! ## Protocol levels -/

/-- **An attach goes only to a daemon at this version's level.** An older or a newer level, an
answer with no level and no answer are each refused. -/
theorem admits_iff (level : Option Nat) : admits level = true ↔ level = some protocol := by
  simp [admits]

/-! ## A daemon's info as this linger reads it -/

/-- What `named` does to each field of a daemon from before `wire`: `protocol` reads as `wire`. -/
def rename (field : String × String) : String × String :=
  if field.1 == "protocol" then ("wire", field.2) else field

theorem named_wired {fields : List (String × String)} {w : String}
    (wired : fields.lookup "wire" = some w) : named fields = fields.filter (·.1 != "protocol") := by
  simp only [named, wired]

theorem named_unwired {fields : List (String × String)} (unwired : fields.lookup "wire" = none) :
    named fields = fields.map rename := by
  simp only [named, unwired]
  rfl

/-- Fields with the key `k` dropped hold no value under it… -/
theorem lookup_filter_self (l : List (String × String)) (k : String) :
    (l.filter (·.1 != k)).lookup k = none := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    obtain ⟨key, value⟩ := kv
    by_cases same : key = k
    · subst same
      simp [List.filter, ih]
    · have kept : (key != k) = true := bne_iff_ne.mpr same
      have other : (k == key) = false := beq_eq_false_iff_ne.mpr fun e => same e.symm
      simp only [List.filter, kept, List.lookup_cons, other, ih]

/-- …and the value they held under any other key. -/
theorem lookup_filter_ne (l : List (String × String)) {k k' : String} (h : k' ≠ k) :
    (l.filter (·.1 != k)).lookup k' = l.lookup k' := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    obtain ⟨key, value⟩ := kv
    by_cases same : key = k
    · subst same
      have other : (k' == key) = false := beq_eq_false_iff_ne.mpr h
      simp [List.filter, List.lookup_cons, other, ih]
    · have kept : (key != k) = true := bne_iff_ne.mpr same
      simp only [List.filter, kept, List.lookup_cons, ih]

/-- Renamed fields hold no `protocol`. -/
theorem lookup_rename_protocol (l : List (String × String)) :
    (l.map rename).lookup "protocol" = none := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    obtain ⟨key, value⟩ := kv
    by_cases same : key = "protocol"
    · subst same
      simp [rename, List.lookup_cons, ih]
    · have stays : (key == "protocol") = false := beq_eq_false_iff_ne.mpr same
      have other : ("protocol" == key) = false := beq_eq_false_iff_ne.mpr fun e => same e.symm
      simp only [List.map_cons, rename, stays, Bool.false_eq_true, ↓reduceIte, List.lookup_cons,
        other, ih]

/-- Of fields that hold no `wire`, the renamed fields' `wire` is the `protocol` they held. -/
theorem lookup_rename_wire (l : List (String × String)) (unwired : l.lookup "wire" = none) :
    (l.map rename).lookup "wire" = l.lookup "protocol" := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    obtain ⟨key, value⟩ := kv
    by_cases p : key = "protocol"
    · subst p
      simp [rename]
    · by_cases w : key = "wire"
      · subst w
        simp at unwired
      · have hw : ("wire" == key) = false := beq_eq_false_iff_ne.mpr fun e => w e.symm
        have hp : ("protocol" == key) = false := beq_eq_false_iff_ne.mpr fun e => p e.symm
        have stays : (key == "protocol") = false := beq_eq_false_iff_ne.mpr p
        have rest : l.lookup "wire" = none := by simpa only [List.lookup_cons, hw] using unwired
        simp only [List.map_cons, rename, stays, Bool.false_eq_true, ↓reduceIte, List.lookup_cons,
          hw, hp, ih rest]

/-- Renaming leaves the value under every other key as it was. -/
theorem lookup_rename_other (l : List (String × String)) {k : String} (hw : k ≠ "wire")
    (hp : k ≠ "protocol") : (l.map rename).lookup k = l.lookup k := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    obtain ⟨key, value⟩ := kv
    have otherWire : (k == "wire") = false := beq_eq_false_iff_ne.mpr hw
    by_cases p : key = "protocol"
    · subst p
      have otherProtocol : (k == "protocol") = false := beq_eq_false_iff_ne.mpr hp
      simp only [List.map_cons, rename, beq_self_eq_true, ↓reduceIte, List.lookup_cons, otherWire,
        otherProtocol, ih]
    · have stays : (key == "protocol") = false := beq_eq_false_iff_ne.mpr p
      simp only [List.map_cons, rename, stays, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, ih]

/-- **A daemon's `info` as this linger reads it holds its protocol level as `wire`**: the
daemon's `wire`, or, of a daemon from before `wire`, its `protocol`; it holds no `protocol`, and
every other field as the daemon gave it. -/
theorem named_reads (fields : List (String × String)) :
    (named fields).lookup "protocol" = none ∧
      (named fields).lookup "wire" = (fields.lookup "wire").or (fields.lookup "protocol") ∧
      ∀ key, key ≠ "wire" → key ≠ "protocol" → (named fields).lookup key = fields.lookup key := by
  cases wired : fields.lookup "wire" with
  | some w =>
    rw [named_wired wired]
    exact
      ⟨lookup_filter_self _ _, by
        rw [lookup_filter_ne _ (by simp), wired]; rfl, fun key _ hp => lookup_filter_ne _ hp⟩
  | none =>
    rw [named_unwired wired]
    exact
      ⟨lookup_rename_protocol _, by
        rw [lookup_rename_wire _ wired]; rfl, fun key hw hp => lookup_rename_other _ hw hp⟩

/-- Two byte arrays that list the same bytes are one. -/
theorem toList_inj {a b : ByteArray} (same : a.toList = b.toList) : a = b := by
  simp only [ByteArray.toList, toList_loop, List.reverse_nil, List.nil_append,
    List.drop_zero] at same
  exact ByteArray.ext (Array.toList_inj.mp same)

/-- Two texts whose UTF-8 bytes are the same are one. -/
theorem text_inj {a b : String} (same : a.toUTF8.toList = b.toUTF8.toList) : a = b :=
  String.toByteArray_inj.mp (by simpa using toList_inj same)

/-! ## What a decoder holds

A decoder that read a stream is the one that read only the bytes after the stream's whole frames
(`held`), and past its first `n` frames reads what it reads of the stream, those frames aside
(`feed_after`). -/

/-- A header's four length bytes read as the length it announces. -/
theorem readU32_announced (l0 l1 l2 l3 : UInt8) :
    (readU32 [l0, l1, l2, l3]).toNat = announced l0 l1 l2 l3 := by
  have h0 := l0.toNat_lt
  have h1 := l1.toNat_lt
  have h2 := l2.toNat_lt
  have h3 := l3.toNat_lt
  simp only [readU32, announced, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    UInt32.toNat_ofNat']
  omega

/-- A stream shorter than a header holds no whole frame. -/
theorem frames_short (xs : List UInt8)
    (hno : ∀ t l0 l1 l2 l3 rest, xs = t :: l0 :: l1 :: l2 :: l3 :: rest → False) :
    frames xs = ([], xs) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons => exact (hno a b c d e tail rfl).elim
  all_goals simp [frames]

/-- The whole frames of a stream that begins with a header, one step. -/
theorem frames_cons5 (t l0 l1 l2 l3 : UInt8) (rest : List UInt8) :
    frames (t :: l0 :: l1 :: l2 :: l3 :: rest) =
      if maxPayload < announced l0 l1 l2 l3 then ([], [t, l0, l1, l2, l3])
      else
        if rest.length < announced l0 l1 l2 l3 then ([], t :: l0 :: l1 :: l2 :: l3 :: rest)
        else
          ((t :: l0 :: l1 :: l2 :: l3 :: rest.take (announced l0 l1 l2 l3)) ::
              (frames (rest.drop (announced l0 l1 l2 l3))).1,
            (frames (rest.drop (announced l0 l1 l2 l3))).2) := by
  rw [frames.eq_def]

/-- The frame of a message that fits is the first whole frame of a stream it begins. -/
theorem frames_encode (m : Msg) (hm : m.WF) (rest : List UInt8) :
    frames (encode m ++ rest) = (encode m :: (frames rest).1, (frames rest).2) := by
  have hp : m.payload.length ≤ maxPayload := hm.1
  have hlt : m.payload.length < 4294967296 := by
    have he : maxPayload = 262144 := by rfl
    omega
  obtain ⟨b0, b1, b2, b3, hw⟩ :
    ∃ b0 b1 b2 b3, writeU32 (UInt32.ofNat m.payload.length) = [b0, b1, b2, b3] := ⟨_, _, _, _, rfl⟩
  have hb : announced b0 b1 b2 b3 = m.payload.length := by
    rw [← readU32_announced, ← hw, readU32_writeU32, UInt32.toNat_ofNat']
    omega
  have he : encode m = m.tag :: b0 :: b1 :: b2 :: b3 :: m.payload := by simp [encode, hw]
  rw [he]
  simp only [List.cons_append]
  rw [frames_cons5, hb, ite_eq_right (by omega),
    ite_eq_right
      (by
        simp only [List.length_append]; omega)]
  simp only [List.take_left, List.drop_left]

/-- What the decoder reads of a stream that begins with a header, one step. -/
theorem takeFrames_cons5 (t l0 l1 l2 l3 : UInt8) (rest : List UInt8) :
    takeFrames (t :: l0 :: l1 :: l2 :: l3 :: rest) =
      if maxPayload < announced l0 l1 l2 l3 then ([], true, [])
      else
        if rest.length < announced l0 l1 l2 l3 then (t :: l0 :: l1 :: l2 :: l3 :: rest, false, [])
        else
          ((takeFrames (rest.drop (announced l0 l1 l2 l3))).1,
            (takeFrames (rest.drop (announced l0 l1 l2 l3))).2.1,
            decodeMsg t (rest.take (announced l0 l1 l2 l3)) ::
              (takeFrames (rest.drop (announced l0 l1 l2 l3))).2.2) := by
  rw [takeFrames.eq_def]
  dsimp only
  rw [readU32_announced]
  by_cases over : maxPayload < announced l0 l1 l2 l3
  · rw [ite_eq_left over, ite_eq_left over]
  · rw [ite_eq_right over, ite_eq_right over]
    by_cases short : rest.length < announced l0 l1 l2 l3
    · rw [ite_eq_left short,
        ite_eq_left
          (by
            rw [List.length_take]; omega)]
    · rw [ite_eq_right short,
        ite_eq_right
          (by
            rw [List.length_take]; omega)]

/-- Past a stream's first `n` whole frames, the decoder reads what it reads of the stream, those
frames' messages aside, and it reads a message of each whole frame. -/
theorem takeFrames_after (bytes : List UInt8) :
    ∀ n,
      takeFrames (after n bytes) =
          ((takeFrames bytes).1, (takeFrames bytes).2.1, (takeFrames bytes).2.2.drop n) ∧
        (takeFrames bytes).2.2.length = (frames bytes).1.length := by
  fun_induction frames bytes with
  | case1 t l0 l1 l2 l3 rest over =>
    intro n
    have head : takeFrames [t, l0, l1, l2, l3] = ([], true, []) := by
      rw [takeFrames_cons5, ite_eq_left over]
    simp only [after, frames_cons5, ite_eq_left over, List.drop_nil, List.flatten_nil,
      List.nil_append, head, takeFrames_cons5, List.length_nil, and_self]
  | case2 t l0 l1 l2 l3 rest fits short =>
    intro n
    simp only [after, frames_cons5, ite_eq_right fits, ite_eq_left short, List.drop_nil,
      List.flatten_nil, List.nil_append, takeFrames_cons5, List.length_nil, and_self]
  | case3 t l0 l1 l2 l3 rest fits long ih =>
    intro n
    have hp : (rest.take (announced l0 l1 l2 l3)).length = announced l0 l1 l2 l3 := by
      rw [List.length_take]; omega
    have hb : (readU32 [l0, l1, l2, l3]).toNat = (rest.take (announced l0 l1 l2 l3)).length := by
      rw [readU32_announced, hp]
    have hle : (rest.take (announced l0 l1 l2 l3)).length ≤ maxPayload := by omega
    obtain ⟨-, count⟩ := ih 0
    rw [takeFrames_cons5, ite_eq_right fits, ite_eq_right long]
    cases n with
    | zero =>
      have e :
        after 0 (t :: l0 :: l1 :: l2 :: l3 :: rest) =
          t ::
            l0 ::
            l1 ::
            l2 ::
            l3 ::
            (rest.take (announced l0 l1 l2 l3) ++ after 0 (rest.drop (announced l0 l1 l2 l3))) := by
        simp only [after, frames_cons5, ite_eq_right fits, ite_eq_right long, List.drop_zero,
          List.flatten_cons, List.cons_append, List.append_assoc]
      rw [e, takeFrames_header t l0 l1 l2 l3 _ _ hb hle, (ih 0).1]
      simp [count]
    | succ
      n =>
      have e :
        after (n + 1) (t :: l0 :: l1 :: l2 :: l3 :: rest) =
          after n (rest.drop (announced l0 l1 l2 l3)) := by
        simp only [after, frames_cons5, ite_eq_right fits, ite_eq_right long, List.drop_succ_cons]
      rw [e, (ih n).1]
      simp [count]
  | case4 xs hno =>
    intro n
    have short := (takeFrames_short xs hno).1
    simp [after, frames_short xs hno, short]

/-- After a stream's whole frames, the decoder holds what it holds of the bytes after them. -/
theorem takeFrames_held (bytes : List UInt8) :
    (takeFrames (held bytes)).1 = (takeFrames bytes).1 ∧
      (takeFrames (held bytes)).2.1 = (takeFrames bytes).2.1 := by
  have h := (takeFrames_after bytes (frames bytes).1.length).1
  have e : after (frames bytes).1.length bytes = held bytes := by simp [after, held]
  rw [e] at h
  rw [h]
  exact ⟨rfl, rfl⟩

/-- A new decoder reads past a stream's first `n` whole frames what it reads of the stream, those
frames' messages aside. -/
theorem feed_after (n : Nat) (bytes : List UInt8) :
    Decoder.feed {} (after n bytes) =
      ((Decoder.feed {} bytes).1, (Decoder.feed {} bytes).2.drop n) := by
  have h := (takeFrames_after bytes n).1
  simp only [Decoder.feed, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rw [h]

/-- A new decoder reads a message of each of a stream's whole frames. -/
theorem feed_count (bytes : List UInt8) :
    (Decoder.feed {} bytes).2.length = (frames bytes).1.length := by
  have h := (takeFrames_after bytes 0).2
  simp only [Decoder.feed, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rcases hb : takeFrames bytes with ⟨b, e, ms⟩
  rw [hb] at h
  exact h

end Linger.Session.Wire

namespace Linger.Session

/-! ## linger's codec

`wire` bundles the codec's parts: each of its fields is the part this module proves things of, so
that a statement over `wire` reads, once simplified, as one over the parts. -/

/-- linger's codec frames a message as `Wire.encode` does. -/
@[simp]
theorem wire_encode : wire.encode = Wire.encode := rfl

/-- linger's codec decodes with a `Wire.Decoder`. -/
theorem wire_D : wire.D = Wire.Decoder := rfl

/-- linger's codec starts a connection's decoder empty. -/
@[simp]
theorem wire_start : wire.start = ({} : Wire.Decoder) := rfl

/-- linger's codec's decoder fails as it errs. -/
@[simp]
theorem wire_failed : wire.failed = Wire.Decoder.errored := rfl

/-- linger's codec reads a chunk as `Wire.Decoder.feed` does. -/
@[simp]
theorem wire_feed : wire.feed = Wire.Decoder.feed := rfl

/-- linger's codec carries typed bytes as `Wire.inputFrames` does. -/
@[simp]
theorem wire_inputFrames : wire.inputFrames = Wire.inputFrames := rfl

/-- linger's codec carries key events as `Wire.keyFrames` does. -/
@[simp]
theorem wire_keyFrames : wire.keyFrames = Wire.keyFrames := rfl

/-- linger's codec admits the protocol levels `Wire.admits` admits. -/
@[simp]
theorem wire_admits : wire.admits = Wire.admits := rfl

/-- linger's codec reads an `info` answer's fields as `Wire.named` does. -/
@[simp]
theorem wire_named : wire.named = Wire.named := rfl

/-- **linger's decoder holds only what it must**: whatever chunks it read, it is the decoder that
read only the bytes after their whole frames (`Wire.held`). -/
theorem wire_held (chunks : List (List UInt8)) :
    (Wire.feedAll wire.feed wire.start chunks).1 =
      (wire.feed wire.start (Wire.held chunks.flatten)).1 := by
  show
    (Wire.feedAll Wire.Decoder.feed {} chunks).1 =
      (Wire.Decoder.feed {} (Wire.held chunks.flatten)).1
  rw [Wire.feedAll_feed, Wire.Decoder.feedAll_flatten _ _ (by simp)]
  obtain ⟨buf, err⟩ := Wire.takeFrames_held chunks.flatten
  simp only [Wire.Decoder.feed, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rcases hb : Wire.takeFrames chunks.flatten with ⟨b, e, ms⟩
  rcases hh : Wire.takeFrames (Wire.held chunks.flatten) with ⟨b', e', ms'⟩
  rw [hb, hh] at buf
  rw [hb, hh] at err
  simp only at buf err
  rw [buf, err]

/-! ## A connection's framer

The daemon reads a connection's bytes into its framer (`Framer.take`) only while the framer holds
nothing (`Framer.holds`), and steps one release of it a round (`Framer.release`). -/

/-- A framer holds an event to release exactly when it holds any. -/
theorem Framer.holds_iff (f : Framer) (id : Nat) : f.holds = true ↔ f.pending id ≠ [] := by
  rcases f with ⟨⟨buf, errored⟩, held, told⟩
  cases held <;> cases errored <;> cases told <;> simp [Framer.holds, Framer.pending]

/-- Messages that are all input are typed bytes, each a `.msg` from the connection. -/
theorem Framer.inputs_typed (id : Nat) :
    ∀ l : List Wire.Msg,
      (∀ m ∈ l, m.isInput = true) →
        ∃ typed : List (List UInt8), l.map (Event.msg id) = typed.map fun b => .msg id (.input b)
  | [], _ => ⟨[], rfl⟩
  | m :: l, h => by
    obtain ⟨typed, ht⟩ := Framer.inputs_typed id l fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases m with
    | input b => exact ⟨b :: typed, by simp [ht]⟩
    | _ => exact absurd (h _ List.mem_cons_self) (by simp [Wire.Msg.isInput])

/-- What a framer holds up to its first message that is not input, and from it on, is what it
holds. -/
theorem Framer.held_split (f : Framer) :
    f.held.takeWhile (·.isInput) ++ f.held.dropWhile (·.isInput) = f.held :=
  List.takeWhile_append_dropWhile

/-- **A release gives input and at most one other event**: typed bytes, each a `.msg` from the
connection, then at most one event, so that a round steps at most one request of a connection,
however many its read carried, and all the input before it. -/
theorem Framer.release_shape (f : Framer) (id : Nat) :
    ∃ typed : List (List UInt8),
      ∃ last : Option Event,
        (f.release id).2 = typed.map (fun b => .msg id (.input b)) ++ last.toList := by
  have inputs : ∀ m ∈ f.held.takeWhile (·.isInput), m.isInput = true :=
    List.all_eq_true.mp List.all_takeWhile
  obtain ⟨typed, ht⟩ := Framer.inputs_typed id _ inputs
  unfold Framer.release
  split
  · next m rest _ => exact ⟨typed, some (.msg id m), by simp [ht]⟩
  · next hd =>
      have hall := Framer.held_split f
      rw [hd, List.append_nil] at hall
      rw [hall] at ht
      split
      · exact ⟨typed, some (.malformed id), by simp [ht]⟩
      · exact ⟨typed, none, by simp [ht]⟩

/-- **A release gives the first events a framer holds**: what it gives, then what the framer it
leaves holds, is what the framer held, in order. -/
theorem Framer.release_pending (f : Framer) (id : Nat) :
    (f.release id).2 ++ (f.release id).1.pending id = f.pending id := by
  have hsplit := Framer.held_split f
  unfold Framer.release Framer.pending
  split
  · next m rest hd =>
      rw [hd] at hsplit
      conv =>
        rhs; rw [← hsplit]
      simp
  · next hd =>
      rw [hd, List.append_nil] at hsplit
      split
      · next h =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          simp [h]
      · simp

/-- **A release gives an event while the framer holds one**, so that the session hears every
event a connection's framer holds, one release a round. -/
theorem Framer.release_ne_nil (f : Framer) (id : Nat) (h : f.holds = true) :
    (f.release id).2 ≠ [] := by
  have hsplit := Framer.held_split f
  unfold Framer.release
  split
  · simp
  · next hd =>
      rw [hd, List.append_nil] at hsplit
      split
      · simp
      · next
          hm =>
          have hheld : f.held ≠ [] := by
            intro he
            apply hm
            simpa [Framer.holds, he] using h
          simpa using hheld

/-- A release keeps the framer's decoder. -/
theorem Framer.release_decoder (f : Framer) (id : Nat) : (f.release id).1.decoder = f.decoder := by
  unfold Framer.release
  split
  · rfl
  · split <;> rfl

/-- A release leaves a framer at most the messages it held. -/
theorem Framer.release_held_le (f : Framer) (id : Nat) :
    (f.release id).1.held.length ≤ f.held.length := by
  have hsplit := congrArg List.length (Framer.held_split f)
  unfold Framer.release
  split
  · next m rest hd =>
      rw [hd] at hsplit
      simp only [List.length_append, List.length_cons] at hsplit
      simp only
      omega
  · split <;> simp

/-- A run of a connection's framer from `f`, for the connection `id`: each `some chunk` a read of
`chunk`, each `none` a release; the framer after them, and the events the releases gave, in
order. -/
def Framer.run (id : Nat) : Framer → List (Option (List UInt8)) → Framer × List Event
  | f, [] => (f, [])
  | f, some chunk :: ops => Framer.run id (f.take chunk) ops
  | f, none :: ops =>
    ((Framer.run id (f.release id).1 ops).1,
      (f.release id).2 ++ (Framer.run id (f.release id).1 ops).2)

/-- What the releases of a run from `f` give, then what the framer after it holds: what `f` held,
then the messages the run's reads decode from `f`'s decoder, as `.msg` events, then `.malformed`
when that decoder fails, unless `f` has released it already. -/
theorem Framer.run_pending (id : Nat) (f : Framer) (ops : List (Option (List UInt8))) :
    (Framer.run id f ops).2 ++ (Framer.run id f ops).1.pending id =
      f.held.map (.msg id) ++
        (Wire.feedAll wire.feed f.decoder (ops.filterMap (·))).2.map (.msg id) ++
        if (Wire.feedAll wire.feed f.decoder (ops.filterMap (·))).1.errored && !f.told then
          [.malformed id]
        else [] := by
  induction ops generalizing f with
  | nil => simp [Framer.run, Framer.pending, Wire.feedAll]
  | cons op ops ih =>
    cases op with
    | some chunk =>
      simp only [Framer.run]
      rw [ih]
      simp [Framer.take, Wire.feedAll, List.append_assoc]
    | none =>
      simp only [Framer.run, List.filterMap_cons_none]
      rw [List.append_assoc, ih, Framer.release_decoder]
      have hrel := Framer.release_pending f id
      unfold Framer.pending at hrel
      rw [Framer.release_decoder] at hrel
      by_cases he : f.decoder.errored
      · have hnil : ∀ cs, Wire.feedAll wire.feed f.decoder cs = (f.decoder, []) := by
          intro cs
          induction cs with
          | nil => rfl
          | cons c cs ihc =>
            simp only [Wire.feedAll]
            rw [show wire.feed f.decoder c = (f.decoder, []) from
                Wire.Decoder.feed_errored f.decoder c he,
              ihc]
            rfl
        rw [hnil]
        simpa [List.append_assoc] using hrel
      · have htold : (f.release id).1.told = f.told := by
          unfold Framer.release
          split
          · rfl
          · split
            · next h => simp [he] at h
            · rfl
        have hrel' :
          (f.release id).2 ++ (f.release id).1.held.map (.msg id) = f.held.map (.msg id) := by
          simpa [he] using hrel
        rw [htold]
        simp only [← List.append_assoc]
        rw [hrel']

/-- **The releases give the decoded stream**: over any run of reads and releases of a new
framer, what the releases gave, then what the framer still holds, is the messages linger's codec
decodes from every byte the reads took, in order, each a `.msg` from the connection, then
`.malformed` when those bytes do not decode: no message is lost or comes twice, and `.malformed`
comes last. The bytes alone decide it, as one feed of them all (`Wire.Decoder.feedAll_flatten`),
so how the operating system splits them into reads changes when events come, never which. -/
theorem Framer.run_stream (id : Nat) (ops : List (Option (List UInt8))) :
    (Framer.run id {} ops).2 ++ (Framer.run id {} ops).1.pending id =
      (wire.feed {} (ops.filterMap (·)).flatten).2.map (.msg id) ++
        if (wire.feed {} (ops.filterMap (·)).flatten).1.errored then [.malformed id] else [] := by
  have h := Framer.run_pending id {} ops
  have hf :
    Wire.feedAll wire.feed ({} : Wire.Decoder) (ops.filterMap (·)) =
      wire.feed {} (ops.filterMap (·)).flatten :=
    (Wire.feedAll_feed _ _).trans (Wire.Decoder.feedAll_flatten _ _ (by simp))
  rw [hf] at h
  simp only [List.map_nil, List.nil_append, Bool.not_false, Bool.and_true] at h
  exact h

/-! ## What a framer keeps

A framer that read a stream and released `n` events is the one a new framer is once it read the
stream and released them: its decoder is the one that read the stream, it holds the messages
after the first `n`, and it told the stream's failure once the releases gave more events than the
stream's messages (`Framer.Read`). So a run leaves the framer a new one leaves that read only the
bytes past the frames whose events the releases gave (`Framer.run_after`). -/

/-- A new framer's decoder reads nothing of no bytes. -/
theorem Wire.Decoder.feed_start_nil :
    Wire.Decoder.feed {} [] = ({ buf := [], errored := false }, []) := by
  simpa [Wire.decode] using Wire.decode_encode_stream [] (by simp)

/-- A framer is one that read the stream `B` and released `n` events: its decoder is a new one
that read `B`, it holds the messages that decoder read after the first `n`, it told the stream's
failure exactly when the releases gave more events than those messages, at most one more, and
only once that decoder failed. -/
structure Framer.Read (f : Framer) (B : List UInt8) (n : Nat) : Prop where
  /-- Its decoder is a new one that read `B`. -/
  decoder : f.decoder = (Wire.Decoder.feed {} B).1
  /-- It holds the messages read after the first `n`. -/
  held : f.held = (Wire.Decoder.feed {} B).2.drop n
  /-- It told the failure exactly when the releases gave more events than messages. -/
  told : f.told = decide ((Wire.Decoder.feed {} B).2.length < n)
  /-- The releases gave at most one event more than the messages. -/
  le : n ≤ (Wire.Decoder.feed {} B).2.length + 1
  /-- They gave one more only once the decoder failed. -/
  errs : (Wire.Decoder.feed {} B).2.length < n → (Wire.Decoder.feed {} B).1.errored = true

/-- A new framer read nothing and released nothing. -/
theorem Framer.Read.start : Framer.Read {} [] 0 where
  decoder := by rw [Wire.Decoder.feed_start_nil]
  held := by
    rw [Wire.Decoder.feed_start_nil]; rfl
  told := by
    rw [Wire.Decoder.feed_start_nil]; rfl
  le := by
    rw [Wire.Decoder.feed_start_nil]; simp
  errs := by
    rw [Wire.Decoder.feed_start_nil]; simp

/-- A framer that read `B` reads on through a read's bytes as one that read them after `B`. -/
theorem Framer.Read.take {f : Framer} {B : List UInt8} {n : Nat} (h : Framer.Read f B n)
    (chunk : List UInt8) : Framer.Read (f.take chunk) (B ++ chunk) n := by
  have split := Wire.Decoder.feed_append {} B chunk
  have dec : (f.take chunk).decoder = (Wire.Decoder.feed f.decoder chunk).1 := rfl
  have hel : (f.take chunk).held = f.held ++ (Wire.Decoder.feed f.decoder chunk).2 := rfl
  have tol : (f.take chunk).told = f.told := rfl
  rw [h.decoder] at dec hel
  by_cases past : (Wire.Decoder.feed {} B).2.length < n
  · have stuck :
      Wire.Decoder.feed (Wire.Decoder.feed {} B).1 chunk = ((Wire.Decoder.feed {} B).1, []) :=
      Wire.Decoder.feed_errored _ _ (h.errs past)
    rw [stuck] at split dec hel
    exact
      { decoder := by rw [dec, split]
        held := by
          rw [hel, split, h.held]; simp
        told := by
          rw [tol, h.told, split]; simp
        le := by
          have := h.le; rw [split]; simp; omega
        errs := fun _ => by
          rw [split]; simpa using h.errs past }
  · have le' : n ≤ (Wire.Decoder.feed {} B).2.length := by omega
    exact
      { decoder := by rw [dec, split]
        held := by rw [hel, split, h.held, List.drop_append_of_le_length le']
        told := by
          rw [tol, h.told, split]
          simp only [List.length_append, decide_eq_decide]
          omega
        le := by
          rw [split]; simp only [List.length_append]; omega
        errs := fun over => by
          rw [split] at over; simp only [List.length_append] at over; omega }

/-- A framer that read `B` and released `n` events, released once more, released `n` and the
events that release gave. -/
theorem Framer.Read.release {f : Framer} {B : List UInt8} {n : Nat} (h : Framer.Read f B n)
    (id : Nat) : Framer.Read (f.release id).1 B (n + (f.release id).2.length) := by
  have hsplit := Framer.held_split f
  have hlen : f.held.length = (Wire.Decoder.feed {} B).2.length - n := by
    rw [h.held, List.length_drop]
  unfold Framer.release
  split
  · next m rest hd =>
      rw [hd] at hsplit
      have nonempty : f.held ≠ [] := by
        rw [← hsplit]; simp
      have short : n < (Wire.Decoder.feed {} B).2.length := by
        rcases Nat.lt_or_ge n (Wire.Decoder.feed {} B).2.length with lt | ge
        · exact lt
        · exact
            absurd
              (by
                rw [h.held]; exact List.drop_eq_nil_of_le ge)
              nonempty
      have count := congrArg List.length hsplit
      simp only [List.length_append, List.length_cons] at count
      exact
        { decoder := h.decoder
          held := by
            show rest = _
            have drop : f.held.drop ((f.held.takeWhile (·.isInput)).length + 1) = rest := by
              conv =>
                lhs; arg 2; rw [← hsplit]
              simp
            simp only [List.length_map, List.length_append, List.length_cons, List.length_nil]
            rw [← List.drop_drop, ← h.held, drop]
          told := by
            show f.told = _
            rw [h.told]
            simp only [List.length_map, List.length_append, List.length_cons, List.length_nil,
              decide_eq_decide]
            omega
          le := by
            simp only [List.length_map, List.length_append, List.length_cons, List.length_nil]
            omega
          errs := fun over => by
            simp only [List.length_map, List.length_append, List.length_cons,
              List.length_nil] at over
            omega }
  · next hd =>
      split
      · next fails =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at fails
          have le' : n ≤ (Wire.Decoder.feed {} B).2.length := by
            have := h.told
            rw [fails.2] at this
            simp only [false_eq_decide_iff, Nat.not_lt] at this
            exact this
          exact
            { decoder := h.decoder
              held := by
                show [] = _
                simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
                rw [List.drop_eq_nil_of_le]
                omega
              told := by
                show true = _
                simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
                simp only [true_eq_decide_iff]
                omega
              le := by
                simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
                omega
              errs := fun _ => by
                rw [← h.decoder]; exact fails.1 }
      · next quiet =>
          by_cases told : f.told = true
          · have past : (Wire.Decoder.feed {} B).2.length < n := by
              have := h.told
              rw [told] at this
              simpa using this
            have empty : f.held = [] := by
              rw [h.held]; exact List.drop_eq_nil_of_le (by omega)
            exact
              { decoder := h.decoder
                held := by
                  show [] = _
                  simp only [List.length_map, empty, List.length_nil, Nat.add_zero]
                  rw [← empty, h.held]
                told := by
                  show f.told = _
                  simp only [List.length_map, empty, List.length_nil, Nat.add_zero]
                  exact h.told
                le := by
                  simp only [List.length_map, empty, List.length_nil, Nat.add_zero]; exact h.le
                errs := by
                  simp only [List.length_map, empty, List.length_nil, Nat.add_zero]
                  exact h.errs }
          · have told' : f.told = false := by simpa using told
            have le' : n ≤ (Wire.Decoder.feed {} B).2.length := by
              have := h.told
              rw [told'] at this
              simp only [false_eq_decide_iff, Nat.not_lt] at this
              exact this
            exact
              { decoder := h.decoder
                held := by
                  show [] = _
                  simp only [List.length_map]
                  rw [List.drop_eq_nil_of_le]
                  omega
                told := by
                  show f.told = _
                  rw [told']
                  simp only [List.length_map, false_eq_decide_iff, Nat.not_lt]
                  omega
                le := by
                  simp only [List.length_map]; omega
                errs := fun over => by
                  simp only [List.length_map] at over; omega }

/-- A run from a framer that read `B` and released `n` events leaves one that read `B` and the
run's reads, and released `n` and the run's events. -/
theorem Framer.Read.run (id : Nat) (ops : List (Option (List UInt8))) :
    ∀ (f : Framer) (B : List UInt8) (n : Nat),
      Framer.Read f B n →
        Framer.Read (Framer.run id f ops).1 (B ++ (ops.filterMap (·)).flatten)
          (n + (Framer.run id f ops).2.length) := by
  induction ops with
  | nil =>
    intro f B n h; simpa [Framer.run] using h
  | cons op ops ih =>
    intro f B n h
    cases op with
    | some chunk =>
      have := ih (f.take chunk) (B ++ chunk) n (h.take chunk)
      simpa [Framer.run, List.append_assoc] using this
    | none =>
      have := ih (f.release id).1 B (n + (f.release id).2.length) (h.release id)
      simpa [Framer.run, Nat.add_assoc] using this

/-- **A framer keeps nothing of a frame whose event it gave**: a run of a new framer leaves the
framer a new one leaves that read only the bytes past the frames whose events the run's releases
gave (`Wire.after`), then released `.malformed` when they gave it. -/
theorem Framer.run_after (id : Nat) (ops : List (Option (List UInt8))) :
    (Framer.run id {} ops).1 =
      (Framer.run id {}
          (some (Wire.after (Framer.run id {} ops).2.length (ops.filterMap (·)).flatten) ::
            if
                (Wire.frames (ops.filterMap (·)).flatten).1.length <
                  (Framer.run id {} ops).2.length then
              [none]
            else [])).1 := by
  have c := Framer.Read.run id ops {} [] 0 Framer.Read.start
  simp only [List.nil_append, Nat.zero_add] at c
  generalize (ops.filterMap (·)).flatten = B at c ⊢
  generalize (Framer.run id {} ops).1 = f at c ⊢
  generalize (Framer.run id {} ops).2.length = n at c ⊢
  rw [← Wire.feed_count]
  have fed := Wire.feed_after n B
  obtain ⟨decoder, held, told⟩ := f
  obtain ⟨hd, hh, ht, -, he⟩ := c
  simp only at hd hh ht he
  subst hd hh ht
  by_cases past : (Wire.Decoder.feed {} B).2.length < n
  · rw [ite_eq_left past]
    have empty : (Wire.Decoder.feed {} B).2.drop n = [] := List.drop_eq_nil_of_le (by omega)
    simp only [Framer.run, Framer.take, wire_feed, fed, List.nil_append, empty, Framer.release,
      List.dropWhile_nil, he past, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true past]
  · rw [ite_eq_right past]
    simp only [Framer.run, Framer.take, wire_feed, fed, List.nil_append, decide_eq_false past]

/-- A run from `f` that reads only while the framer holds nothing, each read at most `n` bytes, as
the daemon reads a connection, at most 65,536 bytes a read. -/
def Framer.Paced (id n : Nat) : Framer → List (Option (List UInt8)) → Prop
  | _, [] => True
  | f, some chunk :: ops =>
    f.holds = false ∧ chunk.length ≤ n ∧ Framer.Paced id n (f.take chunk) ops
  | f, none :: ops => Framer.Paced id n (f.release id).1 ops

/-- Over a paced run from a framer whose buffer is quiet and that holds at most one read's
messages, the framer holds at most one read's messages after it. -/
theorem Framer.paced_held_le_of (id n : Nat) (ops : List (Option (List UInt8))) :
    ∀ f : Framer,
      Wire.takeFrames f.decoder.buf = (f.decoder.buf, false, []) →
        f.held.length * 5 ≤ n + 4 →
        Framer.Paced id n f ops → (Framer.run id f ops).1.held.length * 5 ≤ n + 4 := by
  induction ops with
  | nil =>
    intro f _ hf _; exact hf
  | cons op ops ih =>
    intro f hq hf paced
    cases op with
    | some chunk =>
      obtain ⟨hold, hn, paced⟩ := paced
      have hempty : f.held = [] := by
        simp only [Framer.holds, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hold
        exact hold.1
      apply ih (f.take chunk) _ _ paced
      · exact Wire.Decoder.feed_quiet f.decoder chunk hq
      · have := Wire.Decoder.feed_quiet_msgs_le f.decoder chunk hq
        simp only [Framer.take, hempty, List.nil_append, wire_feed]
        omega
    | none =>
      apply ih (f.release id).1 _ _ paced
      · rw [Framer.release_decoder]
        exact hq
      · have := Framer.release_held_le f id
        have : (f.release id).1.held.length * 5 ≤ f.held.length * 5 := Nat.mul_le_mul_right 5 this
        omega

/-- **A framer holds at most one read's messages**: over any run from a new framer that reads only
while it holds nothing, each read at most `n` bytes, the framer never holds more than a fifth of
`n` bytes in messages, and one more, since the smallest frame is its five-byte header and the
first a read completes may begin in the bytes the decoder held: at the daemon's 65,536 bytes a
read, 13,108 messages. -/
theorem Framer.paced_held_le (id n : Nat) (ops : List (Option (List UInt8)))
    (paced : Framer.Paced id n {} ops) : (Framer.run id {} ops).1.held.length * 5 ≤ n + 4 :=
  Framer.paced_held_le_of id n ops {} (by simp) (by simp) paced

/-- A framer holds as events the messages it holds, and `.malformed` once. -/
theorem Framer.pending_length_le (f : Framer) (id : Nat) :
    (f.pending id).length ≤ f.held.length + 1 := by
  unfold Framer.pending
  split <;> simp

/-! ## The session's ending -/

/-- A message of the connection `id` is a fence exactly when it is `info`. -/
theorem Event.fenceOf_msg (id : Nat) (m : Wire.Msg) :
    Event.fenceOf id (.msg id m) = (m == .info) := by cases m <;> simp [Event.fenceOf]

/-- The fences ahead of the messages `l`, as events of the connection `id`, then events whose
first is no fence: the `info`s before the first message of another kind. -/
theorem takeWhile_fences (id : Nat) (l : List Wire.Msg) (T : List Event)
    (hT : T.takeWhile (Event.fenceOf id) = []) :
    (l.map (Event.msg id) ++ T).takeWhile (Event.fenceOf id) =
      (l.takeWhile (· == .info)).map (Event.msg id) := by
  induction l with
  | nil => simpa using hT
  | cons m l
    ih =>
    simp only [List.map_cons, List.cons_append, List.takeWhile_cons, Event.fenceOf_msg]
    split <;> simp [ih]

/-- **The ending releases exactly the leading fences**: what a framer's ending gives, of the reads
its connection's socket would give, is the `info`s ahead of every other event it holds once it
took the first of them, so that a fence behind input the session did not step, or behind any
other request, goes unanswered. -/
theorem Framer.fences_takeWhile (f : Framer) (id : Nat) (reads : List (List UInt8)) :
    (f.fences id reads).2 =
      ((f.take (reads.headD [])).pending id).takeWhile (Event.fenceOf id) := by
  unfold Framer.fences Framer.pending
  rw [takeWhile_fences]
  split <;> rfl

/-- What the ending releases, then what the framer it leaves holds, is what the framer held once it
took the first of the reads. -/
theorem Framer.fences_pending (f : Framer) (id : Nat) (reads : List (List UInt8)) :
    (f.fences id reads).2 ++ (f.fences id reads).1.pending id =
      (f.take (reads.headD [])).pending id := by
  unfold Framer.fences Framer.pending
  simp only [← List.append_assoc, ← List.map_append, List.takeWhile_append_dropWhile]

/-- A run keeps a quiet buffer quiet. -/
theorem Framer.run_quiet (id : Nat) (ops : List (Option (List UInt8))) :
    ∀ f : Framer,
      Wire.takeFrames f.decoder.buf = (f.decoder.buf, false, []) →
        Wire.takeFrames (Framer.run id f ops).1.decoder.buf =
          ((Framer.run id f ops).1.decoder.buf, false, []) := by
  induction ops with
  | nil =>
    intro f hq; exact hq
  | cons op ops ih =>
    intro f hq
    cases op with
    | some chunk => exact ih _ (Wire.Decoder.feed_quiet f.decoder chunk hq)
    | none =>
      apply ih (f.release id).1
      rw [Framer.release_decoder]
      exact hq

/-- **The ending is bounded by one more read**: over a paced run from a new framer, then the
ending with a first read of at most `n` bytes, the fences it releases are at most what the framer
held, a fifth of `n` bytes in messages and one more, and what the one more read completes, as
many: a client that keeps writing gets one read's answers more, however much it wrote. -/
theorem Framer.paced_fences_le (id n : Nat) (ops : List (Option (List UInt8)))
    (reads : List (List UInt8)) (paced : Framer.Paced id n {} ops)
    (hread : (reads.headD []).length ≤ n) :
    ((Framer.run id {} ops).1.fences id reads).2.length * 5 ≤ 2 * n + 8 := by
  have held := Framer.paced_held_le id n ops paced
  have hq := Framer.run_quiet id ops {} (by simp)
  have hfeed := Wire.Decoder.feed_quiet_msgs_le (Framer.run id {} ops).1.decoder (reads.headD []) hq
  have hle :
    ((Framer.run id {} ops).1.fences id reads).2.length ≤
      (Framer.run id {} ops).1.held.length +
        ((Framer.run id {} ops).1.decoder.feed (reads.headD [])).2.length := by
    unfold Framer.fences
    simp only [List.length_map]
    refine Nat.le_trans (List.takeWhile_sublist _).length_le ?_
    simp [Framer.take, wire_feed]
  omega

/-! ## linger's framing

`framer` bundles a connection's framer's parts: each of its fields is the part this module proves
things of, and its runs are the framer's (`framer_run`, `framer_paced`). -/

/-- linger's framing holds a `Framer`. -/
theorem framer_F : framer.F = Framer := rfl

/-- linger's framing starts a connection's framer new. -/
@[simp]
theorem framer_start : framer.start = ({} : Framer) := rfl

/-- linger's framing takes a read's bytes as `Framer.take` does. -/
@[simp]
theorem framer_take : framer.take = Framer.take := rfl

/-- linger's framing releases as `Framer.release` does. -/
@[simp]
theorem framer_release : framer.release = Framer.release := rfl

/-- linger's framing holds what `Framer.pending` lists. -/
@[simp]
theorem framer_pending : framer.pending = Framer.pending := rfl

/-- linger's framing says that it holds an event as `Framer.holds` does. -/
@[simp]
theorem framer_holds : framer.holds = Framer.holds := rfl

/-- linger's framing gives the session's ending its fences as `Framer.fences` does. -/
@[simp]
theorem framer_fences : framer.fences = Framer.fences := rfl

/-- A run of linger's framing is the framer's. -/
theorem framer_run (id : Nat) (f : framer.F) (ops : List (Option (List UInt8))) :
    framer.run id f ops = Framer.run id f ops := by
  induction ops generalizing f with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | some chunk => exact ih _
    | none =>
      simp only [Framing.run, Framer.run, framer_release, ih]
      rfl

/-- A paced run of linger's framing is the framer's. -/
theorem framer_paced (id n : Nat) (f : framer.F) (ops : List (Option (List UInt8))) :
    framer.Paced id n f ops ↔ Framer.Paced id n f ops := by
  induction ops generalizing f with
  | nil => exact Iff.rfl
  | cons op ops ih =>
    cases op with
    | some chunk => exact and_congr Iff.rfl (and_congr Iff.rfl (ih _))
    | none => exact ih _

/-- **The session hears a connection's messages as its bytes carry them, a request a round**, of
linger's framing and codec: the framer's releases are the decoded stream (`Framer.run_stream`) and
leave the framer that read only the bytes past the frames whose events they gave
(`Framer.run_after`), each input and at most one other event (`Framer.release_shape`), the first
events it holds (`Framer.release_pending`), one while it holds one (`Framer.holds_iff`,
`Framer.release_ne_nil`), and a paced run leaves it at most one read's messages
(`Framer.paced_held_le`) and `.malformed` once; the session's ending releases exactly the fences
ahead of every other event it holds after one more read (`Framer.fences_takeWhile`,
`Framer.fences_pending`), at most one read's answers more (`Framer.paced_fences_le`). -/
theorem framing_exact_holds : FramingExact framer wire := by
  refine
    ⟨fun id ops => ?_, fun f id => Framer.release_shape f id, fun f id =>
      Framer.release_pending f id, fun f id => Framer.holds_iff f id, fun f id h =>
      Framer.release_ne_nil f id h, fun id n ops paced => ?_, fun f id reads =>
      Framer.fences_takeWhile f id reads, fun f id reads => Framer.fences_pending f id reads,
      fun id n ops reads paced hread => ?_⟩
  · simp only [framer_run]
    exact ⟨Framer.run_stream id ops, Framer.run_after id ops⟩
  · rw [framer_paced] at paced
    rw [framer_run]
    have held := Framer.paced_held_le id n ops paced
    have := Framer.pending_length_le (Framer.run id {} ops).1 id
    show (Framer.pending (Framer.run id {} ops).1 id).length * 5 ≤ n + 9
    omega
  · rw [framer_paced] at paced
    rw [framer_run]
    exact Framer.paced_fences_le id n ops reads paced hread

/-- A framing whose release gives its request ahead of the input before it gives, of a framer that
holds an input and then `info`, the `info` first, not what the framer held in order. -/
theorem framing_exact_rejects_reordered_holds : ¬FramingExact (Framing.reordered framer) wire := by
  intro h
  have := h.2.2.1 ({ held := [.input [0], .info] } : Framer) 0
  simp [Framing.reordered, Framer.release, Framer.pending, Wire.Msg.isInput] at this

/-- A framing that starts again after each release gives, of a framer that holds two `info`
requests, the first and then nothing, the second lost. -/
theorem framing_exact_rejects_forgetful_holds : ¬FramingExact (Framing.forgetful framer) wire := by
  intro h
  have := h.2.2.1 ({ held := [.info, .info] } : Framer) 0
  simp [Framing.forgetful, Framer.release, Framer.pending, Wire.Msg.isInput] at this

/-- A framing whose release gives what two would gives, of a framer that holds two `info` requests,
both in one release, which is no input and at most one other event. -/
theorem framing_exact_rejects_batched_holds : ¬FramingExact (Framing.batched framer) wire := by
  intro h
  obtain ⟨typed, last, shape⟩ := h.2.1 ({ held := [.info, .info] } : Framer) 0
  simp only [Framing.batched, framer_release, Framer.release, Wire.Msg.isInput] at shape
  cases typed with
  | nil => cases last <;> simp at shape
  | cons b bs => simp at shape

/-- A framing that never says that it holds an event says so of a framer that holds `info`. -/
theorem framing_exact_rejects_quiet_holds : ¬FramingExact (Framing.quiet framer) wire := by
  intro h
  have := h.2.2.2.1 ({ held := [.info] } : Framer) 0
  simp [Framing.quiet, Framer.pending] at this

/-- A framing whose release gives nothing gives nothing of a framer that holds `info`. -/
theorem framing_exact_rejects_stalled_holds : ¬FramingExact (Framing.stalled framer) wire := by
  intro h
  have := h.2.2.2.2.1 ({ held := [.info] } : Framer) 0
  simp [Framing.stalled, Framer.holds] at this

/-- A framing that takes nothing of a read's bytes holds nothing once a read brought an `info`
request, which the codec reads from its bytes. -/
theorem framing_exact_rejects_unread_holds : ¬FramingExact (Framing.unread framer) wire := by
  intro h
  have hd :
    Wire.Decoder.feed {} (Wire.encode .info) = ({ buf := [], errored := false }, [.info]) := by
    simpa [Wire.decode] using
      Wire.decode_encode_stream [.info] (by simp [Wire.fits_wf .info trivial])
  have := (h.1 0 [some (Wire.encode .info)]).1
  simp [Framing.run, Framing.unread, Framer.pending, hd] at this

/-- A framing whose ending takes every read the socket would give answers, of a new framer whose
socket would give an empty read and then two reads of one `info` request each, both, past the bound
of the one read the ending takes. -/
theorem framing_exact_rejects_greedy_holds : ¬FramingExact (Framing.greedy framer) wire := by
  intro h
  have hd2 :
    Wire.Decoder.feed {} (Wire.encode .info ++ Wire.encode .info) =
      ({ buf := [], errored := false }, [.info, .info]) := by
    simpa [Wire.decode] using
      Wire.decode_encode_stream [.info, .info] (by simp [Wire.fits_wf .info trivial])
  have := h.2.2.2.2.2.2.2.2 0 0 [] [[], Wire.encode .info, Wire.encode .info] trivial (by simp)
  simp [Framing.greedy, Framing.run, Framer.fences, Framer.take, hd2] at this

/-- A framing whose ending releases as a round does gives, of a framer that holds input and then
`info`, both, the input the session did not step and the fence behind it. -/
theorem framing_exact_rejects_hasty_holds : ¬FramingExact (Framing.hasty framer) wire := by
  intro h
  have := h.2.2.2.2.2.2.1 ({ held := [.input [0], .info] } : Framer) 0 []
  simp [Framing.hasty, Framer.release, Framer.take, Framer.pending, Wire.Msg.isInput,
    Wire.Decoder.feed_start_nil, Event.fenceOf] at this

/-- A framing whose ending answers no fence drops, of a new framer whose socket would give one
`info` request, the request its one read took. -/
theorem framing_exact_rejects_deaf_holds : ¬FramingExact (Framing.deaf framer) wire := by
  intro h
  have hd1 :
    Wire.Decoder.feed {} (Wire.encode .info) = ({ buf := [], errored := false }, [.info]) := by
    simpa [Wire.decode] using
      Wire.decode_encode_stream [.info] (by simp [Wire.fits_wf .info trivial])
  have := h.2.2.2.2.2.2.2.1 ({} : Framer) 0 [Wire.encode .info]
  simp [Framing.deaf, Framer.take, Framer.pending, hd1] at this

/-- A framing that keeps every byte its connection sent keeps, once it released the `info` request
of a read of that request's frame alone, the frame's bytes, which a new framing that read only the
bytes past that frame does not hold. -/
theorem framing_exact_rejects_hoarding_holds : ¬FramingExact (Framing.hoarding framer) wire := by
  intro h
  have hd :
    Wire.Decoder.feed {} (Wire.encode .info) = ({ buf := [], errored := false }, [.info]) := by
    simpa [Wire.decode] using
      Wire.decode_encode_stream [.info] (by simp [Wire.fits_wf .info trivial])
  have whole : Wire.frames (Wire.encode .info) = ([Wire.encode .info], []) := by
    simpa [Wire.frames_short [] (by simp)] using
      Wire.frames_encode .info (Wire.fits_wf .info trivial) []
  have := congrArg Prod.snd (h.1 0 [some (Wire.encode .info), none]).2
  simp [Framing.run, Framing.hoarding, Framer.take, Framer.release, Wire.Msg.isInput, hd, whole,
    Wire.after] at this
  simp [Wire.encode] at this

end Linger.Session
