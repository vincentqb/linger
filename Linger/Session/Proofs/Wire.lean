module

public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
import all Linger.Session.CoreCode.Wire

namespace Linger.Session.Wire

@[simp]
theorem writeU32_length (n : UInt32) : (writeU32 n).length = 4 := by simp [writeU32]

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

theorem decodeMsg_unknown (t : UInt8) (p : List UInt8) (h : knownTag t = false ∨ t = 0 ∧ p ≠ []) :
    decodeMsg t p = .unknown t p := by
  rcases h with h | ⟨rfl, bytes⟩
  · fun_cases decodeMsg t p <;>
      first
      | rfl
      | (exfalso; subst_vars; revert h; decide)
  · simp [decodeMsg, bytes]

@[simp]
theorem readMode_modeByte (m : Mode) : readMode (modeByte m) = some m := by cases m <;> decide

@[simp]
theorem decodeAttach_payload (m : Mode) (cols rows : UInt32) :
    decodeAttach (modeByte m :: (writeU32 cols ++ writeU32 rows)) = .attach m cols rows := by
  simp [decodeAttach, List.drop_append_of_le_length]

theorem decodeAttach_unknown (p : List UInt8) (h : p.head?.bind readMode = none) :
    decodeAttach p = .unknown 18 p := by simp [decodeAttach, h]

@[simp]
theorem readFlag_flagByte (b : Bool) (rest : List UInt8) : readFlag (flagByte b :: rest) = b := by
  cases b <;> rfl

@[simp]
theorem readOutcome_outcomeBytes (o : Outcome) : readOutcome (outcomeBytes o) = o := by
  cases o <;> rfl

@[simp]
theorem outcomeBytes_length (o : Outcome) : (outcomeBytes o).length = 2 := by cases o <;> rfl

theorem toUTF8_length (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := by
  have loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    (ByteArray.toList.loop bs i r).length = r.length + (bs.size - i) := by
    fun_induction ByteArray.toList.loop bs i r with simp_all <;> omega
  simpa [ByteArray.toList] using loop s.toUTF8 0 []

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

theorem decodeMissed_natBytes (entered kept : Nat) :
    decodeMissed (natBytes entered ++ natBytes kept) = .missed entered kept := by
  have h := readNat_natBytes kept []
  rw [List.append_nil] at h
  simp [decodeMissed, readNat_natBytes, h]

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

theorem decodeMsg_roundtrip (m : Msg) (hm : m.WF) : decodeMsg m.tag m.payload = m := by
  cases m with
  | unknown t p => exact decodeMsg_unknown t p hm.2
  | missed entered kept => simp [decodeMsg, Msg.tag, Msg.payload, decodeMissed_natBytes]
  | saving failed late =>
    cases failed <;> cases late <;> simp [decodeMsg, Msg.tag, Msg.payload, readFlag, flagByte]
  | _ => simp [decodeMsg, Msg.tag, Msg.payload]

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

theorem takeFrames_short (xs : List UInt8)
    (hno : ∀ t l0 l1 l2 l3 rest, xs = t :: l0 :: l1 :: l2 :: l3 :: rest → False) :
    takeFrames xs = (xs, false, []) ∧ xs.length ≤ 4 := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons => exact (hno a b c d e tail rfl).elim
  all_goals simp [takeFrames]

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

theorem takeFrames_errored_buf (bytes : List UInt8) (h : (takeFrames bytes).2.1 = true) :
    (takeFrames bytes).1 = [] := by fun_induction takeFrames bytes <;> simp_all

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

theorem Decoder.feed_errored (d : Decoder) (chunk : List UInt8) (hd : d.errored) :
    d.feed chunk = (d, []) := by simp [Decoder.feed, hd]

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

theorem Decoder.feed_buf_le (d : Decoder) (chunk : List UInt8) (hd : ¬d.errored) :
    ((d.feed chunk).1).buf.length ≤ 4 + maxPayload := by
  have h := takeFrames_buf_le (d.buf ++ chunk)
  rcases hres : takeFrames (d.buf ++ chunk) with ⟨buf, err, msgs⟩
  rw [hres] at h
  simpa [Decoder.feed, hd, hres] using h

theorem decodeMsg_payload_le (t : UInt8) (p : List UInt8) (hp : p.length ≤ maxPayload) :
    (decodeMsg t p).payload.length ≤ maxPayload := by
  have h9 : (9 : Nat) ≤ maxPayload := by simp [maxPayload]
  have attach : (decodeAttach p).payload.length ≤ maxPayload := by
    unfold decodeAttach
    split <;> simp only [Msg.payload, List.length_cons, List.length_append, writeU32_length] <;>
      omega
  have missed : (decodeMissed p).payload.length ≤ maxPayload := by
    rw [decodeMissed_payload]
    exact hp
  fun_cases decodeMsg t p <;>
    first
    | exact attach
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

theorem Decoder.feed_msgs_le (d : Decoder) (chunk : List UInt8) :
    (d.feed chunk).2.length * 5 ≤ d.buf.length + chunk.length := by
  unfold Decoder.feed
  split
  · simp
  · have h := takeFrames_msgs_le (d.buf ++ chunk)
    rcases hres : takeFrames (d.buf ++ chunk) with ⟨buf, err, msgs⟩
    rw [hres] at h
    simpa using h

theorem takeFrames_leftover_stable (bytes : List UInt8) :
    takeFrames (takeFrames bytes).1 = ((takeFrames bytes).1, false, []) := by
  fun_induction takeFrames bytes with
  | case1 => simp
  | case2 _ _ _ _ _ _ len _ payload =>
    rw [takeFrames.eq_def]
    simp_all [len, payload]
  | case3 _ _ _ _ _ _ _ _ _ _ _ _ _ heq ih => simpa [heq] using ih
  | case4 xs hno => simpa using (takeFrames_short xs hno).1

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

theorem decode_encode_chunked (ms : List Msg) (hms : ∀ m ∈ ms, m.WF) (chunks : List (List UInt8))
    (hc : chunks.flatten = ms.flatMap encode) :
    Decoder.feedAll {} chunks = ({ buf := [], errored := false }, ms) := by
  rw [Decoder.feedAll_flatten _ _ (by simp), hc]
  simpa [decode] using decode_encode_stream ms hms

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

theorem knownTag_tag_of_assigned (m : Msg) (h : ∀ t p, m ≠ .unknown t p) :
    knownTag m.tag = true := by
  cases m with
  | unknown t p => exact absurd rfl (h t p)
  | _ => rfl

theorem fits_wf (m : Msg) (h : m.Fits) : m.WF := by
  cases m with
  | unknown t p =>
    obtain ⟨short, unassigned⟩ := h
    refine ⟨short, ?_⟩
    rcases unassigned with ⟨rfl, bytes⟩ | rfl | rfl | ⟨low, high⟩ | ⟨low, high⟩ | above
    · exact .inr ⟨rfl, bytes⟩
    · exact .inl (by decide : knownTag 3 = false)
    · exact .inl (by decide : knownTag 9 = false)
    · have inside : ¬(t < 11 ∨ 13 < t) := by
        simp only [UInt8.lt_iff_toNat_lt, UInt8.reduceToNat, not_or, Nat.not_lt]
        omega
      left
      simp only [knownTag, Bool.and_eq_false_iff]
      right
      simpa using inside
    · have past : ¬t ≤ 20 := by
        simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
        omega
      have before : ¬24 ≤ t := by
        simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
        omega
      left
      simp [knownTag, past, before]
    · have high : ¬t ≤ 20 := by
        simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
        omega
      have past : ¬t ≤ 28 := by
        simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat]
        omega
      left
      simp [knownTag, high, past]
  | missed entered kept =>
    refine ⟨?_, trivial⟩
    have e := natBytes_length_le entered
    have k := natBytes_length_le kept
    simp only [Msg.Fits] at h
    simp only [Msg.payload, List.length_append]
    omega
  | output
  | infoReply
  | err
  | upgrade
  | offer => exact ⟨h, trivial⟩
  | resize
  | attach => exact ⟨by simp [Msg.payload, writeU32, maxPayload], trivial⟩
  | ended o => exact ⟨by cases o <;> simp [Msg.payload, outcomeBytes, maxPayload], trivial⟩
  | _ => exact ⟨by simp [Msg.payload, maxPayload], trivial⟩

theorem feedAll_feed (d : Decoder) (chunks : List (List UInt8)) :
    feedAll Decoder.feed d chunks = d.feedAll chunks := by
  induction chunks generalizing d with
  | nil => rfl
  | cons c cs ih => simp [feedAll, Decoder.feedAll, ih]

theorem inputChunks_flatten (bytes : List UInt8) : (inputChunks bytes).flatten = bytes := by
  induction bytes using inputChunks.induct with
  | case1 => simp [inputChunks]
  | case2 b rest ih => rw [inputChunks, List.flatten_cons, ih, List.take_append_drop]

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

theorem admits_iff (level : Option Nat) : admits level = true ↔ level = some protocol := by
  simp [admits]

theorem toList_inj {a b : ByteArray} (same : a.toList = b.toList) : a = b := by
  simp only [ByteArray.toList, toList_loop, List.reverse_nil, List.nil_append,
    List.drop_zero] at same
  exact ByteArray.ext (Array.toList_inj.mp same)

theorem text_inj {a b : String} (same : a.toUTF8.toList = b.toUTF8.toList) : a = b :=
  String.toByteArray_inj.mp (by simpa using toList_inj same)

theorem readU32_announced (l0 l1 l2 l3 : UInt8) :
    (readU32 [l0, l1, l2, l3]).toNat = announced l0 l1 l2 l3 := by
  have h0 := l0.toNat_lt
  have h1 := l1.toNat_lt
  have h2 := l2.toNat_lt
  have h3 := l3.toNat_lt
  simp only [readU32, announced, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    UInt32.toNat_ofNat']
  omega

theorem frames_short (xs : List UInt8)
    (hno : ∀ t l0 l1 l2 l3 rest, xs = t :: l0 :: l1 :: l2 :: l3 :: rest → False) :
    frames xs = ([], xs) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons => exact (hno a b c d e tail rfl).elim
  all_goals simp [frames]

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

theorem takeFrames_held (bytes : List UInt8) :
    (takeFrames (held bytes)).1 = (takeFrames bytes).1 ∧
      (takeFrames (held bytes)).2.1 = (takeFrames bytes).2.1 := by
  have h := (takeFrames_after bytes (frames bytes).1.length).1
  have e : after (frames bytes).1.length bytes = held bytes := by simp [after, held]
  rw [e] at h
  rw [h]
  exact ⟨rfl, rfl⟩

theorem feed_after (n : Nat) (bytes : List UInt8) :
    Decoder.feed {} (after n bytes) =
      ((Decoder.feed {} bytes).1, (Decoder.feed {} bytes).2.drop n) := by
  have h := (takeFrames_after bytes n).1
  simp only [Decoder.feed, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rw [h]

theorem feed_count (bytes : List UInt8) :
    (Decoder.feed {} bytes).2.length = (frames bytes).1.length := by
  have h := (takeFrames_after bytes 0).2
  simp only [Decoder.feed, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rcases hb : takeFrames bytes with ⟨b, e, ms⟩
  rw [hb] at h
  exact h

end Linger.Session.Wire

namespace Linger.Session

@[simp]
theorem wire_encode : wire.encode = Wire.encode := rfl

theorem wire_D : wire.D = Wire.Decoder := rfl

@[simp]
theorem wire_start : wire.start = ({} : Wire.Decoder) := rfl

@[simp]
theorem wire_failed : wire.failed = Wire.Decoder.errored := rfl

@[simp]
theorem wire_feed : wire.feed = Wire.Decoder.feed := rfl

@[simp]
theorem wire_admits : wire.admits = Wire.admits := rfl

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

theorem Framer.holds_iff (f : Framer) (id : Nat) : f.holds = true ↔ f.pending id ≠ [] := by
  rcases f with ⟨⟨buf, errored⟩, held, told⟩
  cases held <;> cases errored <;> cases told <;> simp [Framer.holds, Framer.pending]

theorem Framer.release_length (f : Framer) (id : Nat) : (f.release id).2.length ≤ 1 := by
  unfold Framer.release
  split
  · simp
  · split <;> simp

theorem Framer.release_pending (f : Framer) (id : Nat) :
    (f.release id).2 ++ (f.release id).1.pending id = f.pending id := by
  unfold Framer.release Framer.pending
  split
  · next m rest hd => simp [hd]
  · next hd =>
      split
      · next h =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          simp [hd, h]
      · next => simp [hd]

theorem Framer.release_ne_nil (f : Framer) (id : Nat) (h : f.holds = true) :
    (f.release id).2 ≠ [] := by
  unfold Framer.release
  split
  · simp
  · next hd =>
      split
      · simp
      · next hm => exact absurd (by simpa [Framer.holds, hd] using h) hm

theorem Framer.release_decoder (f : Framer) (id : Nat) : (f.release id).1.decoder = f.decoder := by
  unfold Framer.release
  split
  · rfl
  · split <;> rfl

theorem Framer.release_held_le (f : Framer) (id : Nat) :
    (f.release id).1.held.length ≤ f.held.length := by
  unfold Framer.release
  split
  · next m rest hd => simp [hd]
  · split <;> simp

def Framer.run (id : Nat) : Framer → List (Option (List UInt8)) → Framer × List Event
  | f, [] => (f, [])
  | f, some chunk :: ops => Framer.run id (f.take chunk) ops
  | f, none :: ops =>
    ((Framer.run id (f.release id).1 ops).1,
      (f.release id).2 ++ (Framer.run id (f.release id).1 ops).2)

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

theorem Wire.Decoder.feed_start_nil :
    Wire.Decoder.feed {} [] = ({ buf := [], errored := false }, []) := by
  simpa [Wire.decode] using Wire.decode_encode_stream [] (by simp)

structure Framer.Read (f : Framer) (B : List UInt8) (n : Nat) : Prop where
  decoder : f.decoder = (Wire.Decoder.feed {} B).1
  held : f.held = (Wire.Decoder.feed {} B).2.drop n
  told : f.told = decide ((Wire.Decoder.feed {} B).2.length < n)
  le : n ≤ (Wire.Decoder.feed {} B).2.length + 1
  errs : (Wire.Decoder.feed {} B).2.length < n → (Wire.Decoder.feed {} B).1.errored = true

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

theorem Framer.Read.release {f : Framer} {B : List UInt8} {n : Nat} (h : Framer.Read f B n)
    (id : Nat) : Framer.Read (f.release id).1 B (n + (f.release id).2.length) := by
  have hlen : f.held.length = (Wire.Decoder.feed {} B).2.length - n := by
    rw [h.held, List.length_drop]
  unfold Framer.release
  split
  · next m rest hd =>
      rw [hd, List.length_cons] at hlen
      exact
        { decoder := h.decoder
          held := by
            show rest = _
            rw [List.length_singleton, ← List.drop_drop, ← h.held, hd, List.drop_one,
              List.tail_cons]
          told := by
            show f.told = _
            rw [h.told]
            simp only [List.length_singleton, decide_eq_decide]
            omega
          le := by
            simp only [List.length_singleton]
            omega
          errs := fun over => by
            simp only [List.length_singleton] at over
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
          rw [hd, List.length_nil] at hlen
          exact
            { decoder := h.decoder
              held := by
                show f.held = _
                rw [hd, List.drop_eq_nil_of_le]
                simp only [List.length_singleton]
                omega
              told := by
                show true = _
                simp only [List.length_singleton, true_eq_decide_iff]
                omega
              le := by
                simp only [List.length_singleton]
                omega
              errs := fun _ => by
                rw [← h.decoder]; exact fails.1 }
      · exact h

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
      he past, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true past]
  · rw [ite_eq_right past]
    simp only [Framer.run, Framer.take, wire_feed, fed, List.nil_append, decide_eq_false past]

def Framer.Paced (id n : Nat) : Framer → List (Option (List UInt8)) → Prop
  | _, [] => True
  | f, some chunk :: ops =>
    f.holds = false ∧ chunk.length ≤ n ∧ Framer.Paced id n (f.take chunk) ops
  | f, none :: ops => Framer.Paced id n (f.release id).1 ops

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

theorem Framer.paced_held_le (id n : Nat) (ops : List (Option (List UInt8)))
    (paced : Framer.Paced id n {} ops) : (Framer.run id {} ops).1.held.length * 5 ≤ n + 4 :=
  Framer.paced_held_le_of id n ops {} (by simp) (by simp) paced

theorem Framer.pending_length_le (f : Framer) (id : Nat) :
    (f.pending id).length ≤ f.held.length + 1 := by
  unfold Framer.pending
  split <;> simp

theorem Event.fenceOf_msg (id : Nat) (m : Wire.Msg) :
    Event.fenceOf id (.msg id m) = (m == .info) := by cases m <;> simp [Event.fenceOf]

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

theorem Framer.fences_takeWhile (f : Framer) (id : Nat) (reads : List (List UInt8)) :
    (f.fences id reads).2 =
      ((f.take (reads.headD [])).pending id).takeWhile (Event.fenceOf id) := by
  unfold Framer.fences Framer.pending
  rw [takeWhile_fences]
  split <;> rfl

theorem Framer.fences_pending (f : Framer) (id : Nat) (reads : List (List UInt8)) :
    (f.fences id reads).2 ++ (f.fences id reads).1.pending id =
      (f.take (reads.headD [])).pending id := by
  unfold Framer.fences Framer.pending
  simp only [← List.append_assoc, ← List.map_append, List.takeWhile_append_dropWhile]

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

theorem framer_F : framer.F = Framer := rfl

@[simp]
theorem framer_start : framer.start = ({} : Framer) := rfl

@[simp]
theorem framer_take : framer.take = Framer.take := rfl

@[simp]
theorem framer_release : framer.release = Framer.release := rfl

@[simp]
theorem framer_pending : framer.pending = Framer.pending := rfl

@[simp]
theorem framer_holds : framer.holds = Framer.holds := rfl

@[simp]
theorem framer_fences : framer.fences = Framer.fences := rfl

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

theorem framer_paced (id n : Nat) (f : framer.F) (ops : List (Option (List UInt8))) :
    framer.Paced id n f ops ↔ Framer.Paced id n f ops := by
  induction ops generalizing f with
  | nil => exact Iff.rfl
  | cons op ops ih =>
    cases op with
    | some chunk => exact and_congr Iff.rfl (and_congr Iff.rfl (ih _))
    | none => exact ih _

theorem framing_exact_holds : FramingExact framer wire := by
  refine
    ⟨fun id ops => ?_, fun f id => Framer.release_length f id, fun f id =>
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

theorem framing_exact_rejects_forgetful_holds : ¬FramingExact (Framing.forgetful framer) wire := by
  intro h
  have := h.2.2.1 ({ held := [.info, .info] } : Framer) 0
  simp [Framing.forgetful, Framer.release, Framer.pending] at this

theorem framing_exact_rejects_batched_holds : ¬FramingExact (Framing.batched framer) wire := by
  intro h
  have := h.2.1 ({ held := [.info, .info] } : Framer) 0
  simp [Framing.batched, Framer.release] at this

theorem framing_exact_rejects_quiet_holds : ¬FramingExact (Framing.quiet framer) wire := by
  intro h
  have := h.2.2.2.1 ({ held := [.info] } : Framer) 0
  simp [Framing.quiet, Framer.pending] at this

theorem framing_exact_rejects_stalled_holds : ¬FramingExact (Framing.stalled framer) wire := by
  intro h
  have := h.2.2.2.2.1 ({ held := [.info] } : Framer) 0
  simp [Framing.stalled, Framer.holds] at this

theorem framing_exact_rejects_unread_holds : ¬FramingExact (Framing.unread framer) wire := by
  intro h
  have hd :
    Wire.Decoder.feed {} (Wire.encode .info) = ({ buf := [], errored := false }, [.info]) := by
    simpa [Wire.decode] using
      Wire.decode_encode_stream [.info] (by simp [Wire.fits_wf .info trivial])
  have := (h.1 0 [some (Wire.encode .info)]).1
  simp [Framing.run, Framing.unread, Framer.pending, hd] at this

theorem framing_exact_rejects_greedy_holds : ¬FramingExact (Framing.greedy framer) wire := by
  intro h
  have hd2 :
    Wire.Decoder.feed {} (Wire.encode .info ++ Wire.encode .info) =
      ({ buf := [], errored := false }, [.info, .info]) := by
    simpa [Wire.decode] using
      Wire.decode_encode_stream [.info, .info] (by simp [Wire.fits_wf .info trivial])
  have := h.2.2.2.2.2.2.2.2 0 0 [] [[], Wire.encode .info, Wire.encode .info] trivial (by simp)
  simp [Framing.greedy, Framing.run, Framer.fences, Framer.take, hd2] at this

theorem framing_exact_rejects_hasty_holds : ¬FramingExact (Framing.hasty framer) wire := by
  intro h
  have := h.2.2.2.2.2.2.1 ({ held := [.kill] } : Framer) 0 []
  simp [Framing.hasty, Framer.release, Framer.take, Framer.pending, Wire.Decoder.feed_start_nil,
    Event.fenceOf] at this

theorem framing_exact_rejects_deaf_holds : ¬FramingExact (Framing.deaf framer) wire := by
  intro h
  have hd1 :
    Wire.Decoder.feed {} (Wire.encode .info) = ({ buf := [], errored := false }, [.info]) := by
    simpa [Wire.decode] using
      Wire.decode_encode_stream [.info] (by simp [Wire.fits_wf .info trivial])
  have := h.2.2.2.2.2.2.2.1 ({} : Framer) 0 [Wire.encode .info]
  simp [Framing.deaf, Framer.take, Framer.pending, hd1] at this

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
  simp [Framing.run, Framing.hoarding, Framer.take, Framer.release, hd, whole, Wire.after] at this
  simp [Wire.encode] at this

end Linger.Session
