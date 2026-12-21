module

public import Input.CoreCode
public import Input.CoreCode.Encode
import all Input.CoreSpec
import all Input.CoreCode
import all Input.CoreCode.Encode
import all Input.Proofs

public section

/-! The encoder sends what a terminal sends: `Input.encode` is `Input.Event.bytes` for every event
under every set of modes, its keys through the spec's sequences, its pastes through one pass over
their text, and its mouse reports through each coding. The decoder reads what it sends of a run
of events, each but the last one whose bytes settle, as the keys each types, and a bracketed
paste's body holds no ESC. -/

namespace Input

private theorem withAlt_eq (mods : Mods) (bytes : List UInt8) :
    withAlt mods bytes = (if mods.alt then [0x1B] else []) ++ bytes := by
  unfold withAlt
  split <;> rfl

private theorem decimal_one : Seq.decimal 1 = [0x31] := by
  simp [Seq.decimal, Nat.toDigits_of_lt_base, Nat.toNat_digitChar_of_lt_ten]

private theorem params_one (p : Nat) : params [1, p] = [0x31, 0x3B] ++ Seq.decimal p := by
  simp [params, decimal_one]

private theorem finalKey_eq (ss3 : Bool) (mods : Mods) (final : UInt8) :
    finalKey ss3 mods final =
      if mods.param = 1 then [0x1B, if ss3 then 0x4F else 0x5B, final]
      else [0x1B, 0x5B, 0x31, 0x3B] ++ Seq.decimal mods.param ++ [final] := by
  unfold finalKey csi
  split
  · rfl
  · simp [params_one]

private theorem tildeKey_eq (mods : Mods) (n : Nat) : tildeKey mods n = Named.tilde mods n := by
  unfold tildeKey csi Named.tilde
  split <;> simp [params]

private theorem functionKey_eq (mods : Mods) (n : Fin 12) :
    functionKey mods n =
      if n.val < 4 then Named.function mods (UInt8.ofNat (0x50 + n.val))
      else Named.tilde mods ([15, 17, 18, 19, 20, 21, 23, 24].getD (n.val - 4) 0) := by
  rcases n with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, h⟩
  all_goals
    first
    | omega
    | simp [functionKey, finalKey_eq, tildeKey_eq, Named.function]

private theorem keyBytes_eq (m : Modes) (mods : Mods) (k : Named) :
    keyBytes m mods k = Named.bytes m mods k := by
  cases k <;>
    simp only [keyBytes, Named.bytes, withAlt_eq, finalKey_eq, Named.cursor, tildeKey_eq,
      functionKey_eq]

private theorem pushChar_toList (bytes : Array UInt8) (c : Char) :
    (pushChar bytes c).toList = bytes.toList ++ String.utf8EncodeChar c := by simp [pushChar]

private theorem foldl_bracketedStep (cs : List Char) (bytes : Array UInt8) :
    (cs.foldl bracketedStep bytes).toList =
      bytes.toList ++ (bracketedChars cs).flatMap String.utf8EncodeChar := by
  induction cs generalizing bytes with
  | nil => simp [bracketedChars]
  | cons c cs ih =>
    rw [List.foldl_cons, ih, bracketedStep, pushChar_toList]
    simp [bracketedChars]

private theorem utf8_cr : String.utf8EncodeChar '\r' = [0x0D] := rfl

private theorem foldl_typedStep (cs : List Char) (bytes : Array UInt8) (cr : Bool) :
    ((cs.foldl typedStep (bytes, cr)).1).toList =
      bytes.toList ++
        (typedChars (if cr = true ∧ cs.head? = some '\n' then cs.tail else cs)).flatMap
          String.utf8EncodeChar := by
  induction cs generalizing bytes cr with
  | nil => simp [typedChars]
  | cons c rest ih =>
    rw [List.foldl_cons]
    by_cases hn : c = '\n'
    · subst hn
      cases cr
      · simp only [typedStep, ite_true, Bool.false_eq_true, ite_false]
        rw [ih]
        simp [typedChars.eq_3, utf8_cr]
      · simp only [typedStep, ite_true]
        rw [ih]
        simp
    · by_cases hr : c = '\r'
      · subst hr
        simp only [typedStep, hn, ite_false, ite_true]
        rw [ih]
        cases rest with
        | nil => simp [typedChars.eq_4 '\r' [] (by simp) (by decide), printing, utf8_cr]
        | cons d rest =>
          by_cases hd : d = '\n'
          · subst hd
            simp [typedChars.eq_2, utf8_cr]
          · simp [hd, typedChars.eq_4 '\r' (d :: rest) (by simp [hd]) (by decide), printing,
              utf8_cr]
      · simp only [typedStep, hn, hr, ite_false]
        rw [ih, pushChar_toList]
        by_cases hp : printing c = true ∨ c = '\t' <;>
          simp [hp, hn, hr, typedChars.eq_4 c rest (by simp [hr]) hn]

private theorem pasted_eq (m : Modes) (text : String) : pasted m text = pasteBytes m text := by
  unfold pasted pasteBytes
  split
  · rw [Array.toList_append, String.foldl_eq_foldl_toList, foldl_bracketedStep]
  · rw [String.foldl_eq_foldl_toList, foldl_typedStep]
    simp

private theorem sgrReport_eq (release : Bool) (code x y : Nat) :
    sgrReport release code x y =
      [0x1B, 0x5B, 0x3C] ++ Seq.decimal code ++ [0x3B] ++ Seq.decimal x ++ [0x3B] ++
        Seq.decimal y ++
        [if release then 0x6D else 0x4D] := by
  simp [sgrReport, params]

private theorem mouseBytes_eq (m : Modes) (e : Mouse) : mouseBytes m e = Mouse.bytes m e := by
  unfold mouseBytes Mouse.bytes
  split
  · cases m.coding with
    | x10 =>
      simp only [show 32 + (e.column + 1) = 33 + e.column by omega,
        show 32 + (e.row + 1) = 33 + e.row by omega]
    | utf8 => rfl
    | sgr => rw [sgrReport_eq]
    | urxvt => simp [csi, params]
    | pixels =>
      cases e.pixels with
      | some p =>
        obtain ⟨x, y⟩ := p
        dsimp only
        exact sgrReport_eq _ _ _ _
      | none => rfl
  · rfl

/-- **The encoder sends what a terminal sends**: under every set of modes, `Input.encode` is
`Input.Event.bytes` for every event. -/
theorem encode_eq_bytes (m : Modes) (e : Event) : encode m e = Event.bytes m e := by
  cases e with
  | key k mods => exact keyBytes_eq m mods k
  | paste text => exact pasted_eq m text
  | mouse e => exact mouseBytes_eq m e

private theorem toNat_ofNat_valid (n : Nat) (h : n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000)) :
    (Char.ofNat n).toNat = n := by
  rw [Char.ofNat, dite_eq_left_of_eq_true (eq_true h)]
  rfl

private theorem char_lt (c : Char) : c.toNat < 0x110000 := by
  have := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar, Char.toNat_val] at this
  omega

private theorem decode_utf8 (c : Char) : decode (String.utf8EncodeChar c).toArray = some c := by
  have hb : ByteArray.mk (String.utf8EncodeChar c).toArray = [c].utf8Encode := by
    rw [List.utf8Encode_singleton, ← List.data_toByteArray]
  have hs : String.fromUTF8? [c].utf8Encode = some (String.ofList [c]) := by
    simp only [String.fromUTF8?, ByteArray.isValidUTF8_utf8Encode, ↓reduceDIte]
    rfl
  simp only [decode, hb, hs, String.toList_ofList]

private theorem utf8_one (c : Char) (h : c.toNat < 0x80) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  simp only [String.utf8EncodeChar, Char.toNat_val, show c.toNat ≤ 0x7f by omega, ↓reduceIte]

private theorem utf8_two (c : Char) (h1 : 0x80 ≤ c.toNat) (h2 : c.toNat ≤ 0x7ff) :
    String.utf8EncodeChar c =
      [UInt8.ofNat (c.toNat / 64 % 0x20 + 0xc0), UInt8.ofNat (c.toNat % 0x40 + 0x80)] := by
  simp only [String.utf8EncodeChar, Char.toNat_val, show ¬c.toNat ≤ 0x7f by omega, h2, ↓reduceIte]

private theorem utf8_three (c : Char) (h1 : 0x7ff < c.toNat) (h2 : c.toNat ≤ 0xffff) :
    String.utf8EncodeChar c =
      [UInt8.ofNat (c.toNat / 4096 % 0x10 + 0xe0), UInt8.ofNat (c.toNat / 64 % 0x40 + 0x80),
        UInt8.ofNat (c.toNat % 0x40 + 0x80)] := by
  simp only [String.utf8EncodeChar, Char.toNat_val, show ¬c.toNat ≤ 0x7f by omega,
    show ¬c.toNat ≤ 0x7ff by omega, h2, ↓reduceIte]

private theorem utf8_four (c : Char) (h1 : 0xffff < c.toNat) :
    String.utf8EncodeChar c =
      [UInt8.ofNat (c.toNat / 262144 % 0x08 + 0xf0), UInt8.ofNat (c.toNat / 4096 % 0x40 + 0x80),
        UInt8.ofNat (c.toNat / 64 % 0x40 + 0x80), UInt8.ofNat (c.toNat % 0x40 + 0x80)] := by
  simp only [String.utf8EncodeChar, Char.toNat_val, show ¬c.toNat ≤ 0x7f by omega,
    show ¬c.toNat ≤ 0x7ff by omega, show ¬c.toNat ≤ 0xffff by omega, ↓reduceIte]

private theorem utf8_wide (c : Char) (h : 0x80 ≤ c.toNat) :
    ∃ lead rest,
      String.utf8EncodeChar c = lead :: rest ∧
        0xc2 ≤ lead.toNat ∧ ∀ b ∈ rest, 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xbf := by
  have hc := char_lt c
  by_cases h2 : c.toNat ≤ 0x7ff
  · refine ⟨_, _, utf8_two c h h2, ?_, ?_⟩
    · simp only [UInt8.toNat_ofNat']
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, UInt8.toNat_ofNat']
      omega
  · by_cases h3 : c.toNat ≤ 0xffff
    · refine ⟨_, _, utf8_three c (by omega) h3, ?_, ?_⟩
      · simp only [UInt8.toNat_ofNat']
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          UInt8.toNat_ofNat']
        omega
    · refine ⟨_, _, utf8_four c (by omega), ?_, ?_⟩
      · simp only [UInt8.toNat_ofNat']
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          UInt8.toNat_ofNat']
        omega

private theorem utf8_no_escape (c : Char) (h : c.toNat ≠ 0x1B) :
    (0x1B : UInt8) ∉ String.utf8EncodeChar c := by
  intro hm
  by_cases ha : c.toNat < 0x80
  · rw [utf8_one c ha, List.mem_singleton] at hm
    have := congrArg UInt8.toNat hm
    simp only [UInt8.toNat_ofNat', UInt8.toNat_ofNat] at this
    omega
  · obtain ⟨lead, rest, he, hl, hr⟩ := utf8_wide c (by omega)
    rw [he, List.mem_cons] at hm
    rcases hm with hm | hm
    · rw [← hm] at hl
      exact absurd hl (by decide)
    · exact absurd (hr _ hm).1 (by decide)

private theorem idle_lead (p : Bool) (b : UInt8) (h : 0xc2 ≤ b.toNat ∧ b.toNat ≤ 0xf4) :
    idle p b =
      ({ paste := p,
         mode := if b.toNat ≤ 0xdf then .utf2 b else if b.toNat ≤ 0xef then .utf3 b else .utf4 b },
        none) := by
  unfold idle
  repeat'
    (first
      | rfl
      | split)
  all_goals simp_all [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt]
  all_goals omega

private theorem cont_true (b : UInt8) (h : 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xbf) :
    (0x80 ≤ b && b ≤ 0xbf) = true := by
  simp [UInt8.le_iff_toNat_le]
  omega

private theorem feed_cont (b : UInt8) (h : 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xbf) :
    feed {} b = ({}, []) := by
  have hi : idle false b = ({ paste := false }, none) := by
    unfold idle
    repeat'
      (first
        | rfl
        | split)
    all_goals simp_all [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt]
    all_goals omega
  simp [feed, step, hi, deliver]

private theorem deliver_some (p : Bool) (c : Char) :
    deliver p (some (.text c)) = if printing c then [.text c] else [] := by
  cases hp : printing c <;>
    simp [deliver, Option.filter, show printable c = printing c from rfl, hp]

private theorem run_two (p : Bool) (b1 b2 : UInt8) (h1 : 0xc2 ≤ b1.toNat ∧ b1.toNat ≤ 0xdf)
    (h2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xbf) :
    run feed { paste := p } [b1, b2] =
      ({ paste := p }, deliver p ((decode #[b1, b2]).map .text)) := by
  have l1 := idle_lead p b1 (by omega)
  simp only [show b1.toNat ≤ 0xdf from h1.2, ↓reduceIte] at l1
  simp [run, feed, step, l1, utf8Step, cont_true b2 h2, stored, deliver]

private theorem run_three (p : Bool) (b1 b2 b3 : UInt8) (h1 : 0xe0 ≤ b1.toNat ∧ b1.toNat ≤ 0xef)
    (h2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xbf) (h3 : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xbf) :
    run feed { paste := p } [b1, b2, b3] =
      ({ paste := p }, deliver p ((decode #[b1, b2, b3]).map .text)) := by
  have l1 := idle_lead p b1 (by omega)
  simp only [show ¬b1.toNat ≤ 0xdf by omega, show b1.toNat ≤ 0xef from h1.2, ↓reduceIte] at l1
  simp [run, feed, step, l1, utf8Step, cont_true b2 h2, cont_true b3 h3, stored, deliver]

private theorem run_four (p : Bool) (b1 b2 b3 b4 : UInt8) (h1 : 0xf0 ≤ b1.toNat ∧ b1.toNat ≤ 0xf4)
    (h2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xbf) (h3 : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xbf)
    (h4 : 0x80 ≤ b4.toNat ∧ b4.toNat ≤ 0xbf) :
    run feed { paste := p } [b1, b2, b3, b4] =
      ({ paste := p }, deliver p ((decode #[b1, b2, b3, b4]).map .text)) := by
  have l1 := idle_lead p b1 (by omega)
  simp only [show ¬b1.toNat ≤ 0xdf by omega, show ¬b1.toNat ≤ 0xef by omega, ↓reduceIte] at l1
  simp [run, feed, step, l1, utf8Step, cont_true b2 h2, cont_true b3 h3, cont_true b4 h4, stored,
    deliver]

private theorem run_utf8 (p : Bool) (c : Char) (h : 0x80 ≤ c.toNat) :
    run feed { paste := p } (String.utf8EncodeChar c) =
      ({ paste := p }, if printing c then [.text c] else []) := by
  have hd := decode_utf8 c
  have hc := char_lt c
  rw [← deliver_some]
  by_cases h2 : c.toNat ≤ 0x7ff
  · rw [utf8_two c h h2] at hd ⊢
    rw [run_two p _ _
        (by
          simp only [UInt8.toNat_ofNat']; omega)
        (by
          simp only [UInt8.toNat_ofNat']; omega),
      hd]
    rfl
  · by_cases h3 : c.toNat ≤ 0xffff
    · rw [utf8_three c (by omega) h3] at hd ⊢
      rw [run_three p _ _ _
          (by
            simp only [UInt8.toNat_ofNat']; omega)
          (by
            simp only [UInt8.toNat_ofNat']; omega)
          (by
            simp only [UInt8.toNat_ofNat']; omega),
        hd]
      rfl
    · rw [utf8_four c (by omega)] at hd ⊢
      rw [run_four p _ _ _ _
          (by
            simp only [UInt8.toNat_ofNat']; omega)
          (by
            simp only [UInt8.toNat_ofNat']; omega)
          (by
            simp only [UInt8.toNat_ofNat']; omega)
          (by
            simp only [UInt8.toNat_ofNat']; omega),
        hd]
      rfl

private theorem ascii_plain :
    ∀ v,
      v < 0x80 →
        v ≠ 0x1B →
        run feed {} (String.utf8EncodeChar (Char.ofNat v)) = ({}, Key.ofChar (Char.ofNat v)) := by
  decide +kernel

private theorem ascii_pasted :
    ∀ v,
      v < 0x80 →
        v ≠ 0x1B →
        run feed { paste := true } (String.utf8EncodeChar (Char.ofNat v)) =
          ({ paste := true }, if printing (Char.ofNat v) then [.text (Char.ofNat v)] else []) := by
  decide +kernel

private theorem ascii_alt :
    ∀ v,
      v < 0x80 →
        v ≠ 0x1B ∧ v ≠ 0x5B ∧ v ≠ 0x4F →
        run feed { mode := .escape } (String.utf8EncodeChar (Char.ofNat v)) = ({}, []) := by
  decide +kernel

private theorem run_char (c : Char) (h : c.toNat ≠ 0x1B) :
    run feed {} (String.utf8EncodeChar c) = ({}, Key.ofChar c) := by
  by_cases ha : c.toNat < 0x80
  · have := ascii_plain c.toNat ha h
    rwa [Char.ofNat_toNat] at this
  · rw [run_utf8 false c (by omega)]
    simp only [Key.ofChar, h, show ¬(c.toNat = 8 ∨ c.toNat = 0x7F) by omega,
      show ¬c.toNat = 9 by omega, show ¬(c.toNat = 10 ∨ c.toNat = 13) by omega,
      show ¬c.toNat < 0x20 by omega, ↓reduceIte]

private theorem run_char_pasted (c : Char) (h : c.toNat ≠ 0x1B) :
    run feed { paste := true } (String.utf8EncodeChar c) =
      ({ paste := true }, if printing c then [.text c] else []) := by
  by_cases ha : c.toNat < 0x80
  · have := ascii_pasted c.toNat ha h
    rwa [Char.ofNat_toNat] at this
  · exact run_utf8 true c (by omega)

private theorem run_conts (bs : List UInt8) (h : ∀ b ∈ bs, 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xbf) :
    run feed {} bs = ({}, []) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [run, feed_cont b (h b List.mem_cons_self),
      ih fun x hx => h x (List.mem_cons_of_mem b hx), List.append_nil]

private theorem run_alt (c : Char) (h1 : c.toNat ≠ 0x1B) (h2 : c.toNat ≠ 0x5B)
    (h3 : c.toNat ≠ 0x4F) : run feed {} (0x1B :: String.utf8EncodeChar c) = ({}, []) := by
  rw [show (0x1B :: String.utf8EncodeChar c) = [0x1B] ++ String.utf8EncodeChar c from rfl,
    run_append_quiet {} { mode := .escape } _ _ rfl]
  by_cases ha : c.toNat < 0x80
  · have := ascii_alt c.toNat ha ⟨h1, h2, h3⟩
    rwa [Char.ofNat_toNat] at this
  · obtain ⟨lead, rest, he, hl, hr⟩ := utf8_wide c (by omega)
    have n1 : lead ≠ 0x1b := fun e => absurd (e ▸ hl) (by decide)
    have n2 : lead ≠ 0x5b := fun e => absurd (e ▸ hl) (by decide)
    have n3 : lead ≠ 0x4f := fun e => absurd (e ▸ hl) (by decide)
    have hf : feed { mode := .escape } lead = ({}, []) := by simp [feed, step, deliver]
    rw [he, show lead :: rest = [lead] ++ rest from rfl,
      run_append_quiet _ {} _ _ (by simp only [run, hf, List.append_nil]), run_conts rest hr]

private def settlesB (bytes : List UInt8) : Bool :=
  !([0x1B] : List UInt8).isSuffixOf bytes && !([0x1B, 0x5B] : List UInt8).isSuffixOf bytes &&
    !([0x1B, 0x4F] : List UInt8).isSuffixOf bytes &&
    match bytes with
    | [0x1B, 0x5B, 0x4D, _, c, r] => !(0xC2 ≤ c && c ≤ 0xDF || 0xC2 ≤ r && r ≤ 0xDF)
    | _ => true

private theorem settles_eq (m : Modes) (e : Event) :
    Event.settles m e = settlesB (Event.bytes m e) := rfl

private def Good (bytes : List UInt8) (keys : List Key) : Prop :=
  readBack feed flush bytes = ({}, keys) ∧ (settlesB bytes = true → run feed {} bytes = ({}, keys))

private theorem good_run {bytes : List UInt8} {keys : List Key}
    (h : run feed {} bytes = ({}, keys)) : Good bytes keys :=
  ⟨by simp only [readBack, h, flush_idle, List.append_nil], fun _ => h⟩

private theorem good_wait {bytes : List UInt8} {keys : List Key}
    (h : readBack feed flush bytes = ({}, keys)) (hs : settlesB bytes = false) : Good bytes keys :=
  ⟨h, fun h' => absurd (hs.symm.trans h') Bool.false_ne_true⟩

private theorem decimal_digit (n : Nat) (h : n < 10) : Seq.decimal n = [UInt8.ofNat (48 + n)] := by
  simp [Seq.decimal, Nat.toDigits_of_lt_base h, Nat.toNat_digitChar_of_lt_ten h]

private theorem decimal_digits (n : Nat) (h1 : 10 ≤ n) (h2 : n < 100) :
    Seq.decimal n = [UInt8.ofNat (48 + n / 10), UInt8.ofNat (48 + n % 10)] := by
  rw [Seq.decimal, Nat.toDigits_of_base_le (by decide) h1,
    Nat.toDigits_of_lt_base (by omega : n / 10 < 10)]
  simp [Nat.toNat_digitChar_of_lt_ten (by omega : n / 10 < 10),
    Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt n (by decide : 10 > 0))]

private theorem run_csi_quiet (ps : List UInt8) (final : UInt8)
    (hps : ∀ b ∈ ps, 0x20 ≤ b ∧ b ≤ 0x3F) (hp : ps.foldl advance .empty = .other)
    (hf : 0x40 ≤ final ∧ final ≤ 0x7e) :
    run feed {} ([0x1B, 0x5B] ++ (ps ++ [final])) = ({}, []) := by
  rw [run_append_quiet {} { mode := .csi .empty } _ _ rfl,
    run_append_quiet _ { mode := .csi .other } _ _ (by rw [run_csi_params false .empty ps hps, hp])]
  simp only [run, feed_csi_other_final false final hf, List.append_nil]

private theorem run_cursor_mods (p : Nat) (final : UInt8) (hf : 0x40 ≤ final ∧ final ≤ 0x7e) :
    run feed {} ([0x1B, 0x5B, 0x31, 0x3B] ++ Seq.decimal p ++ [final]) = ({}, []) := by
  rw [show
      ([0x1B, 0x5B, 0x31, 0x3B] ++ Seq.decimal p ++ [final] : List UInt8) =
        [0x1B, 0x5B] ++ (([0x31, 0x3B] ++ Seq.decimal p) ++ [final])
      by simp]
  refine run_csi_quiet _ final ?_ ?_ hf
  · intro b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (rfl | rfl) | hb
    · decide
    · decide
    · exact decimal_params p b hb
  · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, advance_semicolon,
      foldl_advance_other]

private theorem run_tilde_mods (n p : Nat) :
    run feed {} ([0x1B, 0x5B] ++ Seq.decimal n ++ (0x3B :: Seq.decimal p) ++ [0x7E]) =
      ({}, []) := by
  rw [show
      ([0x1B, 0x5B] ++ Seq.decimal n ++ (0x3B :: Seq.decimal p) ++ [0x7E] : List UInt8) =
        [0x1B, 0x5B] ++ ((Seq.decimal n ++ 0x3B :: Seq.decimal p) ++ [0x7E])
      by simp]
  refine run_csi_quiet _ 0x7E ?_ ?_ (by decide)
  · intro b hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact decimal_params n b hb
    · decide
    · exact decimal_params p b hb
  · simp only [List.foldl_append, List.foldl_cons, advance_semicolon, foldl_advance_other]

private theorem good_cursor (m : Modes) (mods : Mods) (final : UInt8) (key : List Key)
    (hf : 0x40 ≤ final ∧ final ≤ 0x7e) (hcsi : run feed {} [0x1B, 0x5B, final] = ({}, key))
    (hss3 : run feed {} [0x1B, 0x4F, final] = ({}, key)) :
    Good (Named.cursor m mods final) (if mods.param = 1 then key else []) := by
  unfold Named.cursor
  by_cases hp : mods.param = 1
  · simp only [hp, ↓reduceIte]
    cases m.appCursor
    · exact good_run hcsi
    · exact good_run hss3
  · simp only [hp, ↓reduceIte]
    exact good_run (run_cursor_mods mods.param final hf)

private theorem good_tilde (mods : Mods) (n : Nat)
    (h : run feed {} ([0x1B, 0x5B] ++ Seq.decimal n ++ [0x7E]) = ({}, [])) :
    Good (Named.tilde mods n) [] := by
  unfold Named.tilde
  by_cases hp : mods.param = 1
  · simp only [hp, ↓reduceIte, List.append_nil]
    exact good_run h
  · simp only [hp, ↓reduceIte]
    exact good_run (run_tilde_mods n mods.param)

private theorem good_function (mods : Mods) (final : UInt8) (hf : 0x40 ≤ final ∧ final ≤ 0x7e)
    (h : run feed {} [0x1B, 0x4F, final] = ({}, [])) : Good (Named.function mods final) [] := by
  unfold Named.function
  by_cases hp : mods.param = 1
  · simp only [hp, ↓reduceIte]
    exact good_run h
  · simp only [hp, ↓reduceIte]
    exact good_run (run_cursor_mods mods.param final hf)

private theorem good_char (m : Modes) (mods : Mods) (c : Char) :
    Good (Named.bytes m mods (.char c)) (Named.keys mods (.char c)) := by
  simp only [Named.bytes, Named.keys]
  by_cases hp : printing c = true
  · simp only [hp, ↓reduceIte]
    generalize (if mods.ctrl = true then Named.ctrlChar c else c) = d
    cases mods.alt
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      by_cases h27 : d.toNat = 0x1B
      · rw [show d = Char.ofNat 0x1B by rw [← h27, Char.ofNat_toNat]]
        exact good_wait rfl rfl
      · exact good_run (run_char d h27)
    · simp only [↓reduceIte, List.singleton_append]
      by_cases h27 : d.toNat = 0x1B
      · rw [show d = Char.ofNat 0x1B by rw [← h27, Char.ofNat_toNat]]
        exact good_wait rfl rfl
      · simp only [h27, ↓reduceIte]
        by_cases h5b : d.toNat = 0x5B
        · rw [show d = Char.ofNat 0x5B by rw [← h5b, Char.ofNat_toNat]]
          exact good_wait rfl rfl
        · by_cases h4f : d.toNat = 0x4F
          · rw [show d = Char.ofNat 0x4F by rw [← h4f, Char.ofNat_toNat]]
            exact good_wait rfl rfl
          · exact good_run (run_alt d h27 h5b h4f)
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    exact good_run rfl

private theorem good_key (m : Modes) (mods : Mods) (k : Named) :
    Good (Named.bytes m mods k) (Named.keys mods k) := by
  cases k with
  | char c => exact good_char m mods c
  | enter =>
    rcases mods with ⟨s, a, ct⟩
    cases a
    · exact good_run rfl
    · exact good_run rfl
  | tab =>
    rcases mods with ⟨s, a, ct⟩
    cases s <;> cases a
    all_goals exact good_run rfl
  | backspace =>
    rcases mods with ⟨s, a, ct⟩
    cases a <;> cases ct
    all_goals exact good_run rfl
  | escape =>
    rcases mods with ⟨s, a, ct⟩
    cases a
    · exact good_wait rfl rfl
    · exact good_wait rfl rfl
  | up => exact good_cursor m mods 0x41 [.up] (by decide) rfl rfl
  | down => exact good_cursor m mods 0x42 [.down] (by decide) rfl rfl
  | right =>
    have := good_cursor m mods 0x43 [] (by decide) rfl rfl
    rwa [ite_self] at this
  | left =>
    have := good_cursor m mods 0x44 [] (by decide) rfl rfl
    rwa [ite_self] at this
  | home => exact good_cursor m mods 0x48 [.home] (by decide) rfl rfl
  | end_ => exact good_cursor m mods 0x46 [.end] (by decide) rfl rfl
  | insert => exact good_tilde mods 2 (decimal_digit 2 (by decide) ▸ rfl)
  | delete => exact good_tilde mods 3 (decimal_digit 3 (by decide) ▸ rfl)
  | pageUp => exact good_tilde mods 5 (decimal_digit 5 (by decide) ▸ rfl)
  | pageDown => exact good_tilde mods 6 (decimal_digit 6 (by decide) ▸ rfl)
  | f n =>
    rcases n with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩
    · exact good_function mods 0x50 (by decide) rfl
    · exact good_function mods 0x51 (by decide) rfl
    · exact good_function mods 0x52 (by decide) rfl
    · exact good_function mods 0x53 (by decide) rfl
    · exact good_tilde mods 15 (decimal_digits 15 (by decide) (by decide) ▸ rfl)
    · exact good_tilde mods 17 (decimal_digits 17 (by decide) (by decide) ▸ rfl)
    · exact good_tilde mods 18 (decimal_digits 18 (by decide) (by decide) ▸ rfl)
    · exact good_tilde mods 19 (decimal_digits 19 (by decide) (by decide) ▸ rfl)
    · exact good_tilde mods 20 (decimal_digits 20 (by decide) (by decide) ▸ rfl)
    · exact good_tilde mods 21 (decimal_digits 21 (by decide) (by decide) ▸ rfl)
    · exact good_tilde mods 23 (decimal_digits 23 (by decide) (by decide) ▸ rfl)
    · exact good_tilde mods 24 (decimal_digits 24 (by decide) (by decide) ▸ rfl)
    · omega

private theorem picture_safe (c : Char) : (controlPicture c).toNat ≠ 0x1B := by
  unfold controlPicture
  split
  · rw [toNat_ofNat_valid _ (by omega)]
    omega
  · split
    · rw [toNat_ofNat_valid _ (by omega)]
      omega
    · rw [toNat_ofNat_valid _ (by omega)]
      omega

private theorem bracketed_safe (cs : List Char) : ∀ d ∈ bracketedChars cs, d.toNat ≠ 0x1B := by
  intro d hd
  simp only [bracketedChars, List.mem_map] at hd
  obtain ⟨c, -, rfl⟩ := hd
  split
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, printing, Bool.and_eq_true] at h
    rcases h with ((h | rfl) | rfl) | rfl
    · omega
    · decide
    · decide
    · decide
  · exact picture_safe c

private theorem typed_safe (cs : List Char) : ∀ d ∈ typedChars cs, d.toNat ≠ 0x1B := by
  induction cs using typedChars.induct with
  | case1 => simp [typedChars]
  | case2 rest ih =>
    intro d hd
    rw [typedChars.eq_2, List.mem_cons] at hd
    rcases hd with rfl | hd
    · decide
    · exact ih d hd
  | case3 rest ih =>
    intro d hd
    rw [typedChars.eq_3, List.mem_cons] at hd
    rcases hd with rfl | hd
    · decide
    · exact ih d hd
  | case4 c rest h1 h2 h3 ih =>
    intro d hd
    rw [typedChars.eq_4 c rest h1 h2] at hd
    simp only [h3, ↓reduceIte, List.mem_cons] at hd
    rcases hd with rfl | hd
    · simp only [Bool.or_eq_true, decide_eq_true_eq, printing, Bool.and_eq_true] at h3
      rcases h3 with (h | rfl) | rfl
      · omega
      · decide
      · decide
    · exact ih d hd
  | case5 c rest h1 h2 h3 ih =>
    intro d hd
    rw [typedChars.eq_4 c rest h1 h2] at hd
    simp only [h3, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact picture_safe c
    · exact ih d hd

private theorem run_typed (ds : List Char) (h : ∀ d ∈ ds, d.toNat ≠ 0x1B) :
    run feed {} (ds.flatMap String.utf8EncodeChar) = ({}, ds.flatMap Key.ofChar) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.flatMap_cons, run_append, run_char d (h d List.mem_cons_self),
      ih fun x hx => h x (List.mem_cons_of_mem d hx)]

private theorem run_pasted (ds : List Char) (h : ∀ d ∈ ds, d.toNat ≠ 0x1B) :
    run feed { paste := true } (ds.flatMap String.utf8EncodeChar) =
      ({ paste := true }, (ds.filter printing).map Key.text) := by
  induction ds with
  | nil => rfl
  | cons d ds
    ih =>
    simp only [List.flatMap_cons, run_append, run_char_pasted d (h d List.mem_cons_self),
      ih fun x hx => h x (List.mem_cons_of_mem d hx)]
    cases hp : printing d <;> simp [hp]

private theorem good_paste (m : Modes) (text : String) :
    Good (Event.bytes m (.paste text)) (Event.keys m (.paste text)) := by
  simp only [Event.bytes, Event.keys, pasteBytes]
  cases m.bracketedPaste
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact good_run (run_typed _ (typed_safe _))
  · simp only [↓reduceIte]
    apply good_run
    rw [List.append_assoc, run_append_quiet {} { paste := true } _ _ rfl, run_append,
      run_pasted _ (bracketed_safe _)]
    rw [show run feed { paste := true } (Seq.bytes .pasteEnd) = ({}, []) from rfl, List.append_nil]

private theorem code_le (m : Modes) (e : Mouse) : Mouse.code m e ≤ 125 := by
  have hb : e.button.code ≤ 65 := by cases e.button <;> decide
  unfold Mouse.code
  repeat' split
  all_goals omega

private theorem mouse_tail (c r : UInt8) (hc : c ≠ 0x1b) (hr : r ≠ 0x1b) :
    (run feed { mode := .mouse 1 } [c, r]).2 = [] ∧
      flush (run feed { mode := .mouse 1 } [c, r]).1 = ({}, []) ∧
      (¬(0xc2 ≤ c ∧ c ≤ 0xdf) →
        ¬(0xc2 ≤ r ∧ r ≤ 0xdf) → (run feed { mode := .mouse 1 } [c, r]).1 = {}) := by
  have hm :
    ∀ (k : Fin 3) (x : UInt8),
      x ≠ 0x1b →
        feed { mode := .mouse k } x =
          (if 0xc2 ≤ x ∧ x ≤ 0xdf then { mode := .mouseLead k } else valued false k, []) := by
    intro k x hx
    simp [feed, step, mouseStep, deliver, hx]
  by_cases h1 : 0xc2 ≤ c ∧ c ≤ 0xdf
  · have e1 : feed { mode := .mouse 1 } c = ({ mode := .mouseLead 1 }, []) := by
      rw [hm 1 c hc, ite_eq_left h1]
    by_cases h2 : 0x80 ≤ r ∧ r ≤ 0xbf
    · have e2 : feed { mode := .mouseLead 1 } r = ({ mode := .mouse 0 }, []) := by
        simp [feed, step, leadStep, valued, deliver, h2]
      simp only [run, e1, e2]
      exact ⟨rfl, rfl, fun h => absurd h1 h⟩
    · have e2 : feed { mode := .mouseLead 1 } r = feed { mode := .mouse 0 } r := by
        simp [feed, step, leadStep, deliver, h2]
      rw [hm 0 r hr] at e2
      simp only [run, e1, e2]
      by_cases h3 : 0xc2 ≤ r ∧ r ≤ 0xdf
      · rw [ite_eq_left h3]
        exact ⟨rfl, rfl, fun h => absurd h1 h⟩
      · rw [ite_eq_right h3]
        exact ⟨rfl, rfl, fun h => absurd h1 h⟩
  · have e1 : feed { mode := .mouse 1 } c = ({ mode := .mouse 0 }, []) := by
      rw [hm 1 c hc, ite_eq_right h1]
      rfl
    simp only [run, e1, hm 0 r hr]
    by_cases h3 : 0xc2 ≤ r ∧ r ≤ 0xdf
    · rw [ite_eq_left h3]
      exact ⟨rfl, rfl, fun _ h => absurd h3 h⟩
    · rw [ite_eq_right h3]
      exact ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem settlesB_x10 (b c r : UInt8) (h : settlesB [0x1B, 0x5B, 0x4D, b, c, r] = true) :
    ¬(0xc2 ≤ c ∧ c ≤ 0xdf) ∧ ¬(0xc2 ≤ r ∧ r ≤ 0xdf) := by
  simp only [settlesB, List.isSuffixOf, List.isPrefixOf, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at h
  simp only [UInt8.le_iff_toNat_le] at h ⊢
  simp at h ⊢
  omega

private theorem good_x10 (b c r : UInt8) (hb : 0x1b < b ∧ b < 0xc2) (hc : c ≠ 0x1b)
    (hr : r ≠ 0x1b) : Good [0x1B, 0x5B, 0x4D, b, c, r] [] := by
  have hrun : run feed {} [0x1B, 0x5B, 0x4D, b, c, r] = run feed { mode := .mouse 1 } [c, r] := by
    rw [show ([0x1B, 0x5B, 0x4D, b, c, r] : List UInt8) = [0x1B, 0x5B, 0x4D] ++ ([b] ++ [c, r]) from
        rfl,
      run_append_quiet {} { mode := .mouse 2 } _ _ run_csi_mouse,
      run_append_quiet _ (valued false 2) _ _
        (by
          simp only [run, feed_mouse_value 2 b hb]; rfl)]
    rfl
  obtain ⟨t1, t2, t3⟩ := mouse_tail c r hc hr
  refine ⟨?_, fun hs => ?_⟩
  · simp only [readBack, hrun, t1, t2, List.append_nil]
  · obtain ⟨n1, n2⟩ := settlesB_x10 b c r hs
    rw [hrun]
    exact Prod.ext (t3 n1 n2) t1

private theorem run_wide_report (b x y : Nat) (hb : b < 2016) (hx : x < 2016) (hy : y < 2016) :
    run feed {} ([0x1B, 0x5B, 0x4D] ++ Seq.wide b ++ Seq.wide x ++ Seq.wide y) = ({}, []) := by
  have := reads_mouseWide ⟨b, hb⟩ ⟨x, hx⟩ ⟨y, hy⟩
  simpa only [reads, Seq.waits, Seq.pasting, Seq.bytes, Bool.false_eq_true, ↓reduceIte] using this

private theorem run_decimal_report (b x y : Nat) :
    run feed {}
        ([0x1B, 0x5B] ++ Seq.decimal b ++ [0x3B] ++ Seq.decimal x ++ [0x3B] ++ Seq.decimal y ++
          [0x4D]) =
      ({}, []) := by
  have := reads_mouseDecimal b x y
  simpa only [reads, Seq.waits, Seq.pasting, Seq.bytes, Bool.false_eq_true, ↓reduceIte] using this

private theorem run_sgr (code x y : Nat) (final : UInt8) (hf : 0x40 ≤ final ∧ final ≤ 0x7e) :
    run feed {}
        ([0x1B, 0x5B, 0x3C] ++ Seq.decimal code ++ [0x3B] ++ Seq.decimal x ++ [0x3B] ++
          Seq.decimal y ++
          [final]) =
      ({}, []) := by
  rw [show
      ([0x1B, 0x5B, 0x3C] ++ Seq.decimal code ++ [0x3B] ++ Seq.decimal x ++ [0x3B] ++
            Seq.decimal y ++
            [final] :
          List UInt8) =
        [0x1B, 0x5B] ++
          ((0x3C :: (Seq.decimal code ++ [0x3B] ++ Seq.decimal x ++ [0x3B] ++ Seq.decimal y)) ++
            [final])
      by simp]
  refine run_csi_quiet _ final ?_ ?_ hf
  · intro v hv
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | (((hv | rfl) | hv) | rfl) | hv
    · decide
    · exact decimal_params code v hv
    · decide
    · exact decimal_params x v hv
    · decide
    · exact decimal_params y v hv
  · simp only [List.foldl_cons, show advance .empty 0x3C = .other from rfl, foldl_advance_other]

private theorem ofNat_ne_escape (n : Nat) (h1 : 28 ≤ n) (h2 : n < 256) : UInt8.ofNat n ≠ 0x1b := by
  intro h
  have := congrArg UInt8.toNat h
  simp only [UInt8.toNat_ofNat', UInt8.toNat_ofNat] at this
  omega

private theorem good_mouse (m : Modes) (e : Mouse) : Good (Mouse.bytes m e) [] := by
  have hcode := code_le m e
  unfold Mouse.bytes
  split
  · rcases m with ⟨ac, bp, tr, co⟩
    cases co with
    | x10 =>
      dsimp only
      split
      · rename_i hbound
        apply good_x10
        · simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat', UInt8.toNat_ofNat]
          omega
        · exact ofNat_ne_escape _ (by omega) (by omega)
        · exact ofNat_ne_escape _ (by omega) (by omega)
      · exact good_run rfl
    | utf8 =>
      dsimp only
      split
      · exact good_run (run_wide_report _ _ _ (by omega) (by omega) (by omega))
      · exact good_run rfl
    | sgr => exact good_run (run_sgr _ _ _ _ (by split <;> decide))
    | urxvt => exact good_run (run_decimal_report _ _ _)
    | pixels =>
      dsimp only
      split
      · exact good_run (run_sgr _ _ _ _ (by split <;> decide))
      · exact good_run rfl
  · exact good_run rfl

private theorem good_event (m : Modes) (e : Event) : Good (Event.bytes m e) (Event.keys m e) := by
  cases e with
  | key k mods => exact good_key m mods k
  | paste text => exact good_paste m text
  | mouse e => exact good_mouse m e

private theorem readBack_append {xs : List UInt8} {ks : List Key} (ys : List UInt8)
    (h : run feed {} xs = ({}, ks)) :
    readBack feed flush (xs ++ ys) =
      ((readBack feed flush ys).1, ks ++ (readBack feed flush ys).2) := by
  simp only [readBack, run_append, h, List.append_assoc]

/-- **An event's bytes read back as its keys**: the decoder reads what `Input.Event.bytes` sends of
any event under any modes, from its first state and then the end of the wait for more, as
`Input.Event.keys` says, and ends in its first state. -/
theorem readBack_event (m : Modes) (e : Event) :
    readBack feed flush (Event.bytes m e) = ({}, Event.keys m e) := (good_event m e).1

/-- **What the encoder sends reads back as the keys it types**: the decoder reads the bytes
`Input.encode` sends of a run of events, each but the last one whose bytes settle, as the keys of
each in turn, and ends in its first state. -/
theorem readBack_encode (m : Modes) (es : List Event)
    (settle : ∀ e ∈ es.dropLast, Event.settles m e = true) :
    readBack feed flush (es.flatMap (encode m)) = ({}, es.flatMap (Event.keys m)) := by
  rw [show encode m = Event.bytes m from funext (encode_eq_bytes m)]
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases rest with _ | ⟨d, ds⟩
    · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using readBack_event m e
    · have hs : settlesB (Event.bytes m e) = true := by
        rw [← settles_eq]
        exact settle e List.mem_cons_self
      rw [List.flatMap_cons, readBack_append _ ((good_event m e).2 hs),
        ih fun x hx => settle x (List.mem_cons_of_mem e hx)]
      simp only [List.flatMap_cons]

/-- **A bracketed paste's text stays between its markers**: while bracketed paste is on, the bytes
`Input.encode` sends of a paste are `CSI 200 ~`, a body with no ESC, and `CSI 201 ~`. -/
theorem encode_paste_inside (m : Modes) (text : String) (bracketed : m.bracketedPaste = true) :
    ∃ body : List UInt8,
      encode m (.paste text) = Seq.bytes .pasteStart ++ body ++ Seq.bytes .pasteEnd ∧
        (0x1B : UInt8) ∉ body := by
  refine ⟨(bracketedChars text.toList).flatMap String.utf8EncodeChar, ?_, ?_⟩
  · rw [encode_eq_bytes]
    simp only [Event.bytes, pasteBytes, bracketed, ↓reduceIte]
  · intro hm
    obtain ⟨d, hd, hb⟩ := List.mem_flatMap.mp hm
    exact utf8_no_escape d (bracketed_safe _ d hd) hb

end Input
