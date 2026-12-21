module

public import Input.CoreCode
public import Input.CoreCode.Encode
public import Input.CoreSpec.Wrong
import all Input.CoreSpec
import all Input.CoreCode
import Input.Proofs
import Input.Proofs.Encode

/-! The input package's headline theorems, proved of its decoder and its encoder: `lake comparator`
checks that these are exactly the statements of `Challenge.lean`. -/

public section

namespace Input

theorem paste_only_text (state : Input.State) (byte : UInt8) (pasting : state.paste = true) :
    ∀ key ∈ (Input.feed state byte).2, ∃ c, key = .text c := fun key member =>
  Input.feed_paste_only_text state byte key pasting member

theorem paste_only_text_rejects_enter :
    ¬∀ (state : Input.State) (byte : UInt8),
        state.paste = true →
          ∀
            key ∈
              ((fun (state : Input.State) (_ : UInt8) => (state, [Input.Key.enter])) state byte).2,
            ∃ c, key = .text c := by
  intro h
  obtain ⟨c, same⟩ := h { paste := true } 0 rfl .enter (by simp)
  cases same

theorem paste_only_text_applies :
    ∃ (state : Input.State) (byte : UInt8) (_ : state.paste = true) (key : Input.Key),
      key ∈ (Input.feed state byte).2 :=
  ⟨{ paste := true }, 0x61, rfl, .text 'a', by
    rw [show (Input.feed { paste := true } 0x61).2 = [.text 'a'] from rfl]
    simp⟩

theorem flush_in_paste (state : Input.State) (pasting : state.paste = true) :
    Input.flush state = (state, []) := Input.flush_pasting state pasting

theorem flush_in_paste_rejects_held_dropped :
    ¬∀ (state : Input.State), state.paste = true → Input.heldDropped state = (state, []) := by
  intro h
  have held := h { paste := true, mode := .escape } rfl
  simp [Input.heldDropped] at held

theorem decode_conforms (s : Input.Seq) :
    Input.reads Input.feed Input.flush s = ({ paste := s.pastes }, s.keys) := by
  cases s with
  | up b
  | down b
  | right b
  | left b
  | enter b
  | backspace b => cases b <;> rfl
  | home f
  | end_ f =>
    rcases f with ⟨f, hf⟩
    match f, hf with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | _ + 4, h => exact absurd h (by omega)
  | ctrl l =>
    rcases l with ⟨l, hl⟩
    match l, hl with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | 8, _ => rfl
    | 9, _ => rfl
    | 10, _ => rfl
    | 11, _ => rfl
    | 12, _ => rfl
    | 13, _ => rfl
    | 14, _ => rfl
    | 15, _ => rfl
    | 16, _ => rfl
    | 17, _ => rfl
    | 18, _ => rfl
    | 19, _ => rfl
    | 20, _ => rfl
    | 21, _ => rfl
    | 22, _ => rfl
    | 23, _ => rfl
    | 24, _ => rfl
    | 25, _ => rfl
    | _ + 26, h => exact absurd h (by omega)
  | text i =>
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | 8, _ => rfl
    | 9, _ => rfl
    | 10, _ => rfl
    | 11, _ => rfl
    | 12, _ => rfl
    | 13, _ => rfl
    | 14, _ => rfl
    | 15, _ => rfl
    | 16, _ => rfl
    | 17, _ => rfl
    | 18, _ => rfl
    | 19, _ => rfl
    | 20, _ => rfl
    | 21, _ => rfl
    | 22, _ => rfl
    | 23, _ => rfl
    | 24, _ => rfl
    | 25, _ => rfl
    | 26, _ => rfl
    | 27, _ => rfl
    | 28, _ => rfl
    | 29, _ => rfl
    | 30, _ => rfl
    | 31, _ => rfl
    | 32, _ => rfl
    | 33, _ => rfl
    | 34, _ => rfl
    | 35, _ => rfl
    | 36, _ => rfl
    | 37, _ => rfl
    | 38, _ => rfl
    | 39, _ => rfl
    | 40, _ => rfl
    | 41, _ => rfl
    | 42, _ => rfl
    | 43, _ => rfl
    | 44, _ => rfl
    | 45, _ => rfl
    | 46, _ => rfl
    | 47, _ => rfl
    | 48, _ => rfl
    | 49, _ => rfl
    | 50, _ => rfl
    | 51, _ => rfl
    | 52, _ => rfl
    | 53, _ => rfl
    | 54, _ => rfl
    | 55, _ => rfl
    | 56, _ => rfl
    | 57, _ => rfl
    | 58, _ => rfl
    | 59, _ => rfl
    | 60, _ => rfl
    | 61, _ => rfl
    | 62, _ => rfl
    | 63, _ => rfl
    | 64, _ => rfl
    | 65, _ => rfl
    | 66, _ => rfl
    | 67, _ => rfl
    | 68, _ => rfl
    | 69, _ => rfl
    | 70, _ => rfl
    | 71, _ => rfl
    | 72, _ => rfl
    | 73, _ => rfl
    | 74, _ => rfl
    | 75, _ => rfl
    | 76, _ => rfl
    | 77, _ => rfl
    | 78, _ => rfl
    | 79, _ => rfl
    | 80, _ => rfl
    | 81, _ => rfl
    | 82, _ => rfl
    | 83, _ => rfl
    | 84, _ => rfl
    | 85, _ => rfl
    | 86, _ => rfl
    | 87, _ => rfl
    | 88, _ => rfl
    | 89, _ => rfl
    | 90, _ => rfl
    | 91, _ => rfl
    | 92, _ => rfl
    | 93, _ => rfl
    | 94, _ => rfl
    | _ + 95, h => exact absurd h (by omega)
  | escape =>
    simp [Input.reads, Input.run, Input.flush, Input.Seq.waits, Input.Seq.bytes, Input.Seq.pasting,
      Input.Seq.keys, Input.Seq.pastes, Input.feed, Input.step, Input.idle, Input.deliver]
  | mouse b x y => exact Input.reads_mouse b x y
  | mouseWide b x y => exact Input.reads_mouseWide b x y
  | privateCsi m body f => exact Input.reads_privateCsi m body f
  | mouseDecimal b x y => exact Input.reads_mouseDecimal b x y
  | focus into => cases into <;> rfl
  | _ => rfl

theorem decode_conforms_rejects_ss3 :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.ss3Dropped Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  -- SS3 A is Up in application cursor mode
  intro h
  have := congrArg Prod.snd (h (.up true))
  exact
    absurd this
      (by
        simp [Input.reads, Input.run, Input.ss3Dropped, Input.Seq.bytes, Input.Seq.waits,
          Input.Seq.keys, Input.Seq.pasting, Input.feed, Input.step, Input.idle, Input.deliver])

theorem decode_conforms_rejects_delete :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.delDeletes Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  -- DEL is what Backspace sends
  intro h
  have := congrArg Prod.snd (h (.backspace false))
  exact
    absurd this
      (by
        simp [Input.reads, Input.run, Input.delDeletes, Input.Seq.bytes, Input.Seq.waits,
          Input.Seq.keys, Input.Seq.pasting])

theorem decode_conforms_rejects_mouse :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.mouseTyped Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  -- an X10 left press at column 10, row 5, its values typed
  intro h
  exact List.cons_ne_nil _ _ (congrArg Prod.snd (h (.mouse 0 10 5)))

theorem decode_conforms_rejects_private :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.privateEnds Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  -- SGR's `CSI < 0 ; 1 M`, its digits typed
  intro h
  exact List.cons_ne_nil _ _ (congrArg Prod.snd (h (.privateCsi 0 [16, 27, 17] 13)))

theorem decode_conforms_rejects_decimal :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.reportAnyM Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  -- urxvt's `CSI 32 ; 10 ; 5 M`, which then awaits three values
  intro h
  have d32 : Seq.decimal 32 = [0x33, 0x32] := by
    rw [Seq.decimal, Nat.toDigits_of_base_le (by decide) (by decide),
      Nat.toDigits_of_lt_base (n := 32 / 10) (b := 10) (by decide),
      show Nat.digitChar (32 / 10) = '3' from Nat.digitChar_eq_three.mpr rfl,
      show Nat.digitChar (32 % 10) = '2' from Nat.digitChar_eq_two.mpr rfl]
    rfl
  have d10 : Seq.decimal 10 = [0x31, 0x30] := by
    rw [Seq.decimal, Nat.toDigits_of_base_le (by decide) (by decide),
      Nat.toDigits_of_lt_base (n := 10 / 10) (b := 10) (by decide),
      show Nat.digitChar (10 / 10) = '1' from Nat.digitChar_eq_one.mpr rfl,
      show Nat.digitChar (10 % 10) = '0' from Nat.digitChar_eq_zero.mpr rfl]
    rfl
  have d5 : Seq.decimal 5 = [0x35] := by
    rw [Seq.decimal, Nat.toDigits_of_lt_base (n := 5) (b := 10) (by decide),
      show Nat.digitChar 5 = '5' from Nat.digitChar_eq_five.mpr rfl]
    rfl
  have e := h (.mouseDecimal 32 10 5)
  simp only [reads, Seq.waits, Seq.bytes, Seq.pasting, Bool.false_eq_true, ↓reduceIte, d32, d10,
    d5] at e
  exact Input.Mode.noConfusion (congrArg (fun r => r.1.mode) e)

theorem decode_conforms_rejects_focus :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.focusTab Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  -- `CSI I`, read as Tab
  intro h
  exact List.cons_ne_nil _ _ (congrArg Prod.snd (h (.focus true)))

theorem decode_conforms_rejects_narrow :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.mouseNarrow Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  -- private mode 1005's column 200, its lead read as a value of its own
  intro h
  exact List.cons_ne_nil _ _ (congrArg Prod.snd (h (.mouseWide 200 0 0)))

theorem encode_conforms (m : Input.Modes) (e : Input.Event) :
    Input.encode m e = Input.Event.bytes m e := Input.encode_eq_bytes m e

theorem encode_conforms_rejects_csi :
    ¬∀ (m : Input.Modes) (e : Input.Event), Input.csiAlways m e = Input.Event.bytes m e := by
  intro h
  exact absurd (h { appCursor := true } (.key .up {})) (by decide +kernel)

theorem encode_conforms_rejects_bracketed :
    ¬∀ (m : Input.Modes) (e : Input.Event), Input.alwaysBracketed m e = Input.Event.bytes m e := by
  intro h
  exact absurd (h {} (.paste "")) (by decide +kernel)

theorem encode_conforms_rejects_x10 :
    ¬∀ (m : Input.Modes) (e : Input.Event), Input.x10Always m e = Input.Event.bytes m e := by
  intro h
  exact
    absurd
      (h { tracking := .normal, coding := .utf8 }
        (.mouse { action := .press, button := .left, column := 300, row := 0 }))
      (by decide +kernel)

theorem encode_conforms_rejects_motion :
    ¬∀ (m : Input.Modes) (e : Input.Event), Input.anyMotion m e = Input.Event.bytes m e := by
  intro h
  exact
    absurd
      (h { tracking := .normal }
        (.mouse { action := .motion, button := .none, column := 0, row := 0 }))
      (by decide +kernel)

theorem encode_reads_back (m : Input.Modes) (es : List Input.Event)
    (settle : ∀ e ∈ es.dropLast, Input.Event.settles m e = true) :
    Input.readBack Input.feed Input.flush (es.flatMap (Input.encode m)) =
      ({}, es.flatMap (Input.Event.keys m)) := Input.readBack_encode m es settle

theorem encode_reads_back_rejects_raw :
    ¬∀ (m : Input.Modes) (es : List Input.Event),
        (∀ e ∈ es.dropLast, Input.Event.settles m e = true) →
          Input.readBack Input.feed Input.flush (es.flatMap (Input.pasteRaw m)) =
            ({}, es.flatMap (Input.Event.keys m)) := by
  intro h
  exact absurd (h {} [.paste (String.ofList ['\x01'])] (by simp)) (by decide +kernel)

theorem encode_reads_back_rejects_bracketed :
    ¬∀ (m : Input.Modes) (es : List Input.Event),
        (∀ e ∈ es.dropLast, Input.Event.settles m e = true) →
          Input.readBack Input.feed Input.flush (es.flatMap (Input.alwaysBracketed m)) =
            ({}, es.flatMap (Input.Event.keys m)) := by
  intro h
  exact absurd (h {} [.paste (String.ofList ['\t'])] (by simp)) (by decide +kernel)

theorem paste_stays_inside (m : Input.Modes) (text : String) (bracketed : m.bracketedPaste = true) :
    ∃ body : List UInt8,
      Input.encode m (.paste text) =
          Input.Seq.bytes .pasteStart ++ body ++ Input.Seq.bytes .pasteEnd ∧
        (0x1B : UInt8) ∉ body := Input.encode_paste_inside m text bracketed

theorem paste_stays_inside_rejects_raw :
    ¬∀ (m : Input.Modes) (text : String),
        m.bracketedPaste = true →
          ∃ body : List UInt8,
            Input.pasteRaw m (.paste text) =
                Input.Seq.bytes .pasteStart ++ body ++ Input.Seq.bytes .pasteEnd ∧
              (0x1B : UInt8) ∉ body := by
  intro h
  obtain ⟨body, same, clean⟩ := h { bracketedPaste := true } (String.ofList ['\x1b']) rfl
  have raw : (String.ofList ['\x1b']).toUTF8.toList = [0x1B] := by decide +kernel
  simp only [Input.pasteRaw, ↓reduceIte, raw] at same
  have inside : [0x1B] = body := List.append_cancel_left (List.append_cancel_right same)
  exact clean (inside ▸ List.mem_singleton_self _)

end Input
