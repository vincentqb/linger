module

public import Input.CoreSpec
public import Input.CoreSpec.Wrong
meta import SoftwareChallenge

public section

def Input.feed : Input.State → UInt8 → Input.State × List Input.Key := sorry

def Input.flush : Input.State → Input.State × List Input.Key := sorry

def Input.encode : Input.Modes → Input.Event → List UInt8 := sorry

namespace Input

theorem paste_only_text (state : Input.State) (byte : UInt8) (pasting : state.paste = true) :
    ∀ key ∈ (Input.feed state byte).2, ∃ c, key = .text c := by sorry

@[kills paste_only_text]
theorem paste_only_text_rejects_enter :
    ¬∀ (state : Input.State) (byte : UInt8),
        state.paste = true →
          ∀
            key ∈
              ((fun (state : Input.State) (_ : UInt8) => (state, [Input.Key.enter])) state byte).2,
            ∃ c, key = .text c := by
  sorry

@[witness paste_only_text]
theorem paste_only_text_applies :
    ∃ (state : Input.State) (byte : UInt8) (_ : state.paste = true) (key : Input.Key),
      key ∈ (Input.feed state byte).2 := by
  sorry

theorem flush_in_paste (state : Input.State) (pasting : state.paste = true) :
    Input.flush state = (state, []) := by sorry

@[kills flush_in_paste]
theorem flush_in_paste_rejects_held_dropped :
    ¬∀ (state : Input.State), state.paste = true → Input.heldDropped state = (state, []) := by sorry

theorem decode_conforms (s : Input.Seq) :
    Input.reads Input.feed Input.flush s = ({ paste := s.pastes }, s.keys) := by sorry

@[kills decode_conforms]
theorem decode_conforms_rejects_ss3 :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.ss3Dropped Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  sorry

@[kills decode_conforms]
theorem decode_conforms_rejects_delete :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.delDeletes Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  sorry

@[kills decode_conforms]
theorem decode_conforms_rejects_mouse :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.mouseTyped Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  sorry

@[kills decode_conforms]
theorem decode_conforms_rejects_private :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.privateEnds Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  sorry

@[kills decode_conforms]
theorem decode_conforms_rejects_decimal :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.reportAnyM Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  sorry

@[kills decode_conforms]
theorem decode_conforms_rejects_focus :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.focusTab Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  sorry

@[kills decode_conforms]
theorem decode_conforms_rejects_narrow :
    ¬∀ (s : Input.Seq),
        Input.reads (Input.mouseNarrow Input.feed) Input.flush s =
          ({ paste := s.pastes }, s.keys) := by
  sorry

theorem encode_conforms (m : Input.Modes) (e : Input.Event) :
    Input.encode m e = Input.Event.bytes m e := by sorry

@[kills encode_conforms]
theorem encode_conforms_rejects_csi :
    ¬∀ (m : Input.Modes) (e : Input.Event), Input.csiAlways m e = Input.Event.bytes m e := by sorry

@[kills encode_conforms]
theorem encode_conforms_rejects_bracketed :
    ¬∀ (m : Input.Modes) (e : Input.Event), Input.alwaysBracketed m e = Input.Event.bytes m e := by
  sorry

@[kills encode_conforms]
theorem encode_conforms_rejects_x10 :
    ¬∀ (m : Input.Modes) (e : Input.Event), Input.x10Always m e = Input.Event.bytes m e := by sorry

@[kills encode_conforms]
theorem encode_conforms_rejects_motion :
    ¬∀ (m : Input.Modes) (e : Input.Event), Input.anyMotion m e = Input.Event.bytes m e := by sorry

theorem encode_reads_back (m : Input.Modes) (es : List Input.Event)
    (settle : ∀ e ∈ es.dropLast, Input.Event.settles m e = true) :
    Input.readBack Input.feed Input.flush (es.flatMap (Input.encode m)) =
      ({}, es.flatMap (Input.Event.keys m)) := by
  sorry

@[kills encode_reads_back]
theorem encode_reads_back_rejects_raw :
    ¬∀ (m : Input.Modes) (es : List Input.Event),
        (∀ e ∈ es.dropLast, Input.Event.settles m e = true) →
          Input.readBack Input.feed Input.flush (es.flatMap (Input.pasteRaw m)) =
            ({}, es.flatMap (Input.Event.keys m)) := by
  sorry

@[kills encode_reads_back]
theorem encode_reads_back_rejects_bracketed :
    ¬∀ (m : Input.Modes) (es : List Input.Event),
        (∀ e ∈ es.dropLast, Input.Event.settles m e = true) →
          Input.readBack Input.feed Input.flush (es.flatMap (Input.alwaysBracketed m)) =
            ({}, es.flatMap (Input.Event.keys m)) := by
  sorry

theorem paste_stays_inside (m : Input.Modes) (text : String) (bracketed : m.bracketedPaste = true) :
    ∃ body : List UInt8,
      Input.encode m (.paste text) =
          Input.Seq.bytes .pasteStart ++ body ++ Input.Seq.bytes .pasteEnd ∧
        (0x1B : UInt8) ∉ body := by
  sorry

@[kills paste_stays_inside]
theorem paste_stays_inside_rejects_raw :
    ¬∀ (m : Input.Modes) (text : String),
        m.bracketedPaste = true →
          ∃ body : List UInt8,
            Input.pasteRaw m (.paste text) =
                Input.Seq.bytes .pasteStart ++ body ++ Input.Seq.bytes .pasteEnd ∧
              (0x1B : UInt8) ∉ body := by
  sorry

end Input
