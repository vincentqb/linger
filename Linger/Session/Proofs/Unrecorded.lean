module

import all Linger.Session.CoreCode
import Input.Proofs.Encode
public import Linger.Session.CoreSpec

/-! # Typed input is never recorded

What a writer types reaches the program, and of the session only the text of a paste's pieces a
record holds, which the session reads through its size in bytes alone: whether keys write the
program anything, and so whether they take the size, depends on the text held only through its
size, as a paste's bytes are empty only for an empty paste without bracketed paste
(`pasteBytes_isEmpty`), and the text kept after keys is as long whatever the text before them was
as long (`kept_size`). Reading each record's held text as spaces as long (`State.blindHeld`), an
event other than a message of input or keys commutes with that reading (`step_blindHeld`), and two
messages that read the same but for their input, alike in what it decides (`Typed.acts`), lead
states that read alike to states that read alike, asking the same effects but for what they write
the program (`step_msg_typed`). So two traces that differ at most in input end in the same state
once its records' held text is dropped (`trace_typed_unheld`).

**Friend module**, as `Linger.Session.Proofs.Session` is: these statements read the session's
private handlers and its records. -/

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)

/-- A text of spaces as long in bytes as `t`, as `Wire.Key.blind` reads a piece of a paste. -/
def blindText (t : String) : String := String.ofList (List.replicate t.utf8ByteSize ' ')

/-- Spaces take a byte each. -/
theorem utf8ByteSize_spaces (n : Nat) :
    (String.ofList (List.replicate n ' ')).utf8ByteSize = n := by
  induction n with
  | zero => rfl
  | succ n
    ih =>
    rw [List.replicate_succ, String.ofList_cons, String.utf8ByteSize_append,
      String.utf8ByteSize_singleton, ih]
    have space : ' '.utf8Size = 1 := by decide
    omega

/-- A text read as `blindText` takes as many bytes as the text. -/
theorem utf8ByteSize_blindText (t : String) : (blindText t).utf8ByteSize = t.utf8ByteSize :=
  utf8ByteSize_spaces _

/-- Texts that take as many bytes read alike as `blindText`. -/
theorem blindText_eq {t t' : String} (h : t.utf8ByteSize = t'.utf8ByteSize) :
    blindText t = blindText t' := by
  unfold blindText
  rw [h]

/-- A record with the text of a paste's pieces it holds read as `blindText`. -/
abbrev Peer.blindHeld (c : Peer) : Peer := { c with held := blindText c.held }

/-- A state with the text each record holds read as `blindText`. -/
abbrev State.blindHeld (s : State) : State := { s with clients := s.clients.map Peer.blindHeld }

/-- A state with its held text read as spaces holds the same records, once their held text is
dropped. -/
theorem State.unheld_blindHeld (s : State) : s.blindHeld.unheld = s.unheld := by
  show { s with clients := (s.clients.map Peer.blindHeld).map Peer.unheld } = _
  rw [List.map_map]
  rfl

/-- A connection's record, in a state with its held text read as spaces, is its record read so. -/
theorem client?_blindHeld (s : State) (id : Nat) :
    s.blindHeld.client? id = (s.client? id).map Peer.blindHeld := by
  simp only [State.client?, List.find?_map]
  rfl

/-- Replacing a record commutes with reading the held text as spaces. -/
theorem setClient_blindHeld (s : State) (c : Peer) :
    (s.setClient c).blindHeld = s.blindHeld.setClient c.blindHeld := by
  show
    { s with
        clients :=
          (s.clients.map fun c' : Peer => if c'.id == c.id then c else c').map Peer.blindHeld } =
      { s with
        clients :=
          (s.clients.map Peer.blindHeld).map fun c' : Peer =>
            if c'.id == c.blindHeld.id then c.blindHeld else c' }
  rw [List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c' _
  show
    Peer.blindHeld (if c'.id == c.id then c else c') =
      if c'.id == c.id then c.blindHeld else c'.blindHeld
  split <;> rfl

/-- The place the connection made the one active last takes reads no held text. -/
theorem nextSeq_blindHeld (s : State) : s.blindHeld.nextSeq = s.nextSeq := by
  simp only [State.nextSeq, List.foldl_map]

/-- What the session tells its attached clients of its saves reads no held text. -/
theorem showSaves_blindHeld (s : State) (told : Saves) :
    showSaves s.blindHeld told = showSaves s told := by
  simp only [showSaves, List.filter_map, List.map_map, Function.comp_def]

/-- The size owner the fold over records chooses reads alike when every record reads with its held
text as spaces. -/
theorem foldl_owner_blindHeld (l : List Peer) (acc : Option Peer) :
    (l.map Peer.blindHeld).foldl
        (fun best c =>
          match best with
          | none => some c
          | some b => if c.seq ≥ b.seq then some c else some b)
        (acc.map Peer.blindHeld) =
      (l.foldl
            (fun best c =>
              match best with
              | none => some c
              | some b => if c.seq ≥ b.seq then some c else some b)
            acc).map
        Peer.blindHeld := by
  induction l generalizing acc with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [← ih]
    congr 1
    cases acc with
    | none => rfl
    | some
      b =>
      show
        (if c.seq ≥ b.seq then some c.blindHeld else some b.blindHeld) =
          Option.map Peer.blindHeld (if c.seq ≥ b.seq then some c else some b)
      split <;> rfl

/-- The record that sizes the session is the same, read with its held text as spaces. -/
theorem sizeOwner_blindHeld (s : State) :
    sizeOwner s.blindHeld = (sizeOwner s).map Peer.blindHeld := by
  unfold sizeOwner
  have hf :
    s.blindHeld.clients.filter (·.sizes) = (s.clients.filter (·.sizes)).map Peer.blindHeld := by
    show (s.clients.map Peer.blindHeld).filter (·.sizes) = _
    rw [List.filter_map]
    rfl
  rw [hf]
  exact foldl_owner_blindHeld _ none

/-- A resize reads no held text. -/
theorem resize_blindHeld (s : State) (cols rows : UInt32) :
    resize s.blindHeld cols rows = ((resize s cols rows).1.blindHeld, (resize s cols rows).2) := by
  have hr :
    (s.blindHeld.clients.filter Peer.follows).map
        (fun c => (Effect.restart c.id (s.vt.pushes, s.vt.takes) : Effect Plan)) =
      (s.clients.filter Peer.follows).map fun c => .restart c.id (s.vt.pushes, s.vt.takes) := by
    show ((s.clients.map Peer.blindHeld).filter Peer.follows).map _ = _
    rw [List.filter_map, List.map_map]
    rfl
  unfold resize
  split
  · rfl
  · exact Prod.ext rfl (congrArg (List.cons _) hr)

/-- A resize for the record that sizes the session reads no held text. -/
theorem resizeOwned_blindHeld (s : State) (c : Peer) :
    resizeOwned s.blindHeld c.blindHeld = ((resizeOwned s c).1.blindHeld, (resizeOwned s c).2) := by
  unfold resizeOwned
  rw [sizeOwner_blindHeld]
  have ho :
    ((sizeOwner s).map Peer.blindHeld).any (·.id == c.blindHeld.id) =
      (sizeOwner s).any (·.id == c.id) := by
    cases sizeOwner s <;> rfl
  rw [ho]
  change
    (if c.sizes && (sizeOwner s).any (·.id == c.id) then resize s.blindHeld c.cols c.rows
      else (s.blindHeld, [])) =
      _
  split
  · exact resize_blindHeld s c.cols c.rows
  · rfl

/-- A resize from a control connection reads no held text. -/
theorem controlResize_blindHeld (s : State) (c : Peer) (cols rows : UInt32) :
    controlResize s.blindHeld c.blindHeld cols rows =
      ((controlResize s c cols rows).1.blindHeld, (controlResize s c cols rows).2) := by
  unfold controlResize
  rw [sizeOwner_blindHeld, Option.isSome_map]
  split
  · rfl
  · split
    · rfl
    · dsimp only
      rw [resize_blindHeld]

/-- Making a connection the one active last reads no held text. -/
theorem freshen_blindHeld (s : State) (c : Peer) :
    freshen s.blindHeld c.blindHeld =
      ((freshen s c).1.blindHeld, (freshen s c).2.1.blindHeld, (freshen s c).2.2) := by
  have hs :
    ({ s.blindHeld.setClient ({ c with seq := s.nextSeq } : Peer).blindHeld with
          attachSeq := s.nextSeq + 1 } :
        State) =
      State.blindHeld
        { s.setClient { c with seq := s.nextSeq } with attachSeq := s.nextSeq + 1 } := by
    rw [← setClient_blindHeld]
  conv =>
    lhs; unfold freshen
  rw [nextSeq_blindHeld]
  change
    ((if ({ c with seq := s.nextSeq } : Peer).sizes then
            resize
              ({ s.blindHeld.setClient ({ c with seq := s.nextSeq } : Peer).blindHeld with
                  attachSeq := s.nextSeq + 1 } :
                State)
              c.cols c.rows
          else
            (({ s.blindHeld.setClient ({ c with seq := s.nextSeq } : Peer).blindHeld with
                  attachSeq := s.nextSeq + 1 } :
                State),
              [])).1,
        ({ c with seq := s.nextSeq } : Peer).blindHeld,
        (if ({ c with seq := s.nextSeq } : Peer).sizes then
            resize
              ({ s.blindHeld.setClient ({ c with seq := s.nextSeq } : Peer).blindHeld with
                  attachSeq := s.nextSeq + 1 } :
                State)
              c.cols c.rows
          else
            (({ s.blindHeld.setClient ({ c with seq := s.nextSeq } : Peer).blindHeld with
                  attachSeq := s.nextSeq + 1 } :
                State),
              [])).2) =
      _
  rw [hs]
  unfold freshen
  dsimp only
  split
  · rw [resize_blindHeld]
  · rfl

/-- Whether someone can type reads no held text. -/
theorem focused_blindHeld (s : State) : s.blindHeld.focused = s.focused := by
  simp only [State.focused, List.any_map]
  rfl

/-- The focus reports a connection owes read no held text. -/
theorem focusEffects_blindHeld (typist before : Bool) (s : State) :
    (focusEffects typist before s.blindHeld : List (Effect Plan)) =
      focusEffects typist before s := by
  unfold focusEffects
  rw [focused_blindHeld]

/-- Detaching every record reads no held text. -/
theorem detachEvery_blindHeld (s : State) :
    detachEvery s.blindHeld = (detachEvery s).blindHeld := by
  show
    { s with
        clients :=
          (s.clients.map Peer.blindHeld).map fun c : Peer => { c with attached := false } } =
      { s with
        clients := (s.clients.map fun c : Peer => { c with attached := false }).map Peer.blindHeld }
  rw [List.map_map, List.map_map]
  rfl

/-- Whether a writer's `detachAll` saves reads no held text. -/
theorem detachSaves_blindHeld (s : State) : s.blindHeld.detachSaves = s.detachSaves := by
  simp only [State.detachSaves, List.any_map]
  rfl

/-- What output sends the clients reads no held text. -/
theorem broadcast_blindHeld (s : State) (bytes after : List UInt8) :
    (broadcast s.blindHeld bytes after : List (Effect Plan)) = broadcast s bytes after := by
  simp only [broadcast, List.filter_map, List.flatMap_map]
  rfl

/-- What a second ending flushes reads no held text. -/
theorem flushOnly_blindHeld (s : State) :
    (flushOnly s.blindHeld : List (Effect Plan)) = flushOnly s := by
  unfold flushOnly
  rw [broadcast_blindHeld]
  rfl

/-- A session's ending reads no held text. -/
theorem conclude_blindHeld (s : State) (ending : Ending) (keep : Bool) :
    conclude s.blindHeld ending keep =
      ((conclude s ending keep).1.blindHeld, (conclude s ending keep).2) := by
  unfold conclude
  simp only [broadcast_blindHeld]
  simp only [State.blindHeld, List.map_map, List.filter_map, List.flatMap_map]
  rfl

/-- Removing a record commutes with reading the held text as spaces. -/
theorem dropClient_blindHeld (s : State) (id : Nat) :
    (s.dropClient id).blindHeld = s.blindHeld.dropClient id := by
  simp only [State.dropClient, List.filter_map]
  rfl

/-- Counting what the daemon dropped commutes with reading the held text as spaces. -/
theorem countDrop_blindHeld (s : State) (id bytes : Nat) :
    (s.countDrop id bytes).blindHeld = s.blindHeld.countDrop id bytes := by
  show
    { s with
        clients :=
          (s.clients.map fun c : Peer =>
                if c.id == id then { c with dropped := min (c.dropped + bytes) Peer.droppedCap }
                else c).map
            Peer.blindHeld } =
      { s with
        clients :=
          (s.clients.map Peer.blindHeld).map fun c : Peer =>
            if c.id == id then { c with dropped := min (c.dropped + bytes) Peer.droppedCap }
            else c }
  rw [List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  show
    Peer.blindHeld
        (if c.id == id then { c with dropped := min (c.dropped + bytes) Peer.droppedCap } else c) =
      if c.id == id then { c.blindHeld with dropped := min (c.dropped + bytes) Peer.droppedCap }
      else c.blindHeld
  split <;> rfl

/-- A record's removal reads no held text. -/
theorem dropConnection_blindHeld (s : State) (id : Nat) :
    dropConnection s.blindHeld id =
      ((dropConnection s id).1.blindHeld, (dropConnection s id).2) := by
  unfold dropConnection
  dsimp only
  rw [← dropClient_blindHeld, focusEffects_blindHeld, client?_blindHeld, focused_blindHeld]
  simp only [List.any_map, List.all_map, Option.any_map, Function.comp_def]
  split <;> rfl

/-- What a leaving owes the pty reads no held text. -/
theorem inherit_blindHeld (s t : State) (id : Nat) :
    inherit s.blindHeld t.blindHeld id = ((inherit s t id).1.blindHeld, (inherit s t id).2) := by
  unfold inherit
  rw [sizeOwner_blindHeld, sizeOwner_blindHeld, Option.any_map]
  show
    (if s.ended.isNone && (sizeOwner s).any (fun c => c.id == id) then
        match (sizeOwner t).map Peer.blindHeld with
        | some c => resize t.blindHeld c.cols c.rows
        | none => (t.blindHeld, [])
      else (t.blindHeld, [])) =
      _
  split
  · cases sizeOwner t with
    | none => rfl
    | some c => exact resize_blindHeld t c.cols c.rows
  · rfl

/-- A connection's close reads no held text. -/
theorem closeClient_blindHeld (s : State) (id : Nat) :
    closeClient s.blindHeld id = ((closeClient s id).1.blindHeld, (closeClient s id).2) := by
  have drop := dropConnection_blindHeld s id
  have heir := inherit_blindHeld s (dropConnection s id).1 id
  unfold closeClient
  dsimp only
  rw [drop]
  dsimp only
  rw [heir]

/-- The `info` answer reads no held text. -/
theorem infoText_blindHeld (s : State) : infoText s.blindHeld = infoText s := by
  simp only [infoText, infoFields, List.filter_map, List.length_map]
  rfl

/-- A message that carries no input or keys reads no held text: answered in a state whose held text
reads as spaces, it leaves the state it leaves read so, and asks the same effects. -/
theorem onMsg_blindHeld (s : State) (c : Peer) (m : Msg) (hi : ∀ bs, m ≠ .input bs)
    (hk : ∀ ks, m ≠ .keys ks) :
    onMsg s.blindHeld c.blindHeld m = ((onMsg s c m).1.blindHeld, (onMsg s c m).2) := by
  cases m with
  | input bs => exact absurd rfl (hi bs)
  | keys ks => exact absurd rfl (hk ks)
  | attach mode cols rows =>
    unfold onMsg
    dsimp only
    split
    · rfl
    · rw [nextSeq_blindHeld, focused_blindHeld, ←
        setClient_blindHeld s
          { c with
            attached := true, mode, seq := s.nextSeq, cols, rows, joined := Output.passes s.scan }]
      split
      · rename_i ending h1
        have h2 : s.ended = some ending := h1
        simp only [State.setClient, h2]
      · rename_i h1
        have h2 : s.ended = none := h1
        rw [resizeOwned_blindHeld
            {
              s.setClient
                { c with
                  attached := true, mode, seq := s.nextSeq, cols, rows,
                  joined := Output.passes s.scan } with
              attachSeq := s.nextSeq + 1, lookSeq := s.outSeq, asking := false, notice := none,
              finished := none, unseenLines := false }
            { c with
              attached := true, mode, seq := s.nextSeq, cols, rows,
              joined := Output.passes s.scan }]
        dsimp only
        rw [focusEffects_blindHeld]
        simp only [State.setClient, h2]
  | resize cols rows =>
    unfold onMsg
    dsimp only
    split
    · split
      · rw [←
          setClient_blindHeld s
            { c with
              cols, rows }]
      · rfl
    · split
      · rw [freshen_blindHeld s
            { c with
              cols, rows }]
      · exact controlResize_blindHeld s c cols rows
  | wait =>
    unfold onMsg
    dsimp only
    split
    · rfl
    · rw [← setClient_blindHeld s { c with waiting := true }]
  | detachAll =>
    unfold onMsg
    dsimp only
    split
    · rfl
    · refine Prod.ext ?_ ?_
      · show { detachEvery s.blindHeld with dirty := s.dirty && !s.blindHeld.detachSaves } = _
        rw [detachEvery_blindHeld, detachSaves_blindHeld]
      · show
          (if s.ended.isSome then []
              else focusEffects true s.blindHeld.focused (detachEvery s.blindHeld)) ++
              (if s.blindHeld.detachSaves then [.checkpoint] else []) ++
              ((s.clients.map Peer.blindHeld).filter (·.attached) |>.flatMap fun c' =>
                [Effect.send c'.id .detached, .close c'.id]) ++
              [.send c.id .done] =
            _
        rw [detachEvery_blindHeld, focusEffects_blindHeld, focused_blindHeld, detachSaves_blindHeld,
          List.filter_map, List.flatMap_map]
        rfl
  | info =>
    unfold onMsg
    dsimp only
    rw [infoText_blindHeld]
  | _ =>
    unfold onMsg
    dsimp only
    repeat' split
    all_goals rfl

/-- An event that is no message of input or keys reads no held text. -/
theorem step_blindHeld (s : State) (ev : Event) (hi : ∀ id bs, ev ≠ .msg id (.input bs))
    (hk : ∀ id ks, ev ≠ .msg id (.keys ks)) :
    step s.blindHeld ev = ((step s ev).1.blindHeld, (step s ev).2) := by
  cases ev with
  | connected id =>
    simp only [step, List.any_map, Function.comp_def, List.length_map]
    split
    · rfl
    · split
      · rfl
      · simp only [State.blindHeld, List.map_append, List.map_cons, List.map_nil]
        rfl
  | msg id m =>
    simp only [step]
    rw [client?_blindHeld]
    cases s.client? id with
    | none => rfl
    | some c =>
      exact
        onMsg_blindHeld s c m (fun bs h => hi id bs (by rw [h])) (fun ks h => hk id ks (by rw [h]))
  | malformed id =>
    simp only [step]
    rw [client?_blindHeld]
    cases s.client? id with
    | none => rfl
    | some c =>
      rw [closeClient_blindHeld]
      simp only [Option.map_some]
  | closed id =>
    simp only [step]
    rw [closeClient_blindHeld]
  | ptyOut chunk =>
    simp only [step, broadcast_blindHeld]
    simp only [State.blindHeld, List.any_map, List.map_map, Function.comp_def]
    split
    · simp only [List.map_map]
      rfl
    · rfl
  | childExited outcome =>
    simp only [step]
    rw [conclude_blindHeld, flushOnly_blindHeld]
    simp only [List.any_map, Function.comp_def, seenBy]
  | stopped outcome =>
    simp only [step]
    rw [conclude_blindHeld, flushOnly_blindHeld]
  | signal signal =>
    simp only [step]
    rw [conclude_blindHeld, flushOnly_blindHeld]
  | tick now =>
    simp only [step]
    split <;> rfl
  | dropped id
    bytes =>
    show (s.blindHeld.countDrop id bytes, []) = ((s.countDrop id bytes).blindHeld, [])
    rw [countDrop_blindHeld]
  | checkpointFailed
  | checkpointSaved _
  | checkpointLate => exact Prod.ext rfl (showSaves_blindHeld s _)
  | _ => rfl

/-- Two lists joined are empty exactly when both are. -/
theorem append_isEmpty {α : Type} (a b : List α) : (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by
  cases a <;> rfl

/-- Texts that take as many bytes are both empty or neither. -/
theorem isEmpty_of_size {t t' : String} (h : t.utf8ByteSize = t'.utf8ByteSize) :
    t.isEmpty = t'.isEmpty := by
  rw [String.isEmpty_eq_utf8ByteSize_beq_zero, String.isEmpty_eq_utf8ByteSize_beq_zero, h]

/-- A character's UTF-8 bytes are never empty. -/
theorem utf8EncodeChar_isEmpty (c : Char) : (String.utf8EncodeChar c).isEmpty = false := by
  have len := String.length_utf8EncodeChar c
  have pos := c.utf8Size_pos
  cases h : String.utf8EncodeChar c with
  | nil =>
    rw [h, List.length_nil] at len
    omega
  | cons _ _ => rfl

/-- The UTF-8 bytes of characters are empty exactly when there are no characters. -/
theorem flatMap_utf8EncodeChar_isEmpty (l : List Char) :
    (l.flatMap String.utf8EncodeChar).isEmpty = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons c rest =>
    rw [List.flatMap_cons, append_isEmpty, utf8EncodeChar_isEmpty]
    rfl

/-- A paste typed as keys has characters exactly when the text has. -/
theorem typedChars_isEmpty (l : List Char) : (Input.typedChars l).isEmpty = l.isEmpty := by
  unfold Input.typedChars
  split
  · rfl
  · rfl
  · rfl
  · split <;> rfl

/-- A text's characters are empty exactly when the text is. -/
theorem toList_isEmpty (t : String) : t.toList.isEmpty = t.isEmpty := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, String.isEmpty_iff, String.toList_eq_nil_iff]

/-- A paste writes nothing exactly when bracketed paste is off and its text is empty. -/
theorem pasteBytes_isEmpty (m : Input.Modes) (t : String) :
    (Input.pasteBytes m t).isEmpty = (!m.bracketedPaste && t.isEmpty) := by
  unfold Input.pasteBytes
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    rw [Bool.not_eq_true] at h
    rw [h, flatMap_utf8EncodeChar_isEmpty, typedChars_isEmpty, toList_isEmpty]
    rfl

/-- A paste the session encodes writes nothing exactly when bracketed paste is off and its text is
empty. -/
theorem enc_paste_isEmpty (modes : Terminal.Vt.Modes) (size : Nat × Nat) (t : String) :
    (Hears.enc modes size (.paste t)).isEmpty = (!(keyModes modes).bracketedPaste && t.isEmpty) :=
  pasteBytes_isEmpty _ t

/-- Whether a paste writes anything depends on its text only through its size in bytes. -/
theorem enc_paste_size (modes : Terminal.Vt.Modes) (size : Nat × Nat) (t t' : String)
    (h : t.utf8ByteSize = t'.utf8ByteSize) :
    (Hears.enc modes size (.paste t)).isEmpty = (Hears.enc modes size (.paste t')).isEmpty := by
  rw [enc_paste_isEmpty, enc_paste_isEmpty, isEmpty_of_size h]

/-- The session encodes a key event as `Hears.enc` says. -/
theorem encAt_eq (modes : Terminal.Vt.Modes) (size : Nat × Nat) :
    encAt modes size = Hears.enc modes size := by
  funext e
  exact Input.encode_eq_bytes _ _

/-- Whether the text held writes anything, as a paste of its own when any was held, depends on it
only through its size in bytes. -/
theorem held_isEmpty (enc : Input.Event → List UInt8)
    (paste :
      ∀ t t' : String,
        t.utf8ByteSize = t'.utf8ByteSize → (enc (.paste t)).isEmpty = (enc (.paste t')).isEmpty)
    {h h' : String} (size : h.utf8ByteSize = h'.utf8ByteSize) :
    (if h.isEmpty then [] else enc (.paste h)).isEmpty =
      (if h'.isEmpty then [] else enc (.paste h')).isEmpty := by
  rw [isEmpty_of_size size]
  split
  · rfl
  · exact paste _ _ size

/-- Whether keys write anything depends on the text held before them only through its size in bytes,
when a paste's does on its text's. -/
theorem keys_isEmpty_size (enc : Input.Event → List UInt8)
    (paste :
      ∀ t t' : String,
        t.utf8ByteSize = t'.utf8ByteSize → (enc (.paste t)).isEmpty = (enc (.paste t')).isEmpty)
    (ks : List Wire.Key) (h h' : String) (size : h.utf8ByteSize = h'.utf8ByteSize) :
    (Hears.keys enc h ks).isEmpty = (Hears.keys enc h' ks).isEmpty := by
  induction ks generalizing h h' with
  | nil => rfl
  | cons k rest
    ih =>
    have appended : ∀ text : String, (h ++ text).utf8ByteSize = (h' ++ text).utf8ByteSize := by
      intro text
      rw [String.utf8ByteSize_append, String.utf8ByteSize_append, size]
    cases k with
    | piece text =>
      simp only [Hears.keys, size]
      split
      · exact ih _ _ (appended text)
      · rw [append_isEmpty, append_isEmpty, paste _ _ (appended text)]
    | event e =>
      cases e with
      | paste text =>
        simp only [Hears.keys]
        rw [append_isEmpty, append_isEmpty, paste _ _ (appended text)]
      | key k mods =>
        simp only [Hears.keys]
        rw [append_isEmpty, append_isEmpty, append_isEmpty, append_isEmpty,
          held_isEmpty enc paste size]
      | mouse m =>
        simp only [Hears.keys]
        rw [append_isEmpty, append_isEmpty, append_isEmpty, append_isEmpty,
          held_isEmpty enc paste size]

/-- Keys that read alike, after held texts as long in bytes, keep texts as long in bytes. -/
theorem kept_size (h h' : String) (ks ks' : List Wire.Key) (size : h.utf8ByteSize = h'.utf8ByteSize)
    (blind : ks.map Wire.Key.blind = ks'.map Wire.Key.blind) :
    (Hears.kept h ks).utf8ByteSize = (Hears.kept h' ks').utf8ByteSize := by
  induction ks generalizing h h' ks' with
  | nil =>
    cases ks' with
    | nil => exact size
    | cons _ _ => cases blind
  | cons k rest ih =>
    cases ks' with
    | nil => cases blind
    | cons k' rest' =>
      simp only [List.map_cons, List.cons.injEq] at blind
      obtain ⟨hk, hrest⟩ := blind
      cases k with
      | piece text =>
        cases k' with
        | piece
          text' =>
          have ht : text.utf8ByteSize = text'.utf8ByteSize := by
            have e := congrArg String.utf8ByteSize (Wire.Key.piece.inj hk)
            rwa [utf8ByteSize_spaces, utf8ByteSize_spaces] at e
          simp only [Hears.kept]
          apply ih
          · rw [size, ht]
            split
            · rw [String.utf8ByteSize_append, String.utf8ByteSize_append, size, ht]
            · rfl
          · exact hrest
        | event _ => cases hk
      | event e =>
        cases k' with
        | piece _ => cases hk
        | event e' =>
          simp only [Hears.kept]
          exact ih _ _ _ rfl hrest

/-- Records that read alike hold texts as long in bytes. -/
theorem Peer.held_size {c c' : Peer} (hc : c.blindHeld = c'.blindHeld) :
    c.held.utf8ByteSize = c'.held.utf8ByteSize := by
  have e : (blindText c.held).utf8ByteSize = (blindText c'.held).utf8ByteSize :=
    congrArg (fun p : Peer => p.held.utf8ByteSize) hc
  rwa [utf8ByteSize_blindText, utf8ByteSize_blindText] at e

/-- Records that read alike are the same once they hold the same text. -/
theorem Peer.with_held {c c' : Peer} (hc : c.blindHeld = c'.blindHeld) (t : String) :
    ({ c with held := t } : Peer) = { c' with held := t } := by
  show ({ c.blindHeld with held := t } : Peer) = { c'.blindHeld with held := t }
  rw [hc]

/-- Making a connection the one active last, from states and records that read alike, leaves states
and records that read alike and asks the same resize. -/
theorem freshen_typed {s s' : State} {c c' : Peer} (alike : s.blindHeld = s'.blindHeld)
    (hc : c.blindHeld = c'.blindHeld) :
    (freshen s c).1.blindHeld = (freshen s' c').1.blindHeld ∧
      (freshen s c).2.1.blindHeld = (freshen s' c').2.1.blindHeld ∧
      (freshen s c).2.2 = (freshen s' c').2.2 := by
  have e := freshen_blindHeld s c
  rw [alike, hc, freshen_blindHeld s' c'] at e
  simp only [Prod.mk.injEq] at e
  exact ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩

/-- A connection made the one active last, or not, as `b` says, from states and records that read
alike, leaves states and records that read alike and asks the same effects. -/
theorem chosen_typed {s s' : State} {c c' : Peer} (alike : s.blindHeld = s'.blindHeld)
    (hc : c.blindHeld = c'.blindHeld) (b : Bool) :
    (if b then freshen s c else (s, c, [])).1.blindHeld =
        (if b then freshen s' c' else (s', c', [])).1.blindHeld ∧
      (if b then freshen s c else (s, c, [])).2.1.blindHeld =
        (if b then freshen s' c' else (s', c', [])).2.1.blindHeld ∧
      (if b then freshen s c else (s, c, [])).2.2 =
        (if b then freshen s' c' else (s', c', [])).2.2 := by
  cases b
  · exact ⟨alike, hc, rfl⟩
  · exact freshen_typed alike hc

/-- A record put back with held texts as long, after states and records that read alike, leaves
states that read alike. -/
theorem tail_typed {r r' : State × Peer × List (Effect Plan)} (h1 : r.1.blindHeld = r'.1.blindHeld)
    (h2 : r.2.1.blindHeld = r'.2.1.blindHeld) {t t' : String} (ht : blindText t = blindText t') :
    (r.1.setClient { r.2.1 with held := t }).blindHeld =
      (r'.1.setClient { r'.2.1 with held := t' }).blindHeld := by
  rw [setClient_blindHeld, setClient_blindHeld, h1]
  show
    r'.1.blindHeld.setClient { r.2.1 with held := blindText t } =
      r'.1.blindHeld.setClient { r'.2.1 with held := blindText t' }
  rw [ht, Peer.with_held h2]

/-- Keys alike in what they decide, after held texts as long, take the size alike. -/
theorem takes_typed (modes : Terminal.Vt.Modes) (size : Nat × Nat) {h h' : String}
    {ks ks' : List Wire.Key} (hs : h.utf8ByteSize = h'.utf8ByteSize)
    (acts :
      ∀ modes size held,
        Typed.acts modes size held (.keys ks) = Typed.acts modes size held (.keys ks')) :
    (ks.any Wire.Key.isPiece || !(Hears.keys (encAt modes size) h ks).isEmpty) =
      (ks'.any Wire.Key.isPiece || !(Hears.keys (encAt modes size) h' ks').isEmpty) := by
  rw [encAt_eq]
  have a :
    (ks.any Wire.Key.isPiece || !(Hears.keys (Hears.enc modes size) h ks).isEmpty) =
      (ks'.any Wire.Key.isPiece || !(Hears.keys (Hears.enc modes size) h ks').isEmpty) :=
    congrArg Prod.snd (acts modes size h)
  rw [a, keys_isEmpty_size _ (enc_paste_size modes size) ks' h h' hs]

/-- Keys alike in what they decide, after held texts as long, write the program anything alike. -/
theorem bytes_typed (modes : Terminal.Vt.Modes) (size : Nat × Nat) {h h' : String}
    {ks ks' : List Wire.Key} (hs : h.utf8ByteSize = h'.utf8ByteSize)
    (acts :
      ∀ modes size held,
        Typed.acts modes size held (.keys ks) = Typed.acts modes size held (.keys ks')) :
    (Hears.keys (encAt modes size) h ks).isEmpty =
      (Hears.keys (encAt modes size) h' ks').isEmpty := by
  rw [encAt_eq]
  have a :
    (!(Hears.keys (Hears.enc modes size) h ks).isEmpty) =
      !(Hears.keys (Hears.enc modes size) h ks').isEmpty :=
    congrArg Prod.fst (acts modes size h)
  rw [Bool.not_inj a, keys_isEmpty_size _ (enc_paste_size modes size) ks' h h' hs]

/-- Keys that are alike in what they decide take the session's size alike, from states and records
that read alike. -/
theorem takesSize_typed {s s' : State} {c c' : Peer} {ks ks' : List Wire.Key}
    (alike : s.blindHeld = s'.blindHeld) (hc : c.blindHeld = c'.blindHeld)
    (acts :
      ∀ modes size held,
        Typed.acts modes size held (.keys ks) = Typed.acts modes size held (.keys ks')) :
    takesSize s c ks = takesSize s' c' ks' := by
  have hvt : s.vt = s'.vt := (congrArg StateRec.vt alike :)
  have hsizes : c.sizes = c'.sizes := (congrArg Peer.sizes hc :)
  have hcols : c.cols = c'.cols := (congrArg Peer.cols hc :)
  have hrows : c.rows = c'.rows := (congrArg Peer.rows hc :)
  unfold takesSize
  rw [hvt, hsizes, hcols, hrows]
  exact takes_typed _ _ (Peer.held_size hc) acts

/-- Two inputs answered from states and records that read alike leave states that read alike and ask
the same effects but for what they write the program. -/
theorem onMsg_input_typed {s s' : State} {c c' : Peer} (a b : List UInt8)
    (alike : s.blindHeld = s'.blindHeld) (hc : c.blindHeld = c'.blindHeld) :
    (onMsg s c (.input a)).1.blindHeld = (onMsg s' c' (.input b)).1.blindHeld ∧
      (onMsg s c (.input a)).2.map Effect.blind = (onMsg s' c' (.input b)).2.map Effect.blind := by
  have hended : s.ended = s'.ended := (congrArg StateRec.ended alike :)
  have hmode : c.mode = c'.mode := (congrArg Peer.mode hc :)
  have hatt : c.attached = c'.attached := (congrArg Peer.attached hc :)
  have hid : c.id = c'.id := (congrArg Peer.id hc :)
  unfold onMsg
  dsimp only
  rw [hended, hmode, hatt]
  cases s'.ended with
  | some ending =>
    dsimp only
    exact ⟨alike, by rw [hid]⟩
  | none =>
    dsimp only
    split
    · exact ⟨alike, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := chosen_typed alike hc c'.attached
      refine ⟨tail_typed h1 h2 rfl, ?_⟩
      rw [List.map_append, List.map_append, h3, hid]
      rfl

/-- What keys write the program, or nothing, reads alike whatever bytes they write. -/
theorem typed_blind (c : Bool) (id : Nat) (B B' : List UInt8) :
    (if c then [] else [Effect.typePty id B]).map (Effect.blind (Plan := Plan)) =
      (if c then [] else [Effect.typePty id B']).map Effect.blind := by
  cases c <;> rfl

/-- Two lists of keys that read alike and are alike in what they decide, answered from states and
records that read alike, leave states that read alike and ask the same effects but for what they
write the program. -/
theorem onMsg_keys_typed {s s' : State} {c c' : Peer} {ks ks' : List Wire.Key}
    (alike : s.blindHeld = s'.blindHeld) (hc : c.blindHeld = c'.blindHeld)
    (blind : ks.map Wire.Key.blind = ks'.map Wire.Key.blind)
    (acts :
      ∀ modes size held,
        Typed.acts modes size held (.keys ks) = Typed.acts modes size held (.keys ks')) :
    (onMsg s c (.keys ks)).1.blindHeld = (onMsg s' c' (.keys ks')).1.blindHeld ∧
      (onMsg s c (.keys ks)).2.map Effect.blind = (onMsg s' c' (.keys ks')).2.map Effect.blind := by
  have hended : s.ended = s'.ended := (congrArg StateRec.ended alike :)
  have hmode : c.mode = c'.mode := (congrArg Peer.mode hc :)
  have hatt : c.attached = c'.attached := (congrArg Peer.attached hc :)
  have hid : c.id = c'.id := (congrArg Peer.id hc :)
  have takes := takesSize_typed alike hc acts
  unfold onMsg
  dsimp only
  rw [hended, hmode, hatt, takes]
  cases s'.ended with
  | some ending =>
    dsimp only
    exact ⟨alike, by rw [hid]⟩
  | none =>
    dsimp only
    split
    · exact ⟨alike, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := chosen_typed alike hc (c'.attached && takesSize s' c' ks')
      have hvt :
        (if c'.attached && takesSize s' c' ks' then freshen s c else (s, c, [])).1.vt =
          (if c'.attached && takesSize s' c' ks' then freshen s' c' else (s', c', [])).1.vt :=
        (congrArg StateRec.vt h1 :)
      refine ⟨tail_typed h1 h2 (blindText_eq (kept_size _ _ ks ks' (Peer.held_size hc) blind)), ?_⟩
      rw [List.map_append, List.map_append, h3, hvt, hid, bytes_typed _ _ (Peer.held_size hc) acts]
      congr 1
      exact typed_blind _ _ _ _

/-- Two messages that read the same but for their input are the same message that carries neither,
two inputs, or two lists of keys that read alike. -/
theorem Msg.blind_cases {m m' : Msg} (h : m.blind = m'.blind) :
    (m = m' ∧ (∀ bs, m ≠ .input bs) ∧ ∀ ks, m ≠ .keys ks) ∨
      (∃ a b, m = .input a ∧ m' = .input b) ∨
      ∃ a b, m = .keys a ∧ m' = .keys b ∧ a.map Wire.Key.blind = b.map Wire.Key.blind := by
  cases m with
  | input a =>
    cases m' with
    | input b => exact .inr (.inl ⟨a, b, rfl, rfl⟩)
    | _ => simp [Msg.blind] at h
  | keys a =>
    cases m' with
    | keys b =>
      simp only [Msg.blind, Msg.keys.injEq] at h
      exact .inr (.inr ⟨a, b, rfl, rfl, h⟩)
    | _ => simp [Msg.blind] at h
  | _ =>
    refine .inl ⟨?_, fun _ e => (by cases e), fun _ e => (by cases e)⟩
    cases m' with
    | input b => simp [Msg.blind] at h
    | keys b => simp [Msg.blind] at h
    | _ => simp_all [Msg.blind]

/-- Two messages that read the same but for their input, alike in what it decides, answered from
states and records that read alike, leave states that read alike and ask the same effects but for
what they write the program. -/
theorem onMsg_typed {s s' : State} {c c' : Peer} {m m' : Msg} (alike : s.blindHeld = s'.blindHeld)
    (hc : c.blindHeld = c'.blindHeld) (blind : m.blind = m'.blind)
    (acts : ∀ modes size held, Typed.acts modes size held m = Typed.acts modes size held m') :
    (onMsg s c m).1.blindHeld = (onMsg s' c' m').1.blindHeld ∧
      (onMsg s c m).2.map Effect.blind = (onMsg s' c' m').2.map Effect.blind := by
  rcases Msg.blind_cases blind with ⟨rfl, hi, hk⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl, hb⟩
  · have e := onMsg_blindHeld s c m hi hk
    rw [alike, hc, onMsg_blindHeld s' c' m hi hk] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact ⟨e1.symm, by rw [e2]⟩
  · exact onMsg_input_typed a b alike hc
  · exact onMsg_keys_typed alike hc hb acts

/-- Two messages from one connection that read the same but for their input, alike in what it
decides, lead states that read alike to states that read alike, with the same effects but for what
they write the program. -/
theorem step_msg_typed {s s' : State} (id : Nat) {m m' : Msg} (alike : s.blindHeld = s'.blindHeld)
    (blind : m.blind = m'.blind)
    (acts : ∀ modes size held, Typed.acts modes size held m = Typed.acts modes size held m') :
    (step s (.msg id m)).1.blindHeld = (step s' (.msg id m')).1.blindHeld ∧
      (step s (.msg id m)).2.map Effect.blind = (step s' (.msg id m')).2.map Effect.blind := by
  have hcl : (s.client? id).map Peer.blindHeld = (s'.client? id).map Peer.blindHeld := by
    rw [← client?_blindHeld, ← client?_blindHeld, alike]
  simp only [step]
  cases hs : s.client? id with
  | none =>
    cases hs' : s'.client? id with
    | none => exact ⟨alike, rfl⟩
    | some c' =>
      rw [hs, hs'] at hcl
      cases hcl
  | some c =>
    cases hs' : s'.client? id with
    | none =>
      rw [hs, hs'] at hcl
      cases hcl
    | some c' =>
      rw [hs, hs'] at hcl
      exact onMsg_typed alike (Option.some.inj hcl) blind acts

/-- Two traces that differ at most in input, from states that read alike, end in states that read
alike, with the same effects but for what they write the program. -/
theorem trace_typed (s s' : State) (alike : s.blindHeld = s'.blindHeld) (evs evs' : List Event)
    (typed : Typed evs evs') :
    (trace step s evs).1.blindHeld = (trace step s' evs').1.blindHeld ∧
      (trace step s evs).2.map Effect.blind = (trace step s' evs').2.map Effect.blind := by
  induction typed generalizing s s' with
  | nil => exact ⟨alike, rfl⟩
  | @same ev evs evs' _
    ih =>
    have h :
      (step s ev).1.blindHeld = (step s' ev).1.blindHeld ∧
        (step s ev).2.map Effect.blind = (step s' ev).2.map Effect.blind := by
      by_cases hm : ∃ id m, ev = .msg id m
      · obtain ⟨id, m, rfl⟩ := hm
        exact step_msg_typed id alike rfl (fun _ _ _ => rfl)
      · have hi : ∀ id bs, ev ≠ .msg id (.input bs) := fun id _ e => hm ⟨id, _, e⟩
        have hk : ∀ id ks, ev ≠ .msg id (.keys ks) := fun id _ e => hm ⟨id, _, e⟩
        have e := step_blindHeld s ev hi hk
        rw [alike, step_blindHeld s' ev hi hk] at e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact ⟨e1.symm, by rw [e2]⟩
    obtain ⟨h1, h2⟩ := ih (step s ev).1 (step s' ev).1 h.1
    simp only [trace, List.map_append]
    exact ⟨h1, by rw [h.2, h2]⟩
  | @msg id m m' _ _ blind acts evs evs' _
    ih =>
    obtain ⟨hs, he⟩ := step_msg_typed id alike blind acts
    obtain ⟨h1, h2⟩ := ih _ _ hs
    simp only [trace, List.map_append]
    exact ⟨h1, by rw [he, h2]⟩

/-- Lists of records that read alike once their held text is dropped, and that hold the same
texts, are the same. -/
theorem peers_eq_of_unheld :
    ∀ {l l' : List Peer},
      l.map Peer.unheld = l'.map Peer.unheld → l.map (·.held) = l'.map (·.held) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | c :: l, c' :: l', h, held => by
    simp only [List.map_cons, List.cons.injEq] at h held
    have hc : c = c' := by
      have e : ({ c.unheld with held := c.held } : Peer) = { c'.unheld with held := c'.held } := by
        rw [h.1, held.1]
      exact e
    rw [hc, peers_eq_of_unheld h.2 held.2]

/-- States that are the same once their records' held text is dropped, and whose records hold the
same texts, are the same. -/
theorem State.eq_of_unheld {s s' : State} (h : s.unheld = s'.unheld)
    (held : (State.peers s).map (·.held) = (State.peers s').map (·.held)) : s = s' := by
  have hl : s.clients = s'.clients := peers_eq_of_unheld (congrArg StateRec.clients h :) held
  have e :
    ({ s.unheld with clients := s.clients } : State) =
      { s'.unheld with clients := s'.clients } := by
    rw [h, hl]
  exact e

/-- **Typed input is never recorded**: two traces from one state, whose events differ at most in
the input their messages carry, end in the same state once its records' held text is dropped, and
ask the same effects but for what they write the program. -/
theorem trace_typed_unheld (s : State) (evs evs' : List Event) (typed : Typed evs evs') :
    (trace step s evs).1.unheld = (trace step s evs').1.unheld ∧
      (trace step s evs).2.map Effect.blind = (trace step s evs').2.map Effect.blind := by
  obtain ⟨st, eff⟩ := trace_typed s s rfl evs evs' typed
  refine ⟨?_, eff⟩
  rw [← State.unheld_blindHeld, st, State.unheld_blindHeld]

end Linger.Session
