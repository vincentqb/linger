module

public import Linger.App.CoreSpec.Remote
import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Codec
import all Linger.App.CoreCode.Serve
import all Linger.App.Proofs.Serve
import all Linger.Session.Proofs.Wire
import all Linger.Session.CoreCode.Wire
import all Linger.Display.CoreCode.Listing

/-! # A session's terminal as bytes: the stream carries exactly what an attach client writes

What `serve`'s base64 encoder writes, its decoder reads back. The first bytes an attach client
writes of an attach's session answer the attach's request and wait for its subscriber, and later
ones wait after those that waited; a free writer sends what waits, as one update whose `data`
decodes to it, and then nothing waits. When the attach ends, one not yet opened answers its request
with what it found and what its request said, as a call's result shows them, and an open one's last
update carries what waits and `closed`, how the attach ended, as the spec says (`endResult`). -/

namespace Linger.App.Serve

/-! ## Base64 -/

/-- The characters of the padded base64 of `bytes`. -/
def Base64.chars : List UInt8 → List Char
  | a :: b :: c :: rest =>
    Base64.char (a.toNat / 4) ::
      Base64.char (a.toNat % 4 * 16 + b.toNat / 16) ::
      Base64.char (b.toNat % 16 * 4 + c.toNat / 64) ::
      Base64.char (c.toNat % 64) :: Base64.chars rest
  | [a, b] =>
    [Base64.char (a.toNat / 4), Base64.char (a.toNat % 4 * 16 + b.toNat / 16),
      Base64.char (b.toNat % 16 * 4), '=']
  | [a] => [Base64.char (a.toNat / 4), Base64.char (a.toNat % 4 * 16), '=', '=']
  | [] => []

/-- What the encoder writes after `out` is `out`, then the base64 of the bytes. -/
theorem Base64.encodeTo_toList :
    ∀ (out : String) (bytes : List UInt8),
      (Base64.encodeTo out bytes).toList = out.toList ++ Base64.chars bytes
  | out, a :: b :: c :: rest => by
    unfold Base64.encodeTo
    rw [Base64.encodeTo_toList _ rest]
    simp [String.toList_push, Base64.chars]
  | out, [a, b] => by simp [Base64.encodeTo, String.toList_push, Base64.chars]
  | out, [a] => by simp [Base64.encodeTo, String.toList_push, Base64.chars]
  | out, [] => by simp [Base64.encodeTo, Base64.chars]

/-- Each base64 digit reads back as its value. -/
theorem Base64.digit_char_fin : ∀ n : Fin 64, Base64.digit (Base64.char n.val) = some n.val := by
  decide

/-- No base64 digit is the padding character. -/
theorem Base64.char_ne_pad_fin : ∀ n : Fin 64, Base64.char n.val ≠ '=' := by decide

/-- The base64 digit of a value below 64 reads back as the value. -/
theorem Base64.digit_char {n : Nat} (h : n < 64) : Base64.digit (Base64.char n) = some n :=
  Base64.digit_char_fin ⟨n, h⟩

/-- The base64 digit of a value below 64 is no padding. -/
theorem Base64.char_ne_pad {n : Nat} (h : n < 64) : Base64.char n ≠ '=' :=
  Base64.char_ne_pad_fin ⟨n, h⟩

/-- The base64 of bytes decodes to the bytes. -/
theorem Base64.decode_chars : ∀ bytes : List UInt8, Base64.decode (Base64.chars bytes) = some bytes
  | a :: b :: c :: rest => by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have h1 : a.toNat / 4 < 64 := by omega
    have h2 : a.toNat % 4 * 16 + b.toNat / 16 < 64 := by omega
    have h3 : b.toNat % 16 * 4 + c.toNat / 64 < 64 := by omega
    have h4 : c.toNat % 64 < 64 := by omega
    simp only [Base64.chars]
    rw [Base64.decode.eq_4 _ _ _ _ _ (fun _ d _ => Base64.char_ne_pad h4 d) fun d _ =>
        Base64.char_ne_pad h4 d]
    simp only [Base64.digit_char h1, Base64.digit_char h2, Base64.digit_char h3,
      Base64.digit_char h4, Base64.decode_chars rest]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp [UInt8.toNat_ofNat] <;> omega
  | [a, b] => by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have h1 : a.toNat / 4 < 64 := by omega
    have h2 : a.toNat % 4 * 16 + b.toNat / 16 < 64 := by omega
    have h3 : b.toNat % 16 * 4 < 64 := by omega
    simp only [Base64.chars]
    rw [Base64.decode.eq_3 _ _ _ (Base64.char_ne_pad h3)]
    simp only [Base64.digit_char h1, Base64.digit_char h2, Base64.digit_char h3]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp [UInt8.toNat_ofNat] <;> omega
  | [a] => by
    have ha := a.toNat_lt
    have h1 : a.toNat / 4 < 64 := by omega
    have h2 : a.toNat % 4 * 16 < 64 := by omega
    simp only [Base64.chars]
    rw [Base64.decode.eq_2]
    simp only [Base64.digit_char h1, Base64.digit_char h2]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      List.cons.injEq, and_true]
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_ofNat]
    omega
  | [] => by simp [Base64.chars, Base64.decode]

/-- **What `serve` encodes in base64, `Base64.decode` reads back.** -/
theorem Base64.decode_encode (bytes : List UInt8) :
    Base64.decode (Base64.encode bytes).toList = some bytes := by
  rw [Base64.encode, Base64.encodeTo_toList]
  simpa using Base64.decode_chars bytes

/-- **One byte's input frames**: one frame, of that byte. -/
theorem inputFrames_single (b : UInt8) : Session.Wire.inputFrames [b] = [.input [b]] := by
  simp [Session.Wire.inputFrames, Session.Wire.inputChunks, Session.Wire.inputChunk]

/-! ## The stream -/

/-- An update of an attach's stream is the spec's object of it. -/
theorem Output.update_eq (id : Id) (bytes : List UInt8) (closed : Option Result) :
    Output.update id bytes closed =
      Output.json { closed? := closed, data := Base64.encode bytes, subscription := id } :=
  toValue_output _

/-- An update of an attach's stream carries its bytes, closed or not. -/
theorem Output.update_carries (id : Id) (bytes : List UInt8) (closed : Option Result) :
    Carries id bytes (Output.update id bytes closed) := by
  refine ⟨output_update_names id bytes closed, Base64.encode bytes, ?_, Base64.decode_encode bytes⟩
  rw [Output.update_eq]
  cases closed <;> simp [Output.json, member?_tableOf, optional, List.lookup]

/-- An update of an attach's stream that does not close it carries no `closed`. -/
theorem Output.update_open (id : Id) (bytes : List UInt8) :
    member? "closed" (Output.update id bytes) = none := by
  rw [Output.update_eq]
  simp [Output.json, member?_tableOf, optional, List.lookup]

/-- The stream's last update carries `closed`, with how the attach ended. -/
theorem Output.update_closing (id : Id) (bytes : List UInt8) (closed : Result) :
    member? "closed" (Output.update id bytes (some closed)) = some closed.json := by
  rw [Output.update_eq]
  simp [Output.json, member?_tableOf, optional, List.lookup]

/-! ## How a watch ends -/

/-- What `serve`'s code shows of what a request found and said (`foundShows`) is what a call's
result shows of it as the spec says (`callShows`), of text clean as `Render.textChar` makes it,
`serve`'s records of rows and an ending's fields (`Session.endingFields`). -/
theorem foundShows_eq (found : Api.Found) (said : Log String) :
    foundShows found said =
      callShows Terminal.Render.textChar records Linger.Session.endingFields found said := by
  cases found <;> rfl

/-- How `serve`'s code ends a watch (`closedResult`) is how the spec says it ends (`endResult`). -/
theorem closedResult_eq (found : Api.Found) (said : Log String) :
    closedResult found said =
      endResult Api.answer Os.Answer.code Terminal.Render.textChar records
        Linger.Session.endingFields found said := by
  rw [closedResult, foundShows_eq]
  rfl

/-- `serve`'s records of one row are one record, so that a session's ending shows a record of its
fields. -/
theorem records_one (row : List (String × String)) : ∃ record, records [row] = [record] := ⟨_, rfl⟩

/-- What a value holds under `key` once its member `key` is made with `f` is what it held there, made
with `f`. -/
theorem member?_withMember (key : String) (f : ExactJSON.Value → ExactJSON.Value)
    (v : ExactJSON.Value) : member? key (Remote.withMember key f v) = (member? key v).map f := by
  cases v with
  | table ms =>
    show member? key (ExactJSON.Value.tableOf _) = (ms.toList.lookup key).map f
    rw [member?_tableOf]
    induction ms.toList with
    | nil => rfl
    | cons m rest ih =>
      by_cases same : m.1 = key
      · simp [List.lookup, same]
      · have other : (key == m.1) = false := beq_false_of_ne fun h => same h.symm
        simp [List.lookup, same, other, ih]
  | _ => rfl

/-- A table with its member `key` made with `f` is the table of its members, `key`'s made with
`f`. -/
theorem withMember_tableOf (key : String) (f : ExactJSON.Value → ExactJSON.Value)
    (l : List (String × ExactJSON.Value)) :
    Remote.withMember key f (ExactJSON.Value.tableOf l) =
      ExactJSON.Value.tableOf (l.map fun m => if m.1 = key then (m.1, f m.2) else m) := by
  obtain ⟨ms, eq, listed⟩ := tableOf_members l
  rw [eq]
  exact tableOf_ext fun k => by rw [lookup_mapAt, lookup_mapAt, listed]

/-- A size of rows and columns as a wrong relay reads it: each at most 1000. -/
theorem cappedSize_pair (rows cols : Int) :
    Remote.cappedSize (.array #[.integer rows, .integer cols]) =
      .array #[.integer (min rows 1000), .integer (min cols 1000)] := rfl

/-- **A stream's last update whose `closed` is made `v` says that the attach ended as `v` says.** -/
theorem Output.update_withClosed (v : ExactJSON.Value) (id : Id) (bytes : List UInt8)
    (closed : Result) :
    member? "closed"
        (Remote.withMember "closed" (fun _ => v) (Output.update id bytes (some closed))) =
      some v := by
  rw [member?_withMember, Output.update_eq]
  simp [Output.json, member?_tableOf, optional, List.lookup]

/-- A free writer sends an open attach what waits for its subscriber, as one update with no
`closed`, and then nothing waits. -/
theorem flush_stream (s : State) (version : String) (id : Id) (readOnly : Bool)
    (pending : List UInt8) (link : Link) (ready : s.phase = .ready version)
    (holds : s.watching id = some (.stream readOnly pending link)) :
    (step s (.flush id)).2 =
        (if pending = [] then [] else [.notify "session/output" (Output.update id pending)]) ∧
      (step s (.flush id)).1.watching id = some (.stream readOnly [] link) := by
  refine ⟨?_, ?_⟩ <;> simp [step, flushed, ready, holds, setWatch_watching]

/-- **The first bytes of an attach's session answer its request `done`**, and wait for its
subscriber; the attach opens with a link that awaits nothing, to the host its target names, if
any. -/
theorem read_attaching (s : State) (version : String) (id : Id) (readOnly : Bool)
    (host : Option String) (bytes : List UInt8) (ready : s.phase = .ready version)
    (asked : s.watching id = some (.attaching readOnly host)) :
    (step s (.read id bytes)).2 = [.answer id (result .done {})] ∧
      (step s (.read id bytes)).1.watching id =
        some (.stream readOnly bytes (Link.fresh host)) := by
  refine ⟨?_, ?_⟩ <;> simp [step, readAttach, ready, asked, setWatch_watching]

/-- **Later bytes of an attach's session wait for its subscriber**, after those that waited, in
order, and nothing is sent. -/
theorem read_stream (s : State) (version : String) (id : Id) (readOnly : Bool)
    (pending bytes : List UInt8) (link : Link) (ready : s.phase = .ready version)
    (holds : s.watching id = some (.stream readOnly pending link)) :
    (step s (.read id bytes)).2 = [] ∧
      (step s (.read id bytes)).1.watching id =
        some (.stream readOnly (pending ++ bytes) link) := by
  refine ⟨?_, ?_⟩ <;> simp [step, readAttach, ready, holds, setWatch_watching]

/-! ## Output frames -/

/-- An attach client writes nothing of no message. -/
theorem shown_nil : Session.Wire.shown [] = [] := rfl

/-- An attach client writes the bytes of an output, then what follows it. -/
theorem shown_cons_output (bytes : List UInt8) (rest : List Session.Wire.Msg) :
    Session.Wire.shown (.output bytes :: rest) = bytes ++ Session.Wire.shown rest := rfl

/-- An attach client writes all of the bytes output frames carry, then what follows. -/
theorem shown_outputFrames (bytes : List UInt8) (rest : List Session.Wire.Msg) :
    Session.Wire.shown (Remote.outputFrames bytes ++ rest) = bytes ++ Session.Wire.shown rest := by
  unfold Remote.outputFrames
  conv =>
    rhs; rw [← Session.Wire.inputChunks_flatten bytes]
  induction Session.Wire.inputChunks bytes with
  | nil => simp
  | cons chunk chunks ih => simp [shown_cons_output, ih]

/-- Output frames fit a frame. -/
theorem outputFrames_fit (bytes : List UInt8) : ∀ m ∈ Remote.outputFrames bytes, m.Fits := by
  intro m member
  simp only [Remote.outputFrames, List.mem_map] at member
  obtain ⟨chunk, inChunks, rfl⟩ := member
  have short := Session.Wire.inputChunks_length_le bytes chunk inChunks
  simp only [Session.Wire.Msg.Fits, Session.Wire.maxPayload]
  simp only [Session.Wire.inputChunk] at short
  omega

/-! ## The attach's end -/

/-- **An attach that ends before it opened answers its request** with what it found, never `done`,
and what it said, as a call's result shows them, and is held no more. -/
theorem unwatched_attaching (s : State) (version : String) (id : Id) (readOnly : Bool)
    (host : Option String) (found : Api.Found) (said : Log String)
    (ready : s.phase = .ready version) (asked : s.watching id = some (.attaching readOnly host)) :
    (step s (.unwatched id found said)).2 =
        [.answer id (result (neverOpened found) (foundShows found said))] ∧
      (step s (.unwatched id found said)).1.watching id = none := by
  refine ⟨?_, ?_⟩ <;> simp [step, unwatched, ready, asked, dropWatch_watching]

/-- **An open attach that ends answers every control its link awaits that its session did not
answer it, then sends its last update**, what waits and `closed` with what it found and what its
request said, and is held no more. -/
theorem unwatched_stream (s : State) (version : String) (id : Id) (readOnly : Bool)
    (pending : List UInt8) (link : Link) (found : Api.Found) (said : Log String)
    (ready : s.phase = .ready version)
    (holds : s.watching id = some (.stream readOnly pending link)) :
    (step s (.unwatched id found said)).2 =
        link.settle ++
          [.notify "session/output" (Output.update id pending (some (closedResult found said)))] ∧
      (step s (.unwatched id found said)).1.watching id = none := by
  refine ⟨?_, ?_⟩ <;> simp [step, unwatched, ready, holds, dropWatch_watching]

/-- **An attach's stream is exact, for every session an attach reaches**: the first bytes of its
session answer its request and wait for its subscriber, and later ones wait after those; a free
writer sends what waits, as one update without `closed`; and the attach's end answers a request not
yet answered with what it found and what its request said, or answers the controls its link awaits,
then sends the last update, which carries what waits and `closed`, how the attach ended
(`endResult`). -/
theorem attach_stream (s : State) (version : String) (id : Id) (pending bytes : List UInt8)
    (found : Api.Found) (said : Log String) (ready : s.phase = .ready version) :
    AttachStream State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
      records Linger.Session.endingFields s id pending bytes found said := by
  intro readOnly host link
  refine ⟨fun asked => ?_, fun holds => ?_⟩
  · obtain ⟨answered, dropped⟩ :=
      unwatched_attaching s version id readOnly host found said ready asked
    obtain ⟨opened, waits⟩ := read_attaching s version id readOnly host bytes ready asked
    rw [foundShows_eq] at answered
    exact ⟨opened, waits, answered, dropped⟩
  · obtain ⟨last, dropped⟩ :=
      unwatched_stream s version id readOnly pending link found said ready holds
    obtain ⟨silent, waits⟩ := read_stream s version id readOnly pending bytes link ready holds
    obtain ⟨sent, after⟩ := flush_stream s version id readOnly pending link ready holds
    refine
      ⟨silent, waits, ?_, ?_, after,
        ⟨_, last, Output.update_carries id pending _, by
          rw [Output.update_closing, closedResult_eq]⟩,
        dropped⟩
    · intro empty
      simp [sent, empty]
    · intro waiting
      exact
        ⟨_, by simp [sent, waiting], Output.update_carries id pending none,
          Output.update_open id pending⟩

end Linger.App.Serve
