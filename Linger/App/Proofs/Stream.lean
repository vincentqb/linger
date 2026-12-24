module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Codec
import all Linger.App.CoreCode.Serve
import all Linger.App.Proofs.Serve
import all Linger.Session.Proofs.Wire
import all Linger.Session.CoreCode.Wire
import all Linger.Display.CoreCode.Listing

/-! # A session's terminal as bytes: the stream carries exactly what an attach client writes

What `serve`'s base64 encoder writes, its decoder reads back. A read of an attach's connection adds
to what waits for the subscriber exactly the bytes an attach client writes of the messages the
read's bytes end, the first read answers the attach's request, and once a message ends the attach,
or the framing breaks, the stream's last update carries what waited and `closed`; a free writer
sends what waits, as one update whose `data` decodes to it, and then nothing waits. A screen an
attach shows, an ended session's or a read-only attach's of a saved one, is read as its output
frames (`paint`), which leave exactly its bytes waiting; and when the attach ends, one not yet
opened answers its request with what it found and what its request said, as a call's result shows
them, and an open one's last update carries what waits and `closed`, how the attach ended, as the
spec says (`endResult`). -/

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

/-- What an attach found when a read's messages end it, in `serve`'s code (`stopFound`), is what
the spec says it found (`Stop.found`). -/
theorem stopFound_eq (messages : List Session.Wire.Msg) :
    stopFound messages = Stop.found messages := rfl

/-- **A read of an attach's connection is `Streamed`**, for an attach the connection holds, its
request having said `said` as of the read. -/
theorem streamed_spec (s : State) (id : Id) (readOnly : Bool) (link : Link)
    (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (said : Log String)
    (held : (s.watching id).isSome) :
    Streamed readOnly link Session.Wire.Decoder.feed Session.Wire.Decoder.errored (result .done {})
      (fun f =>
        endResult Api.answer Os.Answer.code Terminal.Render.textChar records
          Linger.Session.endingFields f said)
      id dec pending bytes (streamed s id readOnly link dec pending bytes said).2
      ((streamed s id readOnly link dec pending bytes said).1.watching id) := by
  unfold Streamed
  split
  · rename_i broken
    simp only [streamed, broken, ↓reduceIte, dropWatch_watching]
    exact
      ⟨by simp, _, rfl, Output.update_carries id _ _, by
        rw [Output.update_closing, closedResult_eq]⟩
  · rename_i whole
    split
    · rename_i ends
      simp only [streamed, whole, ends, Bool.false_eq_true, ↓reduceIte, dropWatch_watching]
      exact
        ⟨by simp, _, rfl, Output.update_carries id _ _, by
          rw [Output.update_closing, closedResult_eq, stopFound_eq]⟩
    · rename_i going
      simp only [streamed, whole, going, Bool.false_eq_true, ↓reduceIte, queueTurn_watching,
        setWatch_watching]
      obtain ⟨w, holds⟩ := Option.isSome_iff_exists.mp held
      simp [holds]

/-- A free writer sends an open attach what waits for its subscriber, as one update with no
`closed`, and then nothing waits. -/
theorem flush_stream (s : State) (version : String) (id : Id) (readOnly : Bool)
    (dec : Session.Wire.Decoder) (pending : List UInt8) (link : Link)
    (ready : s.phase = .ready version)
    (holds : s.watching id = some (.stream readOnly dec pending link)) :
    (step s (.flush id)).2 =
        (if pending = [] then [] else [.notify "session/output" (Output.update id pending)]) ∧
      (step s (.flush id)).1.watching id = some (.stream readOnly dec [] link) := by
  refine ⟨?_, ?_⟩ <;> simp [step, flushed, ready, holds, setWatch_watching]

/-- **The first read of an attach answers its request `done`**, and is streamed as every read
is. -/
theorem read_attaching (s : State) (version : String) (id : Id) (readOnly : Bool)
    (host : Option String) (bytes : List UInt8) (said : Log String)
    (ready : s.phase = .ready version) (asked : s.watching id = some (.attaching readOnly host)) :
    step s (.read id bytes said) =
      ((streamed s id readOnly (Link.fresh host) {} [] bytes said).1,
        .answer id (result .done {}) ::
          (streamed s id readOnly (Link.fresh host) {} [] bytes said).2) := by
  simp [step, readAttach, ready, asked]

/-- A later read of an attach is streamed. -/
theorem read_stream (s : State) (version : String) (id : Id) (readOnly : Bool)
    (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (said : Log String) (link : Link)
    (ready : s.phase = .ready version)
    (holds : s.watching id = some (.stream readOnly dec pending link)) :
    step s (.read id bytes said) = streamed s id readOnly link dec pending bytes said := by
  simp [step, readAttach, ready, holds]

/-! ## A shown screen -/

/-- An attach client writes all of the bytes output frames carry, then what follows. -/
theorem shown_outputFrames (bytes : List UInt8) (rest : List Session.Wire.Msg) :
    Session.Wire.shown (Remote.outputFrames bytes ++ rest) = bytes ++ Session.Wire.shown rest := by
  unfold Remote.outputFrames
  conv =>
    rhs; rw [← Session.Wire.inputChunks_flatten bytes]
  induction Session.Wire.inputChunks bytes with
  | nil => simp
  | cons chunk chunks ih => simp [Session.Wire.shown, ih]

/-- Output frames fit a frame. -/
theorem outputFrames_fit (bytes : List UInt8) : ∀ m ∈ Remote.outputFrames bytes, m.Fits := by
  intro m member
  simp only [Remote.outputFrames, List.mem_map] at member
  obtain ⟨chunk, inChunks, rfl⟩ := member
  have short := Session.Wire.inputChunks_length_le bytes chunk inChunks
  simp only [Session.Wire.Msg.Fits, Session.Wire.maxPayload]
  simp only [Session.Wire.inputChunk] at short
  omega

/-- No output frame ends an attach. -/
theorem outputFrames_ends (bytes : List UInt8) :
    (Remote.outputFrames bytes).any Session.Wire.Msg.ends = false := by
  simp [Remote.outputFrames, Session.Wire.Msg.ends]

/-- **A shown screen's read decodes to the screen's output frames**, as an attach client decodes
it, and leaves the decoder as it started. -/
theorem feed_paint (screen : List UInt8) :
    Session.Wire.Decoder.feed {} (paint screen) =
      ({ buf := [], errored := false }, Remote.outputFrames screen) := by
  have decoded :=
    Session.Wire.decode_encode_stream (Remote.outputFrames screen)
      (fun m member => Session.Wire.fits_wf m (outputFrames_fit screen m member))
  exact decoded

/-- **A shown screen's read answers the attach's request `done`**, and leaves exactly the
screen's bytes waiting for its subscriber. -/
theorem read_paint (s : State) (version : String) (id : Id) (readOnly : Bool) (host : Option String)
    (screen : List UInt8) (said : Log String) (ready : s.phase = .ready version)
    (asked : s.watching id = some (.attaching readOnly host)) :
    (step s (.read id (paint screen) said)).2 = [.answer id (result .done {})] ∧
      (step s (.read id (paint screen) said)).1.watching id =
        some (.stream readOnly {} screen (Link.fresh host)) := by
  have shown := shown_outputFrames screen []
  simp only [Session.Wire.shown, List.append_nil] at shown
  rw [read_attaching s version id readOnly host (paint screen) said ready asked]
  simp [streamed, feed_paint, outputFrames_ends, shown, setWatch_watching, asked, Link.fresh_heard]

/-! ## The attach's end -/

/-- **An attach that ends before it opened answers its request** with what it found and what it
said, as a call's result shows them, and is held no more. -/
theorem unwatched_attaching (s : State) (version : String) (id : Id) (readOnly : Bool)
    (host : Option String) (found : Api.Found) (said : Log String)
    (ready : s.phase = .ready version) (asked : s.watching id = some (.attaching readOnly host)) :
    (step s (.unwatched id found said)).2 = [.answer id (result found (foundShows found said))] ∧
      (step s (.unwatched id found said)).1.watching id = none := by
  refine ⟨?_, ?_⟩ <;> simp [step, unwatched, ready, asked, dropWatch_watching]

/-- **An open attach that ends answers every control its link awaits that its daemon did not
confirm or its host did not answer, then sends its last update**, what waits and `closed` with
what it found and what its request said, and is held no more. -/
theorem unwatched_stream (s : State) (version : String) (id : Id) (readOnly : Bool)
    (dec : Session.Wire.Decoder) (pending : List UInt8) (link : Link) (found : Api.Found)
    (said : Log String) (ready : s.phase = .ready version)
    (holds : s.watching id = some (.stream readOnly dec pending link)) :
    (step s (.unwatched id found said)).2 =
        link.settle ++
          [.notify "session/output" (Output.update id pending (some (closedResult found said)))] ∧
      (step s (.unwatched id found said)).1.watching id = none := by
  refine ⟨?_, ?_⟩ <;> simp [step, unwatched, ready, holds, dropWatch_watching]

/-- **An attach's stream is exact, for every session an attach reaches**: every read is
`Streamed`, the first answering the attach's request; a shown screen's read leaves exactly the
screen waiting; a free writer sends what waits, as one update without `closed`; and the attach's
end answers a request not yet answered with what it found and what its request said, or sends the
last update, which carries what waits and `closed`, how the attach ended (`endResult`). -/
theorem attach_stream (s : State) (version : String) (id : Id) (dec : Session.Wire.Decoder)
    (pending bytes screen : List UInt8) (found : Api.Found) (said : Log String)
    (ready : s.phase = .ready version) :
    AttachStream State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
      records Linger.Session.endingFields paint Session.Wire.Decoder.feed {}
      Session.Wire.Decoder.errored s id dec pending bytes screen found said := by
  intro readOnly host link
  refine ⟨fun asked => ?_, fun holds => ?_⟩
  · obtain ⟨answered, dropped⟩ :=
      unwatched_attaching s version id readOnly host found said ready asked
    obtain ⟨painted, shown⟩ := read_paint s version id readOnly host screen said ready asked
    rw [read_attaching s version id readOnly host bytes said ready asked]
    rw [foundShows_eq] at answered
    exact
      ⟨⟨_, rfl, streamed_spec s id readOnly _ {} [] bytes said (by simp [asked])⟩, painted, shown,
        answered, dropped⟩
  · obtain ⟨last, dropped⟩ :=
      unwatched_stream s version id readOnly dec pending link found said ready holds
    rw [read_stream s version id readOnly dec pending bytes said link ready holds]
    obtain ⟨sent, after⟩ := flush_stream s version id readOnly dec pending link ready holds
    refine
      ⟨streamed_spec s id readOnly link dec pending bytes said (by simp [holds]), ?_, ?_, after,
        ⟨_, last, Output.update_carries id pending _, by
          rw [Output.update_closing, closedResult_eq]⟩,
        dropped⟩
    · intro empty
      simp [sent, empty]
    · intro waiting
      exact
        ⟨_, by simp [sent, waiting], Output.update_carries id pending none,
          Output.update_open id pending⟩

/-- A step that answers `done` every control an `info` in flight covers at any read, as `early`
does, at any state that holds a writable attach of this host's session with one in flight, whose
decoder and subscriber have read and wait for nothing: a read of nothing answers them, though no
answer of its daemon came. -/
theorem attach_stream_rejects_early (r : Api.Found → Shows → ExactJSON.Value) (s : State) (key : Id)
    (near : Near) (held : s.watching key = some (.stream false {} [] (.near near)))
    (fenced : near.fenced ≠ []) :
    ¬AttachStream State.watching (early State.watching (r .done {}) step) r Api.answer
        Os.Answer.code Terminal.Render.textChar records Linger.Session.endingFields paint
        Session.Wire.Decoder.feed {} Session.Wire.Decoder.errored s key {} [] [] [] .done {} := by
  intro h
  have quiet : Session.Wire.Decoder.feed {} [] = ({ buf := [], errored := false }, []) := by
    simpa [Session.Wire.decode] using Session.Wire.decode_encode_stream [] (by simp)
  have sent := ((h false none (.near near)).2 held).1
  simp [Streamed, quiet, Link.heard] at sent
  simp [early, held, Watch.near?, fenced] at sent

/-- A read of its daemon's telling that it dropped a byte of a connection's keys, then of the
`done` that ends its answer to an `info`, as a decoder that has read nothing takes it. -/
theorem feed_dropped_done :
    Session.Wire.Decoder.feed {} (Session.Wire.encode (.dropped 1) ++ Session.Wire.encode .done) =
      ({ buf := [], errored := false }, [.dropped 1, .done]) := by
  simpa [Session.Wire.decode] using
    Session.Wire.decode_encode_stream [.dropped 1, .done]
      (by simp [Session.Wire.Msg.WF, Session.Wire.Msg.payload, Session.Wire.maxPayload])

/-- A step that answers `done` every control an `info` in flight covers that a read answers,
whatever its daemon told it dropped, as `dropsConfirmed` does, at any state that holds a writable
attach of this host's session with one of keys in flight, the request `n`'s, whose decoder and
subscriber have read and wait for nothing: a read of its daemon's telling that it dropped a byte of
the connection's keys, then of the `done` that ends its answer to that `info`, answers `n` `done`,
where its link answers that its daemon dropped keys (`droppedKeys`). -/
theorem attach_stream_rejects_drops_confirmed (s : State) (version : String) (key n : Id)
    (ready : s.phase = .ready version)
    (held :
      s.watching key =
        some (.stream false {} [] (.near { fenced := [{ asker := n, keys := true }] }))) :
    ¬AttachStream State.watching (dropsConfirmed State.watching (result .done {}) step) result
        Api.answer Os.Answer.code Terminal.Render.textChar records Linger.Session.endingFields paint
        Session.Wire.Decoder.feed {} Session.Wire.Decoder.errored s key {} []
        (Session.Wire.encode (.dropped 1) ++ Session.Wire.encode .done) [] .done {} := by
  intro h
  have sent := ((h false none (.near { fenced := [{ asker := n, keys := true }] })).2 held).1
  simp only [dropsConfirmed, held, Option.bind, Watch.near?] at sent
  rw [read_stream s version key false {} [] _ _ _ ready held] at sent
  simp [Streamed, streamed, feed_dropped_done, Link.heard, Near.tells, Near.answer,
    Session.Peer.droppedCap, Session.Wire.Msg.ends] at sent

/-- A step that answers each control of no keys an `info` in flight covers that a read answers
that its daemon dropped keys once it told more dropped, as `keylessDropped` does, at any state that
holds a writable attach of this host's session with a size in flight, the request `n`'s, whose
decoder and subscriber have read and wait for nothing: a read of its daemon's telling that it
dropped a byte of the connection's keys, then of the `done` that ends its answer to that `info`,
answers `n` that its daemon dropped keys, where its link answers it `done`, a size carrying no
keys. -/
theorem attach_stream_rejects_keyless_dropped (s : State) (version : String) (key n : Id)
    (ready : s.phase = .ready version)
    (held :
      s.watching key =
        some (.stream false {} [] (.near { fenced := [{ asker := n, keys := false }] }))) :
    ¬AttachStream State.watching (keylessDropped State.watching step) result Api.answer
        Os.Answer.code Terminal.Render.textChar records Linger.Session.endingFields paint
        Session.Wire.Decoder.feed {} Session.Wire.Decoder.errored s key {} []
        (Session.Wire.encode (.dropped 1) ++ Session.Wire.encode .done) [] .done {} := by
  intro h
  have sent := ((h false none (.near { fenced := [{ asker := n, keys := false }] })).2 held).1
  simp only [keylessDropped] at sent
  rw [read_stream s version key false {} [] _ _ _ ready held] at sent
  simp [Streamed, streamed, feed_dropped_done, Link.heard, Near.tells, Near.answer,
    Session.Peer.droppedCap, Session.Wire.Msg.ends, setWatch_watching, held, Watch.near?] at sent

end Linger.App.Serve
