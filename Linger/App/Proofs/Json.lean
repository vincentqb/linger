module

import all Linger.App.CoreCode.Json
import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Serve
import ExactJSON.Solution.ReadSpecLaws
public import Linger.App.CoreSpec.Serve

/-! # How `serve` reads its lines, and what it reads and writes as JSON

Each field of how `serve` reads its lines and what it reads and writes as JSON,
`Linger.App.Serve.json`, is the function of its name, by which simp and the proofs of the headlines
that state it read the bundle; and the lines its reader reads of chunks of a stream, from the empty
line, are the lines of the stream (`json_lines`): the line being read holds what the stream holds
of the line it continues, its bytes up to `lineCap` and past it only that it passed it
(`HoldsLine`); and what it then holds is what it holds once it read only what it holds of the
stream (`json_held`), the line being read after the bytes the stream leaves unended (`heldLine`).
-/

namespace Linger.App.Serve

/-- `serve` reads a method's call as `Method.reader` reads it. -/
@[simp]
theorem json_reader : json.reader = Method.reader := rfl

/-- `serve` holds of the line it is reading what `Lines` holds. -/
@[simp]
theorem json_L : json.L = Lines := rfl

/-- `serve` reads the lines of its input as `Lines.feed` reads them. -/
@[simp]
theorem json_feed : json.feed = Lines.feed := rfl

/-- `serve` reads a line as `readLine` reads it. -/
@[simp]
theorem json_readLine : json.readLine = readLine := rfl

/-- **`serve` reads a line as ExactJSON reads JSON**, nested at most `Listing.depth` deep, in any
spelling RFC 8259 admits. -/
theorem readLine_eq : readLine = ExactJSON.readSpec Linger.Display.Listing.depth :=
  funext fun b => ExactJSON.reader_run _ b

/-- `serve` reads a call's request and input as `Call.request?` reads them. -/
@[simp]
theorem json_request? : json.request? = Call.request? := rfl

/-- `serve` gives of what a request found and what it shows the result `result` gives. -/
@[simp]
theorem json_result : json.result = result := rfl

/-- `serve` gives of a listing's rows the records `records` gives. -/
@[simp]
theorem json_records : json.records = records := rfl

/-! ## The lines `serve` reads -/

/-- The line being read holds `held`, the bytes of the line the stream continues: its bytes, last
first, and their count, up to `lineCap`; past it, only that `held` passed it. -/
def HoldsLine (l : Lines) (held : List UInt8) : Prop :=
  if l.over then lineCap < held.length
  else l.pending = held.reverse ∧ l.size = held.length ∧ held.length ≤ lineCap

/-- The empty line holds no byte. -/
theorem holdsLine_start : HoldsLine {} [] := by simp [HoldsLine]

/-- A newline ends the line being read as the stream's line ends, and the next is empty. -/
theorem push_newline {l : Lines} {held : List UInt8} (h : HoldsLine l held) :
    l.push 10 = ({}, some (Received.ofLine held)) := by
  unfold HoldsLine at h
  unfold Lines.push
  cases hl : l.over
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hp, -, hle⟩ := h
    simp [Received.ofLine, Received.ofLineAt, hle, hp]
  · simp only [hl, ↓reduceIte] at h
    simp [Received.ofLine, Received.ofLineAt, Nat.not_le.mpr h]

/-- Any other byte ends no line, and the line being read holds it after what it held. -/
theorem push_byte {l : Lines} {held : List UInt8} {b : UInt8} (hb : b ≠ 10) (h : HoldsLine l held) :
    (l.push b).2 = none ∧ HoldsLine (l.push b).1 (held ++ [b]) := by
  obtain ⟨pending, size, over⟩ := l
  unfold HoldsLine at h
  cases over
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hp, hs, hle⟩ := h
    subst hp hs
    by_cases hc : held.length < lineCap
    · simp [Lines.push, hb, hc, HoldsLine]
      omega
    · simp [Lines.push, hb, hc, HoldsLine]
      omega
  · simp only [↓reduceIte] at h
    simp [Lines.push, hb, HoldsLine]
    omega

/-- The step `Lines.feed` folds over the bytes. -/
def feedStep (acc : Lines × List Received) (b : UInt8) : Lines × List Received :=
  match acc.1.push b with
  | (next, some ended) => (next, ended :: acc.2)
  | (next, none) => (next, acc.2)

/-- `Lines.feed` folds `feedStep` from the line being read, and gives the lines in order. -/
theorem feed_foldl (l : Lines) (bytes : List UInt8) :
    l.feed bytes =
      ((bytes.foldl feedStep (l, [])).1, (bytes.foldl feedStep (l, [])).2.reverse) := rfl

/-- The lines the fold ends after `acc`, last first, are the stream's, and the line it is reading
holds what the stream holds of the next. -/
theorem fold_holdsLine (bytes : List UInt8) :
    ∀ (l : Lines) (held : List UInt8) (acc : List Received),
      HoldsLine l held →
        ∃ l' held' out,
          bytes.foldl feedStep (l, acc) = (l', out.reverse ++ acc) ∧
            HoldsLine l' held' ∧
            ∀ rest,
              Received.linesAfter lineCap held (bytes ++ rest) =
                out ++ Received.linesAfter lineCap held' rest := by
  induction bytes with
  | nil => exact fun l held acc h => ⟨l, held, [], by simp, h, by simp⟩
  | cons b bytes ih =>
    intro l held acc h
    by_cases hb : b = 10
    · subst hb
      obtain ⟨l', held', out, run, holds, lines⟩ :=
        ih {} [] (Received.ofLine held :: acc) holdsLine_start
      refine ⟨l', held', Received.ofLine held :: out, ?_, holds, fun rest => ?_⟩
      · simp only [List.foldl_cons, feedStep, push_newline h]
        rw [run]
        simp
      · simp [Received.linesAfter, Received.ofLine, lines]
    · obtain ⟨none₁, holds₁⟩ := push_byte hb h
      obtain ⟨l', held', out, run, holds, lines⟩ := ih (l.push b).1 (held ++ [b]) acc holds₁
      refine ⟨l', held', out, ?_, holds, fun rest => ?_⟩
      · have split : l.push b = ((l.push b).1, none) := by rw [← none₁]
        simp only [List.foldl_cons, feedStep]
        rw [split]
        exact run
      · simp [Received.linesAfter, hb, lines]

/-- The lines `Lines.feed` ends are the stream's, and the line it leaves holds what the stream
holds of the next. -/
theorem feed_holdsLine {l : Lines} {held : List UInt8} (h : HoldsLine l held) (bytes : List UInt8) :
    ∃ held',
      HoldsLine (l.feed bytes).1 held' ∧
        ∀ rest,
          Received.linesAfter lineCap held (bytes ++ rest) =
            (l.feed bytes).2 ++ Received.linesAfter lineCap held' rest := by
  obtain ⟨l', held', out, run, holds, lines⟩ := fold_holdsLine bytes l held [] h
  refine ⟨held', ?_, ?_⟩
  · rw [feed_foldl, run]
    exact holds
  · rw [feed_foldl, run]
    simpa using lines

/-- The lines `serve` reads of chunks, from a line that holds `held`, are the lines the stream they
make ends after `held`. -/
theorem json_run_holds (chunks : List (List UInt8)) :
    ∀ (l : Lines) (held : List UInt8),
      HoldsLine l held →
        (json.run l chunks).2 = Received.linesAfter lineCap held chunks.flatten := by
  induction chunks with
  | nil =>
    intro l held _; simp [Json.run, Received.linesAfter]
  | cons c cs ih =>
    intro l held h
    obtain ⟨held', holds, lines⟩ := feed_holdsLine h c
    show (Lines.feed l c).2 ++ (json.run (Lines.feed l c).1 cs).2 = _
    rw [ih _ held' holds, List.flatten_cons, lines]

/-- **`serve` reads the lines of its input**: the lines it reads of chunks, from the empty line,
are the lines of the stream they make (`Received.lines`). -/
theorem json_lines (chunks : List (List UInt8)) :
    (json.run json.start chunks).2 = Received.lines chunks.flatten :=
  json_run_holds chunks {} [] holdsLine_start

/-! ## What `serve` holds of its input -/

/-- After `held`, bytes that hold no newline leave held the bytes of `held` and theirs, at most a
byte more than `lineCap`. -/
theorem heldAfter_free {bytes : List UInt8} (free : 10 ∉ bytes) :
    ∀ held, Received.heldAfter lineCap held bytes = (held ++ bytes).take (lineCap + 1) := by
  induction bytes with
  | nil =>
    intro held; simp [Received.heldAfter]
  | cons b bytes ih =>
    intro held
    have hb : b ≠ 10 := fun e => free (e ▸ List.mem_cons_self)
    have rest : 10 ∉ bytes := fun m => free (List.mem_cons_of_mem _ m)
    simp [Received.heldAfter, hb, ih rest]

/-- What bytes leave held after a line's bytes, which hold no newline, holds no newline. -/
theorem heldAfter_kept (bytes : List UInt8) :
    ∀ held, 10 ∉ held → 10 ∉ Received.heldAfter lineCap held bytes := by
  induction bytes with
  | nil =>
    intro held free m; exact free (List.mem_of_mem_take m)
  | cons b bytes ih =>
    intro held free
    by_cases hb : b = 10
    · simp only [Received.heldAfter, hb, ite_true]
      exact ih [] (by simp)
    · simp only [Received.heldAfter, hb, ite_false]
      refine ih _ ?_
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨free, fun e => hb e.symm⟩

/-- The line being read after `held`, the bytes of the line it continues: its bytes, last first,
and their count, up to `lineCap`; past it, only that it passed it. -/
def heldLine (held : List UInt8) : Lines :=
  if held.length ≤ lineCap then { pending := held.reverse, size := held.length, over := false }
  else { over := true }

/-- The empty line is the line being read after no byte. -/
theorem heldLine_nil : heldLine [] = {} := by simp [heldLine]

/-- The line being read after bytes is the line being read after the first of them, a byte more
than `lineCap`. -/
theorem heldLine_take (held : List UInt8) : heldLine (held.take (lineCap + 1)) = heldLine held := by
  by_cases short : held.length ≤ lineCap
  · rw [List.take_of_length_le (by omega)]
  · have long : (held.take (lineCap + 1)).length = lineCap + 1 := by
      rw [List.length_take]; omega
    simp [heldLine, long, short]

/-- A newline leaves the empty line, and any other byte the line being read after it. -/
theorem push_heldLine (held : List UInt8) (b : UInt8) :
    ((heldLine held).push b).1 = if b = 10 then heldLine [] else heldLine (held ++ [b]) := by
  by_cases hb : b = 10
  · simp [Lines.push, hb, heldLine_nil]
  · by_cases short : held.length ≤ lineCap
    · by_cases room : held.length < lineCap
      · simp [heldLine, Lines.push, hb, short, room]
        omega
      · simp [heldLine, Lines.push, hb, short, room]
        omega
    · simp [heldLine, Lines.push, hb, short]
      omega

/-- The line `feedStep` leaves is the line `Lines.push` leaves, whatever lines it ended. -/
theorem foldl_feedStep (bytes : List UInt8) :
    ∀ (l : Lines) (acc : List Received),
      (bytes.foldl feedStep (l, acc)).1 = bytes.foldl (fun l b => (l.push b).1) l := by
  induction bytes with
  | nil =>
    intro l acc; rfl
  | cons b bytes ih =>
    intro l acc
    simp only [List.foldl_cons]
    have split : feedStep (l, acc) b = ((l.push b).1, (feedStep (l, acc) b).2) := by
      unfold feedStep
      split <;> simp_all
    rw [split, ih]

/-- The line `Lines.feed` leaves is the line `Lines.push` leaves, byte by byte. -/
theorem feed_fst (l : Lines) (bytes : List UInt8) :
    (Lines.feed l bytes).1 = bytes.foldl (fun l b => (l.push b).1) l := by
  rw [feed_foldl]
  exact foldl_feedStep bytes l []

/-- The line being read after `held` and bytes is the line being read after what they leave held. -/
theorem pushes_heldLine (bytes : List UInt8) :
    ∀ held,
      bytes.foldl (fun l b => (l.push b).1) (heldLine held) =
        heldLine (Received.heldAfter lineCap held bytes) := by
  induction bytes with
  | nil =>
    intro held; simp only [List.foldl_nil, Received.heldAfter, heldLine_take]
  | cons b bytes ih =>
    intro held
    simp only [List.foldl_cons, push_heldLine]
    by_cases hb : b = 10
    · simp only [hb, ite_true, ih, Received.heldAfter]
    · simp only [hb, ite_false, ih, Received.heldAfter]

/-- The line `serve` leaves after chunks is the line `Lines.push` leaves, byte by byte, of the
stream they make. -/
theorem run_fst (chunks : List (List UInt8)) :
    ∀ l : Lines, (json.run l chunks).1 = chunks.flatten.foldl (fun l b => (l.push b).1) l := by
  induction chunks with
  | nil =>
    intro l; rfl
  | cons c cs ih =>
    intro l
    show (json.run (Lines.feed l c).1 cs).1 = _
    rw [ih, feed_fst, List.flatten_cons, List.foldl_append]

/-- **`serve` holds only what it holds of its input**: what it holds after chunks of a stream, from
the empty line, is what it holds once it read only what it holds of the stream (`Received.held`),
the bytes of the line the stream leaves unended, at most a byte more than `lineCap`. -/
theorem json_held (chunks : List (List UInt8)) :
    (json.run json.start chunks).1 = (json.feed json.start (Received.held chunks.flatten)).1 := by
  show (json.run {} chunks).1 = (Lines.feed {} (Received.held chunks.flatten)).1
  have free : 10 ∉ Received.held chunks.flatten := heldAfter_kept _ [] (by simp)
  rw [run_fst, feed_fst, ← heldLine_nil, pushes_heldLine, pushes_heldLine, heldAfter_free free,
    List.nil_append, Received.held, Received.heldAt, heldLine_take]

end Linger.App.Serve
