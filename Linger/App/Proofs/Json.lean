module

import all Linger.App.CoreCode.Json
import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Serve

/-! # How `serve` reads its lines, and what it reads and writes as JSON

Each field of how `serve` reads its lines and what it reads and writes as JSON,
`Linger.App.Serve.json`, is the function of its name, by which simp and the proofs of the headlines
that state it read the bundle; and the lines its reader reads of chunks of a stream, from the empty
line, are the lines of the stream (`json_lines`): the line being read holds what the stream holds
of the line it continues, its bytes up to `lineCap` and past it only that it passed it
(`HoldsLine`).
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
theorem readLine_eq : readLine = ExactJSON.Value.read Linger.Display.Listing.depth := rfl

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
    simp [Received.ofLine, hle, hp]
  · simp only [hl, ↓reduceIte] at h
    simp [Received.ofLine, Nat.not_le.mpr h]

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
              Received.linesAfter held (bytes ++ rest) = out ++ Received.linesAfter held' rest := by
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
      · simp [Received.linesAfter, lines]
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
          Received.linesAfter held (bytes ++ rest) =
            (l.feed bytes).2 ++ Received.linesAfter held' rest := by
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
      HoldsLine l held → (json.run l chunks).2 = Received.linesAfter held chunks.flatten := by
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

end Linger.App.Serve
