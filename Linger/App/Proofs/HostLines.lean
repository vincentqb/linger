module

public import Linger.App.CoreSpec
import all Linger.App.CoreCode.RemoteClient

/-! # A host's lines

linger reads what a host's `serve` writes as `serve` reads its own input, `hostLineCap` in place of
`lineCap`: the reader of `Linger.App.Serve.remote` holds of the line it is reading its bytes so far
while they are at most the cap, and only that they passed it once they do (`readerOf`), so that the
lines it reads of any chunks are the stream's lines up to `hostLineCap` and what it then holds is
what it holds once it read only what it holds of the stream (`remote_hostLines`); and a host's line
reads as `Received.readAt hostLineCap` reads it (`HostLine.read_received`). -/

namespace Linger.App.Serve

/-! ## The line a stream leaves unended -/

/-- The bytes of the line bytes leave unended after `held`, the bytes of a line they continue: the
bytes after their last newline, after `held` when they hold none. -/
def lineAfter : List UInt8 → List UInt8 → List UInt8
  | held, [] => held
  | held, b :: bytes => if b = 10 then lineAfter [] bytes else lineAfter (held ++ [b]) bytes

/-- The lines two runs of bytes end after `held` are those the first ends, then those the second
ends after the line the first leaves unended. -/
theorem linesAfter_append (cap : Nat) (xs ys : List UInt8) :
    ∀ held,
      Received.linesAfter cap held (xs ++ ys) =
        Received.linesAfter cap held xs ++ Received.linesAfter cap (lineAfter held xs) ys := by
  induction xs with
  | nil =>
    intro held; simp [Received.linesAfter, lineAfter]
  | cons b xs ih =>
    intro held
    by_cases hb : b = 10
    · simp [Received.linesAfter, lineAfter, hb, ih]
    · simp [Received.linesAfter, lineAfter, hb, ih]

/-- The line two runs of bytes leave unended after `held` is the line the second leaves after the
first's. -/
theorem lineAfter_append (xs ys : List UInt8) :
    ∀ held, lineAfter held (xs ++ ys) = lineAfter (lineAfter held xs) ys := by
  induction xs with
  | nil =>
    intro held; simp [lineAfter]
  | cons b xs ih =>
    intro held
    by_cases hb : b = 10
    · simp [lineAfter, hb, ih]
    · simp [lineAfter, hb, ih]

/-- Bytes that hold no newline end no line after `held`. -/
theorem linesAfter_free (cap : Nat) {bytes : List UInt8} (free : 10 ∉ bytes) :
    ∀ held, Received.linesAfter cap held bytes = [] := by
  induction bytes with
  | nil =>
    intro held; simp [Received.linesAfter]
  | cons b bytes ih =>
    intro held
    have hb : b ≠ 10 := fun e => free (e ▸ List.mem_cons_self)
    have rest : 10 ∉ bytes := fun m => free (List.mem_cons_of_mem _ m)
    simp [Received.linesAfter, hb, ih rest]

/-- After `held`, bytes that hold no newline leave unended the bytes of `held` and theirs. -/
theorem lineAfter_free {bytes : List UInt8} (free : 10 ∉ bytes) :
    ∀ held, lineAfter held bytes = held ++ bytes := by
  induction bytes with
  | nil =>
    intro held; simp [lineAfter]
  | cons b bytes ih =>
    intro held
    have hb : b ≠ 10 := fun e => free (e ▸ List.mem_cons_self)
    have rest : 10 ∉ bytes := fun m => free (List.mem_cons_of_mem _ m)
    simp [lineAfter, hb, ih rest]

/-- A line its newline ends, of bytes that hold no newline, is the one line of its stream. -/
theorem linesAt_line (cap : Nat) {line : List UInt8} (free : 10 ∉ line) :
    Received.linesAt cap (line ++ [10]) = [Received.ofLineAt cap line] := by
  rw [Received.linesAt, linesAfter_append, linesAfter_free cap free, lineAfter_free free]
  simp [Received.linesAfter]

/-- The line bytes leave unended after a line's bytes, which hold no newline, holds no newline. -/
theorem lineAfter_kept (bytes : List UInt8) : ∀ held, 10 ∉ held → 10 ∉ lineAfter held bytes := by
  induction bytes with
  | nil =>
    intro held free; simpa [lineAfter] using free
  | cons b bytes ih =>
    intro held free
    by_cases hb : b = 10
    · simp only [lineAfter, hb, ite_true]
      exact ih [] (by simp)
    · simp only [lineAfter, hb, ite_false]
      refine ih _ ?_
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨free, fun e => hb e.symm⟩

/-- What a reader of lines up to `cap` holds of a stream after `held` is the first bytes of the line
the stream leaves unended, a byte more than `cap`. -/
theorem heldAfter_eq (cap : Nat) (bytes : List UInt8) :
    ∀ held, Received.heldAfter cap held bytes = (lineAfter held bytes).take (cap + 1) := by
  induction bytes with
  | nil =>
    intro held; simp [Received.heldAfter, lineAfter]
  | cons b bytes ih =>
    intro held
    by_cases hb : b = 10
    · simp [Received.heldAfter, lineAfter, hb, ih]
    · simp [Received.heldAfter, lineAfter, hb, ih]

/-! ## The reader -/

/-- What a reader of lines up to `cap` holds after the bytes of a line, `held`, its newline aside:
the bytes, while they are at most `cap`, and only that they passed it otherwise. -/
def readerOf (cap : Nat) (held : List UInt8) : Reader :=
  if held.length ≤ cap then { held := ⟨held.toArray⟩ } else { over := true }

/-- A reader that holds nothing holds the bytes of no line. -/
theorem readerOf_nil (cap : Nat) : readerOf cap [] = {} := by
  simp [readerOf]
  rfl

/-- A reader holds of a line only its first bytes, a byte more than its cap. -/
theorem readerOf_take (cap : Nat) (held : List UInt8) :
    readerOf cap (held.take (cap + 1)) = readerOf cap held := by
  by_cases short : held.length ≤ cap
  · rw [List.take_of_length_le (by omega)]
  · have long : (held.take (cap + 1)).length = cap + 1 := by
      rw [List.length_take]; omega
    simp [readerOf, long, short]

/-- The size of a byte array is the size of its bytes. -/
theorem size_mk (bytes : Array UInt8) : (ByteArray.mk bytes).size = bytes.size := rfl

/-- The bytes of `bytes` from `start` to `stop` follow those it held: the reader holds the line's
bytes after them. -/
theorem add_readerOf (cap : Nat) (held : List UInt8) (bytes : ByteArray) {start stop : Nat}
    (le : start ≤ stop) (within : stop ≤ bytes.size) :
    (readerOf cap held).add cap bytes start stop =
      readerOf cap (held ++ (bytes.data.extract start stop).toList) := by
  have len : (bytes.data.extract start stop).toList.length = stop - start := by
    simp only [Array.length_toList, Array.size_extract, ByteArray.size_data]
    omega
  by_cases short : held.length ≤ cap
  · by_cases room : held.length + (stop - start) ≤ cap
    · have fits : (held ++ (bytes.data.extract start stop).toList).length ≤ cap := by
        rw [List.length_append, len]; exact room
      simp only [readerOf, short, fits, ↓reduceIte, Reader.add, size_mk, List.size_toArray, room,
        Bool.false_eq_true]
      congr 1
      apply ByteArray.ext
      have whole : held.toArray.extract 0 held.length = held.toArray := by
        rw [← List.size_toArray, Array.extract_size]
      have none :
        held.toArray.extract (held.length + min (stop - start) (bytes.data.size - start))
            held.toArray.size =
          #[] := by
        apply Array.extract_eq_empty_of_le
        simp only [List.size_toArray]
        omega
      simp only [ByteArray.copySlice]
      rw [whole, none, Nat.add_sub_cancel' le, Array.append_empty, ← List.append_toArray,
        Array.toArray_toList]
    · have over : ¬(held ++ (bytes.data.extract start stop).toList).length ≤ cap := by
        rw [List.length_append, len]; exact room
      simp only [readerOf, short, over, ↓reduceIte, Reader.add, size_mk, List.size_toArray, room,
        Bool.false_eq_true]
  · have over : ¬(held ++ (bytes.data.extract start stop).toList).length ≤ cap := by
      rw [List.length_append]; omega
    simp only [readerOf, short, over, ↓reduceIte, Reader.add]

/-- The line a reader read, once a newline ends it, is the line `Received.ofLineAt` reads of its
bytes. -/
theorem ended_readerOf (cap : Nat) (held : List UInt8) :
    ((readerOf cap held).ended).received = Received.ofLineAt cap held := by
  by_cases short : held.length ≤ cap
  · simp [readerOf, Reader.ended, Received.ofLineAt, HostLine.received, short]
  · simp [readerOf, Reader.ended, Received.ofLineAt, HostLine.received, short]

/-- The bytes of a byte array from `start` to `i + 1` are those to `i` and the byte at `i`. -/
theorem extract_succ (bytes : ByteArray) {start i : Nat} (le : start ≤ i) (h : i < bytes.size) :
    (bytes.data.extract start (i + 1)).toList =
      (bytes.data.extract start i).toList ++ [bytes[i]] := by
  have hi : i - start < (bytes.data.toList.drop start).length := by
    simp only [List.length_drop, Array.length_toList, ByteArray.size_data]
    omega
  rw [Array.toList_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.extract_eq_take_drop, show i + 1 - start = i - start + 1 by omega,
    List.take_succ_eq_append_getElem hi, List.getElem_drop]
  simp only [Nat.add_sub_cancel' le, ByteArray.getElem_eq_getElem_data, Array.getElem_toList]

/-- The bytes of a byte array from `i` are the byte at `i` and those after it. -/
theorem drop_getElem (bytes : ByteArray) {i : Nat} (h : i < bytes.size) :
    bytes.data.toList.drop i = bytes[i] :: bytes.data.toList.drop (i + 1) := by
  have hi : i < bytes.data.toList.length := by simpa using h
  rw [List.drop_eq_getElem_cons hi]
  rfl

/-- **The reader reads the lines of a chunk**: of the bytes of `bytes` from `i`, after `held`, the
bytes of the line they continue, and those from `start` to `i`, it ends the lines the stream ends,
after `lines`, and holds the line it leaves unended. -/
theorem feedAt_readerOf (cap : Nat) (bytes : ByteArray) (n : Nat) :
    ∀ (held : List UInt8) (start i : Nat) (lines : Array HostLine),
      bytes.size - i = n →
        start ≤ i →
        i ≤ bytes.size →
        (Reader.feedAt cap bytes (readerOf cap held) start i lines).2.toList.map HostLine.received =
            lines.toList.map HostLine.received ++
              Received.linesAfter cap (held ++ (bytes.data.extract start i).toList)
                (bytes.data.toList.drop i) ∧
          (Reader.feedAt cap bytes (readerOf cap held) start i lines).1 =
            readerOf cap
              (lineAfter (held ++ (bytes.data.extract start i).toList)
                (bytes.data.toList.drop i)) := by
  induction n with
  | zero =>
    intro held start i lines left le within
    have done : i = bytes.size := by omega
    subst done
    have empty : bytes.data.toList.drop bytes.size = [] := List.drop_eq_nil_of_le (by simp)
    rw [Reader.feedAt, dite_eq_right (by omega), empty]
    simp only [Received.linesAfter, List.append_nil, lineAfter, true_and]
    exact add_readerOf cap held bytes le (Nat.le_refl _)
  | succ n ih =>
    intro held start i lines left le within
    have h : i < bytes.size := by omega
    rw [Reader.feedAt, dite_eq_left h, drop_getElem bytes h]
    by_cases nl : bytes[i] = 10
    · rw [ite_eq_left nl, ← readerOf_nil cap]
      obtain ⟨lines', held'⟩ := ih [] (i + 1) (i + 1) _ (by omega) (Nat.le_refl _) h
      refine ⟨?_, ?_⟩
      · rw [lines']
        simp [Received.linesAfter, nl, add_readerOf cap held bytes le (Nat.le_of_lt h),
          ended_readerOf]
      · rw [held']
        simp [lineAfter, nl]
    · rw [ite_eq_right nl]
      obtain ⟨lines', held'⟩ := ih held start (i + 1) lines (by omega) (by omega) h
      refine ⟨?_, ?_⟩
      · rw [lines', extract_succ bytes le h]
        simp [Received.linesAfter, nl]
      · rw [held', extract_succ bytes le h]
        simp [lineAfter, nl]

/-- **The reader reads the lines of a chunk**: after `held`, the bytes of the line the chunk
continues, it ends the lines the chunk ends and holds the line it leaves unended. -/
theorem feed_readerOf (cap : Nat) (held : List UInt8) (bytes : ByteArray) :
    (Reader.feed cap (readerOf cap held) bytes).2.toList.map HostLine.received =
        Received.linesAfter cap held bytes.data.toList ∧
      (Reader.feed cap (readerOf cap held) bytes).1 =
        readerOf cap (lineAfter held bytes.data.toList) := by
  have run :=
    feedAt_readerOf cap bytes bytes.size held 0 0 #[] (by omega) (Nat.le_refl _) (Nat.zero_le _)
  simpa [Reader.feed] using run

/-- **The reader reads the lines of a chunk of a stream's bytes**, as `feed_readerOf` states of any
chunk. -/
theorem feed_readerOf_list (cap : Nat) (held bytes : List UInt8) :
    (Reader.feed cap (readerOf cap held) (ByteArray.mk bytes.toArray)).2.toList.map
          HostLine.received =
        Received.linesAfter cap held bytes ∧
      (Reader.feed cap (readerOf cap held) (ByteArray.mk bytes.toArray)).1 =
        readerOf cap (lineAfter held bytes) := feed_readerOf cap held (ByteArray.mk bytes.toArray)

/-! ## The bundle's reader -/

/-- linger reads a host's lines with a `Reader`: the bytes so far of the line it is reading, and
whether that line passed the cap. -/
theorem remote_H : remote.H = Reader := rfl

/-- linger reads a host's lines from a reader that holds nothing. -/
theorem remote_hostStart : remote.hostStart = readerOf hostLineCap [] := by
  rw [readerOf_nil]
  rfl

/-- linger reads a host's lines with the reader of lines up to `hostLineCap`. -/
theorem remote_hostFeed : remote.hostFeed = Reader.feed hostLineCap := rfl

/-- The lines linger reads of chunks of a host's stream, after `held`, the bytes of the line they
continue, are the lines the stream they make ends after `held`, and it holds the line they leave
unended. -/
theorem remote_hostRun (chunks : List (List UInt8)) :
    ∀ held : List UInt8,
      (remote.hostRun (readerOf hostLineCap held) chunks).2.map HostLine.received =
          Received.linesAfter hostLineCap held chunks.flatten ∧
        (remote.hostRun (readerOf hostLineCap held) chunks).1 =
          readerOf hostLineCap (lineAfter held chunks.flatten) := by
  induction chunks with
  | nil =>
    intro held; exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    intro held
    obtain ⟨lines, after⟩ := feed_readerOf_list hostLineCap held c
    obtain ⟨restLines, restHeld⟩ := ih (lineAfter held c)
    have feed :
      remote.hostFeed (readerOf hostLineCap held) (ByteArray.mk c.toArray) =
        Reader.feed hostLineCap (readerOf hostLineCap held) (ByteArray.mk c.toArray) :=
      rfl
    simp only [RemoteClient.hostRun]
    rw [feed, after, List.map_append, lines, restLines, restHeld, List.flatten_cons,
      linesAfter_append, lineAfter_append]
    exact ⟨rfl, rfl⟩

/-- **linger reads a host's lines as `serve` reads its own input**, `hostLineCap` in place of
`lineCap`: the lines it reads of chunks of a host's stream, from a reader that holds nothing, are
the stream's lines up to `hostLineCap` (`Received.linesAt`), and what it then holds is what it holds
once it read only what it holds of the stream (`Received.heldAt`). -/
theorem remote_hostLines (chunks : List (List UInt8)) :
    (remote.hostRun remote.hostStart chunks).2.map HostLine.received =
        Received.linesAt hostLineCap chunks.flatten ∧
      (remote.hostRun remote.hostStart chunks).1 =
        (remote.hostFeed remote.hostStart
            (ByteArray.mk (Received.heldAt hostLineCap chunks.flatten).toArray)).1 := by
  obtain ⟨lines, after⟩ := remote_hostRun chunks []
  have free : 10 ∉ lineAfter [] chunks.flatten := lineAfter_kept _ [] (by simp)
  have taken : 10 ∉ (lineAfter [] chunks.flatten).take (hostLineCap + 1) := fun m =>
    free (List.mem_of_mem_take m)
  refine ⟨lines, ?_⟩
  rw [remote_hostStart, after, remote_hostFeed,
    (feed_readerOf_list hostLineCap [] (Received.heldAt hostLineCap chunks.flatten)).2]
  simp only [Received.heldAt, heldAfter_eq, lineAfter_free taken, List.nil_append, readerOf_take]
  rfl

/-! ## A host's line, read -/

/-- **A host's line reads as `serve`'s reader of lines up to `hostLineCap` reads it**
(`Received.readAt`): its bytes as `readLine` reads them, and a line longer than `hostLineCap` as no
JSON, ending where it passed `hostLineCap`. -/
theorem HostLine.read_received (readLine : ByteArray → Except ExactJSON.ReadError ExactJSON.Value)
    (line : HostLine) :
    HostLine.read readLine line = Received.readAt hostLineCap readLine line.received := by
  cases line <;> simp [HostLine.read, Received.readAt, HostLine.received]

end Linger.App.Serve
