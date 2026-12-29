module

import all Linger.App.CoreCode.Json
import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Serve
import ExactJSON.Solution.ReadSpecLaws
public import Linger.App.CoreSpec.Serve

namespace Linger.App.Serve

@[simp]
theorem json_reader : json.reader = Method.reader := rfl

@[simp]
theorem json_L : json.L = Lines := rfl

@[simp]
theorem json_feed : json.feed = Lines.feed := rfl

@[simp]
theorem json_readLine : json.readLine = readLine := rfl

theorem readLine_eq : readLine = ExactJSON.readSpec Linger.Display.Listing.depth :=
  funext fun b => ExactJSON.reader_run _ b

@[simp]
theorem json_request? : json.request? = Call.request? := rfl

@[simp]
theorem json_result : json.result = result := rfl

@[simp]
theorem json_records : json.records = records := rfl

def HoldsLine (l : Lines) (held : List UInt8) : Prop :=
  if l.over then lineCap < held.length
  else l.pending = held.reverse ∧ l.size = held.length ∧ held.length ≤ lineCap

theorem holdsLine_start : HoldsLine {} [] := by simp [HoldsLine]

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

def feedStep (acc : Lines × List Received) (b : UInt8) : Lines × List Received :=
  match acc.1.push b with
  | (next, some ended) => (next, ended :: acc.2)
  | (next, none) => (next, acc.2)

theorem feed_foldl (l : Lines) (bytes : List UInt8) :
    l.feed bytes =
      ((bytes.foldl feedStep (l, [])).1, (bytes.foldl feedStep (l, [])).2.reverse) := rfl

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

theorem json_lines (chunks : List (List UInt8)) :
    (json.run json.start chunks).2 = Received.lines chunks.flatten :=
  json_run_holds chunks {} [] holdsLine_start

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

def heldLine (held : List UInt8) : Lines :=
  if held.length ≤ lineCap then { pending := held.reverse, size := held.length, over := false }
  else { over := true }

theorem heldLine_nil : heldLine [] = {} := by simp [heldLine]

theorem heldLine_take (held : List UInt8) : heldLine (held.take (lineCap + 1)) = heldLine held := by
  by_cases short : held.length ≤ lineCap
  · rw [List.take_of_length_le (by omega)]
  · have long : (held.take (lineCap + 1)).length = lineCap + 1 := by
      rw [List.length_take]; omega
    simp [heldLine, long, short]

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

theorem feed_fst (l : Lines) (bytes : List UInt8) :
    (Lines.feed l bytes).1 = bytes.foldl (fun l b => (l.push b).1) l := by
  rw [feed_foldl]
  exact foldl_feedStep bytes l []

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

theorem run_fst (chunks : List (List UInt8)) :
    ∀ l : Lines, (json.run l chunks).1 = chunks.flatten.foldl (fun l b => (l.push b).1) l := by
  induction chunks with
  | nil =>
    intro l; rfl
  | cons c cs ih =>
    intro l
    show (json.run (Lines.feed l c).1 cs).1 = _
    rw [ih, feed_fst, List.flatten_cons, List.foldl_append]

theorem json_held (chunks : List (List UInt8)) :
    (json.run json.start chunks).1 = (json.feed json.start (Received.held chunks.flatten)).1 := by
  show (json.run {} chunks).1 = (Lines.feed {} (Received.held chunks.flatten)).1
  have free : 10 ∉ Received.held chunks.flatten := heldAfter_kept _ [] (by simp)
  rw [run_fst, feed_fst, ← heldLine_nil, pushes_heldLine, pushes_heldLine, heldAfter_free free,
    List.nil_append, Received.held, Received.heldAt, heldLine_take]

end Linger.App.Serve
