module

public import Linger.Session.CoreSpec
public import Linger.Session.CoreCode.Lines
import Linger.Session.Proofs.Process
import all Linger.Session.CoreCode.Disk
import all Linger.Session.CoreCode.Lines

/-! # A log tells each line it drops

What the lines a daemon holds for its log would write out (`drained`), after what its log's writer
already wrote, tells what a log that kept each line that fit and noted each line it dropped tells
(`told`), however the loop's offers and the writer's takes interleave (`inv_fold`); as many takes
as the lines held, and one more, write all of them out (`takes_drain`), so that the log then tells
exactly that (`lines_told_holds`). The bytes held stay within `logCap`, and no note says that no
line was dropped, at every step too. A daemon's loop hands each of its calls to the writer of what
it waits on, and waits for it only as `awaitsOf` says (`off_disk_holds`). -/

namespace Linger.Session.Loop

/-- The entries the lines `queue` write out, in order: each after a note of the lines dropped just
before it. -/
def held {L : Type} (queue : List (Nat × L)) : List (Entry L) :=
  queue.flatMap fun e => note e.1 ++ [Entry.line e.2]

/-- The entries the lines `q` write out once taken: those of the lines it holds, then a note of
the lines dropped since the last. -/
def drained {L : Type} (q : Lines L) : List (Entry L) := held q.queue ++ note q.dropped

theorem held_nil {L : Type} : held ([] : List (Nat × L)) = [] := rfl

theorem held_cons {L : Type} (e : Nat × L) (rest : List (Nat × L)) :
    held (e :: rest) = note e.1 ++ [Entry.line e.2] ++ held rest := by simp [held]

theorem held_append {L : Type} (xs ys : List (Nat × L)) : held (xs ++ ys) = held xs ++ held ys := by
  simp [held]

theorem note_zero {L : Type} : (note 0 : List (Entry L)) = [] := rfl

theorem not_mem_note {L : Type} (n : Nat) : Entry.dropped 0 ∉ (note n : List (Entry L)) := by
  unfold note
  split
  · simp
  · rename_i h
    simp only [List.mem_singleton, Entry.dropped.injEq]
    exact fun e => h e.symm

theorem tally_append {L : Type} (xs ys : List (Entry L)) :
    tally (xs ++ ys) = ys.foldl tallyStep (tally xs) := by simp [tally]

theorem tally_append_congr {L : Type} {xs ys : List (Entry L)} (h : tally xs = tally ys)
    (zs : List (Entry L)) : tally (xs ++ zs) = tally (ys ++ zs) := by
  rw [tally_append, tally_append, h]

theorem tally_dropped {L : Type} (xs : List (Entry L)) (n : Nat) :
    tally (xs ++ [Entry.dropped n]) = ((tally xs).1, (tally xs).2 + n) := by
  rw [tally_append]
  rfl

theorem tally_note {L : Type} (xs : List (Entry L)) (n : Nat) :
    tally (xs ++ note n) = ((tally xs).1, (tally xs).2 + n) := by
  unfold note
  split
  · rename_i h
    subst h
    simp
  · exact tally_dropped xs n

theorem told_kept {L : Type} (lines : List L) (kept : List Bool) (l : L)
    (h : lines.length = kept.length) :
    told (lines ++ [l]) (kept ++ [true]) = told lines kept ++ [Entry.line l] := by
  simp [told, List.zip_append h]

theorem told_dropped {L : Type} (lines : List L) (kept : List Bool) (l : L)
    (h : lines.length = kept.length) :
    told (lines ++ [l]) (kept ++ [false]) = told lines kept ++ [Entry.dropped 1] := by
  simp [told, List.zip_append h]

theorem offered_cons {L : Type} (op : LineOp L) (ops : List (LineOp L)) :
    offered (op :: ops) = offered [op] ++ offered ops := by cases op <;> simp [offered]

/-- The lines a daemon holds for its log and what its log's writer wrote, `s`, keep in step with a
queue of at most `logCap` bytes that keeps each line that fits when offered (`keptStep`, `k`), of
the lines offered so far, `lines`: the queue's sizes are those of the lines held, each line
offered has its verdict, what was written and what is held tell what the verdicts do, no more
lines are held than were offered, the bytes held stay within `logCap`, and no note written says
none dropped. -/
structure Inv {L : Type} (size : L → Nat) (s : Lines L × List (Entry L)) (k : List Nat × List Bool)
    (lines : List L) : Prop where
  sizes : k.1 = s.1.queue.map fun e => size e.2
  lengths : lines.length = k.2.length
  tallies : tally (s.2 ++ drained s.1) = tally (told lines k.2)
  queued : s.1.queue.length ≤ lines.length
  bytes : s.1.bytes size ≤ logCap
  noZero : Entry.dropped 0 ∉ s.2

theorem inv_init {L : Type} (size : L → Nat) :
    Inv size (({} : Lines L), ([] : List (Entry L))) ([], []) [] :=
  ⟨rfl, rfl, rfl, Nat.le_refl 0, Nat.zero_le _, by simp⟩

theorem inv_offer {L : Type} (size : L → Nat) {q : Lines L} {w : List (Entry L)} {sizes : List Nat}
    {kept : List Bool} {lines : List L} (h : Inv size (q, w) (sizes, kept) lines) (l : L) :
    Inv size (Loop.offer size q l, w) (keptStep logCap size (sizes, kept) (.offer l))
      (lines ++ [l]) := by
  have hs : sizes = q.queue.map fun e => size e.2 := h.sizes
  have hn : lines.length = kept.length := h.lengths
  have ht : tally (w ++ drained q) = tally (told lines kept) := h.tallies
  have hq : q.queue.length ≤ lines.length := h.queued
  have hb : q.bytes size ≤ logCap := h.bytes
  have hz : Entry.dropped 0 ∉ w := h.noZero
  have hsum : sizes.sum = q.bytes size := by
    rw [hs]
    rfl
  by_cases hfit : q.bytes size + size l ≤ logCap
  · have ho : Loop.offer size q l = { queue := q.queue ++ [(q.dropped, l)], dropped := 0 } := by
      simp [Loop.offer, hfit]
    have hk :
      keptStep logCap size (sizes, kept) (.offer l) = (sizes ++ [size l], kept ++ [true]) := by
      simp [keptStep, hsum, hfit]
    rw [ho, hk]
    refine ⟨?_, ?_, ?_, ?_, ?_, hz⟩
    · show sizes ++ [size l] = (q.queue ++ [(q.dropped, l)]).map fun e => size e.2
      simp [hs]
    · show (lines ++ [l]).length = (kept ++ [true]).length
      simp [hn]
    · show
        tally (w ++ drained { queue := q.queue ++ [(q.dropped, l)], dropped := 0 }) =
          tally (told (lines ++ [l]) (kept ++ [true]))
      have e :
        w ++ drained { queue := q.queue ++ [(q.dropped, l)], dropped := 0 } =
          (w ++ drained q) ++ [Entry.line l] := by
        simp [drained, held_append, held_cons, held_nil, note_zero]
      rw [e, told_kept _ _ _ hn]
      exact tally_append_congr ht _
    · show (q.queue ++ [(q.dropped, l)]).length ≤ (lines ++ [l]).length
      simp only [List.length_append, List.length_singleton]
      omega
    · show Lines.bytes size { queue := q.queue ++ [(q.dropped, l)], dropped := 0 } ≤ logCap
      simpa [Lines.bytes, List.sum_append_nat] using hfit
  · have ho : Loop.offer size q l = { q with dropped := q.dropped + 1 } := by
      simp [Loop.offer, hfit]
    have hk : keptStep logCap size (sizes, kept) (.offer l) = (sizes, kept ++ [false]) := by
      simp [keptStep, hsum, hfit]
    rw [ho, hk]
    refine ⟨hs, ?_, ?_, ?_, hb, hz⟩
    · show (lines ++ [l]).length = (kept ++ [false]).length
      simp [hn]
    · show
        tally (w ++ drained { q with dropped := q.dropped + 1 }) =
          tally (told (lines ++ [l]) (kept ++ [false]))
      have e0 : w ++ drained q = (w ++ held q.queue) ++ note q.dropped := by simp [drained]
      rw [e0, tally_note] at ht
      have e1 :
        w ++ drained { q with dropped := q.dropped + 1 } =
          (w ++ held q.queue) ++ note (q.dropped + 1) := by
        simp [drained]
      rw [e1, tally_note, told_dropped _ _ _ hn, tally_dropped, ← ht]
      simp [Nat.add_assoc]
    · show q.queue.length ≤ (lines ++ [l]).length
      simp only [List.length_append, List.length_singleton]
      omega

theorem inv_take {L : Type} (size : L → Nat) {q : Lines L} {w : List (Entry L)} {sizes : List Nat}
    {kept : List Bool} {lines : List L} (h : Inv size (q, w) (sizes, kept) lines) :
    Inv size (lineStep process size (q, w) .take) (keptStep logCap size (sizes, kept) .take)
      lines := by
  have hs : sizes = q.queue.map fun e => size e.2 := h.sizes
  have hn : lines.length = kept.length := h.lengths
  have ht : tally (w ++ drained q) = tally (told lines kept) := h.tallies
  have hq : q.queue.length ≤ lines.length := h.queued
  have hb : q.bytes size ≤ logCap := h.bytes
  have hz : Entry.dropped 0 ∉ w := h.noZero
  have hk : keptStep logCap size (sizes, kept) .take = (sizes.drop 1, kept) := rfl
  rw [hk]
  obtain ⟨queue, dropped⟩ := q
  cases queue with
  | cons e rest =>
    obtain ⟨n, l⟩ := e
    have hstep :
      lineStep process size ({ queue := (n, l) :: rest, dropped }, w) .take =
        ({ queue := rest, dropped }, w ++ (note n ++ [Entry.line l])) :=
      rfl
    rw [hstep]
    refine ⟨?_, hn, ?_, ?_, ?_, ?_⟩
    · show sizes.drop 1 = rest.map fun e => size e.2
      simp [hs]
    · show
        tally (w ++ (note n ++ [Entry.line l]) ++ drained { queue := rest, dropped }) =
          tally (told lines kept)
      have e :
        w ++ (note n ++ [Entry.line l]) ++ drained { queue := rest, dropped } =
          w ++ drained { queue := (n, l) :: rest, dropped } := by
        simp [drained, held_cons]
      rw [e]
      exact ht
    · show rest.length ≤ lines.length
      simp only [List.length_cons] at hq
      omega
    · show Lines.bytes size { queue := rest, dropped } ≤ logCap
      simp only [Lines.bytes, List.map_cons, List.sum_cons] at hb ⊢
      omega
    · show Entry.dropped 0 ∉ w ++ (note n ++ [Entry.line l])
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hz hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact not_mem_note n hm
        · simp at hm
  | nil =>
    have hs0 : sizes = [] := hs
    subst hs0
    by_cases hd : dropped = 0
    · subst hd
      have hstep :
        lineStep process size ({ queue := [], dropped := 0 }, w) .take =
          ({ queue := [], dropped := 0 }, w) :=
        rfl
      rw [hstep]
      exact h
    · have hstep :
        lineStep process size ({ queue := [], dropped }, w) .take =
          ({ queue := [], dropped := 0 }, w ++ [Entry.dropped dropped]) := by
        simp [lineStep, process_take, Loop.take, hd]
      rw [hstep]
      refine ⟨rfl, hn, ?_, Nat.zero_le _, Nat.zero_le _, ?_⟩
      · show
          tally
              (w ++ [Entry.dropped dropped] ++ drained ({ queue := [], dropped := 0 } : Lines L)) =
            tally (told lines kept)
        have e :
          w ++ [Entry.dropped dropped] ++ drained ({ queue := [], dropped := 0 } : Lines L) =
            w ++ drained { queue := [], dropped } := by
          simp [drained, held_nil, note, hd]
        rw [e]
        exact ht
      · show Entry.dropped 0 ∉ w ++ [Entry.dropped dropped]
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hz hm
        · simp only [List.mem_singleton, Entry.dropped.injEq] at hm
          exact hd hm.symm

theorem inv_step {L : Type} (size : L → Nat) {s : Lines L × List (Entry L)}
    {k : List Nat × List Bool} {lines : List L} (h : Inv size s k lines) (op : LineOp L) :
    Inv size (lineStep process size s op) (keptStep logCap size k op) (lines ++ offered [op]) := by
  obtain ⟨q, w⟩ := s
  obtain ⟨sizes, kept⟩ := k
  cases op with
  | offer l => exact inv_offer size h l
  | take =>
    have e : lines ++ offered [LineOp.take] = lines := by simp [offered]
    rw [e]
    exact inv_take size h

theorem inv_fold {L : Type} (size : L → Nat) (ops : List (LineOp L)) :
    ∀ (s : Lines L × List (Entry L)) (k : List Nat × List Bool) (lines : List L),
      Inv size s k lines →
        Inv size (ops.foldl (lineStep process size) s) (ops.foldl (keptStep logCap size) k)
          (lines ++ offered ops) := by
  induction ops with
  | nil =>
    intro s k lines h
    simpa [offered] using h
  | cons op ops ih =>
    intro s k lines h
    have := ih _ _ _ (inv_step size h op)
    rw [offered_cons, ← List.append_assoc]
    exact this

theorem takes_stay {L : Type} (size : L → Nat) (m : Nat) (w : List (Entry L)) :
    (List.replicate m LineOp.take).foldl (lineStep process size) (({} : Lines L), w) = ({}, w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

theorem takes_drain {L : Type} (size : L → Nat) (m : Nat) :
    ∀ (s : Lines L × List (Entry L)),
      s.1.queue.length + 1 ≤ m →
        (List.replicate m LineOp.take).foldl (lineStep process size) s =
          ({}, s.2 ++ drained s.1) := by
  induction m with
  | zero =>
    intro s h
    omega
  | succ m ih =>
    intro s h
    obtain ⟨⟨queue, dropped⟩, w⟩ := s
    rw [List.replicate_succ, List.foldl_cons]
    cases queue with
    | cons e rest =>
      obtain ⟨n, l⟩ := e
      have hstep :
        lineStep process size ({ queue := (n, l) :: rest, dropped }, w) .take =
          ({ queue := rest, dropped }, w ++ (note n ++ [Entry.line l])) :=
        rfl
      have hl : rest.length + 1 ≤ m := by
        have h' : ((n, l) :: rest).length + 1 ≤ m + 1 := h
        simp only [List.length_cons] at h'
        omega
      rw [hstep, ih _ hl]
      show
        (({} : Lines L), w ++ (note n ++ [Entry.line l]) ++ drained { queue := rest, dropped }) =
          ({}, w ++ drained { queue := (n, l) :: rest, dropped })
      simp [drained, held_cons]
    | nil =>
      by_cases hd : dropped = 0
      · subst hd
        have hstep :
          lineStep process size ({ queue := [], dropped := 0 }, w) .take = (({} : Lines L), w) :=
          rfl
        rw [hstep, takes_stay]
        show (({} : Lines L), w) = ({}, w ++ drained ({ queue := [], dropped := 0 } : Lines L))
        simp [drained, held_nil, note_zero]
      · have hstep :
          lineStep process size ({ queue := [], dropped }, w) .take =
            (({} : Lines L), w ++ [Entry.dropped dropped]) := by
          simp [lineStep, process_take, Loop.take, hd]
        rw [hstep, takes_stay]
        show
          (({} : Lines L), w ++ [Entry.dropped dropped]) =
            ({}, w ++ drained ({ queue := [], dropped } : Lines L))
        simp [drained, held_nil, note, hd]

theorem lines_told_holds : LinesTold process := by
  refine ⟨rfl, ?_⟩
  intro L size ops
  have h := inv_fold size ops _ _ _ (inv_init size)
  rw [List.nil_append] at h
  refine ⟨h.bytes, h.noZero, ?_⟩
  have hq : (ops.foldl (lineStep process size) ({}, [])).1.queue.length ≤ (offered ops).length :=
    h.queued
  have ho : (offered ops).length ≤ ops.length := List.length_filterMap_le _ _
  have hlen : (ops.foldl (lineStep process size) ({}, [])).1.queue.length + 1 ≤ ops.length + 1 := by
    omega
  show
    tally
        ((ops ++ List.replicate (ops.length + 1) LineOp.take).foldl (lineStep process size)
            ({}, [])).2 =
      tally (told (offered ops) (ops.foldl (keptStep logCap size) ([], [])).2)
  rw [List.foldl_append, takes_drain size _ _ hlen]
  exact h.tallies

theorem off_disk_holds : OffDisk process := by
  have hw : ∀ w : Writer, w ∈ process.writers := by
    intro w
    cases w <;> decide
  refine ⟨fun c => ⟨c.writer, hw _, rfl⟩, ?_, ?_, ?_, fun _ => rfl⟩
  · intro c c' h e
    exact h (Option.some.inj e)
  · intro c
    cases c <;> rfl
  · funext before
    cases before <;> rfl

end Linger.Session.Loop
