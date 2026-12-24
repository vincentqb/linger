module

public import Linger.App.CoreSpec.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Screen
import all Linger.App.CoreSpec.Serve
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.Screener
import all Linger.App.CoreCode.RemoteClient
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Frame
import all Linger.App.Proofs.Table
import all Linger.App.Proofs.RemoteTable
import all Linger.App.Proofs.InFlight
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.HistoryLaid
import all Terminal.Proofs.Counts
import all Terminal.Proofs.Vt.Renderable
import Linger.App.CoreSpec.Ops
import Terminal.CoreCode.Ops

/-! # What passed a table, sent exactly

A table's frames carry what passed since the frame before: the history's edit and the clipboard
writes. This module proves that what a table sends of them is exact (`table_history_holds`): each
frame carries what passed, and a pane that applies each frame's history holds the history of the
table's last look, row for row or a gap where a row was dropped, and has read each write, in order
or a gap; and that a remote table sends its host's frames joined (`remote_table_joined_holds`). -/

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)
open Terminal.Vt (newest lessNewest)

/-! ## Readings -/

/-- A log reads one place for each entry it dropped and each it kept. -/
theorem Log.reads_length {α : Type} (log : Log α) :
    log.reads.length = log.dropped + log.tail.length := by simp [Log.reads]

/-- Masking keeps the first places of two readings. -/
theorem Log.masks_take {α : Type} :
    ∀ (a b : List (Option α)) (k : Nat), Log.Masks a b → Log.Masks (a.take k) (b.take k)
  | [], [], k, _ => by cases k <;> trivial
  | _ :: _, _ :: _, 0, _ => trivial
  | _ :: a, _ :: b, k + 1, ⟨first, rest⟩ => ⟨first, Log.masks_take a b k rest⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

/-- Masking keeps the last places of two readings. -/
theorem Log.masks_drop {α : Type} :
    ∀ (a b : List (Option α)) (k : Nat), Log.Masks a b → Log.Masks (a.drop k) (b.drop k)
  | _, _, 0, h => h
  | [], [], _ + 1, _ => trivial
  | _ :: a, _ :: b, k + 1, ⟨_, rest⟩ => Log.masks_drop a b k rest
  | [], _ :: _, _ + 1, h => h.elim
  | _ :: _, [], _ + 1, h => h.elim

/-- Masking keeps the newest places of two readings. -/
theorem Log.masks_newest {α : Type} (n : Nat) {a b : List (Option α)} (h : Log.Masks a b) :
    Log.Masks (newest n a) (newest n b) := by
  unfold newest
  rw [Log.masks_length a b h]
  exact Log.masks_drop a b _ h

/-- **What a log keeps of entries after gaps** reads, place for place, the entries after any
reading of as many places as the gaps: the dropped as gaps, the kept as themselves. -/
theorem Log.keep_masks {α : Type} (cap dropped : Nat) (entries : List α) (before : List (Option α))
    (counted : before.length = dropped) :
    Log.Masks (Log.keep cap dropped entries).reads (before ++ entries.map some) := by
  have split :
    before ++ entries.map some =
      (before ++ (entries.take (entries.length - cap)).map some) ++
        (entries.drop (entries.length - cap)).map some := by
    rw [List.append_assoc, ← List.map_append, List.take_append_drop]
  have len :
    (before ++ (entries.take (entries.length - cap)).map some).length =
      dropped + (entries.length - cap) := by
    simp only [List.length_append, List.length_map, List.length_take, counted]
    omega
  simp only [Log.keep, Log.reads]
  rw [split, ← len]
  exact Log.masks_append _ _ _ _ (Log.masks_gaps _) (Log.masks_refl _)

/-- **A log after more entries** reads what it read, then what the more read, some places turned
into gaps. -/
theorem Log.join_masks {α : Type} (cap : Nat) (log more : Log α) :
    Log.Masks (Log.join cap log more).reads (log.reads ++ more.reads) := by
  unfold Log.join
  split
  · rename_i zero
    have whole :
      log.reads ++ more.reads =
        List.replicate log.dropped none ++ (log.tail ++ more.tail).map some := by
      simp [Log.reads, zero]
    rw [whole]
    exact Log.keep_masks cap log.dropped _ _ (by simp)
  · have whole :
      log.reads ++ more.reads =
        (log.reads ++ List.replicate more.dropped none) ++ more.tail.map some := by
      simp only [Log.reads, List.append_assoc]
    rw [whole]
    have counted :
      (log.reads ++ List.replicate more.dropped (none : Option α)).length =
        log.dropped + log.tail.length + more.dropped := by
      rw [List.length_append, List.length_replicate, Log.reads_length]
    exact Log.keep_masks cap _ _ _ counted

/-- A log kept to a cap holds at most the cap. -/
theorem Log.keep_tail_le {α : Type} (cap dropped : Nat) (entries : List α) :
    (Log.keep cap dropped entries).tail.length ≤ cap := by
  simp only [Log.keep, List.length_drop]
  omega

/-- A log after more entries holds at most its cap. -/
theorem Log.join_tail_le {α : Type} (cap : Nat) (log more : Log α) :
    (Log.join cap log more).tail.length ≤ cap := by
  unfold Log.join
  split <;> exact Log.keep_tail_le _ _ _

/-- An entry a log holds after more entries is one it held or one of the more. -/
theorem Log.join_tail_mem {α : Type} (cap : Nat) (log more : Log α) {x : α}
    (held : x ∈ (Log.join cap log more).tail) : x ∈ log.tail ∨ x ∈ more.tail := by
  unfold Log.join at held
  split at held
  · exact List.mem_append.mp (List.mem_of_mem_drop held)
  · exact .inr (List.mem_of_mem_drop held)

/-- A log after no entries, then a log within the cap, is that log. -/
theorem Log.join_empty {α : Type} (cap : Nat) (log : Log α) (within : log.tail.length ≤ cap) :
    Log.join cap {} log = log := by
  have none : log.tail.length - cap = 0 := by omega
  obtain ⟨tail, dropped⟩ := log
  dsimp only at none
  unfold Log.join Log.keep
  split
  · rename_i zero
    simp only at zero
    simp [none, zero]
  · simp [none]

/-- **A log less its newest entries** reads what the log read less as many newest places. -/
theorem Log.retract_reads {α : Type} (n : Nat) (log : Log α) :
    (Log.retract n log).reads = lessNewest log.reads n := by
  simp only [Log.retract, Log.reads, lessNewest, List.length_append, List.length_replicate,
    List.length_map, List.take_append, List.take_replicate, ← List.map_take]
  congr 1
  · congr 1
    omega
  · congr 2
    omega

/-- An entry a log holds less its newest entries is one it held. -/
theorem Log.retract_tail_mem {α : Type} (n : Nat) (log : Log α) {x : α}
    (held : x ∈ (Log.retract n log).tail) : x ∈ log.tail := List.mem_of_mem_take held

/-! ## Lists of their newest entries -/

/-- The newest entries of a list after others, as many as the list holds at most, are the list's.
-/
theorem newest_append_left {α : Type} (n : Nat) (front back : List α) (within : n ≤ back.length) :
    newest n (front ++ back) = newest n back := by
  unfold newest
  have gone : front.length ≤ front.length + back.length - n := by omega
  rw [List.drop_append, List.length_append, List.drop_eq_nil_of_le gone, List.nil_append]
  congr 1
  omega

/-- A list that ends another is the newest of it, as many as it holds. -/
theorem newest_suffix {α : Type} {l whole : List α} (h : l <:+ whole) :
    newest l.length whole = l := by
  obtain ⟨front, rfl⟩ := h
  rw [newest_append_left _ _ _ (Nat.le_refl _), Terminal.Vt.newest_of_le (Nat.le_refl _)]

/-- The newest entries of a list, each mapped, are the newest of the mapped list. -/
theorem newest_map {α β : Type} (f : α → β) (n : Nat) (l : List α) :
    newest n (l.map f) = (newest n l).map f := by simp [newest, List.map_drop]

/-- The newest entries of a list are at most as many as asked for. -/
theorem newest_length_le {α : Type} (n : Nat) (l : List α) : (newest n l).length ≤ n := by
  simp only [newest, List.length_drop]
  omega

/-! ## A pane's copy of a history -/

/-- A pane's copy after a history's edit holds at most the rows the history holds. -/
theorem Table.Edit.apply_length_le (copy : List (Option (List Table.Span))) (e : Table.Edit) :
    (Table.Edit.apply copy e).length ≤ e.length := newest_length_le _ _

/-- **An edit as a table keeps it applies as the edit does** to a copy of at most `lengthCap`
rows. -/
theorem Table.Edit.apply_normal (copy : List (Option (List Table.Span))) (e : Table.Edit)
    (within : copy.length ≤ Table.lengthCap) :
    Table.Edit.apply copy (Table.Edit.normal e) = Table.Edit.apply copy e := by
  unfold Table.Edit.normal
  split
  · rename_i over
    have whole :
      (List.replicate (e.length - e.rows.tail.length) (none : Option (List Table.Span)) ++
            (e.rows.tail.drop (e.rows.tail.length - e.length)).map some).length ≤
        e.length := by
      simp only [List.length_append, List.length_replicate, List.length_map, List.length_drop]
      omega
    have long :
      e.length ≤
        (List.replicate e.rows.dropped (none : Option (List Table.Span)) ++
            e.rows.tail.map some).length := by
      simp only [List.length_append, List.length_replicate, List.length_map]
      omega
    simp only [Table.Edit.apply, ite_true, List.nil_append, Log.reads]
    rw [Terminal.Vt.newest_of_le whole, newest_append_left _ _ _ long]
    unfold newest
    rw [List.drop_append, List.drop_replicate, List.length_replicate, List.length_append,
      List.length_replicate, List.length_map, ← List.map_drop]
    congr 1
    · congr 1
      omega
    · congr 2
      omega
  · have same : copy.length - min e.back Table.lengthCap = copy.length - e.back := by omega
    simp only [Table.Edit.apply, same]

/-- The oldest rows of a pane's copy a later edit keeps, then the rows of an edit less those the
later edit takes back, are the copy and the edit's rows less as many. -/
theorem base_retract {α : Type} (copy rows : List α) (erase : Bool) (back taken : Nat) :
    (if erase then [] else copy.take (copy.length - (back + (taken - rows.length)))) ++
        lessNewest rows taken =
      lessNewest ((if erase then [] else copy.take (copy.length - back)) ++ rows) taken := by
  unfold lessNewest
  cases erase
  · simp only [Bool.false_eq_true, ite_false, List.length_append, List.length_take,
      List.take_append, List.take_take]
    congr 1
    · congr 1
      omega
    · congr 1
      omega
  · simp

/-- **Two edits joined apply as the first, then the second**, to a copy of at most `lengthCap`
rows, each place of the joined edit's copy the second's or a gap, when the second erases or
holds, with the rows of the copy it keeps, at least the rows its history holds. -/
theorem Table.Edit.apply_join (copy : List (Option (List Table.Span))) (h m : Table.Edit)
    (within : copy.length ≤ Table.lengthCap)
    (room :
      m.erase = true ∨ m.length ≤ (Table.Edit.apply copy h).length - m.back + m.rows.reads.length) :
    Log.Masks (Table.Edit.apply copy (h.join m))
      (Table.Edit.apply (Table.Edit.apply copy h) m) := by
  unfold Table.Edit.join
  rw [Table.Edit.apply_normal _ _ within]
  split
  · rename_i erasing
    simp only [Table.Edit.apply, erasing, ite_true]
    exact Log.masks_refl _
  · rename_i keeping
    have keeping' : m.erase = false := by simpa using keeping
    have room' := room.resolve_left (by simp [keeping'])
    simp only [Table.Edit.apply, keeping', Bool.false_eq_true, ite_false]
    generalize hX : (if h.erase then [] else copy.take (copy.length - h.back)) ++ h.rows.reads = X
    have rowsLen : h.rows.tail.length + h.rows.dropped = h.rows.reads.length := by
      rw [Log.reads_length]
      omega
    have joined :
      Log.Masks
        ((if h.erase = true then []
          else copy.take (copy.length - (h.back + (m.back - h.rows.reads.length)))) ++
          (Log.join historyCap (Log.retract m.back h.rows) m.rows).reads)
        (lessNewest X m.back ++ m.rows.reads) := by
      rw [← hX, ← base_retract, List.append_assoc]
      refine Log.masks_append _ _ _ _ (Log.masks_refl _) ?_
      rw [← Log.retract_reads]
      exact Log.join_masks _ _ _
    rw [rowsLen]
    refine Log.masks_trans _ _ _ (Log.masks_newest _ joined) ?_
    obtain ⟨front, whole⟩ :=
      Terminal.Vt.suffix_lessNewest (List.drop_suffix (X.length - h.length) X) m.back
    have whole' : lessNewest X m.back = front ++ lessNewest (newest h.length X) m.back := by
      rw [← whole]
      rfl
    rw [whole', List.append_assoc, newest_append_left]
    · exact Log.masks_refl _
    · simp only [List.length_append, lessNewest, List.length_take]
      have := room'
      simp only [Table.Edit.apply] at this
      rw [hX] at this
      omega

/-- **An edit that erases applies as its rows**, whatever the copy: a reader's reading of the
history it carries, of every row. -/
theorem Table.Edit.apply_erasing (copy : List (Option (List Table.Span)))
    (runs : Terminal.Vt.Row → List Table.Span) (pushed taken : Nat) (after : List Terminal.Vt.Row) :
    Table.Edit.apply copy (Table.Edit.between runs pushed taken true after) =
      (Log.keep historyCap 0 (after.map runs)).reads := by
  simp only [Table.Edit.between, Table.Edit.apply, ite_true, List.nil_append]
  apply Terminal.Vt.newest_of_le
  simp only [Log.keep, Log.reads, List.length_append, List.length_replicate, List.length_map,
    List.length_drop]
  omega

/-- What a table keeps of a history's rows reads each row or a gap. -/
theorem keep_rows_masks {S : Type} (cap : Nat) (runs : S → List Table.Span) (rows : List S) :
    Log.Masks (Log.keep cap 0 (rows.map runs)).reads (rows.map fun r => some (runs r)) := by
  have := Log.keep_masks cap 0 (rows.map runs) [] rfl
  rw [List.nil_append, List.map_map] at this
  exact this

/-- **An edit that keeps the history applies to a copy of it** as the history moved: a copy that
reads, row for row or a gap, the history `before` holds reads, after the edit of the rows `taken`
back and the `pushed` newest rows, the history `after` holds, when `after` ends `before` less the
rows taken back, then `pushed` rows. -/
theorem Table.Edit.apply_between (runs : Terminal.Vt.Row → List Table.Span)
    (copy : List (Option (List Table.Span))) (before after added : List Terminal.Vt.Row)
    (pushed taken : Nat) (masks : Log.Masks copy (before.map fun r => some (runs r)))
    (counted : added.length = pushed)
    (moved : after <:+ before.take (before.length - taken) ++ added) :
    Log.Masks (Table.Edit.apply copy (Table.Edit.between runs pushed taken false after))
      (after.map fun r => some (runs r)) := by
  have lenCopy : copy.length = before.length := by rw [Log.masks_length _ _ masks, List.length_map]
  simp only [Table.Edit.between, Table.Edit.apply, Bool.false_eq_true, ite_false]
  have front :
    Log.Masks (copy.take (copy.length - taken))
      ((before.take (before.length - taken)).map fun r => some (runs r)) := by
    rw [lenCopy, List.map_take]
    exact Log.masks_take _ _ _ masks
  generalize historyCap = cap
  by_cases enough : pushed ≤ after.length
  · obtain ⟨lead, whole⟩ := moved
    have most : pushed ≤ added.length := by omega
    have pushedRows : newest pushed after = added := by
      have h1 : newest pushed (lead ++ after) = newest pushed after :=
        newest_append_left _ _ _ enough
      rw [whole, newest_append_left _ _ _ most, Terminal.Vt.newest_of_le (by omega)] at h1
      exact h1.symm
    have back := keep_rows_masks cap runs added
    have joined := Log.masks_newest after.length (Log.masks_append _ _ _ _ front back)
    rw [← List.map_append, newest_map, newest_suffix ⟨lead, whole⟩] at joined
    rw [pushedRows]
    exact joined
  · have few : after.length ≤ pushed := by omega
    have back := keep_rows_masks cap runs after
    have len : (Log.keep cap 0 (after.map runs)).reads.length = after.length := by
      rw [Log.masks_length _ _ back, List.length_map]
    have keepAll : after.length ≤ (Log.keep cap 0 (after.map runs)).reads.length :=
      Nat.le_of_eq len.symm
    rw [Terminal.Vt.newest_of_le few, newest_append_left _ _ _ keepAll,
      Terminal.Vt.newest_of_le (Nat.le_of_eq len)]
    exact back

/-! ## What a log keeps -/

attribute [local irreducible] historyCap

/-- A log keeps, of the entries it is given, only some. -/
theorem Log.keep_tail_mem {α : Type} {cap dropped : Nat} {entries : List α} {x : α}
    (held : x ∈ (Log.keep cap dropped entries).tail) : x ∈ entries := List.mem_of_mem_drop held

/-- A log reads one place for each entry it dropped before and each it is given. -/
theorem Log.keep_reads_length {α : Type} (cap dropped : Nat) (entries : List α) :
    (Log.keep cap dropped entries).reads.length = dropped + entries.length := by
  rw [Log.reads_length]
  simp only [Log.keep, List.length_drop]
  omega

/-- The newest `n` entries of a list are `n` of them, or all when it holds fewer. -/
theorem newest_length {α : Type} (n : Nat) (l : List α) : (newest n l).length = min n l.length := by
  unfold newest
  rw [List.length_drop]
  omega

/-! ## What a frame admits of what passed -/

/-- **A history's edit as serve-table 2 admits it in a frame** (`Table.Admits`): at most
`lengthCap` rows held and taken back, at most as many rows and gaps as it holds, at most
`historyCap` rows, each one admitted. -/
def EditBounded (e : Table.Edit) : Prop :=
  e.length ≤ Table.lengthCap ∧
    e.back ≤ Table.lengthCap ∧
    e.rows.dropped + e.rows.tail.length ≤ e.length ∧
    e.rows.tail.length ≤ historyCap ∧ ∀ row ∈ e.rows.tail, Table.Spans.Admitted row

/-- **What passed, as serve-table 2 admits it in a frame** (`Table.Admits`): its history's edit,
and at most `clipCap` writes, each one admitted. -/
def Bounded (p : Table.Passed) : Prop :=
  EditBounded p.history ∧
    p.clips.tail.length ≤ Table.clipCap ∧ ∀ c, some c ∈ p.clips.tail → Table.Clip.Admitted c

/-- **What passed at a look, as a table joins it to what waits**: a history of at most `lengthCap`
rows, of which it carries at most `historyCap`, each one admitted, and writes each one admitted. -/
def Fits (p : Table.Passed) : Prop :=
  p.history.length ≤ Table.lengthCap ∧
    p.history.rows.tail.length ≤ historyCap ∧
    (∀ row ∈ p.history.rows.tail, Table.Spans.Admitted row) ∧
    ∀ c, some c ∈ p.clips.tail → Table.Clip.Admitted c

/-- A frame serve-table 2 admits, carrying what passed as a frame admits it, is one it admits. -/
theorem Bounded.admits {f : Table.Frame} {p : Table.Passed} (adm : Table.Admits f) (b : Bounded p) :
    Table.Admits { f with passed := p } :=
  ⟨adm.1, adm.2.1, adm.2.2.1, adm.2.2.2.1, adm.2.2.2.2.1, adm.2.2.2.2.2.1, b.1.1, b.1.2.1,
    b.1.2.2.1, b.1.2.2.2.1, b.1.2.2.2.2, b.2.1, b.2.2⟩

/-- Nothing passed is what a frame admits. -/
theorem Bounded.empty : Bounded {} := by simp [Bounded, EditBounded]

/-- What waits once a frame carried what passed is what a frame admits, when what passed was. -/
theorem Bounded.flushed {p : Table.Passed} (b : Bounded p) : Bounded p.flushed := by
  have len := b.1.1
  simp [Bounded, EditBounded, Table.Passed.flushed, len]

/-- **An edit as a table keeps it is one a frame admits** (`Edit.normal`), when it holds at most
`lengthCap` rows and carries at most `historyCap`, each one admitted. -/
theorem EditBounded.normal (e : Table.Edit) (len : e.length ≤ Table.lengthCap)
    (few : e.rows.tail.length ≤ historyCap) (rows : ∀ row ∈ e.rows.tail, Table.Spans.Admitted row) :
    EditBounded (Table.Edit.normal e) := by
  unfold Table.Edit.normal
  split
  · refine ⟨len, Nat.zero_le _, ?_, ?_, fun row held => rows row (List.mem_of_mem_drop held)⟩
    · simp only [List.length_drop]
      omega
    · simp only [List.length_drop]
      omega
  · rename_i within
    exact ⟨len, Nat.min_le_right _ _, Nat.le_of_not_lt within, few, rows⟩

/-- **What passed, joined to what passed at a look, is what a frame admits**, when what passed was
and what passed at the look fits. -/
theorem Bounded.join {p more : Table.Passed} (b : Bounded p) (f : Fits more) :
    Bounded (p.join more) := by
  obtain ⟨⟨-, -, -, -, rowsP⟩, -, clipsP⟩ := b
  obtain ⟨len, few, rowsM, clipsM⟩ := f
  refine ⟨?_, Log.join_tail_le _ _ _, fun c held => ?_⟩
  · show EditBounded (Table.Edit.normal _)
    apply EditBounded.normal
    · split
      · exact len
      · exact len
    · split
      · exact few
      · exact Log.join_tail_le _ _ _
    · split
      · exact rowsM
      · intro row held
        rcases Log.join_tail_mem _ _ _ held with old | new
        · exact rowsP row (Log.retract_tail_mem _ _ old)
        · exact rowsM row new
  · rcases Log.join_tail_mem _ _ _ held with old | new
    · exact clipsP c old
    · exact clipsM c new

/-! ## A mediator's writes -/

/-- A log that keeps writes one at a time keeps only writes it held or was told. -/
theorem fold_tail_mem (log : Log (Option Terminal.Mediation.Clip))
    (c : List (Option Terminal.Mediation.Clip)) {x : Option Terminal.Mediation.Clip}
    (held : x ∈ (c.foldl (fun log c => Log.join Table.clipCap log { tail := [c] }) log).tail) :
    x ∈ log.tail ∨ x ∈ c := by
  induction c generalizing log with
  | nil => exact .inl held
  | cons y rest ih =>
    simp only [List.foldl_cons] at held
    rcases ih _ held with old | later
    · rcases Log.join_tail_mem _ _ _ old with older | new
      · exact .inl older
      · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp new)))
    · exact .inr (List.mem_cons_of_mem _ later)

/-- **The writes a table keeps are writes its mediator told.** -/
theorem clipLog_tail_mem (c : List (Option Terminal.Mediation.Clip))
    {x : Option Terminal.Mediation.Clip} (held : x ∈ (Table.clipLog c).tail) : x ∈ c :=
  (fold_tail_mem {} c held).resolve_left fun h => by cases h

/-- **A log that keeps writes one at a time reads them**, after what it read before, each in order
or a gap where one was dropped. -/
theorem fold_masks (log : Log (Option Terminal.Mediation.Clip))
    (before : List (Option (Option Terminal.Mediation.Clip)))
    (c : List (Option Terminal.Mediation.Clip)) (masks : Log.Masks log.reads before) :
    Log.Masks (c.foldl (fun log c => Log.join Table.clipCap log { tail := [c] }) log).reads
      (before ++ c.map some) := by
  induction c generalizing log before with
  | nil => simpa using masks
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    have joined :=
      Log.masks_trans _ _ _ (Log.join_masks Table.clipCap log { tail := [x] })
        (Log.masks_append _ _ _ _ masks (Log.masks_refl [some x]))
    have next := ih _ (before ++ [some x]) joined
    simpa [List.append_assoc] using next

/-- **A table reads the writes its mediator told**, each in order or a gap where one was
dropped. -/
theorem clipLog_masks (c : List (Option Terminal.Mediation.Clip)) :
    Log.Masks (Table.clipLog c).reads (c.map some) := fold_masks {} [] c trivial

/-- **A pane that has read each write told reads, once what passed joins a look's writes, each of
those too**, in order or a gap where one was dropped. -/
theorem clips_next {clips : Log (Option Terminal.Mediation.Clip)}
    {read : List (Option (Option Terminal.Mediation.Clip))}
    {said : List (Option Terminal.Mediation.Clip)}
    (seen : Log.Masks (read ++ clips.reads) (said.map some))
    (c : List (Option Terminal.Mediation.Clip)) :
    Log.Masks (read ++ (Log.join Table.clipCap clips (Table.clipLog c)).reads)
      ((said ++ c).map some) := by
  have front :=
    Log.masks_append _ _ _ _ (Log.masks_refl read)
      (Log.join_masks Table.clipCap clips (Table.clipLog c))
  rw [← List.append_assoc] at front
  have back := Log.masks_append _ _ _ _ seen (clipLog_masks c)
  rw [List.map_append]
  exact Log.masks_trans _ _ _ front back

/-! ## What a look carries -/

/-- A live terminal's history holds at most `lengthCap` rows. -/
theorem scrollback_le {v : Terminal.Vt.Vt} (hv : Terminal.Vt.LiveReachableVt v) :
    (Terminal.Vt.Vt.scrollback v).length ≤ Table.lengthCap := by
  rw [Terminal.Vt.Vt.scrollback, Terminal.Vt.ring_toList_length]
  exact (Terminal.Vt.good_of_liveReachable hv).sbLe

/-- Every cell of a row of a live terminal's history is one a repaint can reproduce. -/
theorem history_cellOk {v : Terminal.Vt.Vt} (hv : Terminal.Vt.LiveReachableVt v)
    {r : Terminal.Vt.Row} (inHistory : r ∈ Terminal.Vt.Vt.scrollback v) {c : Terminal.Vt.Cell}
    (member : c ∈ r.toList) : Terminal.Vt.CellOk c := by
  obtain ⟨x, lt, same⟩ := List.getElem_of_mem member
  have ok :=
    Terminal.Vt.cellOk_of_laid ((Terminal.Vt.historyRows_of_liveReachable hv).laid r inHistory) x
  have size : x < r.size := by simpa using lt
  have read : r.at x = c := by
    simp only [Terminal.Vt.Row.at, Array.getD, size, dite_true]
    simpa using same
  exact read ▸ ok

/-- **Every row of a live terminal's history, as the table draws it, is one serve-table 2
admits.** -/
theorem history_row_admitted {v : Terminal.Vt.Vt} (hv : Terminal.Vt.LiveReachableVt v)
    {r : Terminal.Vt.Row} (inHistory : r ∈ Terminal.Vt.Vt.scrollback v) :
    Table.Spans.Admitted (Table.row r) := by
  intro s inRow
  refine ⟨?_, fun c inSpan => ?_⟩
  · obtain ⟨x, inCells, penIs⟩ := List.mem_map.mp (Table.pen_mem_runs inRow)
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp inCells
    rw [← penIs]
    exact Table.Pen.of_attrs c.pen
  · obtain ⟨x, inCells, cellIs⟩ := List.mem_map.mp (Table.cell_mem_runs inRow inSpan)
    obtain ⟨c', inRow', rfl⟩ := List.mem_map.mp inCells
    rw [← cellIs]
    exact Table.Cell.of_admitted (history_cellOk hv inHistory inRow')

/-- **A look's edit of a history carries its rows, at most `historyCap`**, the history's length
the edit's: each row one `runs` draws of the history's. -/
theorem between_bounds (runs : Terminal.Vt.Row → List Table.Span) (pushed taken : Nat)
    (erased : Bool) (after : List Terminal.Vt.Row)
    (rowsOk : ∀ r ∈ after, Table.Spans.Admitted (runs r)) :
    (Table.Edit.between runs pushed taken erased after).length = after.length ∧
      (Table.Edit.between runs pushed taken erased after).rows.tail.length ≤ historyCap ∧
      ∀ row ∈ (Table.Edit.between runs pushed taken erased after).rows.tail,
        Table.Spans.Admitted row := by
  unfold Table.Edit.between
  split
  · refine ⟨rfl, Log.keep_tail_le _ _ _, fun row held => ?_⟩
    obtain ⟨r, inAfter, rfl⟩ := List.mem_map.mp (Log.keep_tail_mem held)
    exact rowsOk r inAfter
  · refine ⟨rfl, Log.keep_tail_le _ _ _, fun row held => ?_⟩
    obtain ⟨r, inNewest, rfl⟩ := List.mem_map.mp (Log.keep_tail_mem held)
    exact rowsOk r (List.mem_of_mem_drop inNewest)

/-- **What passed at a live terminal's look fits what a table joins it to**: its edit of the
history and the writes its mediator told, each one serve-table 2 admits. -/
theorem fits_look {v : Terminal.Vt.Vt} (hv : Terminal.Vt.LiveReachableVt v)
    (prev : Option Terminal.Vt.Vt) (c : List (Option Terminal.Mediation.Clip))
    (clips : ∀ clip, some clip ∈ c → Table.Clip.Admitted clip) :
    Fits
      {
        history :=
          Table.Edit.of Table.row Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.pushes
            Terminal.Vt.Vt.takes Terminal.Vt.Vt.erases prev v,
        clips := Table.clipLog c } := by
  have edit :
    ∃ pushed taken erased,
      Table.Edit.of Table.row Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.pushes Terminal.Vt.Vt.takes
          Terminal.Vt.Vt.erases prev v =
        Table.Edit.between Table.row pushed taken erased (Terminal.Vt.Vt.scrollback v) := by
    cases prev with
    | none => exact ⟨0, 0, true, rfl⟩
    | some u => exact ⟨_, _, _, rfl⟩
  obtain ⟨pushed, taken, erased, same⟩ := edit
  obtain ⟨len, few, rows⟩ :=
    between_bounds Table.row pushed taken erased _ fun r held => history_row_admitted hv held
  rw [same]
  refine ⟨?_, few, rows, fun clip held => clips clip (clipLog_tail_mem c held)⟩
  show
    (Table.Edit.between Table.row pushed taken erased (Terminal.Vt.Vt.scrollback v)).length ≤
      Table.lengthCap
  rw [len]
  exact scrollback_le hv

/-! ## A pane's copy across a look -/

/-- A pane's copy, once a frame carried what passed, applies what waits as it is: the history's
length, which it holds at most. -/
theorem apply_flushed (copy : List (Option (List Table.Span))) (p : Table.Passed)
    (within : copy.length ≤ p.history.length) : Table.Edit.apply copy p.flushed.history = copy := by
  simp only [Table.Passed.flushed, Table.Edit.apply, Bool.false_eq_true, ite_false, Nat.sub_zero,
    List.take_length, Log.reads, List.replicate_zero, List.map_nil, List.append_nil]
  exact Terminal.Vt.newest_of_le within

/-- **An edit that erases resets a pane's copy of the history**: whatever the copy, once the edit
joined after what waited applies, it reads the history the edit carries, row for row or a gap. -/
theorem history_erased (copy : List (Option (List Table.Span))) (h : Table.Edit)
    (pushed taken : Nat) (after : List Terminal.Vt.Row) (within : copy.length ≤ Table.lengthCap) :
    Log.Masks
      (Table.Edit.apply copy (h.join (Table.Edit.between Table.row pushed taken true after)))
      (after.map fun r => some (Table.row r)) := by
  have applied := Table.Edit.apply_erasing (Table.Edit.apply copy h) Table.row pushed taken after
  generalize hm : Table.Edit.between Table.row pushed taken true after = m at applied ⊢
  have erasing : m.erase = true := by
    rw [← hm]
    rfl
  have joined := Table.Edit.apply_join copy h m within (.inl erasing)
  rw [applied] at joined
  exact Log.masks_trans _ _ _ joined (keep_rows_masks historyCap Table.row after)

/-- **A look's edit after the look before keeps a pane's copy of the history**: a copy that reads
the history of the look before's terminal, row for row or a gap, once the edit since joined after
what waited applies, reads the history of the terminal the look is at, which the terminal stepped
to. -/
theorem history_after (copy : List (Option (List Table.Span))) (h : Table.Edit)
    {u v : Terminal.Vt.Vt} (hu : Terminal.Vt.LiveReachableVt u)
    (steps : Terminal.Vt.Steps Terminal.Vt.Vt.feed Terminal.Vt.Vt.resize Terminal.Vt.Vt.quiesce u v)
    (within : copy.length ≤ Table.lengthCap)
    (masks :
      Log.Masks (Table.Edit.apply copy h)
        ((Terminal.Vt.Vt.scrollback u).map fun r => some (Table.row r))) :
    Log.Masks
      (Table.Edit.apply copy
        (h.join
          (Table.Edit.of Table.row Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.pushes
            Terminal.Vt.Vt.takes Terminal.Vt.Vt.erases (some u) v)))
      ((Terminal.Vt.Vt.scrollback v).map fun r => some (Table.row r)) := by
  obtain ⟨-, moved⟩ := Terminal.Vt.moved_steps hu steps
  obtain ⟨-, -, -, ⟨added, counted, suffix⟩, -⟩ := Terminal.Vt.counted_of_moved moved
  show Log.Masks (Table.Edit.apply copy (h.join (Table.Edit.between Table.row _ _ _ _))) _
  cases erasing : decide (Terminal.Vt.Vt.erases u < Terminal.Vt.Vt.erases v)
  · have lenU : (Table.Edit.apply copy h).length = (Terminal.Vt.Vt.scrollback u).length := by
      rw [Log.masks_length _ _ masks, List.length_map]
    have sufLen := suffix.length_le
    simp only [List.length_append, List.length_take] at sufLen
    have carried :=
      Table.Edit.apply_between Table.row (Table.Edit.apply copy h) _ _ added _ _ masks counted
        suffix
    generalize hm :
      Table.Edit.between Table.row (Terminal.Vt.Vt.pushes v - Terminal.Vt.Vt.pushes u)
        (Terminal.Vt.Vt.takes v - Terminal.Vt.Vt.takes u) false (Terminal.Vt.Vt.scrollback v) =
      m at carried ⊢
    have room : m.length ≤ (Table.Edit.apply copy h).length - m.back + m.rows.reads.length := by
      rw [← hm]
      simp only [Table.Edit.between, Bool.false_eq_true, ite_false, Log.keep_reads_length,
        List.length_map, newest_length, lenU]
      omega
    exact Log.masks_trans _ _ _ (Table.Edit.apply_join copy h m within (.inr room)) carried
  · exact history_erased copy h _ _ _ within

/-- **A table's first look gives a pane that applies it the terminal's history**, row for row or a
gap, and the writes its mediator told, in order or a gap, what passed at it what a frame admits. -/
theorem held_first {v : Terminal.Vt.Vt} (hv : Terminal.Vt.LiveReachableVt v)
    (c : List (Option Terminal.Mediation.Clip))
    (clips : ∀ clip, some clip ∈ c → Table.Clip.Admitted clip) :
    Bounded
        (({} : Table.Passed).join
          {
            history :=
              Table.Edit.of Table.row Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.pushes
                Terminal.Vt.Vt.takes Terminal.Vt.Vt.erases none v,
            clips := Table.clipLog c }) ∧
      Log.Masks
        (Table.Edit.apply []
          (({} : Table.Passed).join
              {
                history :=
                  Table.Edit.of Table.row Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.pushes
                    Terminal.Vt.Vt.takes Terminal.Vt.Vt.erases none v,
                clips := Table.clipLog c }).history)
        ((Terminal.Vt.Vt.scrollback v).map fun r => some (Table.row r)) ∧
      Log.Masks
        ([] ++
          (({} : Table.Passed).join
              {
                history :=
                  Table.Edit.of Table.row Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.pushes
                    Terminal.Vt.Vt.takes Terminal.Vt.Vt.erases none v,
                clips := Table.clipLog c }).clips.reads)
        (c.map some) := by
  refine
    ⟨Bounded.empty.join (fits_look hv none c clips), history_erased [] {} 0 0 _ (Nat.zero_le _), ?_⟩
  have joined :=
    Log.join_masks Table.clipCap ({} : Log (Option Terminal.Mediation.Clip)) (Table.clipLog c)
  exact Log.masks_trans _ _ _ joined (clipLog_masks c)

/-! ## What a table holds, as a pane reads it -/

/-- **What a table holds, as a pane that applies its frames reads it**, at the connection `s`: the
table `key`, when it is open, at a ready connection, waits with what passed `pending`, which a
frame admits; its last look was at the live terminal `prev`, whose grid it holds as the latest;
and a pane whose copy is `copy`, once it applies what passed, reads that terminal's history, row
for row or a gap, and, having read the writes `read`, then those that passed, has read each write
told, `said`, in order or a gap. -/
def Held (key : Id) (prev : Option Terminal.Vt.Vt) (pending : Table.Passed)
    (copy : List (Option (List Table.Span))) (read : List (Option (Option Terminal.Mediation.Clip)))
    (said : List (Option Terminal.Mediation.Clip)) (s : State) : Prop :=
  ∀ ro ver told latest P dec link,
    s.watching key = some (.table ro ver told latest P dec link) →
      P = pending ∧
        (∃ version, s.phase = .ready version) ∧
        Bounded pending ∧
        copy.length ≤ Table.lengthCap ∧
        ∃ u,
          prev = some u ∧
            Terminal.Vt.LiveReachableVt u ∧
            latest = Table.render u ∧
            Log.Masks (Table.Edit.apply copy pending.history)
              ((Terminal.Vt.Vt.scrollback u).map fun r => some (Table.row r)) ∧
            Log.Masks (read ++ pending.clips.reads) (said.map some)

/-- A connection at its start holds no table. -/
theorem Held.init (key : Id) : Held key none {} [] [] [] State.init := by
  intro _ _ _ _ _ _ _ h
  cases h

/-- **The table a connection holds after an event, it held before**, under the id `key`, with its
latest grid and what passed. -/
def TabledAt (key : Id) (s s' : State) : Prop :=
  ∀ ro ver told latest P dec link,
    s'.watching key = some (.table ro ver told latest P dec link) →
      ∃ ro' ver' told' dec' link', s.watching key = some (.table ro' ver' told' latest P dec' link')

/-- A connection whose watch under `key` is as it was holds the table it held. -/
theorem TabledAt.of_eq {key : Id} {s s' : State} (same : s'.watching key = s.watching key) :
    TabledAt key s s' := fun ro ver told _ _ dec link held =>
  ⟨ro, ver, told, dec, link, same.symm.trans held⟩

/-- A connection that keeps its tables holds, under `key`, the table it held. -/
theorem TabledAt.of_tabled {key : Id} {s s' : State} (kept : Tabled s s') : TabledAt key s s' :=
  fun ro ver told latest P dec link held => kept key ro ver told latest P dec link held

/-- An event that names no watch under `key` keeps the table it held. -/
theorem TabledAt.of_unnamed (s : State) (ev : Event) (key : Id)
    (unnamed : ¬ev.Names Method.reader key) : TabledAt key s (step s ev).1 :=
  TabledAt.of_eq (((frame_step s ev).1 key).resolve_right unnamed)

/-- What a table held, it holds still, at a connection that holds the table it held and stays
ready. -/
theorem Held.of_tabledAt {key : Id} {prev : Option Terminal.Vt.Vt} {pending : Table.Passed}
    {copy : List (Option (List Table.Span))} {read : List (Option (Option Terminal.Mediation.Clip))}
    {said : List (Option Terminal.Mediation.Clip)} {s s' : State}
    (held : Held key prev pending copy read said s) (kept : TabledAt key s s')
    (ready : ∀ version, s.phase = .ready version → s'.phase = .ready version) :
    Held key prev pending copy read said s' := by
  intro ro ver told latest P dec link after
  obtain ⟨ro', ver', told', dec', link', before⟩ := kept ro ver told latest P dec link after
  obtain ⟨same, ⟨version, phase⟩, rest⟩ := held ro' ver' told' latest P dec' link' before
  exact ⟨same, ⟨version, ready version phase⟩, rest⟩

/-- **A ready connection stays ready**, in its version, at every event. -/
theorem phase_kept (s : State) (ev : Event) {version : String} (ready : s.phase = .ready version) :
    (step s ev).1.phase = .ready version := by
  rcases event_line ev with ⟨read, rfl⟩ | notLine
  · exact (line_heard s read).stage version ready
  · show (step s ev).1.stage = _
    rw [(other_state s ev notLine).1]
    exact ready

/-! ## The frames a connection sends of a table -/

/-- **The frames of the table `key` an update of it sends**, after answers of controls: that
update. -/
theorem changed_update (key : Id) (f : Table.Frame) (closed : Option Result) (before : List Effect)
    (replies : ∀ e ∈ before, ∃ n answer, e = .reply n answer) :
    Table.changed key (before ++ [.notify "session/table/changed" (Table.update key f closed)]) =
      [Table.update key f closed] := by
  unfold Table.changed
  rw [List.filterMap_append, List.filterMap_eq_nil_iff.mpr, List.nil_append]
  · simp [Table.update_subscription]
  · intro e held
    obtain ⟨n, answer, rfl⟩ := replies e held
    rfl

/-- **A connection sends a frame of the table `key` only at its flush or its end**, of a table it
holds, ready: at any other event it sends none. -/
theorem changed_quiet (s : State) (ev : Event) (key : Id)
    (quiet :
      ∀ version ro ver told latest P dec link,
        s.phase = .ready version →
          s.watching key = some (.table ro ver told latest P dec link) →
          ev ≠ .flush key ∧ ∀ found said, ev ≠ .unwatched key found said) :
    Table.changed key (step s ev).2 = [] := by
  unfold Table.changed
  rw [List.filterMap_eq_nil_iff]
  intro e held
  cases e
  case notify method params =>
    dsimp only
    split
    · rename_i named
      exfalso
      obtain ⟨method_eq, sub⟩ := named
      subst method_eq
      by_cases tick : ev = .ticked
      · subst tick
        have pending := step_ticked_mem held
        simp [Effect.pending] at pending
      obtain ⟨id, names, kinds⟩ := notify_open s ev tick _ held _ params rfl
      have same : id = key := Id.value_inj (Option.some.inj (names.symm.trans sub))
      subst same
      obtain ⟨ro, ver, told, latest, P, dec, link, tab⟩ :
        ∃ ro ver told latest P dec link,
          s.watching id = some (.table ro ver told latest P dec link) :=
        by
        rcases kinds with ⟨m, -⟩ | ⟨m, -⟩ | ⟨m, -⟩ | ⟨m, -⟩ | ⟨-, tab⟩
        · exact absurd m (by decide)
        · exact absurd m (by decide)
        · exact absurd m (by decide)
        · exact absurd m (by decide)
        · exact tab
      obtain ⟨-, -, other⟩ := (frame_step s ev).2 _ held
      obtain ⟨id', names', ways⟩ := other (by decide) (by decide)
      have same' : id' = id := Id.value_inj (Option.some.inj (names'.symm.trans names))
      subst same'
      rcases ways with ⟨heard, -⟩ | ⟨⟨bytes, said, rfl⟩, w, attached, attach⟩
      · by_cases ready : ∃ version, s.phase = .ready version
        · obtain ⟨version, ready⟩ := ready
          obtain ⟨notFlush, notEnd⟩ := quiet version ro ver told latest P dec link ready tab
          rcases heard with rfl | ⟨found, said, rfl⟩
          · exact notFlush rfl
          · exact notEnd found said rfl
        · have none :=
            others_unready s ev (fun version h => ready ⟨version, h⟩)
              (by rcases heard with rfl | ⟨found, said, rfl⟩ <;> intro read h <;> cases h)
          rw [none] at held
          cases held
      · rw [tab] at attached
        cases attached
        exact (attach : False).elim
    · rfl
  all_goals rfl

/-! ## The tables an event keeps -/

/-- A screen's or a history's look keeps the table it held under its id, holding none it did not
hold. -/
theorem watched_tabledAt (s : State) (id : Id) (screen : Screen) (left : Log Line) :
    TabledAt id s (watched s id screen left).1 := by
  intro ro ver told latest P dec link h
  unfold watched at h
  split at h
  all_goals
    first
    | (simp [setWatch_watching] at h; done)
    | exact ⟨_, _, _, _, _, h⟩

/-- A free writer's update of a watch that is no table holds no table under its id. -/
theorem flushed_tabledAt (s : State) (id : Id)
    (untabled :
      ∀ version ro ver told latest P dec link,
        s.phase = .ready version → s.watching id ≠ some (.table ro ver told latest P dec link)) :
    TabledAt id s (flushed s id).1 := by
  intro ro ver told latest P dec link h
  unfold flushed at h
  split at h
  · simp [setWatch_watching] at h
  · simp [setWatch_watching] at h
  · simp [setWatch_watching] at h
  · rename_i version ro' ver' told' latest' P' dec' link' ready tab
    exact absurd tab (untabled version ro' ver' told' latest' P' dec' link' ready)
  · exact ⟨_, _, _, _, _, h⟩

/-- A watch's end holds no watch under its id, or holds what it held. -/
theorem unwatched_tabledAt (s : State) (id : Id) (found : Api.Found) (said : Log String) :
    TabledAt id s (unwatched s id found said).1 := by
  intro ro ver told latest P dec link h
  unfold unwatched at h
  split at h
  all_goals
    first
    | (simp [dropWatch_watching] at h; done)
    | exact ⟨_, _, _, _, _, h⟩

/-- A read of an attach's connection holds no table under its id. -/
theorem streamed_untabled (s : State) (id : Id) (readOnly : Bool) (link : Link)
    (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (said : Log String) (ro : Bool)
    (ver : Nat) (told : Option Table.Grid) (latest : Table.Grid) (P : Table.Passed)
    (d : Session.Wire.Decoder) (l : Link) :
    (streamed s id readOnly link dec pending bytes said).1.watching id ≠
      some (.table ro ver told latest P d l) := by
  simp only [streamed]
  split
  · simp [dropWatch_watching]
  · split
    · simp [dropWatch_watching]
    · simp [setWatch_watching]

/-- A read of an attach's or a table's connection keeps the table it held under its id, with its
latest grid and what passed, holding none it did not hold. -/
theorem readAttach_tabledAt (s : State) (id : Id) (bytes : List UInt8) (said : Log String) :
    TabledAt id s (readAttach s id bytes said).1 := by
  intro ro ver told latest P dec link h
  unfold readAttach at h
  split at h
  · dsimp only at h
    exact (streamed_untabled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).elim
  · exact (streamed_untabled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).elim
  · simp [setWatch_watching] at h
  · rename_i version ro' ver' told' latest' P' dec' link' ready tab
    split at h
    all_goals
      simp only [setWatch_watching, ite_true, tab, Option.map_some, Option.some.injEq,
        Watch.table.injEq] at h
      obtain ⟨-, -, -, rfl, rfl, -, -⟩ := h
      exact ⟨_, _, _, _, _, tab⟩
  · exact ⟨_, _, _, _, _, h⟩

/-- A parting that carries no look keeps the table it held under its id, with its latest grid and
what passed, holding none it did not hold. -/
theorem parted_tabledAt (s : State) (id : Id) : TabledAt id s (parted s id none).1 := by
  intro ro ver told latest P dec link h
  unfold parted at h
  split at h
  · simp [setWatch_watching] at h
  · rename_i version ro' ver' told' latest' P' dec' link' ready tab
    simp only [queueTurn_watching, setWatch_watching, ite_true, tab, Option.map_some,
      Option.some.injEq, Watch.table.injEq] at h
    obtain ⟨-, -, -, rfl, rfl, -, -⟩ := h
    exact ⟨_, _, _, _, _, tab⟩
  · simp [setWatch_watching] at h
  · simp [setWatch_watching] at h
  · exact ⟨_, _, _, _, _, h⟩

/-- A host's answer keeps the table it held under its id, with its latest grid and what passed. -/
theorem replied_tabledAt (s : State) (id : Id) (answer : Except ExactJSON.RPC.Error Value) :
    TabledAt id s (replied s id answer).1 := by
  intro ro ver told latest P dec link h
  unfold replied at h
  split at h
  · rename_i version w ready held
    split at h
    · exact TabledAt.of_tabled (Tabled.withLink _ held) ro ver told latest P dec link h
    · exact ⟨_, _, _, _, _, h⟩
  · exact ⟨_, _, _, _, _, h⟩

/-- **Every event that is no look of the table `key` and no flush of it, open at a ready
connection, keeps the table it held**, with its latest grid and what passed, holding none it did
not hold. -/
theorem tabledAt_step (s : State) (ev : Event) (key : Id) (unlooked : ev.look? key = none)
    (notFlushed :
      ∀ version ro ver told latest P dec link,
        s.phase = .ready version →
          s.watching key = some (.table ro ver told latest P dec link) → ev ≠ .flush key) :
    TabledAt key s (step s ev).1 := by
  cases ev with
  | received read => exact TabledAt.of_tabled (received_tabled s read)
  | ended => exact TabledAt.of_eq rfl
  | answered asker found shows => exact TabledAt.of_unnamed s _ key id
  | opened id records => exact TabledAt.of_unnamed s _ key fun h => h
  | sampled records => exact TabledAt.of_unnamed s _ key id
  | writable => exact TabledAt.of_unnamed s _ key id
  | ticked => exact TabledAt.of_unnamed s _ key id
  | watched id screen left =>
    by_cases same : id = key
    · subst same
      exact watched_tabledAt s id screen left
    · exact TabledAt.of_unnamed s _ key same
  | tabled id
    look =>
    have other : id ≠ key := by
      intro same
      subst same
      simp [Event.look?] at unlooked
    exact TabledAt.of_unnamed s _ key other
  | flush id =>
    by_cases same : id = key
    · subst same
      exact
        flushed_tabledAt s id fun version ro ver told latest P dec link ready tab =>
          notFlushed version ro ver told latest P dec link ready tab rfl
    · exact TabledAt.of_unnamed s _ key same
  | unwatched id found said =>
    by_cases same : id = key
    · subst same
      exact unwatched_tabledAt s id found said
    · exact TabledAt.of_unnamed s _ key same
  | read id bytes said =>
    by_cases same : id = key
    · subst same
      exact readAttach_tabledAt s id bytes said
    · exact TabledAt.of_unnamed s _ key same
  | parted id last =>
    by_cases same : id = key
    · subst same
      have none : last = none := by
        cases last with
        | none => rfl
        | some look => simp [Event.look?] at unlooked
      subst none
      exact parted_tabledAt s id
    · exact TabledAt.of_unnamed s _ key same
  | replied id answer =>
    by_cases same : id = key
    · subst same
      exact replied_tabledAt s id answer
    · exact TabledAt.of_unnamed s _ key same

/-! ## What a table holds across an event -/

/-- **What a table holds across an event that is no look of it**: it sends no frame of the table
and holds what it held; or, at the flush or the end of the table, open at a ready connection, it
sends one frame, which serve-table 2 admits, carrying what passed, after which a pane that applies
it holds the history of the look before, row for row or a gap, and has read each write told, and
the table holds what waits once the frame carried what passed. -/
theorem held_unlooked (s : State) (ev : Event) (key : Id) (unlooked : ev.look? key = none)
    {prev : Option Terminal.Vt.Vt} {pending : Table.Passed} {copy : List (Option (List Table.Span))}
    {read : List (Option (Option Terminal.Mediation.Clip))}
    {said : List (Option Terminal.Mediation.Clip)} (held : Held key prev pending copy read said s) :
    (Table.changed key (step s ev).2 = [] ∧ Held key prev pending copy read said (step s ev).1) ∨
      ∃ (f : Table.Frame) (closed : Option Result),
        Table.changed key (step s ev).2 = [Table.update key f closed] ∧
          Table.Admits f ∧
          f.passed = pending ∧
          Log.Masks (Table.Edit.apply copy pending.history)
            ((prev.elim [] Terminal.Vt.Vt.scrollback).map fun row => some (Table.row row)) ∧
          Log.Masks (read ++ pending.clips.reads) (said.map some) ∧
          Held key prev pending.flushed (Table.Edit.apply copy pending.history)
            (read ++ pending.clips.reads) said (step s ev).1 := by
  by_cases sends :
    ∃ version ro ver told latest P dec link,
      s.phase = .ready version ∧
        s.watching key = some (.table ro ver told latest P dec link) ∧
        (ev = .flush key ∨ ∃ found said', ev = .unwatched key found said')
  · obtain ⟨version, ro, ver, told, latest, P, dec, link, ready, tab, heard⟩ := sends
    obtain ⟨same, -, bounded, within, u, hprev, hu, hlatest, shown, seen⟩ :=
      held ro ver told latest P dec link tab
    rw [same, hlatest] at tab
    subst hprev
    rcases heard with rfl | ⟨found, said', rfl⟩
    · by_cases quiet : (Table.Grid.held told (Table.render u) && pending.isEmpty) = true
      · left
        have hs : step s (.flush key) = (s.dropTurn (.watch key), []) := by
          simp only [step, flushed, ready, tab, quiet, ite_true]
        rw [hs]
        exact ⟨rfl, Held.of_tabledAt held (TabledAt.of_eq rfl) fun _ h => h⟩
      · right
        have hs :
          step s (.flush key) =
            ((s.setWatch key
                    (.table ro (ver + 1) (some (Table.render u)) (Table.render u) pending.flushed
                      dec link)).dropTurn
                (.watch key),
              [.notify "session/table/changed"
                  (Table.update key
                    { Table.changes (ver + 1) told (Table.render u) with passed := pending }
                    none)]) := by
          simp only [step, flushed, ready, tab, quiet, Bool.false_eq_true, ite_false]
        rw [hs]
        refine
          ⟨_, none, changed_update key _ none [] (fun _ h => by cases h),
            Bounded.admits (Table.render_admits u hu (ver + 1) told) bounded, rfl, shown, seen, ?_⟩
        intro ro' ver' told' latest' P' dec' link' after
        simp only [dropTurn_watching, setWatch_watching, ite_true, tab, Option.map_some,
          Option.some.injEq, Watch.table.injEq] at after
        obtain ⟨-, -, -, rfl, rfl, -, -⟩ := after
        refine
          ⟨rfl, ⟨version, ready⟩, bounded.flushed,
            Nat.le_trans (Table.Edit.apply_length_le _ _) bounded.1.1, u, rfl, hu, rfl, ?_, ?_⟩
        · rw [apply_flushed _ _ (Table.Edit.apply_length_le _ _)]
          exact shown
        · simpa [Table.Passed.flushed, Log.reads] using seen
    · right
      have hs :
        step s (.unwatched key found said') =
          (s.dropWatch key,
            link.settle ++
              [.notify "session/table/changed"
                  (Table.update key
                    { Table.changes (ver + 1) told (Table.render u) with passed := pending }
                    (some (closedResult found said')))]) := by
        simp only [step, unwatched, ready, tab]
      rw [hs]
      refine
        ⟨_, _, changed_update key _ _ _ (settle_replies link),
          Bounded.admits (Table.render_admits u hu (ver + 1) told) bounded, rfl, shown, seen, ?_⟩
      intro _ _ _ _ _ _ _ after
      simp [dropWatch_watching] at after
  · left
    have quiet :
      ∀ version ro ver told latest P dec link,
        s.phase = .ready version →
          s.watching key = some (.table ro ver told latest P dec link) →
          ev ≠ .flush key ∧ ∀ found said, ev ≠ .unwatched key found said :=
      fun version ro ver told latest P dec link ready tab =>
      ⟨fun h => sends ⟨version, ro, ver, told, latest, P, dec, link, ready, tab, .inl h⟩,
        fun found said h =>
        sends ⟨version, ro, ver, told, latest, P, dec, link, ready, tab, .inr ⟨found, said, h⟩⟩⟩
    exact
      ⟨changed_quiet s ev key quiet,
        Held.of_tabledAt held
          (tabledAt_step s ev key unlooked fun version ro ver told latest P dec link ready tab =>
            (quiet version ro ver told latest P dec link ready tab).1)
          fun _ ready => phase_kept s ev ready⟩

/-- **A look of the table `key`** is its look, or a parting's that carries one. -/
theorem look?_some {ev : Event} {key : Id} {look : Table.Look} {parted : Bool}
    (looked : ev.look? key = some (look, parted)) :
    ev = .tabled key look ∧ parted = false ∨ ev = .parted key (some look) ∧ parted = true := by
  cases ev
  case tabled id l =>
    simp only [Event.look?] at looked
    split at looked
    · rename_i same
      subst same
      simp only [Option.some.injEq, Prod.mk.injEq] at looked
      obtain ⟨rfl, rfl⟩ := looked
      exact .inl ⟨rfl, rfl⟩
    · cases looked
  case parted id last =>
    simp only [Event.look?] at looked
    split at looked
    · rename_i same
      subst same
      cases last with
      | none => cases looked
      | some l =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at looked
        obtain ⟨rfl, rfl⟩ := looked
        exact .inr ⟨rfl, rfl⟩
    · cases looked
  all_goals simp [Event.look?] at looked

/-- **What a table holds across a look of it**: it sends no frame of the table; and, when the look
is at a live terminal, with its grid and what passed since the look before, at a terminal the
terminal stepped from when the table is open and the look no parting's, and writes each one
serve-table 2 admits, the table holds what passed joined to what passed at the look, the table's
first look after nothing, and a pane that applies it reads the history of the terminal the look is
at and has read each write told, its first look's having read nothing before. -/
theorem held_looked (s : State) (ev : Event) (key : Id) {look : Table.Look} {parted : Bool}
    (looked : ev.look? key = some (look, parted)) {prev : Option Terminal.Vt.Vt}
    {pending : Table.Passed} {copy : List (Option (List Table.Span))}
    {read : List (Option (Option Terminal.Mediation.Clip))}
    {said : List (Option Terminal.Mediation.Clip)} (held : Held key prev pending copy read said s)
    {v : Terminal.Vt.Vt} (c : List (Option Terminal.Mediation.Clip))
    (hv : Terminal.Vt.LiveReachableVt v) (grid : look.grid = Table.render v)
    (passed :
      look.passed =
        {
          history :=
            Table.Edit.of Table.row Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.pushes
              Terminal.Vt.Vt.takes Terminal.Vt.Vt.erases
              (if parted || !(s.watching key).any Watch.opened then none else prev) v,
          clips := Table.clipLog c })
    (steps :
      ∀ u,
        (if parted || !(s.watching key).any Watch.opened then none else prev) = some u →
          Terminal.Vt.Steps Terminal.Vt.Vt.feed Terminal.Vt.Vt.resize Terminal.Vt.Vt.quiesce u v)
    (clips : ∀ clip, some clip ∈ c → Table.Clip.Admitted clip) :
    Table.changed key (step s ev).2 = [] ∧
      Held key (some v)
        ((if (s.watching key).any Watch.opened then pending else {}).join
          {
            history :=
              Table.Edit.of Table.row Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.pushes
                Terminal.Vt.Vt.takes Terminal.Vt.Vt.erases
                (if parted || !(s.watching key).any Watch.opened then none else prev) v,
            clips := Table.clipLog c })
        (if (s.watching key).any Watch.opened then copy else [])
        (if (s.watching key).any Watch.opened then read else [])
        (if (s.watching key).any Watch.opened then said ++ c else c) (step s ev).1 := by
  have form := look?_some looked
  refine ⟨changed_quiet s ev key fun _ _ _ _ _ _ _ _ _ _ => ?_, ?_⟩
  · rcases form with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  intro ro' ver' told' latest' P' dec' link' after
  rcases form with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change (tabled s key look).1.watching key = _ at after
    unfold tabled at after
    split at after
    · rename_i version ro host dec ready tabling
      simp only [queueTurn_watching, setWatch_watching, ite_true, tabling, Option.map_some,
        Option.some.injEq, Watch.table.injEq] at after
      obtain ⟨-, -, -, rfl, rfl, -, -⟩ := after
      have closed : (s.watching key).any Watch.opened = false := by
        rw [tabling]
        rfl
      simp only [closed, Bool.false_eq_true, ite_false, Bool.not_false, Bool.or_true,
        ite_true] at passed ⊢
      rw [passed]
      have first := held_first hv c clips
      exact
        ⟨rfl, ⟨version, phase_kept s _ ready⟩, first.1, Nat.zero_le _, v, rfl, hv, grid, first.2.1,
          first.2.2⟩
    · rename_i version ro ver told latest P dec link ready tab
      simp only [queueTurn_watching, setWatch_watching, ite_true, tab, Option.map_some,
        Option.some.injEq, Watch.table.injEq] at after
      obtain ⟨-, -, -, rfl, rfl, -, -⟩ := after
      obtain ⟨same, -, bounded, within, u, hprev, hu, -, shown, seen⟩ :=
        held ro ver told latest P dec link tab
      subst hprev
      have opened : (s.watching key).any Watch.opened = true := by
        rw [tab]
        rfl
      simp only [opened, ite_true, Bool.not_true, Bool.or_false, Bool.false_eq_true,
        ite_false] at passed steps ⊢
      rw [passed, same]
      exact
        ⟨rfl, ⟨version, phase_kept s _ ready⟩, bounded.join (fits_look hv _ c clips), within, v,
          rfl, hv, grid, history_after copy pending.history hu (steps u rfl) within shown,
          clips_next seen c⟩
    · rename_i notTabling notTable
      obtain ⟨-, ⟨version, ready⟩, -⟩ := held _ _ _ _ _ _ _ after
      exact (notTable version _ _ _ _ _ _ _ ready after).elim
  · change (parted s key (some look)).1.watching key = _ at after
    unfold parted at after
    split at after
    · rename_i version ro host dec ready tabling
      simp only [queueTurn_watching, setWatch_watching, ite_true, tabling, Option.map_some,
        Option.some.injEq, Watch.table.injEq] at after
      obtain ⟨-, -, -, rfl, rfl, -, -⟩ := after
      have closed : (s.watching key).any Watch.opened = false := by
        rw [tabling]
        rfl
      simp only [closed, Bool.true_or, ite_true, Bool.false_eq_true, ite_false] at passed ⊢
      rw [passed]
      have first := held_first hv c clips
      exact
        ⟨rfl, ⟨version, phase_kept s _ ready⟩, first.1, Nat.zero_le _, v, rfl, hv, grid, first.2.1,
          first.2.2⟩
    · rename_i version ro ver told latest P dec link ready tab
      simp only [queueTurn_watching, setWatch_watching, ite_true, tab, Option.map_some,
        Option.some.injEq, Watch.table.injEq] at after
      obtain ⟨-, -, -, rfl, rfl, -, -⟩ := after
      obtain ⟨same, -, bounded, within, u, -, -, -, -, seen⟩ :=
        held ro ver told latest P dec link tab
      have opened : (s.watching key).any Watch.opened = true := by
        rw [tab]
        rfl
      simp only [opened, ite_true, Bool.true_or] at passed ⊢
      rw [passed, same]
      exact
        ⟨rfl, ⟨version, phase_kept s _ ready⟩, bounded.join (fits_look hv _ c clips), within, v,
          rfl, hv, grid, history_erased copy pending.history 0 0 _ within, clips_next seen c⟩
    · simp [setWatch_watching] at after
    · simp [setWatch_watching] at after
    · rename_i notTabling notTable notAttaching notStream
      obtain ⟨-, ⟨version, ready⟩, -⟩ := held _ _ _ _ _ _ _ after
      exact (notTable version _ _ _ _ _ _ _ ready after).elim

/-! ## A table sends what passed, exactly -/

/-- **A table sends what passed, exactly**, from any state it holds as a pane reads it (`Held`):
the induction of `table_history_holds` over the events. -/
theorem sent_held (key : Id) :
    ∀ (evs : List Event) (prev : Option Terminal.Vt.Vt) (pending : Table.Passed)
      (copy : List (Option (List Table.Span)))
      (read : List (Option (Option Terminal.Mediation.Clip)))
      (said : List (Option Terminal.Mediation.Clip)) (s : State) (states : List Terminal.Vt.Vt)
      (told : List (List (Option Terminal.Mediation.Clip))),
      Held key prev pending copy read said s →
        Table.Told Terminal.Vt.LiveReachableVt Terminal.Vt.Vt.feed Terminal.Vt.Vt.resize
          Terminal.Vt.Vt.quiesce Table.render
          (Table.Edit.of Table.row Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.pushes
            Terminal.Vt.Vt.takes Terminal.Vt.Vt.erases)
          Table.clipLog State.watching step key prev s evs states told →
        Table.Sent Terminal.Vt.Vt.scrollback Terminal.Vt.Vt.pushes Terminal.Vt.Vt.takes
          Terminal.Vt.Vt.erases Table.row State.watching step key prev pending copy read said s evs
          states told
  | [], _, _, _, _, _, _, _, _ => fun _ _ => trivial
  | ev :: evs, prev, pending, copy, read, said, s, states, told => fun held looks => by
    cases looked : ev.look? key with
    | none =>
      simp only [Table.Told, looked] at looks
      rcases held_unlooked s ev key looked held with ⟨quiet, next⟩ |
        ⟨f, closed, sent, adm, carried, shown, seen, next⟩
      · simp only [Table.Sent, looked, quiet, List.isEmpty_nil, ite_true]
        exact ⟨.inl trivial, fun h => (h rfl).elim, sent_held key evs _ _ _ _ _ _ _ _ next looks⟩
      · simp only [Table.Sent, looked, sent, List.isEmpty_cons, Bool.false_eq_true, ite_false]
        exact
          ⟨.inr ⟨f, closed, rfl, adm, carried⟩, fun _ => ⟨shown, seen⟩,
            sent_held key evs _ _ _ _ _ _ _ _ next looks⟩
    | some lp =>
      obtain ⟨look, parted⟩ := lp
      cases states with
      | nil => simp only [Table.Told, looked] at looks
      | cons v vs =>
        cases told with
        | nil => simp only [Table.Told, looked] at looks
        | cons c cs =>
          simp only [Table.Told, looked] at looks
          obtain ⟨hv, grid, passed, steps, clips, rest⟩ := looks
          obtain ⟨quiet, next⟩ := held_looked s ev key looked held c hv grid passed steps clips
          simp only [Table.Sent, looked, quiet, List.isEmpty_nil, ite_true]
          exact ⟨.inl trivial, fun h => (h rfl).elim, sent_held key evs _ _ _ _ _ _ _ _ next rest⟩

/-- **A table sends what passed, exactly** (`table_history`): of the looks an executor tells the
table `key`, each at a live terminal with its grid and what passed since the look before, the
connection sends at most one frame of the table at each event, one serve-table 2 admits that
carries what passed; a pane that applies each frame's history holds the history of the table's
last look, row for row or a gap where a row was dropped, and has read each write told, in order or
a gap. -/
theorem table_history_holds (evs : List Event) (key : Id) (states : List Terminal.Vt.Vt)
    (told : List (List (Option Terminal.Mediation.Clip)))
    (looks : Table.Told.of Terminal.ops screen impl key evs states told) :
    Table.Sent.of Terminal.ops screen impl key evs states told :=
  sent_held key evs none {} [] [] [] State.init states told (Held.init key) looks

/-! ## A remote table sends its host's frames, joined -/

/-- A colour is the one its JSON writes. -/
theorem Table.Color.json_inj : ∀ {a b : Table.Color}, a.json = b.json → a = b := by
  intro a b h
  cases a <;> cases b <;> simp_all [Table.Color.json, ← UInt8.toNat_inj] <;> omega

/-- A pen is the one its JSON writes. -/
theorem Table.Pen.json_inj {a b : Table.Pen} (h : a.json = b.json) : a = b := by
  obtain ⟨fg, bg, attrs⟩ := a
  obtain ⟨fg', bg', attrs'⟩ := b
  simp only [Table.Pen.json] at h
  simp at h
  obtain ⟨hfg, hbg, hattrs⟩ := h
  rw [Table.Color.json_inj hfg, Table.Color.json_inj hbg, show attrs = attrs' by omega]

/-- A cell is the one its JSON writes. -/
theorem Table.Cell.json_inj {a b : Table.Cell} (h : a.json = b.json) : a = b := by
  obtain ⟨w, cs⟩ := a
  obtain ⟨w', cs'⟩ := b
  simp only [Table.Cell.json] at h
  simp at h
  obtain ⟨hw, hcs⟩ := h
  have scalars : cs = cs' :=
    (List.map_inj_right fun x y e =>
          Char.toNat_inj.mp
            (by
              injection e with e; omega)).mp
      hcs
  rw [show w = w' by omega, scalars]

/-- A run is the one its JSON writes. -/
theorem Table.Span.json_inj {a b : Table.Span} (h : a.json = b.json) : a = b := by
  obtain ⟨p, cs⟩ := a
  obtain ⟨p', cs'⟩ := b
  simp only [Table.Span.json] at h
  simp at h
  obtain ⟨hp, hcs⟩ := h
  rw [Table.Pen.json_inj hp, (List.map_inj_right fun _ _ => Table.Cell.json_inj).mp hcs]

/-- A history's edit is the one a frame's `history` member writes of it. -/
theorem Table.Edit.json_inj {e e' : Table.Edit}
    (h :
      Value.tableOf
          [("back", .integer e.back), ("dropped", .integer e.rows.dropped),
            ("erase", .boolean e.erase), ("length", .integer e.length),
            ("rows",
              .array
                (e.rows.tail.map fun spans =>
                    Value.array (spans.map Table.Span.json).toArray).toArray)] =
        Value.tableOf
          [("back", .integer e'.back), ("dropped", .integer e'.rows.dropped),
            ("erase", .boolean e'.erase), ("length", .integer e'.length),
            ("rows",
              .array
                (e'.rows.tail.map fun spans =>
                    Value.array (spans.map Table.Span.json).toArray).toArray)]) :
    e = e' := by
  obtain ⟨erase, back, ⟨tail, dropped⟩, length⟩ := e
  obtain ⟨erase', back', ⟨tail', dropped'⟩, length'⟩ := e'
  simp [tableOf_eq_tableOf_iff, List.lookup] at h
  obtain ⟨hback, hdropped, herase, hlength, htail, -⟩ := h
  have rows : tail = tail' :=
    (List.map_inj_right fun x y e =>
          (List.map_inj_right fun _ _ => Table.Span.json_inj).mp (by simpa using e)).mp
      htail
  rw [show back = back' by omega, show dropped = dropped' by omega, show length = length' by omega,
    herase, rows]

/-- A write, or a gap where one was dropped, is the one a frame's `clipboard` member writes of it.
-/
theorem Table.clip_json_inj :
    ∀ {a b : Option Terminal.Mediation.Clip},
      a.elim .null Table.Clip.json = b.elim .null Table.Clip.json → a = b := by
  intro a b h
  cases a <;> cases b <;> simp_all [Table.Clip.json]
  rename_i x y
  cases x
  cases y
  simp_all

/-- The writes a frame carries are those its `clipboard` member writes. -/
theorem Table.clips_json_inj {c c' : Log (Option Terminal.Mediation.Clip)}
    (h :
      Value.tableOf
          [("dropped", .integer c.dropped),
            ("writes", .array (c.tail.map fun x => x.elim .null Table.Clip.json).toArray)] =
        Value.tableOf
          [("dropped", .integer c'.dropped),
            ("writes", .array (c'.tail.map fun x => x.elim .null Table.Clip.json).toArray)]) :
    c = c' := by
  obtain ⟨tail, dropped⟩ := c
  obtain ⟨tail', dropped'⟩ := c'
  simp [tableOf_eq_tableOf_iff, List.lookup] at h
  obtain ⟨hdropped, htail, -⟩ := h
  rw [show dropped = dropped' by omega,
    (List.map_inj_right fun _ _ => Table.clip_json_inj).mp htail]

/-- **Frames written in the same params carry the same of what passed**: their history's edit and
their writes. -/
theorem Table.passed_of_written {f f' : Table.Frame} {params : Value} (written : f.WrittenIn params)
    (written' : f'.WrittenIn params) : f.passed = f'.passed := by
  obtain ⟨clips, -, history, -⟩ := (Table.Frame.writtenIn_iff f params).mp written
  obtain ⟨clips', -, history', -⟩ := (Table.Frame.writtenIn_iff f' params).mp written'
  have edit := Table.Edit.json_inj (Option.some.inj (history.symm.trans history'))
  have log := Table.clips_json_inj (Option.some.inj (clips.symm.trans clips'))
  have parts : ∀ p q : Table.Passed, p.history = q.history → p.clips = q.clips → p = q := by
    intro p q h c
    cases p
    cases q
    simp_all
  exact parts _ _ edit log

/-- **What passed at the look linger takes of a host's update is what passed at the update's frame**
(`Remote.tableRelay`), whatever grid its subscriber holds. -/
theorem relayed_passed {grid : Option Table.Grid} {f : Table.Frame} {look : Table.Look}
    (relayed :
      (remote.tableRelay (.integer 2) grid
            (notification "session/table/changed" (Table.update (.integer 2) f none))).1 =
        some look) :
    look.passed = f.passed := by
  change (Remote.tableRelay _ _ _).1 = _ at relayed
  by_cases framed :
    ∃ f' : Table.Frame, Table.Admits f' ∧ f'.WrittenIn (Table.update (.integer 2) f none)
  · obtain ⟨f', admits, written⟩ := framed
    rw [(Remote.tables (.integer 2)).1 grid _ _ f' (Table.update_notification _ _ none)
        (Table.update_subscription _ _ none) admits written] at relayed
    cases relayed
    exact Table.passed_of_written written (Table.update_writtenIn _ f none)
  · rw [(Remote.tables (.integer 2)).2.1 grid _ _ (Table.update_notification _ _ none)
        (Table.update_subscription _ _ none) fun f' admits written =>
        framed ⟨f', admits, written⟩] at relayed
    cases relayed

/-- **What a remote table waits with**, at the connection `s`: the table `key`, when it is open,
waits with what passed `pending`, at a ready connection. -/
def Waits (key : Id) (pending : Table.Passed) (s : State) : Prop :=
  ∀ ro ver told latest P dec link,
    s.watching key = some (.table ro ver told latest P dec link) →
      P = pending ∧ ∃ version, s.phase = .ready version

/-- A connection at its start holds no table. -/
theorem Waits.init (key : Id) : Waits key {} State.init := by
  intro _ _ _ _ _ _ _ h
  cases h

/-- What a table waits with, it waits with still, at a connection that holds the table it held and
stays ready. -/
theorem Waits.of_tabledAt {key : Id} {pending : Table.Passed} {s s' : State}
    (held : Waits key pending s) (kept : TabledAt key s s')
    (ready : ∀ version, s.phase = .ready version → s'.phase = .ready version) :
    Waits key pending s' := by
  intro ro ver told latest P dec link after
  obtain ⟨ro', ver', told', dec', link', before⟩ := kept ro ver told latest P dec link after
  obtain ⟨same, version, phase⟩ := held ro' ver' told' latest P dec' link' before
  exact ⟨same, version, ready version phase⟩

/-- **What a table waits with across an event that is no look of it**: it sends no frame of the
table and waits as it did; or, at the flush or the end of the table, open at a ready connection, it
sends one frame, which carries what passed, after which only the history's length waits. -/
theorem joined_unlooked (s : State) (ev : Event) (key : Id) (unlooked : ev.look? key = none)
    {pending : Table.Passed} (held : Waits key pending s) :
    (Table.changed key (step s ev).2 = [] ∧ Waits key pending (step s ev).1) ∨
      ∃ (f : Table.Frame) (closed : Option Result),
        Table.changed key (step s ev).2 = [Table.update key f closed] ∧
          f.passed = pending ∧ Waits key pending.flushed (step s ev).1 := by
  by_cases sends :
    ∃ version ro ver told latest P dec link,
      s.phase = .ready version ∧
        s.watching key = some (.table ro ver told latest P dec link) ∧
        (ev = .flush key ∨ ∃ found said', ev = .unwatched key found said')
  · obtain ⟨version, ro, ver, told, latest, P, dec, link, ready, tab, heard⟩ := sends
    obtain ⟨same, -⟩ := held ro ver told latest P dec link tab
    rw [same] at tab
    rcases heard with rfl | ⟨found, said', rfl⟩
    · by_cases quiet : (Table.Grid.held told latest && pending.isEmpty) = true
      · left
        have hs : step s (.flush key) = (s.dropTurn (.watch key), []) := by
          simp only [step, flushed, ready, tab, quiet, ite_true]
        rw [hs]
        exact ⟨rfl, Waits.of_tabledAt held (TabledAt.of_eq rfl) fun _ h => h⟩
      · right
        have hs :
          step s (.flush key) =
            ((s.setWatch key
                    (.table ro (ver + 1) (some latest) latest pending.flushed dec link)).dropTurn
                (.watch key),
              [.notify "session/table/changed"
                  (Table.update key { Table.changes (ver + 1) told latest with passed := pending }
                    none)]) := by
          simp only [step, flushed, ready, tab, quiet, Bool.false_eq_true, ite_false]
        rw [hs]
        refine ⟨_, none, changed_update key _ none [] (fun _ h => by cases h), rfl, ?_⟩
        intro ro' ver' told' latest' P' dec' link' after
        simp only [dropTurn_watching, setWatch_watching, ite_true, tab, Option.map_some,
          Option.some.injEq, Watch.table.injEq] at after
        obtain ⟨-, -, -, -, rfl, -, -⟩ := after
        exact ⟨rfl, version, ready⟩
    · right
      have hs :
        step s (.unwatched key found said') =
          (s.dropWatch key,
            link.settle ++
              [.notify "session/table/changed"
                  (Table.update key { Table.changes (ver + 1) told latest with passed := pending }
                    (some (closedResult found said')))]) := by
        simp only [step, unwatched, ready, tab]
      rw [hs]
      refine ⟨_, _, changed_update key _ _ _ (settle_replies link), rfl, ?_⟩
      intro _ _ _ _ _ _ _ after
      simp [dropWatch_watching] at after
  · left
    have quiet :
      ∀ version ro ver told latest P dec link,
        s.phase = .ready version →
          s.watching key = some (.table ro ver told latest P dec link) →
          ev ≠ .flush key ∧ ∀ found said, ev ≠ .unwatched key found said :=
      fun version ro ver told latest P dec link ready tab =>
      ⟨fun h => sends ⟨version, ro, ver, told, latest, P, dec, link, ready, tab, .inl h⟩,
        fun found said h =>
        sends ⟨version, ro, ver, told, latest, P, dec, link, ready, tab, .inr ⟨found, said, h⟩⟩⟩
    exact
      ⟨changed_quiet s ev key quiet,
        Waits.of_tabledAt held
          (tabledAt_step s ev key unlooked fun version ro ver told latest P dec link ready tab =>
            (quiet version ro ver told latest P dec link ready tab).1)
          fun _ ready => phase_kept s ev ready⟩

/-- **What a table waits with across a look of it**: it sends no frame of the table, and what
waited, nothing at the table's first look, joins what passed at the look. -/
theorem joined_looked (s : State) (ev : Event) (key : Id) {look : Table.Look} {parted : Bool}
    (looked : ev.look? key = some (look, parted)) {pending : Table.Passed}
    (held : Waits key pending s) {passed : Table.Passed} (carried : look.passed = passed) :
    Table.changed key (step s ev).2 = [] ∧
      Waits key ((if (s.watching key).any Watch.opened then pending else {}).join passed)
        (step s ev).1 := by
  have form := look?_some looked
  refine ⟨changed_quiet s ev key fun _ _ _ _ _ _ _ _ _ _ => ?_, ?_⟩
  · rcases form with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  intro ro' ver' told' latest' P' dec' link' after
  rcases form with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change (tabled s key look).1.watching key = _ at after
    unfold tabled at after
    split at after
    · rename_i version ro host dec ready tabling
      simp only [queueTurn_watching, setWatch_watching, ite_true, tabling, Option.map_some,
        Option.some.injEq, Watch.table.injEq] at after
      obtain ⟨-, -, -, -, rfl, -, -⟩ := after
      have closed : (s.watching key).any Watch.opened = false := by
        rw [tabling]
        rfl
      simp only [closed, Bool.false_eq_true, ite_false]
      rw [carried]
      exact ⟨rfl, version, phase_kept s _ ready⟩
    · rename_i version ro ver told latest P dec link ready tab
      simp only [queueTurn_watching, setWatch_watching, ite_true, tab, Option.map_some,
        Option.some.injEq, Watch.table.injEq] at after
      obtain ⟨-, -, -, -, rfl, -, -⟩ := after
      obtain ⟨same, -⟩ := held ro ver told latest P dec link tab
      have opened : (s.watching key).any Watch.opened = true := by
        rw [tab]
        rfl
      simp only [opened, ite_true]
      rw [same, carried]
      exact ⟨rfl, version, phase_kept s _ ready⟩
    · rename_i notTabling notTable
      obtain ⟨-, version, ready⟩ := held _ _ _ _ _ _ _ after
      exact (notTable version _ _ _ _ _ _ _ ready after).elim
  · change (parted s key (some look)).1.watching key = _ at after
    unfold parted at after
    split at after
    · rename_i version ro host dec ready tabling
      simp only [queueTurn_watching, setWatch_watching, ite_true, tabling, Option.map_some,
        Option.some.injEq, Watch.table.injEq] at after
      obtain ⟨-, -, -, -, rfl, -, -⟩ := after
      have closed : (s.watching key).any Watch.opened = false := by
        rw [tabling]
        rfl
      simp only [closed, Bool.false_eq_true, ite_false]
      rw [carried]
      exact ⟨rfl, version, phase_kept s _ ready⟩
    · rename_i version ro ver told latest P dec link ready tab
      simp only [queueTurn_watching, setWatch_watching, ite_true, tab, Option.map_some,
        Option.some.injEq, Watch.table.injEq] at after
      obtain ⟨-, -, -, -, rfl, -, -⟩ := after
      obtain ⟨same, -⟩ := held ro ver told latest P dec link tab
      have opened : (s.watching key).any Watch.opened = true := by
        rw [tab]
        rfl
      simp only [opened, ite_true]
      rw [same, carried]
      exact ⟨rfl, version, phase_kept s _ ready⟩
    · simp [setWatch_watching] at after
    · simp [setWatch_watching] at after
    · rename_i notTabling notTable notAttaching notStream
      obtain ⟨-, version, ready⟩ := held _ _ _ _ _ _ _ after
      exact (notTable version _ _ _ _ _ _ _ ready after).elim

/-- **A remote table sends its host's frames, joined**, from any state at which it waits with what
passed (`Waits`): the induction of `remote_table_joined_holds` over the events. -/
theorem joined_held (key : Id) :
    ∀ (evs : List Event) (grid : Option Table.Grid) (pending : Table.Passed) (s : State)
      (frames : List Table.Frame),
      Waits key pending s →
        Table.Relayed remote.tableRelay step key grid s evs frames →
        Table.Joined State.watching step key pending s evs frames
  | [], _, _, _, _ => fun _ _ => trivial
  | ev :: evs, grid, pending, s, frames => fun held relayed => by
    cases looked : ev.look? key with
    | none =>
      simp only [Table.Relayed, looked] at relayed
      rcases joined_unlooked s ev key looked held with ⟨quiet, next⟩ |
        ⟨f, closed, sent, carried, next⟩
      · simp only [Table.Joined, looked, quiet, List.isEmpty_nil, ite_true]
        exact ⟨.inl trivial, joined_held key evs _ _ _ _ next relayed⟩
      · simp only [Table.Joined, looked, sent, List.isEmpty_cons, Bool.false_eq_true, ite_false]
        exact ⟨.inr ⟨f, closed, rfl, carried⟩, joined_held key evs _ _ _ _ next relayed⟩
    | some lp =>
      obtain ⟨look, parted⟩ := lp
      cases frames with
      | nil => simp only [Table.Relayed, looked] at relayed
      | cons f fs =>
        simp only [Table.Relayed, looked] at relayed
        obtain ⟨relay, rest⟩ := relayed
        obtain ⟨quiet, next⟩ := joined_looked s ev key looked held (relayed_passed relay)
        simp only [Table.Joined, looked, quiet, List.isEmpty_nil, ite_true]
        exact ⟨.inl trivial, joined_held key evs _ _ _ _ next rest⟩

/-- **A remote table sends its host's frames, joined** (`remote_table_joined`): of the looks linger
takes of its host's frames, the connection sends at most one frame of the table at each event, which
carries what passed, and at each look what waited joins what passed at the host's frame. -/
theorem remote_table_joined_holds (evs : List Event) (key : Id) (frames : List Table.Frame)
    (relayed : Table.Relayed.of remote impl key evs frames) : Table.Joined.of impl key evs frames :=
  joined_held key evs none {} State.init frames (Waits.init key) relayed

end Linger.App.Serve
