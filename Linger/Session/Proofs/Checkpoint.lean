module

import all Linger.Session.CoreCode.Checkpoint
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.HistoryLaid
import Linger.Session.Proofs.Machine
import Linger.Session.CoreSpec.Wrong
public import Linger.Session.CoreSpec

/-! # The reboot-resume codec theorems

The headline `formats_round_trip` (Challenge.lean, part 4) rests on `loadBytes_saveBytes_within`,
`loadBytes_resave` and `loadBytes_decodable` below, the byte-array forms (see "What the runtime
calls") of `load_save_fit`, `load_save_outside`, `load_resave` and `load_decodable`. A
checkpoint round-trips modulo `Vt.quiesce`; the round trip is exact when the parser is
already quiescent (`load_save_exact`), as every decoded checkpoint's is, since the codec
deliberately forgets partial escape sequences. Totality of `load` on arbitrary bytes is by
construction (`R α = List UInt8 → Option _`, structural recursion only), so it needs no
theorem.

Every default combinator round-trip is unconditional but the cell's: `wNat` is LEB128, so
there is no "fits in N bits" side condition anywhere in the format, and a cell reads back when it
keeps the cell rule (`rt_cell`), as every cell of a terminal the store keeps does.
Optional count limits are filters on these same decoded values; `rVt_guarded` proves that the
earlier resource guards refuse exactly the records whose fields are outside the store's bounds
(`fieldsWithin`) and leave the complete decoder's result on every other.

**The `Vt` round trip is not.** `rVt` refuses the record of a terminal the store does not keep
(`within`, `rt_vt_outside`) and hands the decoded fields of any other to
`Vt.ofDecoded`, which returns `none` unless they describe a `Good` **and** `Renderable`
state with a ruler the width of the screen, so `rt_vt` and everything above it carries those
three hypotheses and a fourth, the history the door asks of what it returns, laid out and no
wider than a screen, with every row ending as the door judges it (`HistoryLaid`) — satisfied by
every live session (`load_save_live`), and
false of exactly the records the validation exists to refuse. The two directions are
`rVt_good`/`rVt_shape` and `load_good`/`load_renderable`/`load_tabsOk` (nothing bad is ever
decoded, for **any** byte string) and `load_save_none_of_cols_zero` (the canonical junk record is
refused rather than clamped).
-/

namespace Linger.Session.Checkpoint

open Terminal
open Terminal.Vt

/-- "Reader `r` inverts writer `w`, leaving the rest untouched." -/
abbrev RT {α : Type} (w : α → List UInt8) (r : R α) : Prop :=
  ∀ (a : α) (rest : List UInt8), r (w a ++ rest) = some (a, rest)

/-- Reader `r` inverts writer `w` on the values `p` admits, leaving the rest untouched, and refuses
the others. -/
abbrev RTIf {α : Type} (w : α → List UInt8) (r : R α) (p : α → Bool) : Prop :=
  ∀ (a : α) (rest : List UInt8), r (w a ++ rest) = if p a then some (a, rest) else none

/-- A read that succeeds when `c` holds, then the next one. -/
theorem bind_ite {α β : Type} (c : Prop) [Decidable c] (x : α) (f : α → Option β) :
    (if c then some x else none).bind f = if c then f x else none := by split <;> rfl

/-- Two checks, one after the other, are their conjunction. -/
theorem ite_and_none {β : Type} (a b : Bool) (x : Option β) :
    (if a = true then if b = true then x else none else none) =
      if (a && b) = true then x else none := by
  cases a <;> cases b <;> rfl

/-- Six checks in the reader's order, the dimensions (`d`), the cells of the shown screen, the
history, the stash and the kept screen as it reads them (`g`, `s`, `a`, `k`) and the fields'
bounds last (`f`), refuse what their conjunction in the store's order refuses (`within_eq`). -/
theorem checks_nest {β : Type} (d f g s a k : Bool) {x y : Option β} (h : x = y) :
    (if d = true then none
      else
        if g = true then
          if s = true then
            if a = true then if k = true then if f = true then x else none else none else none
          else none
        else none) =
      if (!d && f && (g && s && a && k)) = true then y else none := by
  subst h
  cases d <;> cases f <;> cases g <;> cases s <;> cases a <;> cases k <;> rfl

theorem rt_nat : RT wNat rNat := by
  intro n rest
  induction n using wNat.induct with
  | case1 n h =>
    rw [wNat, dite_eq_left h]
    have hb : (UInt8.ofNat n) < 128 := by
      simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat', show (128 : UInt8).toNat = 128 from rfl]
      omega
    simp only [List.cons_append, List.nil_append, rNat, hb, ↓reduceIte, UInt8.toNat_ofNat',
      Nat.reducePow, Option.some.injEq, Prod.mk.injEq, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one,
      Nat.reduceAdd, and_true, gt_iff_lt]
    omega
  | case2 n h ih =>
    rw [wNat, dite_eq_right h]
    have hmod : n % 128 < 128 := Nat.mod_lt _ (by omega)
    have hb : ¬(UInt8.ofNat (128 + n % 128)) < 128 := by
      simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat', show (128 : UInt8).toNat = 128 from rfl]
      omega
    simp only [rNat, List.cons_append, hb, ite_false, ih]
    clear hb
    simp only [UInt8.toNat_ofNat']
    have h1 : (128 + n % 128) % 256 = 128 + n % 128 := by omega
    rw [h1]
    have h2 : 128 + n % 128 - 128 + 128 * (n / 128) = n := by omega
    rw [h2]

theorem rt_bool : RT wBool rBool := by
  intro b rest
  cases b <;> rfl

theorem rt_char : RT wChar rChar := by
  intro c rest
  unfold wChar rChar
  rw [rt_nat c.toNat rest]
  have hv : c.toNat.isValidChar := c.valid
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [dite_eq_left hv]
  exact congrArg (fun x => some (x, rest)) (Char.ext rfl)

theorem rt_pair {α β : Type} {wa : α → List UInt8} {ra : R α} {wb : β → List UInt8} {rb : R β}
    (ha : RT wa ra) (hb : RT wb rb) : RT (wPair wa wb) (rPair ra rb) := by
  intro p rest
  unfold wPair rPair
  simp only [List.append_assoc, ha, hb, Option.bind_eq_bind, Option.bind_some]

/-- A pair reads back when its second component does. -/
theorem rtIf_pair {α β : Type} {wa : α → List UInt8} {ra : R α} {wb : β → List UInt8} {rb : R β}
    {p : β → Bool} (ha : RT wa ra) (hb : RTIf wb rb p) :
    RTIf (wPair wa wb) (rPair ra rb) (fun x => p x.2) := by
  intro x rest
  obtain ⟨a, b⟩ := x
  unfold wPair rPair
  simp only [List.append_assoc, ha, hb, Option.bind_eq_bind, Option.bind_some, bind_ite]

theorem rt_opt {α : Type} {w : α → List UInt8} {r : R α} (h : RT w r) : RT (wOpt w) (rOpt r) := by
  intro o rest
  cases o with
  | none => rfl
  | some a =>
    unfold wOpt rOpt
    simp only [List.cons_append, h, Option.bind_eq_bind, Option.bind_some]

/-- An optional value reads back when the value it holds does. -/
theorem rtIf_opt {α : Type} {w : α → List UInt8} {r : R α} {p : α → Bool} (h : RTIf w r p) :
    RTIf (wOpt w) (rOpt r) (fun o => o.all p) := by
  intro o rest
  cases o with
  | none => rfl
  | some a =>
    unfold wOpt rOpt
    simp only [List.cons_append, h, Option.bind_eq_bind, bind_ite, Option.all_some]

theorem rOpt_filter {α : Type} (r : R α) (p : α → Bool) (bytes : List UInt8) :
    rOpt (fun l => (r l).filter (fun out => p out.1)) bytes =
      (rOpt r bytes).filter (fun out => out.1.all p) := by
  cases bytes with
  | nil => rfl
  | cons b bytes =>
    by_cases hz : b = 0
    · subst b; rfl
    · by_cases ho : b = 1
      · subst b
        simp only [rOpt, Option.bind_eq_bind]
        cases hr : r bytes with
        | none => rfl
        | some pair =>
          obtain ⟨x, rest⟩ := pair
          cases hp : p x <;> simp [Option.filter_some, hp]
      · simp [rOpt, hz, ho]

theorem rt_listAux {α : Type} {w : α → List UInt8} {r : R α} (h : RT w r) :
    ∀ (l : List α) (rest : List UInt8),
      rListAux r l.length (l.flatMap w ++ rest) = some (l, rest) := by
  intro l
  induction l with
  | nil =>
    intro rest; rfl
  | cons x xs ih =>
    intro rest
    simp only [List.flatMap_cons, List.length_cons, rListAux, List.append_assoc, h, ih,
      Option.bind_eq_bind, Option.bind_some]

theorem rt_list {α : Type} {w : α → List UInt8} {r : R α} (h : RT w r) :
    RT (wList w) (rList r) := by
  intro l rest
  unfold wList rList
  simp only [List.append_assoc, rt_nat, Option.bind_eq_bind, Option.bind_some]
  exact rt_listAux h l rest

/-- A list reads back when each of its elements does, and its reader refuses it otherwise. -/
theorem rtIf_listAux {α : Type} {w : α → List UInt8} {r : R α} {p : α → Bool} (h : RTIf w r p) :
    ∀ (l : List α) (rest : List UInt8),
      rListAux r l.length (l.flatMap w ++ rest) = if l.all p then some (l, rest) else none := by
  intro l
  induction l with
  | nil =>
    intro rest; rfl
  | cons x xs ih =>
    intro rest
    simp only [List.flatMap_cons, List.length_cons, rListAux, List.append_assoc, h, ih,
      Option.bind_eq_bind, bind_ite, List.all_cons]
    exact ite_and_none _ _ _

/-- A list written after its length reads back when each of its elements does. -/
theorem rtIf_list {α : Type} {w : α → List UInt8} {r : R α} {p : α → Bool} (h : RTIf w r p) :
    RTIf (wList w) (rList r) (fun l => l.all p) := by
  intro l rest
  unfold wList rList
  simp only [List.append_assoc, rt_nat, Option.bind_eq_bind, Option.bind_some]
  exact rtIf_listAux h l rest

/-- A successful counted read returns exactly the declared number of elements. -/
theorem rListAux_length {α : Type} (r : R α) (n : Nat) {bytes rest : List UInt8} {xs : List α}
    (h : rListAux r n bytes = some (xs, rest)) : xs.length = n := by
  induction n generalizing bytes xs with
  | zero =>
    cases h
    rfl
  | succ n ih =>
    simp only [rListAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, tail⟩, _, ⟨ys, tail'⟩, hys, he⟩ := h
    cases he
    simp only [List.length_cons, ih hys]

/-- The early count guard changes only acceptance, preserving values and suffixes. -/
theorem rList_bounded {α : Type} (r : R α) (bytes : List UInt8) (limit : Nat) :
    rList r bytes (some limit) = (rList r bytes).filter (fun out => out.1.length ≤ limit) := by
  unfold rList
  cases hn : rNat bytes with
  | none => rfl
  | some p =>
    obtain ⟨n, rest⟩ := p
    simp only [Option.bind_eq_bind, Option.bind_some, Option.all_some, Option.all_none, ite_true,
      decide_eq_true_eq]
    cases hr : rListAux r n rest with
    | none => simp
    | some p =>
      obtain ⟨xs, tail⟩ := p
      simp only [Option.filter_some, rListAux_length r n hr, decide_eq_true_eq]

/-- Filtering each element reader is equivalent to filtering the decoded list;
neither route changes the decoded values or unread suffix. -/
theorem rListAux_filter {α : Type} (r : R α) (p : α → Bool) (n : Nat) (bytes : List UInt8) :
    rListAux (fun l => (r l).filter (fun out => p out.1)) n bytes =
      (rListAux r n bytes).filter (fun out => out.1.all p) := by
  induction n generalizing bytes with
  | zero => rfl
  | succ n ih =>
    simp only [rListAux, Option.bind_eq_bind]
    cases hr : r bytes with
    | none => rfl
    | some pair =>
      obtain ⟨x, rest⟩ := pair
      simp only [ih]
      cases ht : rListAux r n rest with
      | none => cases hp : p x <;> simp [Option.filter_some, hp, ht]
      | some pair =>
        obtain ⟨xs, tail⟩ := pair
        cases hp : p x <;> cases hps : xs.all p <;> simp [Option.filter_some, hp, hps, ht]

theorem rList_filter {α : Type} (r : R α) (p : α → Bool) (bytes : List UInt8) :
    rList (fun l => (r l).filter (fun out => p out.1)) bytes =
      (rList r bytes).filter (fun out => out.1.all p) := by
  unfold rList
  cases hn : rNat bytes with
  | none => rfl
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    exact rListAux_filter r p n rest

theorem rt_str : RT wStr rStr := by
  intro s rest
  unfold wStr rStr
  simp only [rt_list rt_char, Option.bind_eq_bind, Option.bind_some, String.ofList_toList]

theorem rt_color : RT wColor rColor := by
  intro c rest
  cases c <;> rfl

/-- The pen's last flags read back: struck-through text's alone, in one byte, when concealed and
doubly underlined text are off, and all three, in two bytes, otherwise. -/
theorem rt_penTail (strike conceal double : Bool) (rest : List UInt8) :
    rPenTail (wPenTail strike conceal double ++ rest) = some ((strike, conceal, double), rest) := by
  cases strike <;> cases conceal <;> cases double <;> rfl

theorem rt_pen : RT wPen rPen := by
  intro p rest
  unfold wPen rPen
  simp only [List.append_assoc, rt_color, rt_bool, rt_penTail, Option.bind_eq_bind,
    Option.bind_some]

/-- A cell reads back when it keeps the cell rule (`cellWithin`), and its reader refuses it
otherwise: one of more than eight marks before it reads a mark. -/
theorem rt_cell : RTIf wCell rCell cellWithin := by
  intro c rest
  obtain ⟨base, marks, width, pen⟩ := c
  unfold wCell rCell
  simp only [List.append_assoc, rt_char, rList_bounded, rt_list rt_char, Option.filter_some,
    decide_eq_true_eq, Option.bind_eq_bind, Option.bind_some, bind_ite, rt_nat, rt_pen]
  by_cases hm : marks.length ≤ 8
  · simp only [hm, ↓reduceIte]
  · have hc : cellWithin ⟨base, marks, width, pen⟩ = false := by
      simp only [cellWithin, hm, decide_false, Bool.false_and]
    simp only [hm, hc, ↓reduceIte, Bool.false_eq_true]

/-- Expanding the run-length groups of a list recovers the list. -/
theorem expand_runs {α : Type} [DecidableEq α] (l : List α) : expand (runs l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [runs]
    cases hrt : runs t with
    | nil =>
      rw [hrt] at ih
      simp only [expand] at ih
      simp only [← ih, expand, List.replicate, List.append_nil]
    | cons hd tl =>
      obtain ⟨n, b⟩ := hd
      rw [hrt] at ih
      simp only [expand] at ih
      by_cases hab : a = b
      · subst hab
        simp only [reduceIte, expand, List.replicate_succ, List.cons_append, ih]
      · simp only [hab, reduceIte, expand, List.replicate, List.singleton_append, ih]

theorem rt_rle {α : Type} [DecidableEq α] {w : α → List UInt8} {r : R α} (h : RT w r) :
    RT (wRLE w) (rRLE r) := by
  intro l rest
  unfold wRLE rRLE
  simp only [rt_list (rt_pair rt_nat h), Option.bind_eq_bind, Option.bind_some, Option.all_none,
    ite_true, expand_runs]

/-- The runs of a list hold its elements, each in a run of at least one, so a property holds of
every run's element exactly when it holds of every element. -/
theorem runs_all {α : Type} [DecidableEq α] (p : α → Bool) (l : List α) :
    (runs l).all (fun g => p g.2) = l.all p := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [runs]
    cases hrt : runs t with
    | nil =>
      rw [hrt] at ih
      simp only [List.all_cons, List.all_nil, ← ih]
    | cons hd tl =>
      obtain ⟨n, b⟩ := hd
      rw [hrt] at ih
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, List.all_cons, ← ih, Bool.and_self_left]
      · simp only [hab, ↓reduceIte, List.all_cons, ← ih]

/-- A run-length encoded list reads back when each of its elements does. -/
theorem rtIf_rle {α : Type} [DecidableEq α] {w : α → List UInt8} {r : R α} {p : α → Bool}
    (h : RTIf w r p) : RTIf (wRLE w) (rRLE r) (fun l => l.all p) := by
  intro l rest
  unfold wRLE rRLE
  simp only [rtIf_list (rtIf_pair rt_nat h), runs_all, Option.bind_eq_bind, bind_ite,
    Option.all_none, ite_true, expand_runs]

/-- Encoded run counts give exactly the number of expanded elements. -/
theorem expand_length {α : Type} (groups : List (Nat × α)) :
    (expand groups).length = (groups.map Prod.fst).sum := by
  induction groups with
  | nil => rfl
  | cons pair groups ih =>
    obtain ⟨n, x⟩ := pair
    simp [expand, ih]

/-- The sum check precedes expansion, but accepts exactly the expansions within
the limit, including noncanonical and zero-length runs. -/
theorem rRLE_bounded {α : Type} (r : R α) (bytes : List UInt8) (limit : Nat) :
    rRLE r bytes (some limit) = (rRLE r bytes).filter (fun out => out.1.length ≤ limit) := by
  unfold rRLE
  cases hr : rList (rPair rNat r) bytes with
  | none => rfl
  | some pair =>
    obtain ⟨groups, rest⟩ := pair
    simp only [Option.bind_eq_bind, Option.bind_some, Option.all_some, Option.all_none, ite_true,
      Option.filter_some, expand_length]

/-- A row reads back when each of its cells keeps the cell rule. -/
theorem rt_row : RTIf wRow rRow (fun r => r.toList.all cellWithin) := by
  intro r rest
  unfold wRow rRow
  simp only [rtIf_rle rt_cell, Option.bind_eq_bind, bind_ite]

/-- A screen's rows read back when each of their cells keeps the cell rule (`rowsWithin`). -/
theorem rt_rows (g : Array Row) (rest : List UInt8) :
    rList rRow (wList wRow g.toList ++ rest) =
      if rowsWithin g then some (g.toList, rest) else none := rtIf_list rt_row g.toList rest

theorem rRow_bounded (bytes : List UInt8) (limit : Nat) :
    rRow bytes (some limit) = (rRow bytes).filter (fun out => out.1.size ≤ limit) := by
  unfold rRow
  rw [rRLE_bounded]
  cases hr : rRLE rCell bytes with
  | none => rfl
  | some pair =>
    obtain ⟨cs, rest⟩ := pair
    by_cases h : cs.length ≤ limit <;> simp [Option.filter_some, h]

/-- Both live screen readers enforce the row count and every row's cell budget. -/
theorem rRows_bounded (bytes : List UInt8) (cols rows : Nat) :
    rList (fun l => rRow l (some cols)) bytes (some rows) =
      (rList rRow bytes).filter
        (fun out => out.1.all (fun row => row.size ≤ cols) && out.1.length ≤ rows) := by
  rw [rList_bounded]
  simp only [rRow_bounded]
  rw [rList_filter (fun l => rRow l) (fun row => row.size ≤ cols), Option.filter_filter]

/-- A cursor's byte reads as the hold and the wait it writes, in every format (`waitOf`). -/
theorem waitOf_waitByte (old : Bool) (c : Cursor) :
    waitOf old (waitByte c) = some (c.pending, c.armed) := by
  obtain ⟨x, y, pending, armed⟩ := c
  cases pending <;> cases armed <;> rfl

/-- A cursor's byte reads back as its hold and its wait, before what follows it. -/
theorem rt_wait (old : Bool) (c : Cursor) (rest : List UInt8) :
    rWait old ([waitByte c] ++ rest) = some ((c.pending, c.armed), rest) := by
  simp only [List.singleton_append, rWait, waitOf_waitByte, Option.map_some]

theorem rt_cursor (old : Bool) : RT wCursor (rCursor old) := by
  intro c rest
  unfold wCursor rCursor
  simp only [List.append_assoc, rt_nat, rt_wait, Option.bind_eq_bind, Option.bind_some]

theorem encodingOf_encodingByte (e : Encoding) : encodingOf (encodingByte e) = some e := by
  cases e <;> rfl

theorem rt_encoding : RT wEncoding rEncoding := by
  intro e rest
  simp [wEncoding, rEncoding, encodingOf_encodingByte]

/-- The encoding and the four modes that follow it read back: SGR's flag alone, in one byte, as
format version 6 wrote it, when the encoding is SGR's or none and none of the four holds, and all
of them, in two bytes, otherwise. -/
theorem rt_encodingTail (e : Encoding) (blink reversed eighth synced : Bool) (rest : List UInt8) :
    rEncodingTail (wEncodingTail e blink reversed eighth synced ++ rest) =
      some ((e, blink, reversed, eighth, synced), rest) := by
  cases e <;> cases blink <;> cases reversed <;> cases eighth <;> cases synced <;> rfl

theorem rt_modes : RT (fun m => wModes m) (rModes true) := by
  intro m rest
  unfold wModes rModes
  simp only [List.append_assoc, rt_bool, rt_nat, rt_encodingTail, Option.bind_eq_bind,
    Option.bind_some, ↓reduceIte, Fin.is_lt, ↓reduceDIte, Fin.eta]

/-- Format versions 1 and 2's modes read back with the terminal's own cursor shape. -/
theorem rt_modesV2 (m : Modes) (rest : List UInt8) :
    rModes false (wModes m false ++ rest) = some ({ m with cursorShape := 0 }, rest) := by
  unfold wModes rModes
  simp only [List.append_assoc, rt_bool, rt_nat, rt_encodingTail, Option.bind_eq_bind,
    Option.bind_some, Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-- A saved cursor's last flags read back: its origin mode alone, in one byte, when the character
sets it saved are ASCII, G0 shifted in, and all four, in two bytes, otherwise. -/
theorem rt_originTail (origin g0 g1 so : Bool) (rest : List UInt8) :
    rOriginTail (wOriginTail origin g0 g1 so ++ rest) = some ((origin, g0, g1, so), rest) := by
  cases origin <;> cases g0 <;> cases g1 <;> cases so <;> rfl

theorem rt_saved (old : Bool) : RT wSaved (rSaved old false) := by
  intro s rest
  unfold wSaved wSavedV1 rSaved
  simp only [List.append_assoc, rt_cursor, rt_pen, rt_originTail, Option.bind_eq_bind,
    Option.bind_some, Bool.false_eq_true, ↓reduceIte]

/-- Format version 1's saved cursor reads back with only its position and pen, which is all
version 1 recorded: origin mode off and the character sets ASCII, G0 shifted in. -/
theorem rt_savedV1 (old : Bool) (s : Saved) (rest : List UInt8) :
    rSaved old true (wSavedV1 s ++ rest) = some ({ cur := s.cur, pen := s.pen }, rest) := by
  unfold wSavedV1 rSaved
  simp only [List.append_assoc, rt_cursor, rt_pen, Option.bind_eq_bind, Option.bind_some,
    ↓reduceIte]

/-- The history reads back with its rows and where its oldest row is, and with no ends, when each
of its cells keeps the cell rule: how its rows end follows the screens when a record holds it
(`wEnds`). -/
theorem rt_ring (r : Ring) (rest : List UInt8) :
    rRing (wRing r ++ rest) =
      if rowsWithin r.data then some ({ r with ends := #[] }, rest) else none := by
  unfold wRing rRing
  simp only [List.append_assoc, rt_nat, rt_rows, Option.bind_eq_bind, Option.bind_some, bind_ite,
    Array.toArray_toList]

/-- The history reader's guards change only acceptance: a history of at most `limit` rows, none of
more than `length` cells. -/
theorem rRing_bounded (bytes : List UInt8) (limit length : Nat) :
    rRing bytes (some limit) (some length) =
      (rRing bytes).filter
        (fun out =>
          out.1.data.toList.all (fun row => row.size ≤ length) && out.1.size ≤ limit) := by
  unfold rRing
  cases hn : rNat bytes with
  | none => rfl
  | some pair =>
    obtain ⟨start, rest⟩ := pair
    simp only [Option.bind_eq_bind, Option.bind_some, rRows_bounded]
    cases hr : rList rRow rest with
    | none => rfl
    | some pair =>
      obtain ⟨rows, tail⟩ := pair
      cases h : rows.all (fun row => row.size ≤ length) <;> by_cases h2 : rows.length ≤ limit <;>
        simp [Option.filter_some, Ring.size, h, h2]

/-- The stash reads back when each of its cells keeps the cell rule. -/
theorem rt_alt (old : Bool) :
    RTIf (fun a => wAlt a) (fun l => rAlt old l)
      (fun a => a.all fun screen => rowsWithin screen.1) := by
  unfold wAlt rAlt
  apply rtIf_opt
  intro x rest
  obtain ⟨g, sv⟩ := x
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, rt_rows, rt_saved,
    Option.bind_eq_bind, Option.bind_some, bind_ite, Array.toArray_toList]

/-- Format version 1's stash reads back with only its saved cursor's position and pen, when each
of its cells keeps the cell rule. -/
theorem rt_altV1 (old : Bool) (a : Option (Array Row × Saved)) (rest : List UInt8) :
    rAlt old (wAlt a true ++ rest) none none true =
      if a.all fun screen => rowsWithin screen.1 then
        some (a.map (fun (g, sv) => (g, { cur := sv.cur, pen := sv.pen })), rest)
      else none := by
  unfold wAlt rAlt
  cases a with
  | none => rfl
  | some x =>
    obtain ⟨g, sv⟩ := x
    simp only [wOpt, rOpt, ↓reduceIte, List.cons_append, List.append_assoc, rt_rows, rt_savedV1,
      Option.bind_eq_bind, Option.bind_some, bind_ite, Option.map_some, Option.all_some,
      Array.toArray_toList]

theorem rt_slots : RT wSlots rSlots := by
  intro s rest
  unfold wSlots rSlots
  simp only [List.append_assoc, rt_bool, rt_nat, rt_encoding, Option.bind_eq_bind, Option.bind_some]

/-- The bell's flag, the character REP repeats, what XTSAVE saved and whether the kept alternate
screen and how the rows end follow read back: the flag alone, in one byte, when the terminal holds
no character, XTSAVE saved nothing and neither follows, and with what it holds after it
otherwise. -/
theorem rt_bellTail (bell : Bool) (last : Option Char) (slots : Slots) (kept ends : Bool)
    (rest : List UInt8) :
    rBellTail (wBellTail bell last slots kept ends ++ rest) =
      some ((bell, last, slots, kept, ends), rest) := by
  by_cases h : slots = {}
  · subst h
    cases last <;> cases bell <;> cases kept <;> cases ends <;> simp [wBellTail, rBellTail, rt_char]
  · have held : (slots == {}) = false := by simpa using h
    cases last <;> cases bell <;> cases kept <;> cases ends <;>
      simp [wBellTail, rBellTail, rt_char, rt_slots, held]

/-- The kept alternate screen reads back, after a bell's byte that says whether it follows, when
each of its cells keeps the cell rule. -/
theorem rt_kept (old : Bool) (k : Option (Array Row × Saved)) (rest : List UInt8) :
    rKept old k.isSome (wKept k ++ rest) =
      if k.all fun screen => rowsWithin screen.1 then some (k, rest) else none := by
  cases k with
  | none => rfl
  | some x =>
    obtain ⟨g, sv⟩ := x
    simp only [rKept, wKept, Option.isSome_some, ↓reduceIte, List.append_assoc, rt_rows, rt_saved,
      Option.bind_eq_bind, Option.bind_some, bind_ite, Option.all_some, Array.toArray_toList]

/-- What a record says of the kept screen reads as the terminal's: the screen and the slot it
holds, or, when it holds none, the default that stands for them. -/
theorem keptOf_getD (v : Vt) :
    (keptOf v).getD (keptDefault v.cols v.rows v.altGrid) = (v.altKept, v.altSaved) := by
  unfold keptOf
  split
  · rename_i h
    exact h.symm
  · rfl

/-- The default kept screen depends on whether the alternate screen is shown, not on what it
holds. -/
theorem keptDefault_map (cols rows : Nat) (alt : Option (Array Row × Saved))
    (f : Array Row × Saved → Array Row × Saved) :
    keptDefault cols rows (alt.map f) = keptDefault cols rows alt := by cases alt <;> rfl

theorem endNamed_endByte (e : End) : endNamed (endByte e) = some e := by cases e <;> rfl

theorem rt_end : RT wEnd rEnd := by
  intro e rest
  simp [wEnd, rEnd, endNamed_endByte]

/-- How the rows end reads back, after a bell's byte that says whether it follows. -/
theorem rt_ends (e : Option (Array End × Array End × Array End × Array End)) (rest : List UInt8) :
    rEnds e.isSome (wEnds e ++ rest) = some (e, rest) := by
  cases e with
  | none => rfl
  | some x =>
    obtain ⟨shown, stashed, kept, history⟩ := x
    simp only [rEnds, wEnds, Option.isSome_some, ↓reduceIte, List.append_assoc, rt_list rt_end,
      Option.bind_eq_bind, Option.bind_some, Array.toArray_toList]

/-- What a record says of how the rows end reads as the terminal's: the four arrays it holds, or,
when it holds none, the empty arrays that stand for them. -/
theorem endsOf_getD (v : Vt) :
    (endsOf v).getD (#[], #[], #[], #[]) = (v.ends, v.stashEnds, v.keptEnds, v.sb.ends) := by
  unfold endsOf
  split
  · rename_i h
    exact h.symm
  · rfl

/-- The history read back without its ends, given them back, is the history. -/
theorem ring_ends (r : Ring) : { { r with ends := #[] } with ends := r.ends } = r := rfl

theorem rAlt_bounded (old : Bool) (bytes : List UInt8) (cols rows : Nat) (legacy : Bool) :
    rAlt old bytes (some cols) (some rows) legacy =
      (rAlt old bytes none none legacy).filter
        (fun out =>
          out.1.all
            (fun screen =>
              screen.1.toList.all (fun row => row.size ≤ cols) && screen.1.size ≤ rows)) := by
  unfold rAlt
  rw [← rOpt_filter]
  apply congrArg (fun reader => rOpt reader bytes)
  funext l
  rw [rRows_bounded]
  cases hg : rList rRow l with
  | none => rfl
  | some pair =>
    obtain ⟨grid, rest⟩ := pair
    cases h : grid.all (fun row => row.size ≤ cols) && grid.length ≤ rows <;>
      simp only [Option.filter_some, h, Bool.false_eq_true, ite_false, ite_true,
        Option.bind_eq_bind, Option.bind_none, Option.bind_some] <;>
      cases hs : rSaved old legacy rest <;>
      simp only [Option.bind_none, Option.bind_some, Option.filter_none]
    all_goals
      rename_i pair
      obtain ⟨sv, tail⟩ := pair
      simp only [Option.filter_some, List.size_toArray, h, Bool.false_eq_true, ite_false, ite_true]

theorem rKept_bounded (old follows : Bool) (bytes : List UInt8) (cols rows : Nat) :
    rKept old follows bytes (some cols) (some rows) =
      (rKept old follows bytes).filter
        (fun out =>
          out.1.all
            (fun screen =>
              screen.1.toList.all (fun row => row.size ≤ cols) && screen.1.size ≤ rows)) := by
  cases follows with
  | false => rfl
  | true =>
    simp only [rKept, ↓reduceIte]
    rw [rRows_bounded]
    cases hg : rList rRow bytes with
    | none => rfl
    | some pair =>
      obtain ⟨grid, rest⟩ := pair
      cases h : grid.all (fun row => row.size ≤ cols) && grid.length ≤ rows <;>
        simp only [Option.filter_some, h, Bool.false_eq_true, ite_false, ite_true,
          Option.bind_eq_bind, Option.bind_none, Option.bind_some] <;>
        cases hs : rSaved old false rest <;>
        simp only [Option.bind_none, Option.bind_some, Option.filter_none]
      all_goals
        rename_i pair
        obtain ⟨sv, tail⟩ := pair
        simp only [Option.filter_some, Option.all_some, List.size_toArray, h, Bool.false_eq_true,
          ite_false, ite_true]

/-- A kept screen within the bounds the door holds it to: the one a record holds, or none. -/
theorem kept_all {cols rows : Nat} {kept : Option (Array Row × Saved)} {d : Array Row × Saved}
    (h :
      ((kept.getD d).1.toList.all (fun row => row.size ≤ cols) && (kept.getD d).1.size ≤ rows) =
        true) :
    kept.all
        (fun screen => screen.1.toList.all (fun row => row.size ≤ cols) && screen.1.size ≤ rows) =
      true := by
  cases kept with
  | none => rfl
  | some screen => exact h

/-- Shape validation already entails the cheaper pre-expansion screen budgets. -/
theorem gridOk_bounded {cols rows : Nat} {grid : Array Row} (h : GridOk cols rows grid) :
    (grid.toList.all (fun row => row.size ≤ cols) && grid.size ≤ rows) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨List.all_eq_true.mpr ?_, by simp [h.1]⟩
  intro row hr
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hr)
  have hs := (h.2 i).size
  rw [Array.getD, dite_eq_left hi] at hs
  simp only [decide_eq_true_eq]
  exact Nat.le_of_eq hs

/-- A cell a repaint reproduces keeps the cell rule: at most eight marks, each printable, and the
width of its glyph, at most two, or none. -/
theorem cellWithin_of_cellOk {c : Cell} (h : CellOk c) : cellWithin c = true := by
  unfold cellWithin
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨h.marksLe, fun m hm => h.marks.emittable m hm⟩, ?_⟩
  by_cases h0 : c.width = 0
  · omega
  · rw [← h.width h0]
    exact glyphWidth_le c.base c.marks

/-- Every cell of a row that holds a cell a repaint reproduces at each column keeps the cell
rule. -/
theorem cells_of_cellOk {row : Row} (h : ∀ x, CellOk (row.at x)) :
    row.toList.all cellWithin = true := by
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hi' : i < row.size := by simpa using hi
  have hx := h i
  unfold Row.at at hx
  simp only [Array.getD, hi', ↓reduceDIte] at hx
  exact cellWithin_of_cellOk (by simpa using hx)

/-- Every cell of a grid a repaint reproduces keeps the cell rule. -/
theorem rowsWithin_of_gridOk {cols rows : Nat} {g : Array Row} (h : GridOk cols rows g) :
    rowsWithin g = true := by
  unfold rowsWithin
  rw [List.all_eq_true]
  intro row hr
  exact cells_of_cellOk (rowOk_of_mem h hr).cells

/-- Every cell of rows laid out keeps the cell rule. -/
theorem rowsWithin_of_laid {g : Array Row} (h : ∀ r ∈ g.toList, Ref.laid r = true) :
    rowsWithin g = true := by
  unfold rowsWithin
  rw [List.all_eq_true]
  intro row hr
  exact cells_of_cellOk (cellOk_of_laid (h row hr))

/-- The default kept screen is within the dimensions it stands for. -/
theorem keptDefault_within (cols rows : Nat) (alt : Option (Array Row × Saved)) :
    screenWithin cols rows (keptDefault cols rows alt).1 = true := by
  unfold keptDefault
  split
  · simp [screenWithin]
  · exact gridOk_bounded (gridOk_replicate cols rows {})

/-- What a record says of the kept screen is within the dimensions exactly when the terminal's is:
the screen it holds, or the default that stands for it, which is. -/
theorem keptOf_within (v : Vt) :
    (keptOf v).all (fun screen => screenWithin v.cols v.rows screen.1) =
      (some (v.altKept, v.altSaved)).all (fun screen => screenWithin v.cols v.rows screen.1) := by
  unfold keptOf
  split
  · rename_i h
    have hk : v.altKept = (keptDefault v.cols v.rows v.altGrid).1 := congrArg Prod.fst h
    simp only [Option.all_none, Option.all_some, hk, keptDefault_within]
  · rfl

/-- Every cell of the default kept screen keeps the cell rule: it is blank, or holds no row. -/
theorem keptDefault_cells (cols rows : Nat) (alt : Option (Array Row × Saved)) :
    rowsWithin (keptDefault cols rows alt).1 = true := by
  unfold keptDefault
  split
  · rfl
  · exact rowsWithin_of_gridOk (gridOk_replicate cols rows {})

/-- Every cell of what a record says of the kept screen keeps the cell rule exactly when every
cell of the terminal's does: the screen it holds, or the default that stands for it, which does. -/
theorem keptOf_cells (v : Vt) :
    (keptOf v).all (fun screen => rowsWithin screen.1) =
      (some (v.altKept, v.altSaved)).all (fun screen => rowsWithin screen.1) := by
  unfold keptOf
  split
  · rename_i h
    have hk : v.altKept = (keptDefault v.cols v.rows v.altGrid).1 := congrArg Prod.fst h
    simp only [Option.all_none, Option.all_some, hk, keptDefault_cells]
  · rfl

/-- The bounds of a record of format version 1, whose stash keeps less of its saved cursor, are
those of the terminal's own record: they read no saved cursor. -/
theorem fieldsWithin_mapSaved (cols rows : Nat) (grid : Array Row) (tabs : Array Bool) (sb : Ring)
    (alt kept : Option (Array Row × Saved)) :
    fieldsWithin cols rows grid tabs sb
        (alt.map (fun (g, sv) => (g, { cur := sv.cur, pen := sv.pen }))) kept =
      fieldsWithin cols rows grid tabs sb alt kept := by
  cases alt with
  | none => rfl
  | some screen =>
    obtain ⟨g, sv⟩ := screen
    rfl

/-- **Whether the store keeps a terminal is read off its record**: its dimensions are ones a
terminal takes, the fields its record holds are within them (`fieldsWithin`), the history
read without its ends and the kept screen as the record says it, and every cell it holds keeps the
cell rule (`cellsWithin`). -/
theorem within_eq (v : Vt) :
    within v =
      (!(v.cols != clampDim v.cols || v.rows != clampDim v.rows) &&
        fieldsWithin v.cols v.rows v.grid v.tabs { v.sb with ends := #[] } v.altGrid (keptOf v) &&
        cellsWithin v.grid v.sb v.altGrid (keptOf v)) := by
  have hs :
    fieldsWithin v.cols v.rows v.grid v.tabs { v.sb with ends := #[] } v.altGrid (keptOf v) =
      fieldsWithin v.cols v.rows v.grid v.tabs v.sb v.altGrid (some (v.altKept, v.altSaved)) := by
    unfold fieldsWithin
    rw [keptOf_within]
    rfl
  have hc :
    cellsWithin v.grid v.sb v.altGrid (keptOf v) =
      cellsWithin v.grid v.sb v.altGrid (some (v.altKept, v.altSaved)) := by
    unfold cellsWithin
    rw [keptOf_cells]
  rw [hs, hc]
  unfold within
  simp only [bne, Bool.not_or, Bool.not_not]

/-- **The store keeps every terminal the door admits of its own record**: a `Good` terminal's
dimensions are ones a terminal takes, a `Renderable` one's screens are the shape of
those and hold cells a repaint reproduces, which keep the cell rule, a ruler the width of the
screen is no wider, and a history laid out as a live one is (`HistoryLaid`) holds at most `sbCap`
rows, none of more than 1000 cells, of cells that keep the rule. -/
theorem within_of_good {v : Vt} (h : Good v) (hren : Renderable v) (htabs : TabsOk v)
    (hh : HistoryLaid v) : within v = true := by
  have hc : (v.cols == clampDim v.cols) = true := by
    simp [clampDim, Nat.max_eq_left h.colsPos, Nat.min_eq_left h.colsLe]
  have hr : (v.rows == clampDim v.rows) = true := by
    simp [clampDim, Nat.max_eq_left h.rowsPos, Nat.min_eq_left h.rowsLe]
  have hg : screenWithin v.cols v.rows v.grid = true := gridOk_bounded hren.main
  have ht : decide (v.tabs.size ≤ v.cols) = true := decide_eq_true (Nat.le_of_eq htabs)
  have hn : v.sb.data.toList.all (fun row => row.size ≤ 1000) = true :=
    List.all_eq_true.mpr fun r hr' => decide_eq_true (hh.narrow r (ring_mem_toList.mpr hr'))
  have hs : decide (v.sb.size ≤ sbCap) = true := decide_eq_true h.sbLe
  have ha : v.altGrid.all (fun screen => screenWithin v.cols v.rows screen.1) = true := by
    cases hv : v.altGrid with
    | none => rfl
    | some screen => exact gridOk_bounded (hren.alt screen.1 screen.2 hv)
  have hk :
    (some (v.altKept, v.altSaved)).all (fun screen => screenWithin v.cols v.rows screen.1) =
      true := by
    cases hv : v.altGrid with
    | none => exact gridOk_bounded (hren.kept hv)
    | some screen => simp [screenWithin, hren.keptEmpty screen.1 screen.2 hv]
  have hcg : rowsWithin v.grid = true := rowsWithin_of_gridOk hren.main
  have hcs : rowsWithin v.sb.data = true :=
    rowsWithin_of_laid fun r hr' => hh.laid r (ring_mem_toList.mpr hr')
  have hca : v.altGrid.all (fun screen => rowsWithin screen.1) = true := by
    cases hv : v.altGrid with
    | none => rfl
    | some screen => exact rowsWithin_of_gridOk (hren.alt screen.1 screen.2 hv)
  have hck : (some (v.altKept, v.altSaved)).all (fun screen => rowsWithin screen.1) = true := by
    cases hv : v.altGrid with
    | none => exact rowsWithin_of_gridOk (hren.kept hv)
    | some screen =>
      rw [hren.keptEmpty screen.1 screen.2 hv]
      rfl
  unfold within fieldsWithin cellsWithin
  simp only [hc, hr, hg, ht, hn, hs, ha, hk, hcg, hcs, hca, hck, Bool.and_self]

/-- The store keeps every terminal a session can hold. -/
theorem within_of_liveReachable {v : Vt} (h : LiveReachableVt v) : within v = true :=
  within_of_good (good_of_liveReachable h) (renderable_of_liveReachable h)
    (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h)

/-- A cursor that waits to wrap only while it holds writes a byte of 0 to 2. -/
theorem waitByte_le_two {c : Cursor} (h : c.armed = true → c.pending = true) : waitByte c ≤ 2 := by
  unfold waitByte
  cases hp : c.pending <;> cases ha : c.armed
  · decide
  · exact absurd (hp.symm.trans (h ha)) Bool.false_ne_true
  · decide
  · decide

/-- **A live terminal's cursors write bytes of 0 to 2**: the shown one, the one DECSC saved, the
one the stashed main screen saved and the one XTSAVE kept. -/
theorem waits_live {v : Vt} (h : LiveReachableVt v) :
    waitByte v.cursor ≤ 2 ∧
      waitByte v.saved.cur ≤ 2 ∧
      (∀ g s, v.altGrid = some (g, s) → waitByte s.cur ≤ 2) ∧ waitByte v.altSaved.cur ≤ 2 :=
  have good := good_of_liveReachable h
  ⟨waitByte_le_two good.armHeld, waitByte_le_two good.savArmHeld, fun g s hs =>
    waitByte_le_two (good.altArmHeld g s hs), waitByte_le_two good.keptArmHeld⟩

/-- **The reader's early guards refuse exactly the records outside the store's bounds, and change
nothing else.** On every byte string, including accepted noncanonical encodings, `rVt` is the
unrestricted reader chain with the dimensions checked before any row is read and the fields held to
`fieldsWithin` before the door: each guard is a filter on what the chain reads
(`rRows_bounded`, `rRing_bounded`, `rAlt_bounded`, `rKept_bounded`), checked before the reader
expands what it counts. -/
theorem rVt_guarded (version pushed taken erased : Nat) (bytes : List UInt8) :
    rVt version pushed taken erased bytes =
      (do
        let (cols, l) ← rNat bytes
        let (rows, l) ← rNat l
        if cols != clampDim cols || rows != clampDim rows then
          none
        else
          do
            let (grid, l) ← rList rRow l
            let (cursor, l) ← rCursor (version < 11) l
            let (pen, l) ← rPen l
            let (modes, l) ← rModes (2 < version) l
            let (top, l) ← rNat l
            let (bot, l) ← rNat l
            let (tabs, l) ← rList rBool l
            let (sb, l) ← rRing l
            let (alt, l) ← rAlt (version < 11) l none none (version == 1)
            let (saved, l) ← rSaved (version < 11) (version == 1) l
            let (title, l) ← rStr l
            let (g0, l) ← rBool l
            let (g1, l) ← rBool l
            let (shift, l) ← rBool l
            let ((bell, last, slots, follows, endsFollow), l) ← rBellTail l
            let (kept, l) ← rKept (version < 11) follows l
            let (endings, l) ← rEnds endsFollow l
            if fieldsWithin cols rows grid.toArray tabs.toArray sb alt kept then
              let k := kept.getD (keptDefault cols rows alt)
              let e := endings.getD (#[], #[], #[], #[])
              let v ←
                Vt.ofDecoded cols rows grid.toArray cursor pen modes top bot tabs.toArray
                    { sb with ends := e.2.2.2 } alt saved title g0 g1 shift bell last slots k.1 k.2
                    e.1 e.2.1 e.2.2.1 pushed taken erased
              some (v, l)
            else
              none) := by
  unfold rVt
  simp only [rRows_bounded]
  simp only [rList_bounded, rRing_bounded, rAlt_bounded, rKept_bounded]
  apply Option.ext
  intro out
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · intro h
    obtain ⟨cols, hc, rows, hr, h⟩ := h
    refine ⟨cols, hc, rows, hr, ?_⟩
    split at h
    · contradiction
    rename_i hdims
    simp only [hdims, Bool.false_eq_true, ↓reduceIte]
    simp only [Option.bind_eq_some_iff, Option.filter_eq_some_iff] at h
    obtain
      ⟨grid, ⟨hg, hgc⟩, cursor, hcur, pen, hp, modes, hm, top, ht, bot, hb, tabs, ⟨htab, htc⟩, sb,
        ⟨hsb, hsc⟩, alt, ⟨halt, hac⟩, saved, hsave, title, htitle, g0, hg0, g1, hg1, shift, hshift,
        bell, hbell, kept, ⟨hkept, hkc⟩, endings, hends, v, hv, he⟩ :=
      h
    have hfw :
      fieldsWithin cols.1 rows.1 grid.1.toArray tabs.1.toArray sb.1 alt.1 kept.1 = true := by
      simp only [fieldsWithin, screenWithin, List.size_toArray]
      simp only [hgc, htc, hsc, hac, hkc, Bool.and_self]
    simp only [Option.bind_eq_some_iff]
    exact
      ⟨grid, hg, cursor, hcur, pen, hp, modes, hm, top, ht, bot, hb, tabs, htab, sb, hsb, alt, halt,
        saved, hsave, title, htitle, g0, hg0, g1, hg1, shift, hshift, bell, hbell, kept, hkept,
        endings, hends, by
        simp only [hfw, ↓reduceIte, Option.bind_eq_some_iff]; exact ⟨v, hv, he⟩⟩
  · intro h
    obtain ⟨cols, hc, rows, hr, h⟩ := h
    refine ⟨cols, hc, rows, hr, ?_⟩
    split at h
    · contradiction
    rename_i hdims
    simp only [hdims, Bool.false_eq_true, ↓reduceIte]
    simp only [Option.bind_eq_some_iff] at h
    obtain
      ⟨grid, hg, cursor, hcur, pen, hp, modes, hm, top, ht, bot, hb, tabs, htab, sb, hsb, alt, halt,
        saved, hsave, title, htitle, g0, hg0, g1, hg1, shift, hshift, bell, hbell, kept, hkept,
        endings, hends, h⟩ :=
      h
    split at h
    · rename_i hfw
      simp only [fieldsWithin, Bool.and_eq_true] at hfw
      obtain ⟨⟨⟨⟨hgc, htc⟩, hs1, hs2⟩, hac⟩, hkc⟩ := hfw
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨v, hv, he⟩ := h
      simp only [Option.bind_eq_some_iff, Option.filter_eq_some_iff]
      exact
        ⟨grid, ⟨hg, hgc⟩, cursor, hcur, pen, hp, modes, hm, top, ht, bot, hb, tabs, ⟨htab, htc⟩, sb,
          ⟨hsb, by simp only [hs1, hs2, Bool.and_self]⟩, alt, ⟨halt, hac⟩, saved, hsave, title,
          htitle, g0, hg0, g1, hg1, shift, hshift, bell, hbell, kept, ⟨hkept, hkc⟩, endings, hends,
          v, hv, he⟩
    · contradiction

/-- **The fields round-trip unconditionally; acceptance is exactly `within` and the smart
constructor's decision.** The reader refuses the record of a terminal the store does not keep
(`within`), its early guards by `rVt_guarded` and a cell the rule refuses as it reads it
(`rt_cell`); every other default combinator remains an unconditional inverse.

The claims above it read off this one: `rt_vt` by `ofDecoded_of_good`, `rt_vt_fit` by
`Vt.ofDecoded_fit` and `rt_vt_outside` by `within`. Every format from 3 reads a terminal's record
so, its cursors' bytes among them (`waitOf_waitByte`). -/
theorem rVt_fieldsAt {n : Nat} (hn : 2 < n) (v : Vt) (pushed taken erased : Nat)
    (rest : List UInt8) :
    rVt n pushed taken erased (wVt v ++ rest) =
      if within v then
        (Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid
              v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept
              v.altSaved v.ends v.stashEnds v.keptEnds pushed taken erased).map
          (fun w => (w, rest))
      else none := by
  have shape : decide (2 < n) = true := decide_eq_true hn
  have later : (n == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
  rw [rVt_guarded, within_eq]
  unfold wVt
  simp only [shape, later, Nat.reduceBEq, Nat.reduceLT, decide_true, Bool.false_eq_true, ↓reduceIte,
    List.append_assoc, rt_nat, rt_rows, rt_cursor, rt_pen, rt_modes, rt_list rt_bool, rt_ring,
    rt_alt, rt_saved, rt_str, rt_bool, rt_bellTail, rt_kept, keptOf_getD, rt_ends, endsOf_getD,
    Option.bind_eq_bind, Option.bind_some, bind_ite, Array.toArray_toList]
  refine checks_nest _ _ _ _ _ _ ?_
  exact Option.map_eq_bind.symm

/-- Format version 4's reader reads a terminal's record as `rVt_fieldsAt` says. -/
theorem rVt_fields (v : Vt) (pushed taken erased : Nat) (rest : List UInt8) :
    rVt 4 pushed taken erased (wVt v ++ rest) =
      if within v then
        (Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid
              v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept
              v.altSaved v.ends v.stashEnds v.keptEnds pushed taken erased).map
          (fun w => (w, rest))
      else none := rVt_fieldsAt (by decide) v pushed taken erased rest

/-- **A format version 2 record decodes to the same fields with the terminal's own cursor
shape**, within the same bounds: the one difference between versions 2 and 3. -/
theorem rVt_fieldsV2 (v : Vt) (pushed taken erased : Nat) (rest : List UInt8) :
    rVt 2 pushed taken erased (wVt v 2 ++ rest) =
      if within v then
        (Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen { v.modes with cursorShape := 0 } v.top
              v.bot v.tabs v.sb v.altGrid v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell v.last
              v.slots v.altKept v.altSaved v.ends v.stashEnds v.keptEnds pushed taken erased).map
          (fun w => (w, rest))
      else none := by
  rw [rVt_guarded, within_eq]
  unfold wVt
  simp only [Nat.reduceBEq, Nat.reduceLT, decide_false, Bool.false_eq_true, ↓reduceIte,
    List.append_assoc, rt_nat, rt_rows, rt_cursor, rt_pen, rt_modesV2, rt_list rt_bool, rt_ring,
    rt_alt, rt_saved, rt_str, rt_bool, rt_bellTail, rt_kept, keptOf_getD, rt_ends, endsOf_getD,
    Option.bind_eq_bind, Option.bind_some, bind_ite, Array.toArray_toList]
  refine checks_nest _ _ _ _ _ _ ?_
  exact Option.map_eq_bind.symm

/-- **A format version 1 record decodes to the same fields with both saved cursors keeping only
their position and pen, and the terminal's own cursor shape**, within the same bounds: the
differences between the layouts. -/
theorem rVt_fieldsV1 (v : Vt) (pushed taken erased : Nat) (rest : List UInt8) :
    rVt 1 pushed taken erased (wVt v 1 ++ rest) =
      if within v then
        (Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen { v.modes with cursorShape := 0 } v.top
              v.bot v.tabs v.sb
              (v.altGrid.map (fun (g, sv) => (g, { cur := sv.cur, pen := sv.pen })))
              { cur := v.saved.cur, pen := v.saved.pen } v.title v.g0Line v.g1Line v.shiftOut v.bell
              v.last v.slots v.altKept v.altSaved v.ends v.stashEnds v.keptEnds pushed taken
              erased).map
          (fun w => (w, rest))
      else none := by
  rw [rVt_guarded, within_eq]
  unfold wVt
  simp only [Nat.reduceBEq, Nat.reduceLT, decide_false, ↓reduceIte, List.append_assoc, rt_nat,
    rt_rows, rt_cursor, rt_pen, rt_modesV2, rt_list rt_bool, rt_ring, rt_altV1, rt_savedV1, rt_str,
    rt_bool, rt_bellTail, rt_kept, keptDefault_map, keptOf_getD, rt_ends, endsOf_getD,
    Option.bind_eq_bind, Option.bind_some, bind_ite, Array.toArray_toList, fieldsWithin_mapSaved]
  refine checks_nest _ _ _ _ _ _ ?_
  exact Option.map_eq_bind.symm

/-- The Vt round trip: exact modulo the deliberately-forgotten parser
state, for any state the emulator can actually be in.

`Good` is the smart constructor's hypothesis, and it is not a weakening of
the format: `good_init` and `good_of_liveReachable` say every live session satisfies it,
and a state that does not is precisely one a checkpoint must not restore. An
unconditional statement would be true of `cols := 0`, which is the bug.

**`hren`, `htabs` and `hh`** are there for the same reason and by the same mirror: the door also
refuses a record whose grid is not the shape its dimensions claim, or whose ruler is not the
screen's width, and lays out a history that is not laid out, so the round trip is conditional on
the *input* being that shape. Same answer to "is this a weakening" — an unconditional statement
would cover a screen `Render.restore` cannot repaint, for which `resume_grid`'s conclusion is
false. Every live session satisfies all four (`good_of_liveReachable`,
`renderable_of_liveReachable`, `tabsOk_of_liveReachable`, `historyLaid_of_liveReachable`), so
`load_save_live` below is the honest reading of the cost. -/
theorem rt_vt (v : Vt) (h : Good v) (hren : Renderable v) (htabs : TabsOk v) (hh : HistoryLaid v)
    (rest : List UInt8) :
    rVt 4 v.pushed v.taken v.erased (wVt v ++ rest) = some (v.quiesce, rest) := by
  rw [rVt_fields]
  simp only [within_of_good h hren htabs hh, ↓reduceIte,
    ofDecoded_of_good h hren htabs hh.laid hh.narrow hh.judged, Option.map_some]

/-- The `Vt` round trip of a terminal the store keeps whose fit a session can hold: its record
reads as its fit, its parser state forgotten (`Vt.ofDecoded_fit`), as `rt_vt` reads a
terminal that is its own fit. -/
theorem rt_vt_fit (v : Vt) (hw : within v = true) (h : Good v.fit) (hren : Renderable v.fit)
    (htabs : TabsOk v.fit) (hh : HistoryLaid v.fit) (rest : List UInt8) :
    rVt 4 v.pushed v.taken v.erased (wVt v ++ rest) = some (v.fit.quiesce, rest) := by
  rw [rVt_fields]
  simp only [hw, ↓reduceIte, ofDecoded_fit h hren htabs hh, Option.map_some]

/-- **The record of a terminal the store does not keep reads as nothing**: the reader refuses it
before it holds the terminal (`rVt_guarded`, `rt_cell`). -/
theorem rt_vt_outside (v : Vt) (hw : within v = false) (pushed taken erased : Nat)
    (rest : List UInt8) : rVt 4 pushed taken erased (wVt v ++ rest) = none := by
  rw [rVt_fields]
  simp only [hw, Bool.false_eq_true, ↓reduceIte]

/-! ### The history's counts

Format 12 writes the history's three counts in front of the terminal (`wCounts`), and a record of
an older format, which wrote none, reads as its terminal with no counts (`rCounts`): what
`uncounted` makes of it. -/

/-- `wNat` writes no count as one byte of 0. -/
theorem wNat_zero : wNat 0 = [0] := by
  rw [wNat, dite_eq_left (by decide)]
  rfl

/-- The counts a terminal with none writes: three bytes of 0. -/
theorem wCounts_zero {v : Vt} (hp : v.pushes = 0) (ht : v.takes = 0) (he : v.erases = 0) :
    wCounts v = [0, 0, 0] := by
  simp only [wCounts, hp, ht, he, wNat_zero, List.cons_append, List.nil_append]

/-- The history's counts read back. -/
theorem rt_counts (v : Vt) (rest : List UInt8) :
    rCounts 12 (wCounts v ++ rest) = some ((v.pushed, v.taken, v.erased), rest) := by
  simp only [rCounts, wCounts, Nat.lt_irrefl, ↓reduceIte, List.append_assoc, rt_nat,
    Option.bind_eq_bind, Option.bind_some, Vt.pushes, Vt.takes, Vt.erases]

/-- A record of a format before 12 holds no counts, and reads none. -/
theorem rCounts_old (version : Nat) (old : version < 12) (l : List UInt8) :
    rCounts version l = some ((0, 0, 0), l) := by simp only [rCounts, old, ↓reduceIte]

/-- A record of format 12 whose counts are three bytes of 0 reads no counts. -/
theorem rCounts_zero (l : List UInt8) : rCounts 12 ([0, 0, 0] ++ l) = some ((0, 0, 0), l) := by
  have z : ([0, 0, 0] : List UInt8) ++ l = wNat 0 ++ (wNat 0 ++ (wNat 0 ++ l)) := by
    simp only [wNat_zero, List.cons_append, List.nil_append]
  rw [z]
  simp only [rCounts, Nat.lt_irrefl, ↓reduceIte, rt_nat, Option.bind_eq_bind, Option.bind_some]

/-! ### When the daemon asked for a checkpoint

Format 13 writes the time through `wOpt wNat` (`wAsked`), and reads it as `rOpt rNat` does but
refuses a time held in more bytes than `wNat` writes it in (`rAsked`), so that the bytes that hold
a time are exactly its writer's (`rAsked_canonical`): ten at most below `2 ^ 64`
(`wAsked_length_le`), which a listing reads from a record's first `askedSpan` bytes alone. -/

/-- A value `rOpt` reads followed a tag of 1. -/
theorem rOpt_some {α : Type} {r : R α} {l rest : List UInt8} {a : α}
    (h : rOpt r l = some (some a, rest)) : ∃ t, l = 1 :: t ∧ r t = some (a, rest) := by
  unfold rOpt at h
  split at h
  · simp at h
  · simp at h
  · rename_i t
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, r'⟩, read, same⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨t, rfl, read⟩
  · simp at h

/-- No value `rOpt` reads is a tag of 0. -/
theorem rOpt_none {α : Type} {r : R α} {l rest : List UInt8} (h : rOpt r l = some (none, rest)) :
    l = 0 :: rest := by
  unfold rOpt at h
  split at h
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
    rw [h]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, same⟩ := h
    simp at same
  · simp at h

/-- A time reads back from the bytes `wAsked` writes of it, and so does no time. -/
theorem rt_asked : RT wAsked rAsked := by
  intro a rest
  cases a with
  | none => rfl
  | some n =>
    have read := rt_opt rt_nat (some n) rest
    simp only [rAsked, wAsked, read]
    simp [wOpt]

/-- A record of a format before 13, which wrote no time, reads as undated, and reads nothing for
it. -/
theorem rAskedOf_old (version : Nat) (old : version < 13) (l : List UInt8) :
    rAskedOf version l = some (none, l) := by simp only [rAskedOf, old, ↓reduceIte]

/-- A record of format 13 reads its time as `rAsked` does. -/
theorem rAskedOf_thirteen (l : List UInt8) : rAskedOf 13 l = rAsked l := by simp [rAskedOf]

/-- A record of format 13 whose time is a tag of 0 is undated. -/
theorem rAsked_undated (l : List UInt8) : rAsked (0 :: l) = some (none, l) := rfl

/-- `rNat` reads at least one byte. -/
theorem rNat_shorter {l rest : List UInt8} {n : Nat} (h : rNat l = some (n, rest)) :
    rest.length < l.length := by
  induction l generalizing n rest with
  | nil => simp [rNat] at h
  | cons b t ih =>
    simp only [rNat] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp
    · split at h
      · simp at h
      · rename_i hi rest' read
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have := ih read
        simp only [List.length_cons]
        omega

/-- A count read from exactly as many bytes as `wNat` writes of it was written by `wNat`. -/
theorem rNat_canonical {l rest : List UInt8} {n : Nat} (h : rNat l = some (n, rest))
    (len : l.length = (wNat n).length + rest.length) : l = wNat n ++ rest := by
  induction l generalizing n rest with
  | nil => simp [rNat] at h
  | cons b t ih =>
    simp only [rNat] at h
    split at h
    · rename_i small
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb : b.toNat < 128 := by simpa [UInt8.lt_iff_toNat_lt] using small
      rw [wNat, dite_eq_left hb]
      simp
    · rename_i big
      split at h
      · simp at h
      · rename_i hi rest' read
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hb : 128 ≤ b.toNat := by
          simp only [UInt8.lt_iff_toNat_lt] at big
          exact Nat.le_of_not_lt big
        have hb' : b.toNat < 256 := b.toNat_lt
        have shorter := rNat_shorter read
        by_cases zero : hi = 0
        · subst zero
          have small : b.toNat - 128 + 128 * 0 < 128 := by omega
          rw [wNat, dite_eq_left small] at len
          simp only [List.length_cons, List.length_nil] at len
          omega
        · have large : ¬b.toNat - 128 + 128 * hi < 128 := by omega
          have mod : (b.toNat - 128 + 128 * hi) % 128 = b.toNat - 128 := by omega
          have div : (b.toNat - 128 + 128 * hi) / 128 = hi := by omega
          rw [wNat, dite_eq_right large, mod, div] at len ⊢
          simp only [List.length_cons] at len
          rw [ih read (by omega)]
          have byte : UInt8.ofNat (128 + (b.toNat - 128)) = b := by
            rw [show 128 + (b.toNat - 128) = b.toNat by omega]
            simp
          simp [byte]

/-- `wNat` writes a count below `128 ^ k`, for `k` at least 1, in at most `k` bytes. -/
theorem wNat_length_le (n k : Nat) (pos : 0 < k) (h : n < 128 ^ k) : (wNat n).length ≤ k := by
  induction n using wNat.induct generalizing k with
  | case1 n small =>
    rw [wNat, dite_eq_left small]
    simp only [List.length_cons, List.length_nil]
    omega
  | case2 n large ih =>
    rw [wNat, dite_eq_right large]
    cases k with
    | zero => omega
    | succ
      k =>
      have below : n / 128 < 128 ^ k := by
        rw [Nat.pow_succ] at h
        omega
      have pos' : 0 < k := by
        cases k with
        | zero =>
          simp at below; omega
        | succ k => omega
      have := ih k pos' below
      simp only [List.length_cons]
      omega

/-- A time below `2 ^ 64`, or none, takes at most eleven bytes. -/
theorem wAsked_length_le (a : Option Nat) (h : a.all (· < 2 ^ 64) = true) :
    (wAsked a).length ≤ 11 := by
  cases a with
  | none => simp [wAsked, wOpt]
  | some n =>
    simp only [Option.all_some, decide_eq_true_eq] at h
    have := wNat_length_le n 10 (by omega) (by omega)
    simp only [wAsked, wOpt, List.length_cons]
    omega

/-- The time a record of format 13 holds is held in exactly the bytes `wAsked` writes of it. -/
theorem rAsked_canonical {l rest : List UInt8} {a : Option Nat} (h : rAsked l = some (a, rest)) :
    l = wAsked a ++ rest := by
  unfold rAsked at h
  split at h
  · rename_i n rest' opt
    split at h
    · rename_i len
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨t, rfl, read⟩ := rOpt_some opt
      simp only [List.length_cons] at len
      rw [rNat_canonical read (by omega)]
      rfl
    · simp at h
  · rename_i r notSome
    cases a with
    | none =>
      rw [rOpt_none h]; rfl
    | some n => exact absurd h (notSome n rest)

/-- Bytes begin with `p` exactly when they are `p` and the rest `isPrefixOf?` gives. -/
theorem isPrefixOf?_eq_some_iff {p l r : List UInt8} : p.isPrefixOf? l = some r ↔ l = p ++ r := by
  induction p generalizing l with
  | nil => simp [List.isPrefixOf?, eq_comm]
  | cons x ps ih =>
    cases l with
    | nil => simp [List.isPrefixOf?]
    | cons y ys =>
      simp only [List.isPrefixOf?, List.cons_append, List.cons.injEq]
      by_cases same : x = y
      · subst same
        simp [ih]
      · simp [same, Ne.symm same]

/-- A fresh terminal holds no counts of its history. -/
theorem init_uncounted (cols rows : Nat) :
    (Vt.init cols rows).pushes = 0 ∧
      (Vt.init cols rows).takes = 0 ∧ (Vt.init cols rows).erases = 0 := ⟨rfl, rfl, rfl⟩

/-- The terminal `v` with no counts of its history: none of its rows pushed onto it or taken back
from it, and no erasure. -/
abbrev uncounted (v : Vt) :
    Vt := { v with
    pushed := 0, taken := 0, erased := 0 }

/-- A terminal with no counts is its own `uncounted`. -/
theorem uncounted_of_zero {v : Vt} (hp : v.pushes = 0) (ht : v.takes = 0) (he : v.erases = 0) :
    uncounted v = v := by
  cases v
  simp only [Vt.pushes, Vt.takes, Vt.erases] at hp ht he
  subst hp ht he
  rfl

theorem good_uncounted {v : Vt} (h : Good v) : Good (uncounted v) := { h with }

theorem renderable_uncounted {v : Vt} (h : Renderable v) : Renderable (uncounted v) :=
  ⟨h.main, h.alt, h.kept, h.keptEmpty⟩

/-- **The door reads a record with no counts as its terminal with none**, its parser state
forgotten. -/
theorem ofDecoded_uncounted {v : Vt} (h : Good v) (hren : Renderable v) (htabs : TabsOk v)
    (hh : HistoryLaid v) :
    Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid
        v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept v.altSaved
        v.ends v.stashEnds v.keptEnds 0 0 0 =
      some (uncounted v).quiesce :=
  ofDecoded_of_good (v := uncounted v) (good_uncounted h) (renderable_uncounted hren) htabs hh.laid
    hh.narrow hh.judged

/-- The `Vt` round trip of a record of a format before 12, which holds no counts: its terminal with
none, its parser state forgotten. -/
theorem rt_vt_uncounted (v : Vt) (h : Good v) (hren : Renderable v) (htabs : TabsOk v)
    (hh : HistoryLaid v) (rest : List UInt8) :
    rVt 4 0 0 0 (wVt v ++ rest) = some ((uncounted v).quiesce, rest) := by
  rw [rVt_fields]
  simp only [within_of_good h hren htabs hh, ↓reduceIte, ofDecoded_uncounted h hren htabs hh,
    Option.map_some]

/-- What a record of format version 1 or 2 restores keeps all `Good` watches: the terminal's own
cursor shape in place of the program's, which neither version recorded. -/
theorem good_withShape {v : Vt} (h : Good v) (k : Fin 7) :
    Good { v with modes := { v.modes with cursorShape := k } } := { h with }

theorem renderable_withShape {v : Vt} (h : Renderable v) (k : Fin 7) :
    Renderable { v with modes := { v.modes with cursorShape := k } } :=
  ⟨h.main, h.alt, h.kept, h.keptEmpty⟩

/-- What a format version 1 record of a state restores: the state with each saved cursor keeping
only its position and pen, which is all version 1 recorded of it, of a state whose cursor stands
in the scroll region under origin mode. -/
theorem good_withSavedV1 {v : Vt} (h : Good v)
    (hin : v.modes.origin = true → v.top ≤ v.cursor.y ∧ v.cursor.y ≤ v.bot) :
    Good
      { v with
        saved := { cur := v.saved.cur, pen := v.saved.pen },
        altGrid := v.altGrid.map (fun (g, sv) => (g, { cur := sv.cur, pen := sv.pen })) } := by
  refine
    { h with
      originIn := fun ho => by simp [Vt.originRow, (hin ho).1, (hin ho).2], altCur := ?_,
      altPendX := ?_, keptBlank := ?_, altArmHeld := ?_ }
  · intro g sv heq
    cases hv : v.altGrid with
    | none =>
      rw [hv] at heq; exact nomatch heq
    | some x =>
      obtain ⟨g0, s0⟩ := x
      rw [hv] at heq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      exact h.altCur g0 s0 hv
  · intro g sv heq
    cases hv : v.altGrid with
    | none =>
      rw [hv] at heq; exact nomatch heq
    | some x =>
      obtain ⟨g0, s0⟩ := x
      rw [hv] at heq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      exact h.altPendX g0 s0 hv
  · intro g sv heq
    cases hv : v.altGrid with
    | none =>
      rw [hv] at heq; exact nomatch heq
    | some x =>
      obtain ⟨g0, s0⟩ := x
      exact h.keptBlank g0 s0 hv
  · intro g sv heq
    cases hv : v.altGrid with
    | none =>
      rw [hv] at heq; exact nomatch heq
    | some x =>
      obtain ⟨g0, s0⟩ := x
      rw [hv] at heq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      exact h.altArmHeld g0 s0 hv

theorem renderable_withSavedV1 {v : Vt} (h : Renderable v) :
    Renderable
      { v with
        saved := { cur := v.saved.cur, pen := v.saved.pen },
        altGrid := v.altGrid.map (fun (g, sv) => (g, { cur := sv.cur, pen := sv.pen })) } := by
  refine
    ⟨h.main, fun g sv heq => ?_, fun heq => h.kept (Option.map_eq_none_iff.mp heq), fun g sv heq =>
      ?_⟩
  · cases hv : v.altGrid with
    | none =>
      rw [hv] at heq; exact nomatch heq
    | some x =>
      obtain ⟨g0, s0⟩ := x
      rw [hv] at heq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      exact h.alt g0 s0 hv
  · cases hv : v.altGrid with
    | none =>
      rw [hv] at heq; exact nomatch heq
    | some x =>
      obtain ⟨g0, s0⟩ := x
      exact h.keptEmpty g0 s0 hv

/-- …and keeps every end judged. -/
theorem judged_withSavedV1 {v : Vt} (h : v.endsJudged = true) :
    Vt.endsJudged
        { v with
          modes := { v.modes with cursorShape := 0 },
          saved := { cur := v.saved.cur, pen := v.saved.pen },
          altGrid := v.altGrid.map (fun (g, sv) => (g, { cur := sv.cur, pen := sv.pen })) } =
      true := by
  revert h
  unfold Vt.endsJudged
  cases v.altGrid with
  | none => exact id
  | some x =>
    obtain ⟨g0, s0⟩ := x
    exact id

/-- The format version 1 round trip, for any state a live session can hold whose cursor stands in
the scroll region under origin mode: the state with no counts, its parser quiesced and both saved
cursors keeping only their position and pen. -/
theorem rVtV1_live (v : Vt) (h : LiveReachableVt v)
    (hin : v.modes.origin = true → v.top ≤ v.cursor.y ∧ v.cursor.y ≤ v.bot) (rest : List UInt8) :
    rVt 1 0 0 0 (wVt v 1 ++ rest) =
      some
        ({ (uncounted v).quiesce with
            modes := { v.modes with cursorShape := 0 },
            saved := { cur := v.saved.cur, pen := v.saved.pen },
            altGrid := v.altGrid.map (fun (g, sv) => (g, { cur := sv.cur, pen := sv.pen })) },
          rest) := by
  rw [rVt_fieldsV1]
  simp only [within_of_liveReachable h, ↓reduceIte]
  rw [ofDecoded_of_good (v :=
      { uncounted v with
        modes := { v.modes with cursorShape := 0 },
        saved := { cur := v.saved.cur, pen := v.saved.pen },
        altGrid := v.altGrid.map (fun (g, sv) => (g, { cur := sv.cur, pen := sv.pen })) })
      (good_withSavedV1 (good_withShape (good_uncounted (good_of_liveReachable h)) 0) hin)
      (renderable_withSavedV1
        (renderable_withShape (renderable_uncounted (renderable_of_liveReachable h)) 0))
      (tabsOk_of_liveReachable (v := v) h) (historyLaid_of_liveReachable h).laid
      (historyLaid_of_liveReachable h).narrow
      (judged_withSavedV1 (historyLaid_of_liveReachable h).judged),
    Option.map_some]
  rfl

/-- The format version 2 round trip, for any state a live session can hold: the state with no
counts, its parser quiesced and the terminal's own cursor shape. -/
theorem rVtV2_live (v : Vt) (h : LiveReachableVt v) (rest : List UInt8) :
    rVt 2 0 0 0 (wVt v 2 ++ rest) =
      some ({ (uncounted v).quiesce with modes := { v.modes with cursorShape := 0 } }, rest) := by
  rw [rVt_fieldsV2]
  simp only [within_of_liveReachable h, ↓reduceIte]
  rw [ofDecoded_of_good (v := { uncounted v with modes := { v.modes with cursorShape := 0 } })
      (good_withShape (good_uncounted (good_of_liveReachable h)) 0)
      (renderable_withShape (renderable_uncounted (renderable_of_liveReachable h)) 0)
      (tabsOk_of_liveReachable (v := v) h) (historyLaid_of_liveReachable h).laid
      (historyLaid_of_liveReachable h).narrow (historyLaid_of_liveReachable h).judged,
    Option.map_some]
  rfl

/-- What comes out of the door has its parser at rest: the door sets it so, and the fit keeps it
(`fit_pstate`). -/
theorem quiesce_of_ofDecoded {cols rows : Nat} {grid : Array Row} {cursor : Cursor} {pen : Pen}
    {modes : Modes} {top bot : Nat} {tabs : Array Bool} {sb : Ring}
    {altGrid : Option (Array Row × Saved)} {saved : Saved} {title : String}
    {g0Line g1Line shiftOut bell : Bool} {last : Option Char} {slots : Slots} {altKept : Array Row}
    {altSaved : Saved} {ends stashEnds keptEnds : Array End} {pushed taken erased : Nat} {v : Vt}
    (h :
      Vt.ofDecoded cols rows grid cursor pen modes top bot tabs sb altGrid saved title g0Line g1Line
          shiftOut bell last slots altKept altSaved ends stashEnds keptEnds pushed taken erased =
        some v) :
    v.quiesce = v := by
  obtain ⟨-, hv, -⟩ := ofDecoded_eq_some h
  rw [hv]
  exact quiesce_eq_self (fit_pstate _) (fit_u8need _) (fit_u8acc _)

/-- **The door admits the fit of a terminal whose record it accepts**, when the terminal's parser
is at rest, REP's character is one REP may repeat, its title is one a run sets, its fit's cursor
stands where origin mode lets it and each of its fit's cursors waits to wrap only where it holds:
what it returns is that fit (`ofDecoded_eq_some`), which a session can therefore hold. -/
theorem liveReachable_fit_of_ofDecoded {v : Vt}
    (hd :
      (Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid
            v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept v.altSaved
            v.ends v.stashEnds v.keptEnds v.pushed v.taken v.erased).isSome =
        true)
    (hp : v.pstate = .ground) (hn : v.u8need = 0) (ha : v.u8acc = 0)
    (hl : v.last.filter Vt.repeatable = v.last) (ht : Ref.Titled v.title)
    (ho :
      v.fit.modes.origin = true →
        Vt.originRow v.fit.top v.fit.bot v.fit.cursor.y v.fit.saved
            (Vt.otherOf v.fit.altGrid v.fit.altSaved) =
          true)
    (hc : v.fit.cursor.armed = true → v.fit.cursor.pending = true)
    (hs : v.fit.saved.cur.armed = true → v.fit.saved.cur.pending = true)
    (hg : ∀ g s, v.fit.altGrid = some (g, s) → s.cur.armed = true → s.cur.pending = true)
    (hk : v.fit.altSaved.cur.armed = true → v.fit.altSaved.cur.pending = true) :
    LiveReachableVt v.fit := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨-, hv, -⟩ := ofDecoded_eq_some hw
  have live : LiveReachableVt w := .ofDecoded (decodable_of_ofDecoded hw)
  have hf := titleFit_of_titled ht
  cases v
  simp only at hp hn ha hl hf
  subst hp hn ha
  rw [hl, hf, confine_eq_self ho hc hs hg hk] at hv
  exact hv ▸ live

/-- Every accepted byte string reaches the checked constructor, so the decoder's door admits
what it returns, and starts with an empty parser. The reader chain is destructured once here;
the door's acceptance, safety, shape and reachability below are projections of this result. -/
theorem rVt_decodable {version pushed taken erased : Nat} {l : List UInt8} {v : Vt}
    {rest : List UInt8} (h : rVt version pushed taken erased l = some (v, rest)) :
    v.Decodable ∧ v.quiesce = v := by
  simp only [rVt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, h⟩ := h
  split at h
  · contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain
    ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -,
      _, -, w, hw, he⟩ :=
    h
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  exact he.1 ▸ ⟨Vt.decodable_of_ofDecoded hw, quiesce_of_ofDecoded hw⟩

/-- Every accepted byte string holds a state a live session can hold, through the resume rung,
and starts with an empty parser. -/
theorem rVt_accepted {version pushed taken erased : Nat} {l : List UInt8} {v : Vt}
    {rest : List UInt8} (h : rVt version pushed taken erased l = some (v, rest)) :
    LiveReachableVt v ∧ v.quiesce = v := ⟨.ofDecoded (rVt_decodable h).1, (rVt_decodable h).2⟩

/-- **Nothing bad is ever decoded, from any bytes at all.** Not "from bytes `save`
wrote" — from an arbitrary `List UInt8`, which is what a checkpoint file is: the
attacker-controlled input the `Vt` seal could not reach. If `rVt` yields a `Vt`, that
`Vt` is `Good`.

This is the theorem that makes every
`Good`-hypothesised claim in `packages/terminal/Terminal/Proofs/Render/*` and `Linger/Session/Proofs/Resume.lean` reachable
from the resume path rather than merely stated. -/
theorem rVt_good {version pushed taken erased : Nat} {l : List UInt8} {v : Vt} {rest : List UInt8}
    (h : rVt version pushed taken erased l = some (v, rest)) : Good v :=
  good_of_liveReachable (rVt_accepted h).1

/-- **…and nothing the emitter cannot repaint, either.** The other half of
"nothing bad is ever decoded", from an arbitrary `List UInt8`: if `rVt` yields a `Vt`, that
`Vt`'s grid has exactly `rows` rows of exactly `cols` cells, every cell holds an emittable
base of the width it claims, every wide glyph keeps its shadow, the stashed alt screen is
the same shape, and the tab ruler is the width of the screen.

`Good` implies none of that — `decodedOk` is never passed the grid — and the gap is
observable: checked for `Good` alone, a real checkpoint with its `rows` byte flipped decodes to
a screen whose replay is not the screen it came from. Both properties follow from the accepted
state in `rVt_accepted`, and are projected by `load_renderable` and `load_tabsOk` below. -/
theorem rVt_shape {version pushed taken erased : Nat} {l : List UInt8} {v : Vt} {rest : List UInt8}
    (h : rVt version pushed taken erased l = some (v, rest)) : Renderable v ∧ TabsOk v := by
  have hlive := (rVt_accepted h).1
  exact ⟨renderable_of_liveReachable hlive, tabsOk_of_liveReachable hlive⟩

/-- **…and it is a state a live session can hold** — the third and strongest reading of
"nothing bad is ever decoded", from an arbitrary `List UInt8`. Not merely `Good`,
not merely `Good ∧ Renderable ∧ TabsOk`: a member of the *closure* the replay
theorems are stated over, so a decoded screen is admissible wherever a fed-and-resized one
is.

This is `LiveReachableVt`'s `ofDecoded` rung reached through the readers, and it is the
claim the rung exists for: `load_live` below carries it to the resume path, where
`Session.liveVt_boot_of_load` lifts the shape invariant to a resumed daemon in one step, as
`Linger/Session/Proofs/Session.lean` does for a session booted from `Vt.init`.

The rung is sound only because the *door* establishes every component the relation supplies;
a rung premised on `Good v` instead would be unsound, since `Good` implies neither the grid's
shape nor a zeroed UTF-8 accumulator (the section "The states a running session can actually
hold" of `packages/terminal/Terminal/Proofs/Vt.lean`). -/
theorem rVt_live {version pushed taken erased : Nat} {l : List UInt8} {v : Vt} {rest : List UInt8}
    (h : rVt version pushed taken erased l = some (v, rest)) :
    LiveReachableVt v := (rVt_accepted h).1

/-- **A record's terminal holds the counts the record holds in front of it**: the door loads them
as written, and the fit keeps them (`fit_pushed`). -/
theorem rVt_counts {version pushed taken erased : Nat} {l : List UInt8} {v : Vt} {rest : List UInt8}
    (h : rVt version pushed taken erased l = some (v, rest)) :
    v.pushes = pushed ∧ v.takes = taken ∧ v.erases = erased := by
  simp only [rVt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, h⟩ := h
  split at h
  · contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain
    ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -,
      _, -, w, hw, he⟩ :=
    h
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨-, hv, -⟩ := ofDecoded_eq_some hw
  rw [← he.1, hv]
  exact ⟨fit_pushed _, fit_taken _, fit_erased _⟩

/-! ### The format tag, as a named stage

`stripMagic` is the tag check, named rather than inlined; `load_save_append` and
`load_save_none_of_cols_zero` go through it instead of unfolding the decision into the
parser chain. -/

theorem stripMagic_magic (p : List UInt8) : stripMagic (magic ++ p) = some (13, p) := rfl

/-- Format version 13 reads the history's counts as version 12 did: its layout past the time in
front is version 12's. -/
theorem rCounts_thirteen : rCounts 13 = rCounts 12 := rfl

/-- Format version 13 reads its terminal as version 12 did. -/
theorem rVt_thirteen : rVt 13 = rVt 12 := rfl

/-- Format version 12's tag. -/
theorem stripMagic_v12 (p : List UInt8) : stripMagic (magicV12 ++ p) = some (12, p) := rfl

/-- Format version 12 reads its terminal as version 11 did: its layout past the counts in front is
version 11's. -/
theorem rVt_twelve : rVt 12 = rVt 11 := rfl

/-- Format version 11's tag. -/
theorem stripMagic_v11 (p : List UInt8) : stripMagic (magicV11 ++ p) = some (11, p) := rfl

/-- Format version 11 reads a terminal's record as versions 4 to 10 did: its layout is theirs, and
they read each byte it writes of a cursor's hold and wait as it does (`waitOf_waitByte`). -/
theorem rVt_eleven (v : Vt) (pushed taken erased : Nat) (rest : List UInt8) :
    rVt 11 pushed taken erased (wVt v ++ rest) = rVt 4 pushed taken erased (wVt v ++ rest) := by
  rw [rVt_fieldsAt (by decide), rVt_fieldsAt (by decide)]

/-- Format version 10's tag. -/
theorem stripMagic_v10 (p : List UInt8) : stripMagic (magicV10 ++ p) = some (10, p) := rfl

/-- Format version 10 reads its terminal as versions 4 to 9 did: its layout is version 9's. -/
theorem rVt_ten : rVt 10 = rVt 4 := rfl

/-- Format version 9's tag. -/
theorem stripMagic_v9 (p : List UInt8) : stripMagic (magicV9 ++ p) = some (9, p) := rfl

/-- Format version 9 reads its terminal as versions 4 to 8 did: its layout is theirs, its
additions marked in flags they wrote as a byte of 0 or 1. -/
theorem rVt_nine : rVt 9 = rVt 4 := rfl

/-- Format version 8's tag. -/
theorem stripMagic_v8 (p : List UInt8) : stripMagic (magicV8 ++ p) = some (8, p) := rfl

/-- Format version 8 reads its terminal as versions 4 to 7 did: its layout is theirs, its
additions marked in flags they wrote as a byte of 0 or 1. -/
theorem rVt_eight : rVt 8 = rVt 4 := rfl

/-- Format version 7's tag. -/
theorem stripMagic_v7 (p : List UInt8) : stripMagic (magicV7 ++ p) = some (7, p) := rfl

/-- Format version 7 reads its terminal as versions 4 to 6 did: its layout is theirs, its
additions marked in flags they wrote as a byte of 0 or 1. -/
theorem rVt_seven : rVt 7 = rVt 4 := rfl

/-- Format version 6's tag. -/
theorem stripMagic_v6 (p : List UInt8) : stripMagic (magicV6 ++ p) = some (6, p) := rfl

/-- Format version 6 reads its terminal as versions 4 and 5 did: its layout is theirs, its
additions marked in flags they wrote as a byte of 0 or 1. -/
theorem rVt_six : rVt 6 = rVt 4 := rfl

/-- Format version 5's tag. -/
theorem stripMagic_v5 (p : List UInt8) : stripMagic (magicV5 ++ p) = some (5, p) := rfl

/-- Format version 5 reads its terminal as version 4 did: the layout is the same. -/
theorem rVt_five : rVt 5 = rVt 4 := rfl

/-- Format version 4's tag. -/
theorem stripMagic_v4 (p : List UInt8) : stripMagic (magicV4 ++ p) = some (4, p) := rfl

/-- Format version 3's tag. -/
theorem stripMagic_v3 (p : List UInt8) : stripMagic (magicV3 ++ p) = some (3, p) := rfl

/-- Format version 2's tag. -/
theorem stripMagic_v2 (p : List UInt8) : stripMagic (magicV2 ++ p) = some (2, p) := rfl

/-- Format version 1's tag is the legacy one. -/
theorem stripMagic_legacy (p : List UInt8) : stripMagic (legacyMagic ++ p) = some (1, p) := rfl

/-- Acceptance at the file boundary preserves the door's acceptance and the parser
reset established by `rVt`. This applies to any bytes, including encodings that
were not produced by `save`. -/
theorem load_decodable {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) :
    c.vt.Decodable ∧ c.vt.quiesce = c.vt := by
  simp only [load, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, _⟩, -, ⟨_, _⟩, -, ⟨_, _⟩, -, ⟨vt, _⟩, hvt, _, -, _, -, h⟩ := h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact rVt_decodable hvt
  · exact absurd h (by simp)

/-- **A record of an older format holds a terminal with no counts**: a record whose tag is that of
a format before version 12, which wrote none, loads, when it loads, to a terminal with none. -/
theorem load_older_uncounted {l rest : List UInt8} {v : Nat} (old : v < 12)
    (hs : stripMagic l = some (v, rest)) {c : Ckpt Vt.Vt} (h : load l = some c) :
    c.vt.pushes = 0 ∧ c.vt.takes = 0 ∧ c.vt.erases = 0 := by
  simp only [load, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨version, r⟩, hm, ⟨asked, ra⟩, ha, ⟨counts, r'⟩, hc, ⟨vt, _⟩, hvt, _, -, _, -, h⟩ := h
  rw [hs, Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  rw [rAskedOf_old _ (by omega), Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rw [rCounts_old _ old, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact rVt_counts hvt
  · exact absurd h (by simp)

/-- The first bytes of bytes that begin with no tag of format 13 begin with none either. -/
theorem isPrefixOf?_take_none {l : List UInt8} (n : Nat) (h : magic.isPrefixOf? l = none) :
    magic.isPrefixOf? (l.take n) = none := by
  cases hp : magic.isPrefixOf? (l.take n) with
  | none => rfl
  | some r =>
    rw [isPrefixOf?_eq_some_iff] at hp
    have whole : l = magic ++ (r ++ l.drop n) :=
      calc
        l = l.take n ++ l.drop n := (List.take_append_drop n l).symm
        _ = magic ++ (r ++ l.drop n) := by rw [hp, List.append_assoc]
    rw [whole, (isPrefixOf?_eq_some_iff).2 rfl] at h
    simp at h

/-- A record that begins with no tag of format 13 holds the tag of an older format. -/
theorem stripMagic_lt {l rest : List UInt8} {v : Nat} (h : stripMagic l = some (v, rest))
    (other : magic.isPrefixOf? l = none) : v < 13 := by
  unfold stripMagic at h
  rw [other] at h
  simp only at h
  repeat' split at h
  all_goals
    first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
    | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨_, -, h, -⟩ := h; omega)

/-- **A record of an older format holds a checkpoint no daemon dated**: a record that begins with
no tag of format 13, the one format that holds the time, loads, when it loads, undated. -/
theorem load_undated {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c)
    (other : magic.isPrefixOf? l = none) : c.asked = none := by
  simp only [load, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨version, r⟩, hm, ⟨asked, r'⟩, ha, ⟨_, _⟩, -, ⟨vt, _⟩, -, _, -, _, -, h⟩ := h
  rw [rAskedOf_old _ (stripMagic_lt hm other), Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · exact absurd h (by simp)

/-- The time a record of format 13 holds is the one its first bytes past the tag hold. -/
theorem load_dated {l r : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c)
    (tagged : magic.isPrefixOf? l = some r) : ∃ rest, r = wAsked c.asked ++ rest := by
  have hs : stripMagic l = some (13, r) := by
    unfold stripMagic; rw [tagged]
  simp only [load, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨version, r1⟩, hm, ⟨asked, r2⟩, ha, ⟨_, _⟩, -, ⟨vt, _⟩, -, _, -, _, -, h⟩ := h
  rw [hs, Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  rw [rAskedOf_thirteen] at ha
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨r2, rAsked_canonical ha⟩
  · exact absurd h (by simp)

/-- What `askedOf` reads of bytes that begin with format 13's tag. -/
theorem askedOf_magic (l : List UInt8) : askedOf (magic ++ l) = (rAsked l).bind (·.1) := rfl

/-- The first `askedSpan` bytes of a record of format 13 hold its time, below `2 ^ 64`, whole. -/
theorem askedOf_wAsked (a : Option Nat) (bound : a.all (· < 2 ^ 64) = true) (rest : List UInt8) :
    askedOf ((magic ++ (wAsked a ++ rest)).take askedSpan) = a := by
  have len := wAsked_length_le a bound
  have split :
    (magic ++ (wAsked a ++ rest)).take askedSpan =
      magic ++ (wAsked a ++ rest.take (11 - (wAsked a).length)) := by
    rw [List.take_append, List.take_append, List.take_of_length_le (by simp [magic, askedSpan]),
      List.take_of_length_le
        (by
          simp [magic, askedSpan]; omega)]
    simp [magic, askedSpan]
  rw [split, askedOf_magic, rt_asked]
  rfl

/-- **A checkpoint's first bytes say when its daemon asked for it**, a time below `2 ^ 64`. -/
theorem askedOf_save (c : Ckpt Vt.Vt) (bound : c.asked.all (· < 2 ^ 64) = true) :
    askedOf ((save c).take askedSpan) = c.asked := by
  simp only [save, List.append_assoc]
  exact askedOf_wAsked c.asked bound _

/-- **A record's first bytes say when its daemon asked for the checkpoint it loads as**, a time
below `2 ^ 64`, and none of a record of an older format. -/
theorem askedOf_load {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c)
    (bound : c.asked.all (· < 2 ^ 64) = true) : askedOf (l.take askedSpan) = c.asked := by
  cases tagged : magic.isPrefixOf? l with
  | none =>
    rw [load_undated h tagged]
    unfold askedOf
    rw [isPrefixOf?_take_none askedSpan tagged]
  | some r =>
    obtain ⟨rest, hr⟩ := load_dated h tagged
    rw [isPrefixOf?_eq_some_iff] at tagged
    rw [tagged, hr]
    exact askedOf_wAsked c.asked bound rest

/-- Format 13's tag is its header. -/
theorem magic_header : magic = header version := rfl

/-- **Bytes that begin with no header of format 13 say no time**, as no bytes and the record of an
older format do. -/
theorem askedOf_unheaded {b : List UInt8} (h : headed version b = false) : askedOf b = none := by
  unfold askedOf
  cases hp : magic.isPrefixOf? b with
  | none => rfl
  | some r =>
    rw [isPrefixOf?_eq_some_iff] at hp
    subst hp
    exact absurd h (by simp [headed, ← magic_header, List.take_left' (rfl : magic.length = 5)])

/-- Acceptance at the file boundary preserves the checked state and parser reset established by
`rVt`. -/
theorem load_accepted {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) :
    LiveReachableVt c.vt ∧ c.vt.quiesce = c.vt :=
  ⟨.ofDecoded (load_decodable h).1, (load_decodable h).2⟩

/-- **The top-level no-forge claim**, and the one the runtime is entitled to lean on: a
checkpoint that loads at all loads to a `Good` screen, so the `clampDim` the daemon applies
before `spawnPty` cannot change a loaded screen's dimensions. -/
theorem load_good {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) : Good c.vt :=
  good_of_liveReachable (load_accepted h).1

/-- **The top-level shape claim, for any byte string.** A checkpoint
that loads at all loads to a screen the emitter can reproduce and a ruler the width of that
screen. One destructuring of `load`, projected by the two claims below.

This is what makes the replay theorems reachable from the *resume path* rather than merely
stated over a hypothesis: `Linger/Session/Proofs/Resume.lean`'s `resume_grid_of_load` /
`resume_tabs_of_load` / `resume_sb_of_load` need no hypothesis at all beyond
`load l = some c`, where their `save`-side twins must ask for `Renderable` because their
subject is `save`'s input. -/
theorem load_shape {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) :
    Renderable c.vt ∧ TabsOk c.vt := by
  have hlive := (load_accepted h).1
  exact ⟨renderable_of_liveReachable hlive, tabsOk_of_liveReachable hlive⟩

/-- **The twin of `load_good`**: every byte string `load` accepts decodes to a `Renderable`
screen. Named as its own claim because that is the property `Render.restore`'s theorems ask
for, and because a decoder that checked only `Good` would break it — refutably, from one
flipped byte of a real checkpoint. -/
theorem load_renderable {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) : Renderable c.vt :=
  (load_shape h).1

/-- …and the ruler, which `Renderable` does not carry (`Render.restore_tabs_any`'s
`hvtabs`, `Resume.resume_tabs`'s): a checkpoint that loads names a ruler the width of its
screen, never one of another length. -/
theorem load_tabsOk {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) : TabsOk c.vt :=
  (load_shape h).2

/-- **The top-level reachability claim: a checkpoint that loads loads to a state a live
session can hold.** Strictly stronger than `load_good`, `load_renderable` and `load_tabsOk`
together — those three are its projections (`good_of_liveReachable` and siblings), and it
additionally puts the decoded screen inside the closure every `Render.restore_*_reachable`
theorem quantifies over.

The one-line consequence worth naming: `Linger/Session/Proofs/Session.lean`'s `LiveVt` is provable
for a **resumed** daemon (`Session.liveVt_boot_of_load`), so `Session.run_vt_renderable` and
the shape claims beneath it are not about fresh boots only. That is the whole reason for the
`ofDecoded` rung; this theorem is the bridge.

`load_save_live` below asks for `LiveReachableVt c.vt` rather than `load l = some c`
on purpose: its subject is `save`'s **input**, the state the daemon holds, which reaches
the decoder only through `load_save`'s own conclusion, so assuming that it loads would be
circular. `load_live` is the tool for the other direction — `load`'s output. -/
theorem load_live {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) : LiveReachableVt c.vt :=
  (load_accepted h).1

/-- The reader consumes a complete checkpoint, rejecting every nonempty suffix
after a valid saved record. This also rules out silently accepting concatenated
checkpoints. All parser combinators must preserve their unread suffix for this
claim to reach the final consumption check. -/
theorem load_save_append (c : Ckpt Vt.Vt) (h : Good c.vt) (hren : Renderable c.vt)
    (htabs : TabsOk c.vt) (hh : HistoryLaid c.vt) (rest : List UInt8) :
    load (save c ++ rest) = if rest = [] then some { c with vt := c.vt.quiesce } else none := by
  unfold load save
  simp only [List.append_assoc]
  rw [stripMagic_magic]
  simp only [rAskedOf_thirteen, rt_asked, rCounts_thirteen, rt_counts, rVt_thirteen, rVt_twelve,
    rVt_eleven, rt_vt _ h hren htabs hh, rt_str, rt_list (rt_pair rt_str rt_str),
    Option.bind_eq_bind, Option.bind_some]
  cases rest <;> rfl

/-- The checkpoint round trip, top level: a checkpoint written by `save` loads back to
exactly what was saved, with parser state quiesced. A live source can be
mid-escape or mid-character even between poll rounds. `load_good` and
`load_renderable` establish the shape of every accepted record; they do not
require a canonical encoding or put a resource bound on decoding rejected bytes.

Four hypotheses, all of them the decoder's acceptance seen from this side (`rt_vt`):
`Good`, `Renderable`, `TabsOk` and `HistoryLaid`. `load_save_live` below is the same
claim with all four discharged from reachability, which is the answer to "what does this
cost a real session". -/
theorem load_save (c : Ckpt Vt.Vt) (h : Good c.vt) (hren : Renderable c.vt) (htabs : TabsOk c.vt)
    (hh : HistoryLaid c.vt) : load (save c) = some { c with vt := c.vt.quiesce } := by
  simpa using load_save_append c h hren htabs hh []

/-- **What the four hypotheses cost a real session: nothing.** Every state a live session
can hold is `LiveReachableVt`, and that discharges `Good`, `Renderable`, `TabsOk` and
`HistoryLaid` at once. Stated because `load_save` takes four hypotheses and a reader is entitled
to see, in one place, that the checkpoint every daemon writes loads — the alternative is
four lemma names in a docstring and a reader taking them on trust. -/
theorem load_save_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    load (save c) = some { c with vt := c.vt.quiesce } :=
  load_save c (good_of_liveReachable h) (renderable_of_liveReachable h) (tabsOk_of_liveReachable h)
    (historyLaid_of_liveReachable h)

/-- **A checkpoint reads as its terminal fitted**: the record of a terminal the store keeps whose
fit a session can hold, such as one whose cells an emulator with other widths wrote, loads as that
fit, its parser state forgotten. Of a live terminal, which the store keeps
(`within_of_liveReachable`) and which is its own fit (`fit_of_liveReachable`), this is
`load_save_live`. -/
theorem load_save_fit (c : Ckpt Vt.Vt) (hw : within c.vt = true) (h : LiveReachableVt c.vt.fit) :
    load (save c) = some { c with vt := c.vt.fit.quiesce } := by
  rw [show save c = save c ++ [] from (List.append_nil _).symm]
  unfold load save
  simp only [List.append_assoc]
  rw [stripMagic_magic]
  simp only [rAskedOf_thirteen, rt_asked, rCounts_thirteen, rt_counts, rVt_thirteen, rVt_twelve,
    rVt_eleven,
    rt_vt_fit c.vt hw (good_of_liveReachable h) (renderable_of_liveReachable h)
        (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h),
    rt_str, rt_list (rt_pair rt_str rt_str), Option.bind_eq_bind, Option.bind_some]
  rfl

/-- **A checkpoint of a terminal the store does not keep reads as nothing**: the reader refuses
its record before it holds the terminal (`rt_vt_outside`), and so before it reads what follows. -/
theorem load_save_outside (c : Ckpt Vt.Vt) (hw : within c.vt = false) : load (save c) = none := by
  unfold load save
  simp only [List.append_assoc]
  rw [stripMagic_magic]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_thirteen, rt_asked, rCounts_thirteen,
    rt_counts, rVt_thirteen, rVt_twelve, rVt_eleven]
  rw [rt_vt_outside c.vt hw]
  rfl

/-- **A format version 12 checkpoint still loads.** The record version 12 wrote of a checkpoint,
version 13's layout without the time in front, under its own tag, loads as the record of format 13
of that checkpoint, undated, does. -/
theorem load_saveV12 (c : Ckpt Vt.Vt) (undated : c.asked = none) :
    load (saveV12 c) = load (save c) := by
  unfold load save saveV12
  simp only [List.append_assoc]
  rw [stripMagic_magic, stripMagic_v12, undated]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old 12 (by decide), rAskedOf_thirteen,
    wAsked, wOpt, List.cons_append, List.nil_append, rAsked_undated, rCounts_thirteen, rVt_thirteen]
  rfl

/-- **A format version 11 checkpoint still loads.** The record version 11 wrote of a state a live
session can hold, version 11's layout under its own tag, which version 12 puts its counts in front
of, loads to that state undated, with no counts, its parser quiesced and its labels as they are. -/
theorem load_saveV11_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    load (saveV11 c) =
      some
        { c with
          vt := (uncounted c.vt).quiesce, asked := none } := by
  rw [show saveV11 c = saveV11 c ++ [] from (List.append_nil _).symm]
  unfold load saveV11
  simp only [List.append_assoc]
  rw [stripMagic_v11]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old 11 (by decide),
    rCounts_old 11 (by decide)]
  rw [rVt_eleven,
    rt_vt_uncounted c.vt (good_of_liveReachable h) (renderable_of_liveReachable h)
      (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h)]
  simp only [rt_str, rt_list (rt_pair rt_str rt_str), Option.bind_some]
  rfl

/-- **A format version 10 checkpoint still loads.** The record version 10 wrote of a state a live
session can hold, version 11's layout under its own tag, loads to that state undated, with no counts, its
parser quiesced and its labels as they are. -/
theorem load_saveV10_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    load (saveV10 c) =
      some
        { c with
          vt := (uncounted c.vt).quiesce, asked := none } := by
  rw [show saveV10 c = saveV10 c ++ [] from (List.append_nil _).symm]
  unfold load saveV10
  simp only [List.append_assoc]
  rw [stripMagic_v10]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old 10 (by decide),
    rCounts_old 10 (by decide)]
  rw [rVt_ten,
    rt_vt_uncounted c.vt (good_of_liveReachable h) (renderable_of_liveReachable h)
      (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h)]
  simp only [rt_str, rt_list (rt_pair rt_str rt_str), Option.bind_some]
  rfl

/-- **A format version 9 checkpoint still loads.** The record version 9 wrote of a state a live
session can hold, version 10's layout under its own tag, loads to that state undated, with no counts, its
parser quiesced and its labels as they are. -/
theorem load_saveV9_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    load (saveV9 c) =
      some
        { c with
          vt := (uncounted c.vt).quiesce, asked := none } := by
  rw [show saveV9 c = saveV9 c ++ [] from (List.append_nil _).symm]
  unfold load saveV9
  simp only [List.append_assoc]
  rw [stripMagic_v9]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old 9 (by decide),
    rCounts_old 9 (by decide)]
  rw [rVt_nine,
    rt_vt_uncounted c.vt (good_of_liveReachable h) (renderable_of_liveReachable h)
      (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h)]
  simp only [rt_str, rt_list (rt_pair rt_str rt_str), Option.bind_some]
  rfl

/-- **A format version 8 checkpoint still loads.** The record version 8 wrote of a state a live
session can hold, version 10's layout under its own tag, which version 9 extends, loads to that
state undated, with no counts, its parser quiesced and its labels as they are. -/
theorem load_saveV8_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    load (saveV8 c) =
      some
        { c with
          vt := (uncounted c.vt).quiesce, asked := none } := by
  rw [show saveV8 c = saveV8 c ++ [] from (List.append_nil _).symm]
  unfold load saveV8
  simp only [List.append_assoc]
  rw [stripMagic_v8]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old 8 (by decide),
    rCounts_old 8 (by decide)]
  rw [rVt_eight,
    rt_vt_uncounted c.vt (good_of_liveReachable h) (renderable_of_liveReachable h)
      (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h)]
  simp only [rt_str, rt_list (rt_pair rt_str rt_str), Option.bind_some]
  rfl

/-- **A format version 7 checkpoint still loads.** The record version 7 wrote of a state a live
session can hold, version 10's layout under its own tag, which versions 8 and 9 extend, loads to
that state undated, with no counts, its parser quiesced and its labels as they are. -/
theorem load_saveV7_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    load (saveV7 c) =
      some
        { c with
          vt := (uncounted c.vt).quiesce, asked := none } := by
  rw [show saveV7 c = saveV7 c ++ [] from (List.append_nil _).symm]
  unfold load saveV7
  simp only [List.append_assoc]
  rw [stripMagic_v7]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old 7 (by decide),
    rCounts_old 7 (by decide)]
  rw [rVt_seven,
    rt_vt_uncounted c.vt (good_of_liveReachable h) (renderable_of_liveReachable h)
      (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h)]
  simp only [rt_str, rt_list (rt_pair rt_str rt_str), Option.bind_some]
  rfl

/-- **A format version 6 checkpoint still loads.** The record version 6 wrote of a state a live
session can hold, version 10's layout under its own tag, which versions 7 to 9 extend, loads to
that state undated, with no counts, its parser quiesced and its labels as they are. -/
theorem load_saveV6_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    load (saveV6 c) =
      some
        { c with
          vt := (uncounted c.vt).quiesce, asked := none } := by
  rw [show saveV6 c = saveV6 c ++ [] from (List.append_nil _).symm]
  unfold load saveV6
  simp only [List.append_assoc]
  rw [stripMagic_v6]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old 6 (by decide),
    rCounts_old 6 (by decide)]
  rw [rVt_six,
    rt_vt_uncounted c.vt (good_of_liveReachable h) (renderable_of_liveReachable h)
      (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h)]
  simp only [rt_str, rt_list (rt_pair rt_str rt_str), Option.bind_some]
  rfl

/-- **A format version 5 checkpoint still loads.** The record version 5 wrote of a state a live
session can hold, version 10's layout under its own tag, which versions 6 to 9 extend, loads to
that state undated, with no counts, its parser quiesced and its labels as they are. -/
theorem load_saveV5_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    load (saveV5 c) =
      some
        { c with
          vt := (uncounted c.vt).quiesce, asked := none } := by
  rw [show saveV5 c = saveV5 c ++ [] from (List.append_nil _).symm]
  unfold load saveV5
  simp only [List.append_assoc]
  rw [stripMagic_v5]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old 5 (by decide),
    rCounts_old 5 (by decide)]
  rw [rVt_five,
    rt_vt_uncounted c.vt (good_of_liveReachable h) (renderable_of_liveReachable h)
      (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h)]
  simp only [rt_str, rt_list (rt_pair rt_str rt_str), Option.bind_some]
  rfl

/-- **A format version 4 checkpoint still loads.** The record version 4 wrote of a state a live
session can hold, version 10's layout under its own tag, loads to that state undated, with no counts, its
parser quiesced and its labels as they meant then (`readFields`). -/
theorem load_saveV4_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    load (saveV4 c) =
      some
        { c with
          vt := (uncounted c.vt).quiesce, fields := readFields 4 c.fields, asked := none } := by
  rw [show saveV4 c = saveV4 c ++ [] from (List.append_nil _).symm]
  unfold load saveV4
  simp only [List.append_assoc]
  rw [stripMagic_v4]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old 4 (by decide),
    rCounts_old 4 (by decide)]
  rw [rt_vt_uncounted c.vt (good_of_liveReachable h) (renderable_of_liveReachable h)
      (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h)]
  simp only [rt_str, rt_list (rt_pair rt_str rt_str), Option.bind_some]
  rfl

/-- **A format version 3 checkpoint still loads.** The record version 3 wrote of a state a live
session can hold, version 10's layout under its own tag, loads to that state undated, with no counts, its
parser quiesced and its labels as they meant then (`readFields`). -/
theorem load_saveV3_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    load (saveV3 c) =
      some
        { c with
          vt := (uncounted c.vt).quiesce, fields := readFields 3 c.fields, asked := none } := by
  rw [show saveV3 c = saveV3 c ++ [] from (List.append_nil _).symm]
  unfold load saveV3
  simp only [List.append_assoc]
  rw [stripMagic_v3, show wVt c.vt 3 = wVt c.vt from rfl]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old 3 (by decide),
    rCounts_old 3 (by decide)]
  rw [show rVt 3 = rVt 4 from rfl,
    rt_vt_uncounted c.vt (good_of_liveReachable h) (renderable_of_liveReachable h)
      (tabsOk_of_liveReachable h) (historyLaid_of_liveReachable h)]
  simp only [rt_str, rt_list (rt_pair rt_str rt_str), Option.bind_some]
  rfl

/-- **A format version 2 checkpoint still loads.** The record version 2 wrote of a state a live
session can hold loads to that state undated, with no counts, its parser quiesced, the terminal's own cursor
shape, which version 2 did not record, and its labels as they meant then (`readFields`). -/
theorem load_saveV2_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    load (saveV2 c) =
      some
        { c with
          vt := { (uncounted c.vt).quiesce with modes := { c.vt.modes with cursorShape := 0 } },
          fields := readFields 2 c.fields, asked := none } := by
  rw [show saveV2 c = saveV2 c ++ [] from (List.append_nil _).symm]
  unfold load saveV2
  simp only [List.append_assoc]
  rw [stripMagic_v2]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old 2 (by decide),
    rCounts_old 2 (by decide)]
  rw [rVtV2_live c.vt h]
  simp only [rt_str, rt_list (rt_pair rt_str rt_str), Option.bind_some]
  rfl

/-- **A format version 1 checkpoint still loads.** The record version 1 wrote of a state a live
session can hold, its cursor in the scroll region under origin mode, loads to that state with no
counts, its parser quiesced, both saved cursors, the DECSC slot's and the stashed screen's, keeping
only their position and pen, with origin mode off and the character sets ASCII, G0 shifted in, and
the terminal's own cursor shape, none of which version 1 recorded, and its labels as they meant
then (`readFields`). -/
theorem load_saveV1_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt)
    (hin : c.vt.modes.origin = true → c.vt.top ≤ c.vt.cursor.y ∧ c.vt.cursor.y ≤ c.vt.bot) :
    load (saveV1 c) =
      some
        { c with
          fields := readFields 1 c.fields
          asked := none
          vt :=
            { (uncounted c.vt).quiesce with
              modes := { c.vt.modes with cursorShape := 0 },
              saved := { cur := c.vt.saved.cur, pen := c.vt.saved.pen },
              altGrid :=
                c.vt.altGrid.map (fun (g, sv) => (g, { cur := sv.cur, pen := sv.pen })) } } := by
  rw [show saveV1 c = saveV1 c ++ [] from (List.append_nil _).symm]
  unfold load saveV1
  simp only [List.append_assoc]
  rw [stripMagic_legacy]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old 1 (by decide),
    rCounts_old 1 (by decide)]
  rw [rVtV1_live c.vt h hin]
  simp only [rt_str, rt_list (rt_pair rt_str rt_str), Option.bind_some]
  rfl

/-- Loading, saving and loading an accepted checkpoint again is exact, including
cwd and labels. Its parser is already quiescent, so subsequent checkpoints do not
lose any further state. This does not assert that the original bytes were a
canonical encoding. -/
theorem load_resave {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) :
    load (save c) = some c := by rw [load_save_live c (load_accepted h).1, (load_accepted h).2]

/-- **The tag `save` writes.** Pinned as its own claim because the tag is the one part
of a checkpoint another program reads before trusting the rest, and because a wrong
constant here is invisible to the round trip (`load_save` would still hold of a `save`
that wrote any tag `stripMagic` accepted).

`load` reads no record with `"LZMX"`, the tag from before the rename. Anyone who needs to
read one can check out `e1ac562`, where that reader and its two theorems (`load_legacy_save`, `save_no_legacy`) are green — that is the escape hatch,
and it is cheaper than carrying a branch for a file nobody has. -/
theorem save_tag (c : Ckpt Vt.Vt) : (save c).take 5 = magic := by simp [save, magic]

/-- And when the parser is already quiescent, the round-trip is exact. `hren`, `htabs` and `hh` are
`load_save`'s, hence `ofDecoded_of_good`'s; see there for why they are not a weakening. -/
theorem load_save_exact (c : Ckpt Vt.Vt) (hg : Good c.vt) (hren : Renderable c.vt)
    (htabs : TabsOk c.vt) (hh : HistoryLaid c.vt) (h : c.vt.pstate = .ground) (h8 : c.vt.u8need = 0)
    (ha : c.vt.u8acc = 0) : load (save c) = some c := by
  rw [load_save c hg hren htabs hh]
  congr 1
  cases c with
  | mk vt cwd labels asked =>
    simp only [Ckpt.mk.injEq, and_true]
    cases vt
    simp_all [Vt.quiesce]

/-- **Junk dimensions are refused, not clamped**, stated at the top level rather than only fixtured.
`cols = 0` is the canonical corrupt value: no live session can hold it, `Good` is false
of it, and a decoder that accepted it would hand `Render.restore` a screen every one of
its theorems is vacuous at. The reader refuses it with its dimensions, before it reads a row
(`load_save_outside`).

The `Ckpt` here is a *forged* one — a `Vt` no `init`/`resize`/`feed` path produces, which
is reachable in this file only because the seal's friend import is. That is the point:
the record on disk is the one input an attacker controls, and `save` of such a state is
byte-for-byte what a hostile file looks like. -/
theorem load_save_none_of_cols_zero (c : Ckpt Vt.Vt) (h : c.vt.cols = 0) :
    load (save c) = none := load_save_outside c (by simp [within, h, clampDim])

/-! ### The byte-array writer

Each accumulator writer appends exactly its list writer's bytes, so `saveBytes` writes
`save`'s record byte for byte and every theorem above holds of its bytes. -/

/-- "Accumulator writer `f` appends exactly the bytes list writer `w` returns." -/
abbrev Appends {α : Type} (f : ByteArray → α → ByteArray) (w : α → List UInt8) : Prop :=
  ∀ (acc : ByteArray) (a : α), (f acc a).data.toList = acc.data.toList ++ w a

theorem natB_appends : Appends natB wNat := by
  intro acc n
  fun_induction natB acc n with
  | case1 acc n h => simp [wNat, h]
  | case2 acc n h ih =>
    rw [ih, wNat.eq_1 n]
    simp [h]

theorem boolB_appends : Appends boolB wBool := by
  intro acc b
  simp [boolB, wBool]

theorem charB_appends : Appends charB wChar := fun acc c => natB_appends acc c.toNat

theorem listB_appends {α : Type} {f : ByteArray → α → ByteArray} {w : α → List UInt8}
    (h : Appends f w) : Appends (listB f) (wList w) := by
  have hfold (l : List α) (acc : ByteArray) :
    (l.foldl f acc).data.toList = acc.data.toList ++ l.flatMap w := by
    induction l generalizing acc with
    | nil => simp
    | cons a l ih => simp [ih, h]
  intro acc l
  simp [listB, wList, hfold, natB_appends]

theorem colorB_appends : Appends colorB wColor := by
  intro acc c
  cases c <;> simp [colorB, wColor]

theorem penTailB_appends (acc : ByteArray) (strike conceal double : Bool) :
    (penTailB acc strike conceal double).data.toList =
      acc.data.toList ++ wPenTail strike conceal double := by
  cases strike <;> cases conceal <;> cases double <;> simp [penTailB, wPenTail, boolB_appends]

theorem penB_appends : Appends penB wPen := by
  intro acc p
  simp [penB, wPen, colorB_appends, boolB_appends, penTailB_appends]

theorem cellB_appends : Appends cellB wCell := by
  intro acc c
  simp [cellB, wCell, penB_appends, natB_appends, listB_appends charB_appends, charB_appends]

theorem rleB_appends {α : Type} [DecidableEq α] {f : ByteArray → α → ByteArray} {w : α → List UInt8}
    (h : Appends f w) : Appends (rleB f) (wRLE w) := by
  intro acc l
  apply listB_appends
  intro acc pair
  obtain ⟨n, a⟩ := pair
  simp [h, natB_appends, wPair]

theorem rowB_appends : Appends rowB wRow := fun acc r => rleB_appends cellB_appends acc r.toList

/-- **The byte-array writer is `save`**: the same record, byte for byte. -/
theorem saveBytes_eq (c : Ckpt Vt.Vt) : saveBytes c = ⟨(save c).toArray⟩ := by
  have h : (saveBytes c).data.toList = save c := by
    unfold saveBytes save wVt wRing wAlt
    dsimp only
    generalize keptOf c.vt = kept
    cases c.vt.altGrid with
    | none =>
      cases kept with
      | none => simp [listB_appends rowB_appends, wOpt, wKept]
      | some screen =>
        obtain ⟨g', sv'⟩ := screen
        simp [listB_appends rowB_appends, wOpt, wKept]
    | some screen =>
      obtain ⟨g, sv⟩ := screen
      cases kept with
      | none => simp [listB_appends rowB_appends, wOpt, wKept]
      | some screen =>
        obtain ⟨g', sv'⟩ := screen
        simp [listB_appends rowB_appends, wOpt, wKept]
  apply ByteArray.ext
  simp [← Array.toList_inj, h]

/-! ### The byte-array reader

Each position reader returns what its list reader returns on the bytes from that position,
with the unread suffix given as the position where it starts. So `loadBytes` reads exactly
what `load` reads, and every theorem above holds of the runtime decoder. -/

theorem drop_lt {b : ByteArray} {i : Nat} (h : i < b.size) :
    b.data.toList.drop i = b[i] :: b.data.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (i := i) (by simpa using h)]
  rfl

theorem drop_ge {b : ByteArray} {i : Nat} (h : ¬i < b.size) : b.data.toList.drop i = [] :=
  List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt h)

/-- "Position reader `rb` returns what list reader `r` returns on the bytes from that position,
leaving the bytes from the returned position unread." -/
abbrev Mirrors {α : Type} (rb : RB α) (r : R α) : Prop :=
  ∀ (b : ByteArray) (i : Nat),
    (rb b i).map (fun p => (p.1, b.data.toList.drop p.2)) = r (b.data.toList.drop i)

theorem rNatLongB_mirrors : Mirrors rNatLongB rNat := by
  intro b i
  fun_induction rNatLongB b i with
  | case1 i h hb => simp [drop_lt h, rNat, hb]
  | case2 i h hb hnone ih =>
    rw [hnone] at ih
    simp only [drop_lt h, rNat, ite_eq_right hb, ← ih, Option.map_none]
  | case3 i h hb hi j hsome ih =>
    rw [hsome] at ih
    simp only [drop_lt h, rNat, ite_eq_right hb, ← ih, Option.map_some]
  | case4 i h => simp [drop_ge h, rNat]

/-- The inlined entry is the general reader. -/
theorem rNatB_eq (b : ByteArray) (i : Nat) : rNatB b i = rNatLongB b i := by
  rw [rNatLongB]
  rfl

theorem rNatB_mirrors : Mirrors rNatB rNat := fun b i => by
  rw [rNatB_eq]
  exact rNatLongB_mirrors b i

theorem rBoolB_mirrors : Mirrors rBoolB rBool := by
  intro b i
  by_cases h : i < b.size
  · simp [rBoolB, h, drop_lt h, rBool]
  · simp [rBoolB, h, drop_ge h, rBool]

theorem rCharB_mirrors : Mirrors rCharB rChar := by
  intro b i
  simp only [rCharB, rChar, Option.bind_eq_bind, ← rNatB_mirrors, Option.bind_map, Option.map_bind,
    Function.comp_def]
  congr 1
  funext p
  split <;> rfl

theorem rListAuxB_mirrors {α : Type} {rb : RB α} {r : R α} (h : Mirrors rb r) (n : Nat) :
    Mirrors (rListAuxB rb n) (rListAux r n) := by
  induction n with
  | zero =>
    intro b i; rfl
  | succ k ih =>
    intro b i
    simp only [rListAuxB, rListAux, Option.bind_eq_bind, ← h, ← ih, Option.bind_map,
      Option.map_bind, Function.comp_def, Option.map_some]

theorem rListB_mirrors {α : Type} {rb : RB α} {r : R α} (h : Mirrors rb r) (maxCount : Option Nat) :
    Mirrors (fun b i => rListB rb b i maxCount) (fun l => rList r l maxCount) := by
  intro b i
  simp only [rListB, rList, Option.bind_eq_bind, ← rNatB_mirrors, Option.bind_map, Option.map_bind,
    Function.comp_def]
  congr 1
  funext p
  split
  · exact rListAuxB_mirrors h p.1 b p.2
  · rfl

theorem rStrB_mirrors : Mirrors rStrB rStr := by
  intro b i
  simp only [rStrB, rStr, Option.bind_eq_bind, ← rListB_mirrors rCharB_mirrors none,
    Option.bind_map, Option.map_bind, Function.comp_def, Option.map_some]

theorem rPairB_mirrors {α β : Type} {ra : RB α} {ra' : R α} {rb : RB β} {rb' : R β}
    (ha : Mirrors ra ra') (hb : Mirrors rb rb') : Mirrors (rPairB ra rb) (rPair ra' rb') := by
  intro b i
  simp only [rPairB, rPair, Option.bind_eq_bind, ← ha, ← hb, Option.bind_map, Option.map_bind,
    Function.comp_def, Option.map_some]

theorem rOptB_mirrors {α : Type} {rb : RB α} {r : R α} (h : Mirrors rb r) :
    Mirrors (rOptB rb) (rOpt r) := by
  intro b i
  by_cases hi : i < b.size
  · rw [drop_lt hi]
    by_cases h0 : b[i] = 0
    · simp [rOptB, hi, h0, rOpt]
    · by_cases h1 : b[i] = 1
      · simp [rOptB, hi, h1, rOpt, ← h, Option.bind_map, Function.comp_def]
      · simp [rOptB, hi, h0, h1, rOpt]
  · simp [rOptB, hi, drop_ge hi, rOpt]

theorem rColorB_mirrors : Mirrors rColorB rColor := by
  intro b i
  by_cases hi : i < b.size
  · rw [drop_lt hi]
    by_cases h0 : b[i] = 0
    · simp [rColorB, hi, h0, rColor]
    by_cases h1 : b[i] = 1
    · by_cases hj : i + 1 < b.size
      · simp [rColorB, hi, h1, hj, drop_lt hj, rColor]
      · simp [rColorB, hi, h1, hj, drop_ge hj, rColor]
    by_cases h2 : b[i] = 2
    · by_cases hl : i + 3 < b.size
      · simp [rColorB, hi, h2, hl, drop_lt (show i + 1 < b.size by omega),
          drop_lt (show i + 2 < b.size by omega), drop_lt hl, rColor]
      · by_cases hj : i + 1 < b.size
        · by_cases hk : i + 2 < b.size
          · simp [rColorB, hi, h2, hl, drop_lt hj, drop_lt hk, drop_ge hl, rColor]
          · simp [rColorB, hi, h2, hl, drop_lt hj, drop_ge hk, rColor]
        · simp [rColorB, hi, h2, hl, drop_ge hj, rColor]
    simp [rColorB, hi, h0, h1, h2, rColor]
  · simp [rColorB, hi, drop_ge hi, rColor]

theorem rPenTailB_mirrors : Mirrors rPenTailB rPenTail := by
  intro b i
  by_cases h : i < b.size
  · rw [drop_lt h]
    by_cases hc : (b[i] &&& 2 != 0) = true
    · by_cases h1 : i + 1 < b.size
      · simp [rPenTailB, rPenTail, h, h1, hc, drop_lt h1]
      · simp [rPenTailB, rPenTail, h, h1, hc, drop_ge h1]
    · simp [rPenTailB, rPenTail, h, hc]
  · simp [rPenTailB, rPenTail, h, drop_ge h]

theorem rPenB_mirrors : Mirrors rPenB rPen := by
  intro b i
  simp only [rPenB, rPen, Option.bind_eq_bind, ← rColorB_mirrors, ← rBoolB_mirrors,
    ← rPenTailB_mirrors, Option.bind_map, Option.map_bind, Function.comp_def, Option.map_some]

theorem rCellB_mirrors : Mirrors rCellB rCell := by
  intro b i
  simp only [rCellB, rCell, Option.bind_eq_bind, ← rCharB_mirrors,
    ← rListB_mirrors rCharB_mirrors (some 8), ← rNatB_mirrors, ← rPenB_mirrors, Option.bind_map,
    Option.map_bind, Function.comp_def, Option.map_ite]

theorem pushRun_toList {α : Type} (acc : Array α) (a : α) (n : Nat) :
    (pushRun acc a n).toList = acc.toList ++ List.replicate n a := by
  induction n generalizing acc with
  | zero => simp [pushRun]
  | succ n ih => simp [pushRun, ih, List.replicate_succ]

theorem expandB_toList {α : Type} (acc : Array α) (groups : List (Nat × α)) :
    (expandB acc groups).toList = acc.toList ++ expand groups := by
  induction groups generalizing acc with
  | nil => simp [expandB, expand]
  | cons g groups ih =>
    obtain ⟨n, a⟩ := g
    simp [expandB, expand, ih, pushRun_toList]

theorem foldl_total {α : Type} (groups : List (Nat × α)) (k : Nat) :
    groups.foldl (fun n g => n + g.1) k = k + (groups.map Prod.fst).sum := by
  induction groups generalizing k with
  | nil => simp
  | cons g groups ih => simp [ih, Nat.add_assoc]

/-- `rRLEB` expands into an array the runs `rRLE` expands into a list. -/
theorem rRLEB_mirrors {α : Type} {rb : RB α} {r : R α} (h : Mirrors rb r) (maxLength : Option Nat)
    (b : ByteArray) (i : Nat) :
    (rRLEB rb b i maxLength).map (fun p => (p.1.toList, b.data.toList.drop p.2)) =
      rRLE r (b.data.toList.drop i) maxLength := by
  simp only [rRLEB, rRLE, Option.bind_eq_bind,
    ← rListB_mirrors (rPairB_mirrors rNatB_mirrors h) none, Option.bind_map, Option.map_bind,
    Function.comp_def, foldl_total, Nat.zero_add]
  congr 1
  funext p
  split <;> simp [expandB_toList]

theorem rRowB_mirrors (maxLength : Option Nat) :
    Mirrors (fun b i => rRowB b i maxLength) (fun l => rRow l maxLength) := by
  intro b i
  simp only [rRowB, rRow, Option.bind_eq_bind, ← rRLEB_mirrors rCellB_mirrors, Option.bind_map,
    Function.comp_def, Array.toArray_toList]
  exact Option.map_eq_bind

theorem rWaitB_mirrors (old : Bool) : Mirrors (rWaitB old) (rWait old) := by
  intro b i
  by_cases h : i < b.size
  · rw [drop_lt h]
    cases e : waitOf old b[i] <;> simp [rWaitB, rWait, h, e]
  · simp [rWaitB, rWait, h, drop_ge h]

theorem rCursorB_mirrors (old : Bool) : Mirrors (rCursorB old) (rCursor old) := by
  intro b i
  simp only [rCursorB, rCursor, Option.bind_eq_bind, ← rNatB_mirrors, ← rWaitB_mirrors old,
    Option.bind_map, Option.map_bind, Function.comp_def, Option.map_some]

theorem rEncodingTailB_mirrors : Mirrors rEncodingTailB rEncodingTail := by
  intro b i
  by_cases h : i < b.size
  · rw [drop_lt h]
    by_cases hc : (b[i] &&& 2 != 0) = true
    · by_cases h1 : i + 1 < b.size
      · rw [drop_lt h1]
        cases e : encodingOf (b[i + 1] &&& 7) <;> simp [rEncodingTailB, rEncodingTail, h, h1, hc, e]
      · simp [rEncodingTailB, rEncodingTail, h, h1, hc, drop_ge h1]
    · simp [rEncodingTailB, rEncodingTail, h, hc]
  · simp [rEncodingTailB, rEncodingTail, h, drop_ge h]

theorem rModesB_mirrors (shape : Bool) : Mirrors (rModesB shape) (rModes shape) := by
  intro b i
  cases shape
  · simp only [rModesB, rModes, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
      ← rNatB_mirrors, ← rBoolB_mirrors, ← rEncodingTailB_mirrors, Option.bind_map, Option.map_bind,
      Function.comp_def, Option.map_some]
  · simp only [rModesB, rModes, ↓reduceIte, Option.bind_eq_bind, ← rNatB_mirrors, ← rBoolB_mirrors,
      ← rEncodingTailB_mirrors, Option.bind_map, Option.map_bind, Function.comp_def,
      Option.map_some, apply_dite (Option.map _), Option.map_none]

theorem rOriginTailB_mirrors : Mirrors rOriginTailB rOriginTail := by
  intro b i
  by_cases h : i < b.size
  · rw [drop_lt h]
    by_cases hc : (b[i] &&& 2 != 0) = true
    · by_cases h1 : i + 1 < b.size
      · simp [rOriginTailB, rOriginTail, h, h1, hc, drop_lt h1]
      · simp [rOriginTailB, rOriginTail, h, h1, hc, drop_ge h1]
    · simp [rOriginTailB, rOriginTail, h, hc]
  · simp [rOriginTailB, rOriginTail, h, drop_ge h]

theorem rSavedB_mirrors (old legacy : Bool) : Mirrors (rSavedB old legacy) (rSaved old legacy) := by
  intro b i
  cases legacy <;>
    simp only [rSavedB, rSaved, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
      ← rCursorB_mirrors old, ← rPenB_mirrors, ← rOriginTailB_mirrors, Option.bind_map,
      Option.map_bind, Function.comp_def, Option.map_some]

theorem rRingB_mirrors (maxRows maxLength : Option Nat) :
    Mirrors (fun b i => rRingB b i maxRows maxLength) (fun l => rRing l maxRows maxLength) := by
  intro b i
  simp only [rRingB, rRing, Option.bind_eq_bind, ← rNatB_mirrors,
    ← rListB_mirrors (rRowB_mirrors maxLength), Option.bind_map, Option.map_bind, Function.comp_def,
    Option.map_some]

theorem rAltB_mirrors (old : Bool) (maxCols maxRows : Option Nat) (legacy : Bool) :
    Mirrors (fun b i => rAltB old b i maxCols maxRows legacy)
      (fun l => rAlt old l maxCols maxRows legacy) := by
  intro b i
  apply rOptB_mirrors
  intro b i
  simp only [← rListB_mirrors (rRowB_mirrors maxCols), ← rSavedB_mirrors old legacy,
    Option.bind_eq_bind, Option.bind_map, Option.map_bind, Function.comp_def, Option.map_some]

theorem rEncodingB_mirrors : Mirrors rEncodingB rEncoding := by
  intro b i
  by_cases h : i < b.size
  · rw [drop_lt h]
    cases e : encodingOf b[i] <;> simp [rEncodingB, rEncoding, h, e]
  · simp [rEncodingB, rEncoding, h, drop_ge h]

theorem rSlotsB_mirrors : Mirrors rSlotsB rSlots := by
  intro b i
  simp only [rSlotsB, rSlots, Option.bind_eq_bind, ← rNatB_mirrors, ← rBoolB_mirrors,
    ← rEncodingB_mirrors, Option.bind_map, Option.map_bind, Function.comp_def, Option.map_some]

theorem rBellTailB_mirrors : Mirrors rBellTailB rBellTail := by
  intro b i
  by_cases h : i < b.size
  · rw [drop_lt h]
    by_cases hc : (b[i] &&& 2 != 0) = true <;> by_cases hs : (b[i] &&& 4 != 0) = true <;>
      simp only [rBellTailB, rBellTail, h, hc, hs, dite_true, ite_true, Bool.false_eq_true,
        ite_false, Option.bind_eq_bind, ← rCharB_mirrors, ← rSlotsB_mirrors, Option.bind_map,
        Option.map_bind, Option.map_map, Function.comp_def, Option.map_some, Option.bind_some]
  · simp [rBellTailB, rBellTail, h, drop_ge h]

theorem rKeptB_mirrors (old follows : Bool) (maxCols maxRows : Option Nat) :
    Mirrors (fun b i => rKeptB old follows b i maxCols maxRows)
      (fun l => rKept old follows l maxCols maxRows) := by
  intro b i
  cases follows with
  | false => rfl
  | true =>
    simp only [rKeptB, rKept, ↓reduceIte, ← rListB_mirrors (rRowB_mirrors maxCols),
      ← rSavedB_mirrors old false, Option.bind_eq_bind, Option.bind_map, Option.map_bind,
      Function.comp_def, Option.map_some]

theorem rEndB_mirrors : Mirrors rEndB rEnd := by
  intro b i
  by_cases h : i < b.size
  · rw [drop_lt h]
    cases e : endNamed b[i] <;> simp [rEndB, rEnd, h, e]
  · simp [rEndB, rEnd, h, drop_ge h]

theorem rEndsB_mirrors (follows : Bool) :
    Mirrors (fun b i => rEndsB follows b i) (fun l => rEnds follows l) := by
  intro b i
  cases follows with
  | false => rfl
  | true =>
    simp only [rEndsB, rEnds, ↓reduceIte, ← rListB_mirrors rEndB_mirrors none, Option.bind_eq_bind,
      Option.bind_map, Option.map_bind, Function.comp_def, Option.map_some]

theorem rCountsB_mirrors (version : Nat) : Mirrors (rCountsB version) (rCounts version) := by
  intro b i
  by_cases old : version < 12
  · simp only [rCountsB, rCounts, old, ↓reduceIte, Option.map_some]
  · simp only [rCountsB, rCounts, old, ↓reduceIte, Option.bind_eq_bind, ← rNatB_mirrors,
      Option.bind_map, Option.map_bind, Function.comp_def, Option.map_some]

theorem rAskedB_mirrors : Mirrors rAskedB rAsked := by
  intro b i
  have h := rOptB_mirrors rNatB_mirrors b i
  unfold rAskedB rAsked
  rw [← h]
  cases rOptB rNatB b i with
  | none => rfl
  | some p =>
    obtain ⟨o, j⟩ := p
    cases o with
    | none => rfl
    | some
      n =>
      simp only [Option.map_some, List.length_drop, Array.length_toList, ByteArray.size_data]
      split <;> rfl

theorem rAskedOfB_mirrors (version : Nat) : Mirrors (rAskedOfB version) (rAskedOf version) := by
  intro b i
  by_cases old : version < 13
  · simp only [rAskedOfB, rAskedOf, old, ↓reduceIte, Option.map_some]
  · simp only [rAskedOfB, rAskedOf, old, ↓reduceIte]
    exact rAskedB_mirrors b i

theorem rVtB_mirrors (version pushed taken erased : Nat) :
    Mirrors (rVtB version pushed taken erased) (rVt version pushed taken erased) := by
  intro b i
  simp only [rVtB, rVt, Option.bind_eq_bind, ← rNatB_mirrors, Option.bind_map, Option.map_bind,
    Function.comp_def]
  congr 1
  funext c
  congr 1
  funext r
  split
  · rfl
  · simp only [← rListB_mirrors (rRowB_mirrors (some c.1)), ← rCursorB_mirrors (version < 11),
      ← rPenB_mirrors, ← rModesB_mirrors (2 < version), ← rNatB_mirrors,
      ← rListB_mirrors rBoolB_mirrors, ← rRingB_mirrors,
      ← rAltB_mirrors (version < 11) _ _ (version == 1),
      ← rSavedB_mirrors (version < 11) (version == 1), ← rStrB_mirrors, ← rBoolB_mirrors,
      ← rBellTailB_mirrors, ← rKeptB_mirrors (version < 11), ← rEndsB_mirrors, Option.bind_map,
      Option.map_bind, Function.comp_def, Option.map_some]

theorem prefixB_mirrors (p : List UInt8) (b : ByteArray) (i : Nat) :
    (prefixB p b i).map (b.data.toList.drop ·) = p.isPrefixOf? (b.data.toList.drop i) := by
  induction p generalizing i with
  | nil => rfl
  | cons x p ih =>
    by_cases h : i < b.size
    · rw [drop_lt h]
      by_cases hx : x = b[i] <;> simp [prefixB, h, hx, List.isPrefixOf?, ih]
    · simp [prefixB, h, drop_ge h, List.isPrefixOf?]

/-- The tag check on a byte array is `stripMagic` on its bytes, with the rest given as the
position where it starts. -/
theorem stripMagicB_mirrors (b : ByteArray) :
    (stripMagicB b).map (fun p => (p.1, b.data.toList.drop p.2)) = stripMagic b.data.toList := by
  have hp := prefixB_mirrors magic b 0
  have h12 := prefixB_mirrors magicV12 b 0
  have h11 := prefixB_mirrors magicV11 b 0
  have h10 := prefixB_mirrors magicV10 b 0
  have h9 := prefixB_mirrors magicV9 b 0
  have h8 := prefixB_mirrors magicV8 b 0
  have h7 := prefixB_mirrors magicV7 b 0
  have h6 := prefixB_mirrors magicV6 b 0
  have h5 := prefixB_mirrors magicV5 b 0
  have h4 := prefixB_mirrors magicV4 b 0
  have h3 := prefixB_mirrors magicV3 b 0
  have h2 := prefixB_mirrors magicV2 b 0
  have hl := prefixB_mirrors legacyMagic b 0
  rw [List.drop_zero] at hp h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 hl
  unfold stripMagicB stripMagic
  rw [← hp, ← h12, ← h11, ← h10, ← h9, ← h8, ← h7, ← h6, ← h5, ← h4, ← h3, ← h2, ← hl]
  cases prefixB magic b 0
  case some => rfl
  cases prefixB magicV12 b 0
  case some => rfl
  cases prefixB magicV11 b 0
  case some => rfl
  cases prefixB magicV10 b 0
  case some => rfl
  cases prefixB magicV9 b 0
  case some => rfl
  cases prefixB magicV8 b 0
  case some => rfl
  cases prefixB magicV7 b 0
  case some => rfl
  cases prefixB magicV6 b 0
  case some => rfl
  cases prefixB magicV5 b 0
  case some => rfl
  cases prefixB magicV4 b 0
  case some => rfl
  cases prefixB magicV3 b 0
  case some => rfl
  cases prefixB magicV2 b 0
  case some => rfl
  cases prefixB legacyMagic b 0 <;> rfl

/-- **The runtime decoder is `load`**: on any byte array, `loadBytes` returns what `load`
returns on the array's bytes, so `load_good`, `load_live`, `load_save_live` and every other
theorem about `load` holds of what the runtime decodes. -/
theorem loadBytes_eq (b : ByteArray) : loadBytes b = load b.data.toList := by
  simp only [loadBytes, load, ← stripMagicB_mirrors, Option.bind_eq_bind, Option.bind_map,
    Function.comp_def, ← rAskedOfB_mirrors, ← rCountsB_mirrors, ← rVtB_mirrors, ← rStrB_mirrors,
    ← rListB_mirrors (rPairB_mirrors rStrB_mirrors rStrB_mirrors), List.isEmpty_iff,
    List.drop_eq_nil_iff, Array.length_toList, ByteArray.size_data]

/-! ### What the runtime calls

The runtime writes with `saveBytes` and reads with `loadBytes`; `saveBytes_eq` and
`loadBytes_eq` carry `load_save_live`, `load_save_fit`, `load_save_outside`, `load_resave` and
`load_live` over to them below. The headline `formats_round_trip` (Challenge.lean, part 4) rests
on `loadBytes_saveBytes_within`, `loadBytes_resave`, `loadBytes_decodable` and
`loadBytes_older_uncounted`, and
`Session.liveReachableVt_resumeVt` rests on `loadBytes_live`. -/

/-- What `saveBytes` writes of a live state, `loadBytes` reads back with its parser quiesced. -/
theorem loadBytes_saveBytes_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    loadBytes (saveBytes c) = some { c with vt := c.vt.quiesce } := by
  rw [loadBytes_eq, saveBytes_eq]
  exact load_save_live c h

/-- What `saveBytes` writes of a terminal the store keeps whose fit a session can hold,
`loadBytes` reads back as that fit with its parser quiesced. -/
theorem loadBytes_saveBytes_fit (c : Ckpt Vt.Vt) (hw : within c.vt = true)
    (h : LiveReachableVt c.vt.fit) :
    loadBytes (saveBytes c) = some { c with vt := c.vt.fit.quiesce } := by
  rw [loadBytes_eq, saveBytes_eq]
  exact load_save_fit c hw h

/-- What `saveBytes` writes of a terminal the store does not keep, `loadBytes` reads as
nothing. -/
theorem loadBytes_saveBytes_outside (c : Ckpt Vt.Vt) (hw : within c.vt = false) :
    loadBytes (saveBytes c) = none := by
  rw [loadBytes_eq, saveBytes_eq]
  exact load_save_outside c hw

/-- **What the store keeps of a checkpoint**: of a terminal it keeps whose fit a session can
hold, that fit with its parser quiesced, and of one it does not keep, nothing. -/
theorem loadBytes_saveBytes_within (c : Ckpt Vt.Vt) :
    (within c.vt = true →
        LiveReachableVt c.vt.fit →
        loadBytes (saveBytes c) = some { c with vt := c.vt.fit.quiesce }) ∧
      (within c.vt = false → loadBytes (saveBytes c) = none) :=
  ⟨loadBytes_saveBytes_fit c, loadBytes_saveBytes_outside c⟩

/-- **Every record of an older format that loads holds a terminal with no counts**: a record under
the header of a format before version 12 loads, when it loads, to a terminal with none. -/
theorem loadBytes_older_uncounted {v : Nat} (hv : v ∈ formats) (old : v < 12) (rest : List UInt8)
    {c : Ckpt Vt.Vt} (h : loadBytes ⟨(header v ++ rest).toArray⟩ = some c) :
    c.vt.pushes = 0 ∧ c.vt.takes = 0 ∧ c.vt.erases = 0 := by
  rw [loadBytes_eq] at h
  simp only at h
  obtain ⟨one, -⟩ := List.mem_range'_1.mp hv
  have hs : stripMagic (header v ++ rest) = some (v, rest) := by
    have :
      v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact load_older_uncounted old hs h

/-- **Every record of an older format that loads holds a checkpoint no daemon dated**: a record
under the header of a format before version 13 loads, when it loads, undated. -/
theorem loadBytes_older_undated {v : Nat} (hv : v ∈ formats) (old : v < version) (rest : List UInt8)
    {c : Ckpt Vt.Vt} (h : loadBytes ⟨(header v ++ rest).toArray⟩ = some c) : c.asked = none := by
  rw [loadBytes_eq] at h
  simp only at h
  have old' : v < 13 := old
  obtain ⟨one, -⟩ := List.mem_range'_1.mp hv
  have other : magic.isPrefixOf? (header v ++ rest) = none := by
    have :
      v = 1 ∨
        v = 2 ∨
        v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact load_undated h other

/-- The time a checkpoint's record holds, below `2 ^ 64`, its first `askedSpan` bytes say. -/
theorem askedOf_saveBytes (c : Ckpt Vt.Vt) (bound : c.asked.all (· < 2 ^ 64) = true) :
    askedOf ((saveBytes c).data.toList.take askedSpan) = c.asked := by
  rw [saveBytes_eq]
  exact askedOf_save c bound

/-- The time the checkpoint a file loads as holds, below `2 ^ 64`, its first `askedSpan` bytes
say. -/
theorem askedOf_loadBytes {b : ByteArray} {c : Ckpt Vt.Vt} (h : loadBytes b = some c)
    (bound : c.asked.all (· < 2 ^ 64) = true) : askedOf (b.data.toList.take askedSpan) = c.asked :=
  askedOf_load (by rwa [loadBytes_eq] at h) bound

/-- A cell's fields as a record holds them, read with no cell rule. -/
def rawCell : R Cell := fun l => do
  let (base, l) ← rChar l
  let (marks, l) ← rList rChar l
  let (width, l) ← rNat l
  let (pen, l) ← rPen l
  some ({ base, marks, width, pen }, l)

/-- A row's cells as a record holds them, read with no cell rule. -/
def rawRow : R Row := fun l => do
  let (cs, l) ← rRLE rawCell l
  some (cs.toArray, l)

/-- A cell reads back with no cell rule. -/
theorem rt_rawCell : RT wCell rawCell := by
  intro c rest
  unfold wCell rawCell
  simp only [List.append_assoc, rt_char, rt_list rt_char, rt_nat, rt_pen, Option.bind_eq_bind,
    Option.bind_some]

/-- A row reads back with no cell rule. -/
theorem rt_rawRow : RT wRow rawRow := by
  intro r rest
  unfold wRow rawRow
  simp only [rt_rle rt_rawCell, Option.bind_eq_bind, Option.bind_some]

/-- The rows of a record's screen, read from its bytes past its tag, its time, its history's counts
and its dimensions with no door and no cell rule: what `save` wrote of them (`rawRows_save`), whatever
the reader makes of them. -/
def rawRows (l : List UInt8) : Option (List Row) := do
  let (version, l) ← stripMagic l
  let (_, l) ← rAskedOf version l
  let (_, l) ← rCounts version l
  let (_, l) ← rNat l
  let (_, l) ← rNat l
  let (rows, _) ← rList rawRow l
  pure rows

/-- A record's bytes hold the rows of its screen as they were given. -/
theorem rawRows_save (c : Ckpt Vt.Vt) : rawRows (save c) = some c.vt.grid.toList := by
  unfold rawRows save wVt
  simp only [List.append_assoc]
  rw [stripMagic_magic]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_thirteen, rt_asked, rCounts_thirteen,
    rt_counts, rt_nat, rt_list rt_rawRow]
  rfl

/-- **A record keeps the cells it was given**: two checkpoints whose screens hold other cells have
other records, though the door may read them as one terminal. -/
theorem saveBytes_ne_of_grid {c d : Ckpt Vt.Vt} (h : c.vt.grid ≠ d.vt.grid) :
    (saveBytes c).data ≠ (saveBytes d).data := by
  intro same
  apply h
  have rows := congrArg (fun a : Array UInt8 => rawRows a.toList) same
  simp only [saveBytes_eq, List.toList_toArray, rawRows_save, Option.some.injEq] at rows
  exact Array.toList_inj.mp rows

/-- Today's record past its tag: when its daemon asked for it, the history's counts, the terminal,
the directory and the fields. -/
theorem save_drop (c : Ckpt Vt.Vt) :
    (save c).drop 5 =
      wAsked c.asked ++
        (wCounts c.vt ++ (wVt c.vt ++ (wStr c.cwd ++ wList (wPair wStr wStr) c.fields))) := by
  rw [save, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  exact List.drop_left' rfl

/-- Today's record of an undated checkpoint past its tag and its time: the history's counts, the
terminal, the directory and the fields, the layout of format 12 past its tag. -/
theorem save_drop_undated (c : Ckpt Vt.Vt) (undated : c.asked = none) :
    (save c).drop 6 =
      wCounts c.vt ++ (wVt c.vt ++ (wStr c.cwd ++ wList (wPair wStr wStr) c.fields)) := by
  rw [show 6 = 5 + 1 from rfl, ← List.drop_drop, save_drop, undated]
  rfl

/-- Today's record of an undated checkpoint of a terminal with no counts past its tag, its time and
those counts: the terminal, the directory and the fields, the layout of format 11. -/
theorem save_drop_uncounted (c : Ckpt Vt.Vt) (undated : c.asked = none) (hp : c.vt.pushes = 0)
    (ht : c.vt.takes = 0) (he : c.vt.erases = 0) :
    (save c).drop 9 = wVt c.vt ++ (wStr c.cwd ++ wList (wPair wStr wStr) c.fields) := by
  rw [show 9 = 6 + 3 from rfl, ← List.drop_drop, save_drop_undated c undated, wCounts_zero hp ht he]
  exact List.drop_left' rfl

/-- **A record of format 12 reads as today's does**: its format's header, then the layout of
today's record of an undated checkpoint past its time, loads as that record. -/
theorem loadBytes_twelve (c : Ckpt Vt.Vt) (old : ByteArray) (undated : c.asked = none)
    (tagged : old.data.toList = header 12 ++ (saveBytes c).data.toList.drop 6) :
    loadBytes old = loadBytes (saveBytes c) := by
  rw [loadBytes_eq, loadBytes_eq, tagged, saveBytes_eq]
  dsimp only
  rw [save_drop_undated c undated, show header 12 = magicV12 from rfl, ← load_saveV12 c undated]
  simp only [saveV12, List.append_assoc]

/-- Labels with the key `k` dropped hold the same value under any other key. -/
theorem lookup_filter_other (l : List (String × String)) {k k' : String} (h : k' ≠ k) :
    (l.filter (·.1 != k)).lookup k' = l.lookup k' := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    obtain ⟨key, value⟩ := kv
    by_cases same : key = k
    · subst same
      have other : (k' == key) = false := beq_eq_false_iff_ne.mpr h
      simp [List.filter, List.lookup_cons, other, ih]
    · have kept : (key != k) = true := bne_iff_ne.mpr same
      simp only [List.filter, kept, List.lookup_cons, ih]

/-- A format 3 record `loadBytes` reads as `load_saveV3_live` says: the state with no counts, its
parser quiesced, with its labels as they meant then. -/
theorem loadBytes_saveV3_live (c : Ckpt Vt.Vt) (h : LiveReachableVt c.vt) :
    loadBytes ⟨(saveV3 c).toArray⟩ =
      some
        { c with
          vt := (uncounted c.vt).quiesce, fields := readFields 3 c.fields, asked := none } := by
  rw [loadBytes_eq]
  exact load_saveV3_live c h

/-- A file `loadBytes` accepts saves and loads again exactly. -/
theorem loadBytes_resave {b : ByteArray} {c : Ckpt Vt.Vt} (h : loadBytes b = some c) :
    loadBytes (saveBytes c) = some c := by
  rw [loadBytes_eq, saveBytes_eq]
  exact load_resave (by rwa [loadBytes_eq] at h)

/-- **Every file `loadBytes` accepts holds a terminal the decoder's door admits**: D10's bridge
from `Decoded loadBytes` to `Vt.Decodable`, which `formats_round_trip` states. -/
theorem loadBytes_decodable {b : ByteArray} {c : Ckpt Vt.Vt} (h : loadBytes b = some c) :
    c.vt.Decodable := (load_decodable (by rwa [loadBytes_eq] at h)).1

/-- Every file `loadBytes` accepts holds a state a live session can hold. -/
theorem loadBytes_live {b : ByteArray} {c : Ckpt Vt.Vt} (h : loadBytes b = some c) :
    LiveReachableVt c.vt := .ofDecoded (loadBytes_decodable h)

/-- A terminal a session can hold, where the decoder's door admits what `loadBytes` returns, is
one where it admits every decodable state: the premise of the headlines `formats_round_trip`
took the place of, from the one the component theorems take. -/
theorem live_of_decoded {v : Vt.Vt}
    (h : Live Vt.init Vt.feed Vt.resize Vt.quiesce (Decoded loadBytes) v) : LiveReachableVt v :=
  Session.live_mono (fun _ ⟨_, _, loaded, same⟩ => same ▸ loadBytes_live loaded) h

/-- Every decodable terminal is one `loadBytes` returns: the terminal of its own saved
checkpoint, since the decoder's door leaves no partial parser state to forget. -/
theorem decoded_of_decodable {v : Vt.Vt} (h : v.Decodable) : Decoded loadBytes v := by
  have quiet : v.quiesce = v := quiesce_of_ofDecoded h
  exact
    ⟨saveBytes ⟨v, "", [], none⟩, ⟨v, "", [], none⟩, by
      rw [loadBytes_saveBytes_live ⟨v, "", [], none⟩ (.ofDecoded h), quiet], rfl⟩

/-- The terminals a session can hold are the same whether the decoder's door admits what
`loadBytes` returns or every decodable state. -/
theorem live_decoded_iff {v : Vt.Vt} :
    Live Vt.init Vt.feed Vt.resize Vt.quiesce (Decoded loadBytes) v ↔ LiveReachableVt v :=
  ⟨live_of_decoded, Session.live_mono fun _ h => .ofDecoded (decoded_of_decodable h)⟩

/-- Today's record is its tag, then the rest of it. -/
theorem save_split (c : Ckpt Vt.Vt) : save c = magic ++ (save c).drop 5 := by
  rw [save_drop]
  simp only [save, List.append_assoc]

/-- Today's record of a checkpoint with its tag's version byte made 13, the format it names, is
that record. -/
theorem saveBytes_retag (c : Ckpt Vt.Vt) : (saveBytes c).set! 4 13 = saveBytes c := by
  rw [saveBytes_eq]
  show (⟨((save c).toArray).set! 4 13⟩ : ByteArray) = _
  simp only [Array.set!_eq_setIfInBounds, List.setIfInBounds_toArray]
  rfl

/-- Today's record of a checkpoint past its tag under the header of a format, with the tag's version
byte made 13, is today's record of it. -/
theorem header_retag (v : Nat) (c : Ckpt Vt.Vt) :
    (⟨(header v ++ (saveBytes c).data.toList.drop 5).toArray⟩ : ByteArray).set! 4 13 =
      saveBytes c := by
  rw [saveBytes_eq]
  show (⟨((header v ++ (save c).drop 5).toArray).set! 4 13⟩ : ByteArray) = _
  conv =>
    rhs; rw [save_split]
  simp only [Array.set!_eq_setIfInBounds, List.setIfInBounds_toArray]
  rfl

/-- The fields a record of format `version` reads as are its labels as they meant then. -/
theorem readFields_labelsOf (version : Nat) (labels : List (String × String)) :
    readFields version labels = labelsOf version labels := by
  have described := lookup_filter_other labels (k := "started_by") (k' := "description") (by simp)
  have window :=
    lookup_filter_other labels (k := "started_by") (k' := "tmux.window-title") (by simp)
  have imported :
    importDescription (labels.filter (·.1 != "started_by")) = importDescription labels := by
    simp only [importDescription, window]
  simp only [readFields, labelsOf, described, imported]
  by_cases five : version < 5
  · by_cases four : version < 4
    · simp only [five, four, decide_true, Bool.true_and, true_and, ite_true,
        Option.isNone_iff_eq_none]
    · simp [five, four]
  · have four : ¬version < 4 := by omega
    simp [five, four]

/-- A record whose tag names `version`, a format before 12, and whose terminal reads as that of an
undated record of format 13 with no counts past its tag, its time and its counts, reads as that
record with its labels as they meant then (`labelsOf`). -/
theorem load_relabel {l l' rest rest' : List UInt8} {version : Nat} (older : version < 12)
    (strip : stripMagic l = some (version, rest))
    (strip' : stripMagic l' = some (13, [0, 0, 0, 0] ++ rest'))
    (same : rVt version 0 0 0 rest = rVt 12 0 0 0 rest') :
    load l = (load l').map fun d => { d with fields := labelsOf version d.fields } := by
  unfold load
  rw [strip, strip']
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_old version (by omega),
    rAskedOf_thirteen, List.cons_append, List.nil_append, rAsked_undated, rCounts_old version older,
    rCounts_thirteen, rVt_thirteen, same]
  rw [show (0 :: 0 :: 0 :: rest' : List UInt8) = [0, 0, 0] ++ rest' from rfl, rCounts_zero]
  simp only [Option.bind_some]
  cases rVt 12 0 0 0 rest' with
  | none => rfl
  | some p =>
    obtain ⟨vt, r1⟩ := p
    simp only [Option.bind_some]
    cases rStr r1 with
    | none => rfl
    | some q =>
      obtain ⟨cwd, r2⟩ := q
      simp only [Option.bind_some]
      cases rList (rPair rStr rStr) r2 with
      | none => rfl
      | some r =>
        obtain ⟨labels, r3⟩ := r
        cases r3 <;> simp [readFields_labelsOf, labelsOf]

/-- Today's record's tag names format 13. -/
theorem stripMagic_save (c : Ckpt Vt.Vt) : stripMagic (save c) = some (13, (save c).drop 5) := by
  have strip := stripMagic_magic ((save c).drop 5)
  rwa [← save_split] at strip

/-- Today's record of an undated checkpoint of a terminal with no counts: its tag names format 13,
its time is a tag of 0, and its counts are three bytes of 0. -/
theorem stripMagic_save_uncounted (c : Ckpt Vt.Vt) (undated : c.asked = none) (hp : c.vt.pushes = 0)
    (ht : c.vt.takes = 0) (he : c.vt.erases = 0) :
    stripMagic (save c) = some (13, [0, 0, 0, 0] ++ (save c).drop 9) := by
  rw [stripMagic_save, save_drop, save_drop_uncounted c undated hp ht he, wCounts_zero hp ht he,
    undated]
  rfl

/-- Today's record begins with today's tag. -/
theorem saveBytes_tag (c : Ckpt Vt.Vt) : (saveBytes c).data.toList.take 5 = magic := by
  rw [saveBytes_eq]
  exact save_tag c

/-- The tag of a format from 3 to 11 strips to that format. -/
theorem stripMagic_header {v : Nat} (hv : v ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11]) (p : List UInt8) :
    stripMagic (header v ++ p) = some (v, p) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The tag of format 1 or 2 strips to that format. -/
theorem stripMagic_early {v : Nat} (hv : v ∈ [1, 2]) (p : List UInt8) :
    stripMagic (header v ++ p) = some (v, p) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> rfl

/-- **A record of format 3 to 11 reads as today's does**: its format's header, then the layout of
today's record of an undated checkpoint with no counts past its time and its counts, loads as that
record, with its labels as they meant then (`labelsOf`). -/
theorem loadBytes_retagged {v : Nat} (hv : v ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11]) (c : Ckpt Vt.Vt)
    (undated : c.asked = none) (hp : c.vt.pushes = 0) (ht : c.vt.takes = 0) (he : c.vt.erases = 0)
    (old : ByteArray) (tagged : old.data.toList = header v ++ (saveBytes c).data.toList.drop 9) :
    loadBytes old =
      (loadBytes (saveBytes c)).map fun d => { d with fields := labelsOf v d.fields } := by
  rw [loadBytes_eq, loadBytes_eq, tagged, saveBytes_eq]
  dsimp only
  have older : v < 12 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine
    load_relabel older (stripMagic_header hv ((save c).drop 9))
      (stripMagic_save_uncounted c undated hp ht he) ?_
  rw [save_drop_uncounted c undated hp ht he, rVt_twelve]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [rVt_eleven] <;> rfl

theorem map_pair (o : Option Vt) (f : Vt → Vt) (rest : List UInt8) :
    (o.map f).map (fun w => (w, rest)) = (o.map fun w => (w, rest)).map fun p => (f p.1, p.2) := by
  cases o <;> rfl

/-- A terminal's record of another title reads as the record does, with that title as the door
cuts one (`Vt.titleFit`). -/
theorem rVt_retitle (v : Vt) (t : String) (rest : List UInt8) :
    rVt 4 v.pushed v.taken v.erased (wVt { v with title := t } ++ rest) =
      (rVt 4 v.pushed v.taken v.erased (wVt v ++ rest)).map fun p =>
        ({ p.1 with title := Vt.titleFit t }, p.2) := by
  rw [rVt_fields, rVt_fields, show within { v with title := t } = within v from rfl,
    Vt.ofDecoded_retitle v t]
  cases within v
  · rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    exact map_pair _ (fun w => { w with title := Vt.titleFit t }) rest

/-- **A checkpoint of another title loads exactly when the checkpoint does**, with that title as
the door cuts one (`Vt.titleFit`). -/
theorem load_save_retitle (c : Ckpt Vt.Vt) (t : String) :
    load (save { c with vt := { c.vt with title := t } }) =
      (load (save c)).map fun d => { d with vt := { d.vt with title := Vt.titleFit t } } := by
  unfold load
  rw [stripMagic_save, stripMagic_save, save_drop, save_drop]
  simp only [Option.bind_eq_bind, Option.bind_some, rAskedOf_thirteen, rt_asked, rCounts_thirteen,
    rt_counts, rVt_thirteen, rVt_twelve, rVt_eleven]
  rw [rVt_retitle]
  cases
    rVt 4 c.vt.pushed c.vt.taken c.vt.erased
      (wVt c.vt ++ (wStr c.cwd ++ wList (wPair wStr wStr) c.fields)) with
  | none => rfl
  | some p =>
    obtain ⟨vt, r1⟩ := p
    simp only [Option.map_some, Option.bind_some]
    cases rStr r1 with
    | none => rfl
    | some q =>
      obtain ⟨cwd, r2⟩ := q
      simp only [Option.bind_some]
      cases rList (rPair rStr rStr) r2 with
      | none => rfl
      | some r =>
        obtain ⟨labels, r3⟩ := r
        cases r3 <;> rfl

/-- Two records' common bytes keep a byte both hold at one place. -/
theorem common_cons_same (x : UInt8) (a b : List UInt8) :
    common (x :: a) (x :: b) = x :: common a b := by simp [common]

/-- Two records' common bytes leave out a byte where they differ. -/
theorem common_cons_ne {x y : UInt8} (h : x ≠ y) (a b : List UInt8) :
    common (x :: a) (y :: b) = common a b := by simp [common, h]

/-- Two records' common bytes keep the bytes both begin with. -/
theorem common_append_same (p a b : List UInt8) : common (p ++ a) (p ++ b) = p ++ common a b := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.cons_append, common_cons_same, ih]

/-- A record's common bytes with itself are all of it. -/
theorem common_self (a : List UInt8) : common a a = a := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [common_cons_same, ih]

/-- A terminal's record up to its modes, its cursor's shape left out. -/
def recHead (v : Vt) : List UInt8 :=
  wNat v.cols ++ wNat v.rows ++ wList wRow v.grid.toList ++ wCursor v.cursor ++ wPen v.pen ++
    wModes v.modes false

/-- A terminal's record from its scroll region to its history. -/
def recMid (v : Vt) : List UInt8 :=
  wNat v.top ++ wNat v.bot ++ wList wBool v.tabs.toList ++ wRing v.sb

/-- A terminal's record from its title to its end. -/
def recFin (v : Vt) : List UInt8 :=
  wStr v.title ++ wBool v.g0Line ++ wBool v.g1Line ++ wBool v.shiftOut ++
    wBellTail v.bell v.last v.slots (keptOf v).isSome (endsOf v).isSome ++
    wKept (keptOf v) ++
    wEnds (endsOf v)

/-- Today's layout of a terminal's record: its head, its cursor's shape, its middle, the alternate
screen, the saved cursor and its end. -/
theorem wVt_four (v : Vt) :
    wVt v =
      recHead v ++
        (wNat v.modes.cursorShape.val ++
          (recMid v ++ (wAlt v.altGrid ++ (wSaved v.saved ++ recFin v)))) := by
  simp [wVt, recHead, recMid, recFin, wModes]

/-- Format 2's layout of a terminal's record: today's, the cursor's shape left out. -/
theorem wVt_two (v : Vt) :
    wVt v 2 = recHead v ++ (recMid v ++ (wAlt v.altGrid ++ (wSaved v.saved ++ recFin v))) := by
  simp [wVt, recHead, recMid, recFin, wModes]

/-- Format 1's layout of a terminal's record: format 2's, each saved cursor only its position and
pen. -/
theorem wVt_one (v : Vt) :
    wVt v 1 =
      recHead v ++ (recMid v ++ (wAlt v.altGrid true ++ (wSavedV1 v.saved ++ recFin v))) := by
  simp [wVt, recHead, recMid, recFin, wModes]

/-- A terminal keeps the same alternate screen in its record whatever its cursor's shape and its
saved cursors' origin. -/
theorem keptOf_plain (v : Vt) (k : Fin 7) (o : Bool) :
    keptOf ((v.withShape k).withSavedOrigin o) = keptOf v := by
  unfold keptOf
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  dsimp only [Vt.withSavedOrigin, Vt.withShape]
  rw [keptDefault_map]

/-- A terminal's record ends alike whatever its cursor's shape and its saved cursors' origin. -/
theorem recFin_plain (v : Vt) (k : Fin 7) (o : Bool) :
    recFin ((v.withShape k).withSavedOrigin o) = recFin v := by
  unfold recFin
  rw [keptOf_plain]
  rfl

/-- Today's record of a terminal with the cursor's shape `k`. -/
theorem wVt_shaped (v : Vt) (k : Fin 7) :
    wVt (v.withShape k) =
      recHead v ++
        (wNat k.val ++ (recMid v ++ (wAlt v.altGrid ++ (wSaved v.saved ++ recFin v)))) := by
  rw [wVt_four]
  rfl

/-- Format 2's record of a terminal is the same whatever its cursor's shape. -/
theorem wVt_shaped_two (v : Vt) (k : Fin 7) :
    wVt (v.withShape k) 2 =
      recHead v ++ (recMid v ++ (wAlt v.altGrid ++ (wSaved v.saved ++ recFin v))) := by
  rw [wVt_two]
  rfl

/-- Today's record of a terminal with the cursor's shape `k` and both saved cursors plain, with
origin mode `o`. -/
theorem wVt_plain (v : Vt) (k : Fin 7) (o : Bool) :
    wVt ((v.withShape k).withSavedOrigin o) =
      recHead v ++
        (wNat k.val ++
          (recMid v ++
            (wAlt
                (v.altGrid.map fun gs =>
                  (gs.1, { cur := gs.2.cur, pen := gs.2.pen, origin := o })) ++
              ((wSavedV1 v.saved ++ [if o then 1 else 0]) ++ recFin v)))) := by
  rw [wVt_four, recFin_plain]
  rfl

/-- Format 1's record of a terminal is the same whatever its cursor's shape and its saved cursors'
origin. -/
theorem wVt_plain_one (v : Vt) (k : Fin 7) (o : Bool) :
    wVt ((v.withShape k).withSavedOrigin o) 1 =
      recHead v ++ (recMid v ++ (wAlt v.altGrid true ++ (wSavedV1 v.saved ++ recFin v))) := by
  rw [wVt_one, recFin_plain]
  have alt : wAlt ((v.withShape k).withSavedOrigin o).altGrid true = wAlt v.altGrid true := by
    show
      wAlt (v.altGrid.map fun gs => (gs.1, { cur := gs.2.cur, pen := gs.2.pen, origin := o }))
          true =
        _
    cases v.altGrid <;> rfl
  rw [alt]
  rfl

/-- The cursor's shape 0 is one byte, 0. -/
theorem wNat_shape_zero : wNat (0 : Fin 7).val = [0] := by
  rw [wNat]
  rfl

/-- The cursor's shape 1 is one byte, 1. -/
theorem wNat_shape_one : wNat (1 : Fin 7).val = [1] := by
  rw [wNat]
  rfl

/-- **A record of format 2 is today's record of its terminal with the cursor's shape left out**:
of today's records of an undated checkpoint with its cursor's shape 0 and 1, past the time and the
counts, of one length and differing in one byte, the bytes they have in common under format 2's
tag load as the first, with its labels as they meant then (`labelsOf`). -/
theorem format2_common (c : Ckpt Vt.Vt) (a b : List UInt8) (undated : c.asked = none)
    (hp : c.vt.pushes = 0) (ht : c.vt.takes = 0) (he : c.vt.erases = 0)
    (ha : a = (saveBytes { c with vt := c.vt.withShape 0 }).data.toList.drop 9)
    (hb : b = (saveBytes { c with vt := c.vt.withShape 1 }).data.toList.drop 9) :
    a.length = b.length ∧
      (common a b).length + 1 = a.length ∧
      loadBytes ⟨(header 2 ++ common a b).toArray⟩ =
        (loadBytes (saveBytes { c with vt := c.vt.withShape 0 })).map fun d =>
          { d with fields := labelsOf 2 d.fields } := by
  rw [saveBytes_eq] at ha hb
  dsimp only at ha hb
  rw [save_drop_uncounted { c with vt := c.vt.withShape 0 } undated hp ht he] at ha
  rw [save_drop_uncounted { c with vt := c.vt.withShape 1 } undated hp ht he] at hb
  dsimp only at ha hb
  rw [wVt_shaped, wNat_shape_zero] at ha
  rw [wVt_shaped, wNat_shape_one] at hb
  simp only [List.append_assoc, List.cons_append, List.nil_append] at ha hb
  have zero_one : (0 : UInt8) ≠ 1 := by decide
  have two :
    common a b = wVt (c.vt.withShape 0) 2 ++ (wStr c.cwd ++ wList (wPair wStr wStr) c.fields) := by
    rw [ha, hb, common_append_same, common_cons_ne zero_one, common_self, wVt_shaped_two]
    simp only [List.append_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, hb]
    simp only [List.length_append, List.length_cons]
  · rw [two, ha, wVt_shaped_two]
    simp only [List.length_append, List.length_cons]
    omega
  · rw [loadBytes_eq, loadBytes_eq, two, saveBytes_eq]
    dsimp only
    refine
      load_relabel (by decide) (stripMagic_early (by decide) _)
        (stripMagic_save_uncounted { c with vt := c.vt.withShape 0 } undated hp ht he) ?_
    rw [save_drop_uncounted { c with vt := c.vt.withShape 0 } undated hp ht he, rVt_twelve,
      rVt_eleven, rVt_fieldsV2, rVt_fields]
    rfl

/-- **A record of format 1 is today's record of its terminal with the cursor's shape and the
saved cursors' origin modes left out**: of today's records of an undated checkpoint with its
cursor's shape 0 and its saved cursors plain with origin mode off, and with its cursor's shape 1
and its saved cursors plain with origin mode on, past the time and the counts, of one length and
differing in two bytes, three while the alternate screen is shown, the bytes they have in common
under format 1's tag load as the first, with its labels as they meant then (`labelsOf`). -/
theorem format1_common (c : Ckpt Vt.Vt) (a b : List UInt8) (undated : c.asked = none)
    (hp : c.vt.pushes = 0) (ht : c.vt.takes = 0) (he : c.vt.erases = 0)
    (ha :
      a = (saveBytes { c with vt := (c.vt.withShape 0).withSavedOrigin false }).data.toList.drop 9)
    (hb :
      b = (saveBytes { c with vt := (c.vt.withShape 1).withSavedOrigin true }).data.toList.drop 9) :
    a.length = b.length ∧
      (common a b).length + (if c.vt.stashedCursor.isSome then 3 else 2) = a.length ∧
      loadBytes ⟨(header 1 ++ common a b).toArray⟩ =
        (loadBytes (saveBytes { c with vt := (c.vt.withShape 0).withSavedOrigin false })).map
          fun d => { d with fields := labelsOf 1 d.fields } := by
  rw [saveBytes_eq] at ha hb
  dsimp only at ha hb
  rw [save_drop_uncounted { c with vt := (c.vt.withShape 0).withSavedOrigin false } undated hp ht
      he] at ha
  rw [save_drop_uncounted { c with vt := (c.vt.withShape 1).withSavedOrigin true } undated hp ht
      he] at hb
  dsimp only at ha hb
  rw [wVt_plain, wNat_shape_zero] at ha
  rw [wVt_plain, wNat_shape_one] at hb
  have one := wVt_plain_one c.vt 0 false
  have zero_one : (0 : UInt8) ≠ 1 := by decide
  have common_eq :
    common a b =
      wVt ((c.vt.withShape 0).withSavedOrigin false) 1 ++
        (wStr c.cwd ++ wList (wPair wStr wStr) c.fields) := by
    rw [ha, hb, one]
    rcases c.vt.altGrid with _ | ⟨g, s⟩
    · simp [wAlt, wOpt, wSavedV1, common_append_same, common_cons_same, common_cons_ne zero_one,
        common_self]
    · simp [wAlt, wOpt, wSaved, wSavedV1, wOriginTail, wBool, common_append_same, common_cons_same,
        common_cons_ne zero_one, common_self]
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, hb]
    rcases c.vt.altGrid with _ | ⟨g, s⟩
    · simp [wAlt, wOpt]
    · simp [wAlt, wOpt, wSaved, wSavedV1, wOriginTail, wBool]
  · rw [common_eq, ha, one]
    unfold Vt.stashedCursor
    rcases c.vt.altGrid with _ | ⟨g, s⟩
    · simp [wAlt, wOpt]
      omega
    · simp [wAlt, wOpt, wSaved, wSavedV1, wOriginTail, wBool]
      omega
  · rw [loadBytes_eq, loadBytes_eq, common_eq, saveBytes_eq]
    dsimp only
    refine
      load_relabel (by decide) (stripMagic_early (by decide) _)
        (stripMagic_save_uncounted { c with vt := (c.vt.withShape 0).withSavedOrigin false } undated
          hp ht he)
        ?_
    rw [save_drop_uncounted { c with vt := (c.vt.withShape 0).withSavedOrigin false } undated hp ht
        he,
      rVt_twelve, rVt_eleven, rVt_fieldsV1, rVt_fields]
    dsimp only
    simp only [Vt.withSavedOrigin, Vt.withShape, Option.map_map]
    rfl

end Linger.Session.Checkpoint

namespace Linger.Session

/-! ## linger's store

`store` bundles what linger keeps on disk: each of its fields is the part these modules prove
things of, so that a statement over `store` reads, once simplified, as one over the parts. -/

/-- linger's store saves a checkpoint as `Checkpoint.saveBytes` does. -/
@[simp]
theorem store_save : store.save = Checkpoint.saveBytes := rfl

/-- linger's store loads a checkpoint as `Checkpoint.loadBytes` does. -/
@[simp]
theorem store_load : store.load = Checkpoint.loadBytes := rfl

/-- linger's store keeps the checkpoints of the terminals within `Checkpoint.within`. -/
@[simp]
theorem store_within : store.within = Checkpoint.within := rfl

/-- linger's store writes an end record as `Record.encode` does. -/
@[simp]
theorem store_writeRecord : store.writeRecord = Record.encode := rfl

/-- linger's store reads what an end record says its daemon saw as `Record.published` does. -/
@[simp]
theorem store_published : store.published = Record.published := rfl

/-- linger's store lists a saved session as `Record.savedRow` says. -/
@[simp]
theorem store_savedRow : store.savedRow = Record.savedRow := rfl

/-- linger's store reads when a checkpoint's daemon asked for it as `Checkpoint.askedOf` does. -/
@[simp]
theorem store_asked : store.asked = Checkpoint.askedOf := rfl

/-- The bytes a wrong store writes of a count are those a checkpoint writes of it. -/
theorem countBytes_eq (n : Nat) : Checkpoint.Store.countBytes n = Checkpoint.wNat n := by
  induction n using Nat.strongRecOn with
  | ind n
    ih =>
    rw [Checkpoint.Store.countBytes.eq_1, WellFounded.Nat.fix_eq, Checkpoint.wNat.eq_1 n]
    by_cases small : n < 128
    · simp only [small, ↓reduceDIte]
    · simp only [small, ↓reduceDIte]
      rw [← ih (n / 128) (by omega), Checkpoint.Store.countBytes.eq_1]

/-- A store that counts the rows of the history of a terminal it loads from a record of an older
format as pushed onto it reads the record of format 10 of an undated checkpoint of a quiet terminal
a session can hold, each row of whose history was pushed onto it and none taken back or erased, as
that terminal with its counts, which no record of format 10 holds. -/
theorem countsHistory_older (c : Checkpoint.Ckpt Terminal.Vt.Vt) (undated : c.asked = none)
    (h : Terminal.Vt.LiveReachableVt c.vt) (quiet : c.vt.quiet = true)
    (pushed : (Terminal.Vt.Vt.scrollback c.vt).length = c.vt.pushes) (taken : c.vt.takes = 0)
    (erased : c.vt.erases = 0) :
    (Checkpoint.Store.countsHistory store Terminal.Vt.Vt.scrollback).load
        ⟨(Checkpoint.header 10 ++
              (Checkpoint.saveBytes { c with vt := Checkpoint.uncounted c.vt }).data.toList.drop
                9).toArray⟩ =
      some c := by
  have layout :
    (Checkpoint.saveBytes { c with vt := Checkpoint.uncounted c.vt }).data.toList.drop 9 =
      Checkpoint.wVt c.vt ++
        (Checkpoint.wStr c.cwd ++
          Checkpoint.wList (Checkpoint.wPair Checkpoint.wStr Checkpoint.wStr) c.fields) := by
    rw [Checkpoint.saveBytes_eq]
    exact
      Checkpoint.save_drop_uncounted { c with vt := Checkpoint.uncounted c.vt } undated rfl rfl rfl
  have older :
    Checkpoint.load
        (Checkpoint.header 10 ++
          (Checkpoint.wVt c.vt ++
            (Checkpoint.wStr c.cwd ++
              Checkpoint.wList (Checkpoint.wPair Checkpoint.wStr Checkpoint.wStr) c.fields))) =
      some { c with vt := Checkpoint.uncounted c.vt } := by
    have v10 :
      Checkpoint.header 10 ++
          (Checkpoint.wVt c.vt ++
            (Checkpoint.wStr c.cwd ++
              Checkpoint.wList (Checkpoint.wPair Checkpoint.wStr Checkpoint.wStr) c.fields)) =
        Checkpoint.saveV10 c := by
      simp only [Checkpoint.saveV10, List.append_assoc]
      rfl
    rw [v10, Checkpoint.load_saveV10_live c h,
      Terminal.Vt.quiesce_of_quiet (v := Checkpoint.uncounted c.vt) quiet, undated]
  have current :
    Checkpoint.load
        (Checkpoint.header Checkpoint.version ++ [0] ++ Checkpoint.wNat c.vt.pushes ++ [0, 0] ++
          (Checkpoint.wVt c.vt ++
            (Checkpoint.wStr c.cwd ++
              Checkpoint.wList (Checkpoint.wPair Checkpoint.wStr Checkpoint.wStr) c.fields))) =
      some c := by
    have today :
      Checkpoint.header Checkpoint.version ++ [0] ++ Checkpoint.wNat c.vt.pushes ++ [0, 0] ++
          (Checkpoint.wVt c.vt ++
            (Checkpoint.wStr c.cwd ++
              Checkpoint.wList (Checkpoint.wPair Checkpoint.wStr Checkpoint.wStr) c.fields)) =
        Checkpoint.save c := by
      simp only [Checkpoint.save, Checkpoint.wAsked, undated, Checkpoint.wOpt, Checkpoint.wCounts,
        taken, erased, Checkpoint.wNat_zero, List.append_assoc]
      rfl
    rw [today, Checkpoint.load_save_live c h, Terminal.Vt.quiesce_of_quiet quiet]
  have headed :
    (Checkpoint.formats.any fun v =>
        decide (v < Checkpoint.version) &&
          Checkpoint.headed v
            (Checkpoint.header 10 ++
              (Checkpoint.wVt c.vt ++
                (Checkpoint.wStr c.cwd ++
                  Checkpoint.wList (Checkpoint.wPair Checkpoint.wStr Checkpoint.wStr) c.fields)))) =
      true :=
    List.any_eq_true.mpr ⟨10, by decide, by simp [Checkpoint.headed, Checkpoint.version]⟩
  simp only [Checkpoint.Store.countsHistory, store_load, store_save, Checkpoint.loadBytes_eq,
    layout, headed, ↓reduceIte, older, Option.bind_some]
  rw [show Terminal.Vt.Vt.scrollback (Checkpoint.uncounted c.vt) = Terminal.Vt.Vt.scrollback c.vt
      from rfl,
    pushed, countBytes_eq]
  exact current

end Linger.Session
