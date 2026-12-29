module

import all Linger.Session.CoreCode.Checkpoint
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.HistoryLaid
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

/-- A cursor's byte reads as the hold and the wait it writes. -/
theorem waitOf_waitByte (c : Cursor) : waitOf (waitByte c) = some (c.pending, c.armed) := by
  obtain ⟨x, y, pending, armed⟩ := c
  cases pending <;> cases armed <;> rfl

/-- A cursor's byte reads back as its hold and its wait, before what follows it. -/
theorem rt_wait (c : Cursor) (rest : List UInt8) :
    rWait ([waitByte c] ++ rest) = some ((c.pending, c.armed), rest) := by
  simp only [List.singleton_append, rWait, waitOf_waitByte, Option.map_some]

theorem rt_cursor : RT wCursor rCursor := by
  intro c rest
  unfold wCursor rCursor
  simp only [List.append_assoc, rt_nat, rt_wait, Option.bind_eq_bind, Option.bind_some]

theorem encodingOf_encodingByte (e : Encoding) : encodingOf (encodingByte e) = some e := by
  cases e <;> rfl

theorem rt_encoding : RT wEncoding rEncoding := by
  intro e rest
  simp [wEncoding, rEncoding, encodingOf_encodingByte]

/-- The encoding and the three modes that follow it read back: SGR's flag alone, in one byte, when
the encoding is SGR's or none and none of the three holds, and all of them, in two bytes,
otherwise. -/
theorem rt_encodingTail (e : Encoding) (blink reversed synced : Bool) (rest : List UInt8) :
    rEncodingTail (wEncodingTail e blink reversed synced ++ rest) =
      some ((e, blink, reversed, synced), rest) := by
  cases e <;> cases blink <;> cases reversed <;> cases synced <;> rfl

theorem rt_modes : RT wModes rModes := by
  intro m rest
  unfold wModes rModes
  simp only [List.append_assoc, rt_bool, rt_nat, rt_encodingTail, Option.bind_eq_bind,
    Option.bind_some, Fin.is_lt, ↓reduceDIte, Fin.eta]

/-- A saved cursor's last flags read back: its origin mode alone, in one byte, when the character
sets it saved are ASCII, G0 shifted in, and all four, in two bytes, otherwise. -/
theorem rt_originTail (origin g0 g1 so : Bool) (rest : List UInt8) :
    rOriginTail (wOriginTail origin g0 g1 so ++ rest) = some ((origin, g0, g1, so), rest) := by
  cases origin <;> cases g0 <;> cases g1 <;> cases so <;> rfl

theorem rt_saved : RT wSaved rSaved := by
  intro s rest
  unfold wSaved rSaved
  simp only [List.append_assoc, rt_cursor, rt_pen, rt_originTail, Option.bind_eq_bind,
    Option.bind_some]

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
theorem rt_alt :
    RTIf wAlt (fun l => rAlt l) (fun a => a.all fun screen => rowsWithin screen.1) := by
  unfold wAlt rAlt
  apply rtIf_opt
  intro x rest
  obtain ⟨g, sv⟩ := x
  simp only [List.append_assoc, rt_rows, rt_saved, Option.bind_eq_bind, Option.bind_some, bind_ite,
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
theorem rt_kept (k : Option (Array Row × Saved)) (rest : List UInt8) :
    rKept k.isSome (wKept k ++ rest) =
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

theorem rAlt_bounded (bytes : List UInt8) (cols rows : Nat) :
    rAlt bytes (some cols) (some rows) =
      (rAlt bytes).filter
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
      cases hs : rSaved rest <;>
      simp only [Option.bind_none, Option.bind_some, Option.filter_none]
    all_goals
      rename_i pair
      obtain ⟨sv, tail⟩ := pair
      simp only [Option.filter_some, List.size_toArray, h, Bool.false_eq_true, ite_false, ite_true]

theorem rKept_bounded (follows : Bool) (bytes : List UInt8) (cols rows : Nat) :
    rKept follows bytes (some cols) (some rows) =
      (rKept follows bytes).filter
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
        cases hs : rSaved rest <;>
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

/-- **The reader's early guards refuse exactly the records outside the store's bounds, and change
nothing else.** On every byte string, including accepted noncanonical encodings, `rVt` is the
unrestricted reader chain with the dimensions checked before any row is read and the fields held to
`fieldsWithin` before the door: each guard is a filter on what the chain reads
(`rRows_bounded`, `rRing_bounded`, `rAlt_bounded`, `rKept_bounded`), checked before the reader
expands what it counts. -/
theorem rVt_guarded (pushed taken erased : Nat) (bytes : List UInt8) :
    rVt pushed taken erased bytes =
      (do
        let (cols, l) ← rNat bytes
        let (rows, l) ← rNat l
        if cols != clampDim cols || rows != clampDim rows then
          none
        else
          do
            let (grid, l) ← rList rRow l
            let (cursor, l) ← rCursor l
            let (pen, l) ← rPen l
            let (modes, l) ← rModes l
            let (top, l) ← rNat l
            let (bot, l) ← rNat l
            let (tabs, l) ← rList rBool l
            let (sb, l) ← rRing l
            let (alt, l) ← rAlt l
            let (saved, l) ← rSaved l
            let (title, l) ← rStr l
            let (g0, l) ← rBool l
            let (g1, l) ← rBool l
            let (shift, l) ← rBool l
            let ((bell, last, slots, follows, endsFollow), l) ← rBellTail l
            let (kept, l) ← rKept follows l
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
`Vt.ofDecoded_fit` and `rt_vt_outside` by `within`. -/
theorem rVt_fields (v : Vt) (pushed taken erased : Nat) (rest : List UInt8) :
    rVt pushed taken erased (wVt v ++ rest) =
      if within v then
        (Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid
              v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept
              v.altSaved v.ends v.stashEnds v.keptEnds pushed taken erased).map
          (fun w => (w, rest))
      else none := by
  rw [rVt_guarded, within_eq]
  unfold wVt
  simp only [List.append_assoc, rt_nat, rt_rows, rt_cursor, rt_pen, rt_modes, rt_list rt_bool,
    rt_ring, rt_alt, rt_saved, rt_str, rt_bool, rt_bellTail, rt_kept, keptOf_getD, rt_ends,
    endsOf_getD, Option.bind_eq_bind, Option.bind_some, bind_ite, Array.toArray_toList]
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
    rVt v.pushed v.taken v.erased (wVt v ++ rest) = some (v.quiesce, rest) := by
  rw [rVt_fields]
  simp only [within_of_good h hren htabs hh, ↓reduceIte,
    ofDecoded_of_good h hren htabs hh.laid hh.narrow hh.judged, Option.map_some]

/-- The `Vt` round trip of a terminal the store keeps whose fit a session can hold: its record
reads as its fit, its parser state forgotten (`Vt.ofDecoded_fit`), as `rt_vt` reads a
terminal that is its own fit. -/
theorem rt_vt_fit (v : Vt) (hw : within v = true) (h : Good v.fit) (hren : Renderable v.fit)
    (htabs : TabsOk v.fit) (hh : HistoryLaid v.fit) (rest : List UInt8) :
    rVt v.pushed v.taken v.erased (wVt v ++ rest) = some (v.fit.quiesce, rest) := by
  rw [rVt_fields]
  simp only [hw, ↓reduceIte, ofDecoded_fit h hren htabs hh, Option.map_some]

/-- **The record of a terminal the store does not keep reads as nothing**: the reader refuses it
before it holds the terminal (`rVt_guarded`, `rt_cell`). -/
theorem rt_vt_outside (v : Vt) (hw : within v = false) (pushed taken erased : Nat)
    (rest : List UInt8) : rVt pushed taken erased (wVt v ++ rest) = none := by
  rw [rVt_fields]
  simp only [hw, Bool.false_eq_true, ↓reduceIte]

/-- The history's counts read back. -/
theorem rt_counts (v : Vt) (rest : List UInt8) :
    rCounts (wCounts v ++ rest) = some ((v.pushed, v.taken, v.erased), rest) := by
  simp only [rCounts, wCounts, List.append_assoc, rt_nat, Option.bind_eq_bind, Option.bind_some,
    Vt.pushes, Vt.takes, Vt.erases]

/-! ### When the daemon asked for a checkpoint

A record holds the time as `wOpt wNat` writes it (`wAsked`), and is read as `rOpt rNat` does but
for a time held in more bytes than `wNat` writes it in, which it refuses (`rAsked`), so that the
bytes that hold a time are exactly its writer's (`rAsked_canonical`): ten at most below `2 ^ 64`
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

/-- The time a record holds is held in exactly the bytes `wAsked` writes of it. -/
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
is at rest, REP's character is one REP may repeat, its fit's cursor stands where origin mode lets
it and each of its fit's cursors waits to wrap only where it holds: what it returns is that fit
(`ofDecoded_eq_some`), which a session can therefore hold. -/
theorem liveReachable_fit_of_ofDecoded {v : Vt}
    (hd :
      (Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb v.altGrid
            v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell v.last v.slots v.altKept v.altSaved
            v.ends v.stashEnds v.keptEnds v.pushed v.taken v.erased).isSome =
        true)
    (hp : v.pstate = .ground) (hn : v.u8need = 0) (ha : v.u8acc = 0)
    (hl : v.last.filter Vt.repeatable = v.last)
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
  cases v
  simp only at hp hn ha hl
  subst hp hn ha
  rw [hl, confine_eq_self ho hc hs hg hk] at hv
  exact hv ▸ live

/-- Every accepted byte string reaches the checked constructor, so the decoder's door admits
what it returns, and starts with an empty parser. The reader chain is destructured once here;
the door's acceptance, safety, shape and reachability below are projections of this result. -/
theorem rVt_decodable {pushed taken erased : Nat} {l : List UInt8} {v : Vt} {rest : List UInt8}
    (h : rVt pushed taken erased l = some (v, rest)) : v.Decodable ∧ v.quiesce = v := by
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
theorem rVt_accepted {pushed taken erased : Nat} {l : List UInt8} {v : Vt} {rest : List UInt8}
    (h : rVt pushed taken erased l = some (v, rest)) :
    LiveReachableVt v ∧ v.quiesce = v := ⟨.ofDecoded (rVt_decodable h).1, (rVt_decodable h).2⟩

/-- **Nothing bad is ever decoded, from any bytes at all.** Not "from bytes `save`
wrote" — from an arbitrary `List UInt8`, which is what a checkpoint file is: the
attacker-controlled input the `Vt` seal could not reach. If `rVt` yields a `Vt`, that
`Vt` is `Good`.

This is the theorem that makes every
`Good`-hypothesised claim in `packages/terminal/Terminal/Proofs/Render/*` and `Linger/Session/Proofs/Resume.lean` reachable
from the resume path rather than merely stated. -/
theorem rVt_good {pushed taken erased : Nat} {l : List UInt8} {v : Vt} {rest : List UInt8}
    (h : rVt pushed taken erased l = some (v, rest)) : Good v :=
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
theorem rVt_shape {pushed taken erased : Nat} {l : List UInt8} {v : Vt} {rest : List UInt8}
    (h : rVt pushed taken erased l = some (v, rest)) : Renderable v ∧ TabsOk v := by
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
theorem rVt_live {pushed taken erased : Nat} {l : List UInt8} {v : Vt} {rest : List UInt8}
    (h : rVt pushed taken erased l = some (v, rest)) : LiveReachableVt v := (rVt_accepted h).1

/-! ### The format tag, as a named stage

`stripMagic` is the tag check, named rather than inlined; `load_save_append` and
`load_save_none_of_cols_zero` go through it instead of unfolding the decision into the
parser chain. -/

theorem stripMagic_magic (p : List UInt8) : stripMagic (magic ++ p) = some p := rfl

/-- Acceptance at the file boundary preserves the door's acceptance and the parser
reset established by `rVt`. This applies to any bytes, including encodings that
were not produced by `save`. -/
theorem load_decodable {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) :
    c.vt.Decodable ∧ c.vt.quiesce = c.vt := by
  simp only [load, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, ⟨_, _⟩, -, ⟨_, _⟩, -, ⟨vt, _⟩, hvt, _, -, _, -, h⟩ := h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact rVt_decodable hvt
  · exact absurd h (by simp)

/-- The bytes a checkpoint loads from begin with the format's tag and the time it is dated. -/
theorem load_dated {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) :
    ∃ rest, l = magic ++ (wAsked c.asked ++ rest) := by
  simp only [load, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, tagged, ⟨asked, rest⟩, ha, ⟨_, _⟩, -, ⟨vt, _⟩, -, _, -, _, -, h⟩ := h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨rest, by rw [isPrefixOf?_eq_some_iff.mp tagged, rAsked_canonical ha]⟩
  · exact absurd h (by simp)

/-- What `askedOf` reads of bytes that begin with the format's tag. -/
theorem askedOf_magic (l : List UInt8) : askedOf (magic ++ l) = (rAsked l).bind (·.1) := rfl

/-- The first `askedSpan` bytes of a record hold its time, below `2 ^ 64`, whole. -/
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
below `2 ^ 64`. -/
theorem askedOf_load {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c)
    (bound : c.asked.all (· < 2 ^ 64) = true) : askedOf (l.take askedSpan) = c.asked := by
  obtain ⟨rest, rfl⟩ := load_dated h
  exact askedOf_wAsked c.asked bound rest

/-- The format's tag is its header. -/
theorem magic_header : magic = header version := rfl

/-- **Bytes that begin with no header of this format say no time**, as no bytes and the record of
another format do. -/
theorem askedOf_unheaded {b : List UInt8} (h : headed version b = false) : askedOf b = none := by
  unfold askedOf stripMagic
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
  simp only [rt_asked, rt_counts, rt_vt _ h hren htabs hh, rt_str, rt_list (rt_pair rt_str rt_str),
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
  simp only [rt_asked, rt_counts,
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
  simp only [Option.bind_eq_bind, Option.bind_some, rt_asked, rt_counts]
  rw [rt_vt_outside c.vt hw]
  rfl

/-- Loading, saving and loading an accepted checkpoint again is exact, including
cwd and labels. Its parser is already quiescent, so subsequent checkpoints do not
lose any further state. This does not assert that the original bytes were a
canonical encoding. -/
theorem load_resave {l : List UInt8} {c : Ckpt Vt.Vt} (h : load l = some c) :
    load (save c) = some c := by rw [load_save_live c (load_accepted h).1, (load_accepted h).2]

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

theorem ownPen_eq (p : Pen) : ownPen p = p := by
  unfold ownPen
  split
  · exact Eq.symm ‹_›
  · rfl

theorem rPenB_mirrors : Mirrors rPenB rPen := by
  intro b i
  simp only [rPenB, rPen, ownPen_eq, Option.bind_eq_bind, ← rColorB_mirrors, ← rBoolB_mirrors,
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

theorem rWaitB_mirrors : Mirrors rWaitB rWait := by
  intro b i
  by_cases h : i < b.size
  · rw [drop_lt h]
    cases e : waitOf b[i] <;> simp [rWaitB, rWait, h, e]
  · simp [rWaitB, rWait, h, drop_ge h]

theorem rCursorB_mirrors : Mirrors rCursorB rCursor := by
  intro b i
  simp only [rCursorB, rCursor, Option.bind_eq_bind, ← rNatB_mirrors, ← rWaitB_mirrors,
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

theorem rModesB_mirrors : Mirrors rModesB rModes := by
  intro b i
  simp only [rModesB, rModes, Option.bind_eq_bind, ← rNatB_mirrors, ← rBoolB_mirrors,
    ← rEncodingTailB_mirrors, Option.bind_map, Option.map_bind, Function.comp_def, Option.map_some,
    apply_dite (Option.map _), Option.map_none]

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

theorem rSavedB_mirrors : Mirrors rSavedB rSaved := by
  intro b i
  simp only [rSavedB, rSaved, Option.bind_eq_bind, ← rCursorB_mirrors, ← rPenB_mirrors,
    ← rOriginTailB_mirrors, Option.bind_map, Option.map_bind, Function.comp_def, Option.map_some]

theorem rRingB_mirrors (maxRows maxLength : Option Nat) :
    Mirrors (fun b i => rRingB b i maxRows maxLength) (fun l => rRing l maxRows maxLength) := by
  intro b i
  simp only [rRingB, rRing, Option.bind_eq_bind, ← rNatB_mirrors,
    ← rListB_mirrors (rRowB_mirrors maxLength), Option.bind_map, Option.map_bind, Function.comp_def,
    Option.map_some]

theorem rAltB_mirrors (maxCols maxRows : Option Nat) :
    Mirrors (fun b i => rAltB b i maxCols maxRows) (fun l => rAlt l maxCols maxRows) := by
  intro b i
  apply rOptB_mirrors
  intro b i
  simp only [← rListB_mirrors (rRowB_mirrors maxCols), ← rSavedB_mirrors, Option.bind_eq_bind,
    Option.bind_map, Option.map_bind, Function.comp_def, Option.map_some]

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

theorem rKeptB_mirrors (follows : Bool) (maxCols maxRows : Option Nat) :
    Mirrors (fun b i => rKeptB follows b i maxCols maxRows)
      (fun l => rKept follows l maxCols maxRows) := by
  intro b i
  cases follows with
  | false => rfl
  | true =>
    simp only [rKeptB, rKept, ↓reduceIte, ← rListB_mirrors (rRowB_mirrors maxCols),
      ← rSavedB_mirrors, Option.bind_eq_bind, Option.bind_map, Option.map_bind, Function.comp_def,
      Option.map_some]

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

theorem rCountsB_mirrors : Mirrors rCountsB rCounts := by
  intro b i
  simp only [rCountsB, rCounts, Option.bind_eq_bind, ← rNatB_mirrors, Option.bind_map,
    Option.map_bind, Function.comp_def, Option.map_some]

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

theorem rVtB_mirrors (pushed taken erased : Nat) :
    Mirrors (rVtB pushed taken erased) (rVt pushed taken erased) := by
  intro b i
  simp only [rVtB, rVt, Option.bind_eq_bind, ← rNatB_mirrors, Option.bind_map, Option.map_bind,
    Function.comp_def]
  congr 1
  funext c
  congr 1
  funext r
  split
  · rfl
  · simp only [← rListB_mirrors (rRowB_mirrors (some c.1)), ← rCursorB_mirrors, ← rPenB_mirrors,
      ← rModesB_mirrors, ← rNatB_mirrors, ← rListB_mirrors rBoolB_mirrors, ← rRingB_mirrors,
      ← rAltB_mirrors, ← rSavedB_mirrors, ← rStrB_mirrors, ← rBoolB_mirrors, ← rBellTailB_mirrors,
      ← rKeptB_mirrors, ← rEndsB_mirrors, Option.bind_map, Option.map_bind, Function.comp_def,
      Option.map_some]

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
    (stripMagicB b).map (b.data.toList.drop ·) = stripMagic b.data.toList :=
  prefixB_mirrors magic b 0

/-- **The runtime decoder is `load`**: on any byte array, `loadBytes` returns what `load`
returns on the array's bytes, so `load_good`, `load_live`, `load_save_live` and every other
theorem about `load` holds of what the runtime decodes. -/
theorem loadBytes_eq (b : ByteArray) : loadBytes b = load b.data.toList := by
  simp only [loadBytes, load, ← stripMagicB_mirrors, Option.bind_eq_bind, Option.bind_map,
    Function.comp_def, ← rAskedB_mirrors, ← rCountsB_mirrors, ← rVtB_mirrors, ← rStrB_mirrors,
    ← rListB_mirrors (rPairB_mirrors rStrB_mirrors rStrB_mirrors), List.isEmpty_iff,
    List.drop_eq_nil_iff, Array.length_toList, ByteArray.size_data]

/-! ### What the runtime calls

The runtime writes with `saveBytes` and reads with `loadBytes`; `saveBytes_eq` and
`loadBytes_eq` carry `load_save_live`, `load_save_fit`, `load_save_outside`, `load_resave` and
`load_live` over to them below. The headline `formats_round_trip` (Challenge.lean, part 4) rests
on `loadBytes_saveBytes_within`, `loadBytes_resave`, `loadBytes_decodable` and `loadBytes_unknown`,
and `Session.liveReachableVt_resumeVt` rests on `loadBytes_live`. -/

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

/-- **A checkpoint of a format this version does not read loads as nothing**: bytes that begin with
the header of another format, below 256, begin with no tag of this one. -/
theorem loadBytes_unknown (v : Nat) (rest : List UInt8) (unknown : v ∉ formats) (low : v < 256) :
    loadBytes ⟨(header v ++ rest).toArray⟩ = none := by
  have other : UInt8.ofNat v ≠ 13 := fun same => by
    have value : v = 13 := by simpa [Nat.mod_eq_of_lt low] using congrArg UInt8.toNat same
    exact unknown (List.mem_singleton.mpr value)
  have refused : stripMagic (header v ++ rest) = none := by
    simp [stripMagic, magic, header, List.isPrefixOf?, Ne.symm other]
  rw [loadBytes_eq]
  simp only [load]
  rw [refused]
  rfl

/-- A record past its tag under the header of any format, with that header's format made 13, is the
record. -/
theorem header_retag (v : Nat) (c : Ckpt Vt.Vt) :
    (⟨(header v ++ (saveBytes c).data.toList.drop 5).toArray⟩ : ByteArray).set! 4 13 =
      saveBytes c := by
  have split : save c = magic ++ (save c).drop 5 := by simp [save, magic]
  rw [saveBytes_eq]
  show (⟨((header v ++ (save c).drop 5).toArray).set! 4 13⟩ : ByteArray) = _
  conv =>
    rhs; rw [split]
  simp only [Array.set!_eq_setIfInBounds, List.setIfInBounds_toArray]
  rfl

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
  let l ← stripMagic l
  let (_, l) ← rAsked l
  let (_, l) ← rCounts l
  let (_, l) ← rNat l
  let (_, l) ← rNat l
  let (rows, _) ← rList rawRow l
  pure rows

/-- A record's bytes hold the rows of its screen as they were given. -/
theorem rawRows_save (c : Ckpt Vt.Vt) : rawRows (save c) = some c.vt.grid.toList := by
  unfold rawRows save wVt
  simp only [List.append_assoc]
  rw [stripMagic_magic]
  simp only [Option.bind_eq_bind, Option.bind_some, rt_asked, rt_counts, rt_nat, rt_list rt_rawRow]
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

/-- linger's store reads what a daemon's answer tells that it leaves as `Record.told` does. -/
@[simp]
theorem store_told : store.told = Record.told := rfl

/-- linger's store lists a saved session as `Record.savedRow` says. -/
@[simp]
theorem store_savedRow : store.savedRow = Record.savedRow := rfl

/-- linger's store reads when a checkpoint's daemon asked for it as `Checkpoint.askedOf` does. -/
@[simp]
theorem store_asked : store.asked = Checkpoint.askedOf := rfl

end Linger.Session
