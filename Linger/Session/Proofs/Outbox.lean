module

import all Linger.Session.CoreCode.Outbox
import all Linger.Session.CoreCode.Wire
public import Linger.Session.CoreSpec
import Linger.Session.CoreSpec.Wrong

/-! # What the daemon owes a client, proved — `outbox_exact`

`Linger.Session.outbox` (`Linger/Session/CoreCode/Outbox.lean`) keeps what the daemon owes a
client. This module proves that it meets `Outbox.Exact`, which `outbox_exact` (`Challenge.lean`)
states, and that each wrong outbox of `Linger/Session/CoreSpec/Wrong.lean` does not.

An outbox keeps three counts beside its items: how many bytes they owe, how many of those are
replies and notices, and whether one of them is a restart. `Inv` says that they are what the items
hold, at every outbox the daemon keeps (`reach_inv`), so that the counts the daemon asks of an
outbox every round are those `Outbox.Exact` states of its items. `Shown` carries the bound on the
output an outbox holds through the operations (`reach_shown`): while it holds a restart, the
output before it is what it held when it last passed the cap, and nothing after it is output;
and else the output it holds is what it held at the last mark, which was within the cap, and what
the events at hand sent since. -/

namespace Linger.Session.Outbox

open Terminal

/-! ## Each kind of held item -/

theorem marks_frame {Plan : Type} (b : ByteArray) (s : Bool) :
    (Held.frame b s : Held Plan).marks = false := rfl

theorem marks_repaint {Plan : Type} (p : Plan) (g : Bool) : (Held.repaint p g).marks = false := rfl

theorem marks_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).marks = false := rfl

theorem marks_mark {Plan : Type} (c : Nat × Nat) : (Held.mark c : Held Plan).marks = true := rfl

theorem restarts_frame {Plan : Type} (b : ByteArray) (s : Bool) :
    (Held.frame b s : Held Plan).restarts = false := rfl

theorem restarts_repaint {Plan : Type} (p : Plan) (g : Bool) :
    (Held.repaint p g).restarts = false := rfl

theorem restarts_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).restarts = true := rfl

theorem restarts_mark {Plan : Type} (c : Nat × Nat) :
    (Held.mark c : Held Plan).restarts = false := rfl

theorem drops_frame {Plan : Type} (b : ByteArray) (s : Bool) :
    (Held.frame b s : Held Plan).drops = s := rfl

theorem drops_repaint {Plan : Type} (p : Plan) (g : Bool) : (Held.repaint p g).drops = !g := rfl

theorem drops_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).drops = true := rfl

theorem drops_mark {Plan : Type} (c : Nat × Nat) : (Held.mark c : Held Plan).drops = true := rfl

theorem starts_frame {Plan : Type} (b : ByteArray) (s : Bool) :
    (Held.frame b s : Held Plan).starts = false := rfl

theorem starts_repaint {Plan : Type} (p : Plan) (g : Bool) : (Held.repaint p g).starts = !g := rfl

theorem starts_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).starts = true := rfl

theorem starts_mark {Plan : Type} (c : Nat × Nat) : (Held.mark c : Held Plan).starts = true := rfl

theorem weight_frame {Plan : Type} (b : ByteArray) (s : Bool) :
    (Held.frame b s : Held Plan).weight = b.size := rfl

theorem weight_repaint {Plan : Type} (p : Plan) (g : Bool) : (Held.repaint p g).weight = 0 := rfl

theorem weight_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).weight = 0 := rfl

theorem weight_mark {Plan : Type} (c : Nat × Nat) : (Held.mark c : Held Plan).weight = 0 := rfl

theorem shownWeight_shown {Plan : Type} (b : ByteArray) :
    (Held.frame b true : Held Plan).shownWeight = b.size := rfl

theorem shownWeight_kept {Plan : Type} (b : ByteArray) :
    (Held.frame b false : Held Plan).shownWeight = 0 := rfl

theorem shownWeight_repaint {Plan : Type} (p : Plan) (g : Bool) :
    (Held.repaint p g).shownWeight = 0 := rfl

theorem shownWeight_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).shownWeight = 0 := rfl

theorem shownWeight_mark {Plan : Type} (c : Nat × Nat) :
    (Held.mark c : Held Plan).shownWeight = 0 := rfl

theorem keptWeight_kept {Plan : Type} (b : ByteArray) :
    (Held.frame b false : Held Plan).keptWeight = b.size := rfl

theorem keptWeight_shown {Plan : Type} (b : ByteArray) :
    (Held.frame b true : Held Plan).keptWeight = 0 := rfl

theorem keptWeight_repaint {Plan : Type} (p : Plan) (g : Bool) :
    (Held.repaint p g).keptWeight = 0 := rfl

theorem keptWeight_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).keptWeight = 0 := rfl

theorem keptWeight_mark {Plan : Type} (c : Nat × Nat) :
    (Held.mark c : Held Plan).keptWeight = 0 := rfl

attribute [local simp] marks_frame marks_repaint marks_restart marks_mark restarts_frame
  restarts_repaint restarts_restart restarts_mark drops_frame drops_repaint drops_restart drops_mark
  starts_frame starts_repaint starts_restart starts_mark weight_frame weight_repaint weight_restart
  weight_mark shownWeight_shown shownWeight_kept shownWeight_repaint shownWeight_restart
  shownWeight_mark keptWeight_kept keptWeight_shown keptWeight_repaint keptWeight_restart
  keptWeight_mark

theorem size_mk (l : List UInt8) : (ByteArray.mk l.toArray).size = l.length := rfl

theorem encode_length_pos (m : Wire.Msg) : 0 < (Linger.Session.wire.encode m).length :=
  Nat.succ_pos _

/-! ## Sums over held items -/

theorem sum_map_append {α : Type} (f : α → Nat) (l r : List α) :
    ((l ++ r).map f).sum = (l.map f).sum + (r.map f).sum := by
  simp [List.map_append, List.sum_append]

theorem sum_map_zero {α : Type} {f : α → Nat} : ∀ l : List α, (∀ y ∈ l, f y = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | y :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h y (by simp), sum_map_zero l (fun z hz => h z (by simp [hz]))]

theorem sum_map_dropWhile_le {α : Type} (f : α → Nat) (p : α → Bool) (l : List α) :
    ((l.dropWhile p).map f).sum ≤ (l.map f).sum := by
  conv =>
    rhs; rw [← List.takeWhile_append_dropWhile (p := p) (l := l)]
  rw [sum_map_append]
  omega

theorem sum_map_takeWhile_le {α : Type} (f : α → Nat) (p : α → Bool) (l : List α) :
    ((l.takeWhile p).map f).sum ≤ (l.map f).sum := by
  conv =>
    rhs; rw [← List.takeWhile_append_dropWhile (p := p) (l := l)]
  rw [sum_map_append]
  omega

theorem sum_map_takeWhile_zero {α : Type} {f : α → Nat} {p : α → Bool}
    (h : ∀ y, p y = true → f y = 0) : ∀ l : List α, ((l.takeWhile p).map f).sum = 0
  | [] => rfl
  | y :: l => by
    by_cases hy : p y = true
    · simp [List.takeWhile_cons_of_pos hy, h y hy, sum_map_takeWhile_zero h l]
    · simp [List.takeWhile_cons_of_neg hy]

theorem sum_map_filter_zero {α : Type} {f : α → Nat} {p : α → Bool}
    (h : ∀ y, p y = true → f y = 0) : ∀ l : List α, ((l.filter p).map f).sum = 0
  | [] => rfl
  | y :: l => by
    by_cases hy : p y = true
    · simp [hy, h y hy, sum_map_filter_zero h l]
    · simp [hy, sum_map_filter_zero h l]

theorem any_takeWhile_false {α : Type} {q p : α → Bool} (h : ∀ y, p y = true → q y = false) :
    ∀ l : List α, (l.takeWhile p).any q = false
  | [] => rfl
  | y :: l => by
    by_cases hy : p y = true
    · simp [List.takeWhile_cons_of_pos hy, h y hy, any_takeWhile_false h l]
    · simp [List.takeWhile_cons_of_neg hy]

theorem any_filter_false {α : Type} {q p : α → Bool} (h : ∀ y, p y = true → q y = false) :
    ∀ l : List α, (l.filter p).any q = false
  | [] => rfl
  | y :: l => by
    by_cases hy : p y = true
    · simp [hy, h y hy, any_filter_false h l]
    · simp [hy, any_filter_false h l]

theorem mem_takeWhile {α : Type} {p : α → Bool} {y : α} :
    ∀ l : List α, y ∈ l.takeWhile p → p y = true
  | [], h => by simp at h
  | z :: l, h => by
    by_cases hz : p z = true
    · rw [List.takeWhile_cons_of_pos hz] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact hz
      · exact mem_takeWhile l h
    · rw [List.takeWhile_cons_of_neg hz] at h
      simp at h

/-- Marks weigh nothing, so a measure that gives them none sums the same over what follows the
marks that lead a list. -/
theorem sum_map_dropWhile_marks {f : Item → Nat} (h : ∀ c, f (.mark c) = 0) :
    ∀ l : List Item, ((l.dropWhile Held.marks).map f).sum = (l.map f).sum
  | [] => rfl
  | .mark c :: l => by
    rw [List.dropWhile_cons_of_pos (marks_mark _), sum_map_dropWhile_marks h l]
    simp [h c]
  | .frame _ _ :: _ => by simp
  | .repaint _ _ :: _ => by simp
  | .restart _ :: _ => by simp

theorem any_dropWhile_marks (l : List Item) :
    (l.dropWhile Held.marks).any Held.restarts = l.any Held.restarts := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    cases y with
    | mark c =>
      rw [List.dropWhile_cons_of_pos (marks_mark _), ih]
      simp
    | _ => simp

theorem dropWhile_head {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α) (rest : List α), l.dropWhile p = x :: rest → p x = false
  | [], _, _, h => by simp at h
  | y :: l, x, rest, h => by
    by_cases hy : p y = true
    · rw [List.dropWhile_cons_of_pos hy] at h
      exact dropWhile_head p l x rest h
    · rw [List.dropWhile_cons_of_neg hy] at h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      simpa using hy

theorem isEmpty_dropWhile_restarts (l : List Item) :
    (l.dropWhile (!·.restarts)).isEmpty = !l.any Held.restarts := by
  induction l with
  | nil => rfl
  | cons y l ih => cases y <;> simp [ih]

theorem dropWhile_restart (s : Option (Nat × Nat)) (l : List Item) :
    (Held.restart s :: l).dropWhile (!·.restarts) = Held.restart s :: l :=
  List.dropWhile_cons_of_neg (by simp)

/-! ## What each item weighs -/

theorem shownWeight_le (y : Item) : y.shownWeight ≤ y.weight := by
  rcases y with ⟨bytes, _ | _⟩ | ⟨plan, begun⟩ | since | counts <;> simp

theorem shownSum_le (l : List Item) : (l.map Held.shownWeight).sum ≤ (l.map Held.weight).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := shownWeight_le y
    omega

theorem shownWeight_of_keeps {y : Item} (h : (!y.drops) = true) : y.shownWeight = 0 := by
  rcases y with ⟨bytes, _ | _⟩ | ⟨plan, begun⟩ | since | counts <;> simp_all

theorem restarts_of_keeps {y : Item} (h : (!y.drops) = true) : y.restarts = false := by
  rcases y with ⟨bytes, _ | _⟩ | ⟨plan, begun⟩ | since | counts <;> simp_all

theorem restarts_of_not_starts {y : Item} (h : (!y.starts) = true) : y.restarts = false := by
  rcases y with ⟨bytes, _ | _⟩ | ⟨plan, begun⟩ | since | counts <;> simp_all

theorem shownWeight_of_marks {y : Item} (h : y.marks = true) : y.shownWeight = 0 := by
  cases y <;> simp_all

theorem not_restarts_of_marks {Plan : Type} {y : Held Plan} (h : y.marks = true) :
    y.restarts = false := by cases y <;> simp_all

/-- Every item a repaint leaves is no output its client is shown, but the repaint. -/
theorem shownWeight_place (x : Item) (hx : x.shownWeight = 0) (l : List Item) :
    ((Held.place x l).map Held.shownWeight).sum = 0 := by
  unfold Held.place
  rw [sum_map_append]
  simp only [List.map_cons, List.sum_cons, hx,
    sum_map_takeWhile_zero (fun y hy => shownWeight_of_keeps hy),
    sum_map_filter_zero (fun y hy => shownWeight_of_keeps hy)]

/-- A restart holds no output after it, and the output before it is that before the first item a
restart may take the place of. -/
theorem shownWeight_restartAt (l : List Item) :
    ((Outbox.restartAt l).map Held.shownWeight).sum ≤ (l.map Held.shownWeight).sum := by
  unfold Outbox.restartAt
  rw [sum_map_append]
  simp only [List.map_cons, List.sum_cons, shownWeight_restart,
    sum_map_filter_zero (fun y hy => shownWeight_of_keeps hy)]
  have := sum_map_takeWhile_le Held.shownWeight (!·.starts) l
  omega

theorem restarts_restartAt (l : List Item) : (Outbox.restartAt l).any Held.restarts = true := by
  simp [Outbox.restartAt]

theorem after_restartAt (l : List Item) :
    (((Outbox.restartAt l).dropWhile (!·.restarts)).map Held.shownWeight).sum = 0 := by
  unfold Outbox.restartAt
  rw [List.dropWhile_append_of_pos, dropWhile_restart]
  · simp only [List.map_cons, List.sum_cons, shownWeight_restart, Nat.zero_add]
    exact sum_map_filter_zero (fun y hy => shownWeight_of_keeps hy) _
  · intro y hy
    have hs : (!y.starts) = true := mem_takeWhile (p := fun x : Item => !x.starts) _ hy
    simp [restarts_of_not_starts hs]

/-! ## An outbox's counts are those of its items -/

/-- What an outbox's counts mean: how many bytes its items owe, how many of them are replies and
notices, and whether one of them is a restart. -/
structure Inv (b : Box) : Prop where
  weight : b.weight = (b.held.map Held.weight).sum
  kept : b.kept = (b.held.map Held.keptWeight).sum
  restarting : b.restarting = b.held.any Held.restarts

theorem held_ofHeld (p : ByteArray) (l : List Item) (s : Bool) : (Box.ofHeld p l s).held = l := by
  simp [Box.ofHeld, Box.held]

theorem inv_ofHeld (p : ByteArray) (l : List Item) (s : Bool) : Inv (Box.ofHeld p l s) :=
  ⟨by simp [Box.ofHeld, Box.held], by simp [Box.ofHeld, Box.held], by simp [Box.ofHeld, Box.held]⟩

theorem inv_owing (debt : ByteArray) (s : Bool) : Inv (Box.owing debt s) := ⟨rfl, rfl, rfl⟩

/-- An outbox whose items are another's and one more after them, with the counts of the one more
added, keeps its counts those of its items. -/
theorem inv_snoc {b b' : Box} {x : Item} (hb : Inv b) (hh : b'.held = b.held ++ [x])
    (hw : b'.weight = b.weight + x.weight) (hk : b'.kept = b.kept + x.keptWeight)
    (hr : b'.restarting = (b.restarting || x.restarts)) : Inv b' :=
  ⟨by simp [hw, hh, hb.weight], by simp [hk, hh, hb.kept], by simp [hr, hh, hb.restarting]⟩

theorem committed_send (b : Box) (m : Wire.Msg) : (b.send m).committed = b.committed := by
  unfold Box.send
  dsimp only
  split <;> rfl

theorem showing_send (b : Box) (m : Wire.Msg) : (b.send m).showing = b.showing := by
  unfold Box.send
  dsimp only
  split <;> rfl

theorem held_send (b : Box) (m : Wire.Msg) (hb : Inv b) :
    (b.send m).held =
      Outbox.hold (ByteArray.mk (Linger.Session.wire.encode m).toArray)
        (b.showing && Outbox.output m) b.held := by
  unfold Box.send Outbox.hold
  rw [← hb.restarting]
  by_cases h : (b.showing && Outbox.output m && b.restarting) = true
  · simp only [h, ite_true]
  · simp only [h, Bool.false_eq_true, ite_false, Box.held, List.reverse_cons, List.append_assoc]

theorem inv_send (b : Box) (m : Wire.Msg) (hb : Inv b) : Inv (b.send m) := by
  unfold Box.send
  dsimp only
  split
  · exact hb
  · exact
      inv_snoc (x :=
        .frame (ByteArray.mk (Linger.Session.wire.encode m).toArray) (b.showing && Outbox.output m))
        hb (by simp [Box.held]) rfl (by cases (b.showing && Outbox.output m) <;> simp) (by simp)

theorem inv_repaint (b : Box) (plan : Replay.Plan) : Inv (b.repaint plan) := inv_ofHeld _ _ _

theorem endsMarked_eq (b : Box) : b.endsMarked = b.held.getLast?.any Held.marks := by
  unfold Box.endsMarked Box.held
  cases h : b.back with
  | nil => simp
  | cons x xs => simp [List.getLast?_append]

theorem committed_mark (cap : Nat) (b : Box) (v : Vt.Vt) :
    (b.mark cap v).committed = b.committed := by
  unfold Box.mark
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem showing_mark (cap : Nat) (b : Box) (v : Vt.Vt) : (b.mark cap v).showing = b.showing := by
  unfold Box.mark
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem held_mark (cap : Nat) (b : Box) (v : Vt.Vt) (hb : Inv b) :
    (b.mark cap v).held =
      if b.showing = true then
        Outbox.marked cap (b.committed.size + (b.held.map Held.weight).sum) (Box.count v) b.held
      else b.held := by
  unfold Box.mark Outbox.marked
  rw [← hb.weight, ← hb.restarting, ← endsMarked_eq]
  cases hs : b.showing <;> cases hr : b.restarting <;>
    simp only [Bool.not_false, Bool.not_true, Bool.or_true, Bool.or_false, ite_true, ite_false,
      Bool.false_eq_true]
  split
  · exact held_ofHeld _ _ _
  · split
    · rfl
    · simp [Box.held, List.reverse_cons, List.append_assoc]

theorem inv_mark (cap : Nat) (b : Box) (v : Vt.Vt) (hb : Inv b) : Inv (b.mark cap v) := by
  unfold Box.mark
  split
  · exact hb
  · split
    · exact inv_ofHeld _ _ _
    · split
      · exact hb
      · exact inv_snoc (x := .mark (Box.count v)) hb (by simp [Box.held]) rfl rfl (by simp)

theorem committed_restart (b : Box) (since : Nat × Nat) :
    (b.restart since).committed = b.committed := by
  unfold Box.restart
  split <;> rfl

theorem showing_restart (b : Box) (since : Nat × Nat) : (b.restart since).showing = b.showing := by
  unfold Box.restart
  split <;> rfl

theorem held_restart (b : Box) (since : Nat × Nat) (hb : Inv b) :
    (b.restart since).held =
      if b.showing = true then Outbox.restarted since b.held else b.held := by
  unfold Box.restart Outbox.restarted
  rw [← hb.restarting]
  cases hs : b.showing <;> cases hr : b.restarting <;> simp [Box.held]

theorem inv_restart (b : Box) (since : Nat × Nat) (hb : Inv b) : Inv (b.restart since) := by
  unfold Box.restart
  split
  · exact hb
  · exact inv_snoc (x := .restart (some since)) hb (by simp [Box.held]) rfl rfl (by simp)

/-! ## A fill commits what `Outbox.commit` says -/

/-- `Outbox.commit` passes the marks that lead what it is given. -/
theorem commit_dropWhile {V Plan : Type} (codec : Wire.Codec) (start : V → Plan)
    (count : V → Nat × Nat) (sized : V → Wire.Msg) (missed : Nat × Nat → V → Wire.Msg)
    (step : Plan → Option (List UInt8 × Plan)) (at? : Option V) :
    ∀ l : List (Held Plan),
      Outbox.commit codec start count sized missed step at? l =
        Outbox.commit codec start count sized missed step at? (l.dropWhile Held.marks)
  | [] => rfl
  | .mark _ :: l => by
    rw [List.dropWhile_cons_of_pos (marks_mark _)]
    exact commit_dropWhile codec start count sized missed step at? l
  | .frame _ _ :: _ => by simp
  | .repaint _ _ :: _ => by simp
  | .restart _ :: _ => by simp

theorem skipMarks_spec (f bk : List Item) :
    (Box.skipMarks f bk).1 ++ (Box.skipMarks f bk).2.reverse =
        (f ++ bk.reverse).dropWhile Held.marks ∧
      ((Box.skipMarks f bk).1 = [] → (Box.skipMarks f bk).2 = []) := by
  unfold Box.skipMarks
  rw [List.dropWhile_append]
  split
  · rename_i h
    simp [h]
  · rename_i x rest h
    simp [h]

/-- The commit the outbox makes, as `Outbox.Exact` names it. -/
abbrev commits (step : Replay.Plan → Option (List UInt8 × Replay.Plan)) (at? : Option Vt.Vt) :
    List Item → Option (ByteArray × List Item) :=
  Outbox.commit Linger.Session.wire Replay.start (Outbox.count Vt.Vt.pushes Vt.Vt.takes)
    (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount)
    (Outbox.missed Vt.Vt.pushes Vt.Vt.takes Render.sbRows) step at?

theorem fill_eq (at? : Option Vt.Vt) (step : Replay.Plan → Option (List UInt8 × Replay.Plan))
    (b : Box) (hb : Inv b) :
    (b.fill at? step).map (fun o' => (o'.pending, o'.shows, o'.held)) =
        (if b.pending.isEmpty = true then commits step at? b.held else none).map
          (fun c => (c.1, b.shows, c.2)) ∧
      ∀ b', b.fill at? step = some b' → Inv b' := by
  by_cases hc : b.committed.isEmpty = true
  · have hc' : ¬((!b.committed.isEmpty) = true) := by
      rw [hc]; decide
    have hp : b.pending.isEmpty = true := hc
    rw [ite_eq_left hp]
    unfold Box.fill
    rw [ite_eq_right hc']
    obtain ⟨hsk, hnil⟩ := skipMarks_spec b.front b.back
    have e1 :
      commits step at? b.held =
        commits step at?
          ((Box.skipMarks b.front b.back).1 ++ (Box.skipMarks b.front b.back).2.reverse) := by
      rw [hsk]
      exact commit_dropWhile _ _ _ _ _ _ _ _
    have hW :
      b.weight =
        (((Box.skipMarks b.front b.back).1 ++ (Box.skipMarks b.front b.back).2.reverse).map
            Held.weight).sum := by
      rw [hsk, sum_map_dropWhile_marks (f := Held.weight) (fun _ => rfl)]
      exact hb.weight
    have hK :
      b.kept =
        (((Box.skipMarks b.front b.back).1 ++ (Box.skipMarks b.front b.back).2.reverse).map
            Held.keptWeight).sum := by
      rw [hsk, sum_map_dropWhile_marks (f := Held.keptWeight) (fun _ => rfl)]
      exact hb.kept
    have hR :
      b.restarting =
        ((Box.skipMarks b.front b.back).1 ++ (Box.skipMarks b.front b.back).2.reverse).any
          Held.restarts := by
      rw [hsk, any_dropWhile_marks]
      exact hb.restarting
    have hhead : ∀ x rest, (Box.skipMarks b.front b.back).1 = x :: rest → x.marks = false :=
      fun x rest h =>
      dropWhile_head Held.marks (b.front ++ b.back.reverse) x
        (rest ++ (Box.skipMarks b.front b.back).2.reverse) (by rw [← hsk, h, List.cons_append])
    rw [e1]
    generalize Box.skipMarks b.front b.back = s at hnil hW hK hR hhead ⊢
    rcases s with ⟨_ | ⟨x, rest⟩, bk⟩
    · have hbk : bk = [] := hnil rfl
      subst hbk
      simp [Outbox.commit]
    · have hx := hhead x rest rfl
      dsimp only at hW hK hR ⊢
      cases x with
      | mark c => simp at hx
      | frame bytes
        shown =>
        simp only [List.cons_append, List.map_cons, List.sum_cons, List.any_cons, weight_frame,
          restarts_frame, Bool.false_or] at hW hK hR
        refine ⟨by simp [Outbox.commit, Box.pending, Box.shows, Box.held], ?_⟩
        intro b' hb'
        cases Option.some.inj hb'
        refine ⟨?_, ?_, ?_⟩
        · show b.weight - bytes.size = ((rest ++ bk.reverse).map Held.weight).sum
          omega
        · cases shown
          · show b.kept - bytes.size = ((rest ++ bk.reverse).map Held.keptWeight).sum
            simp only [keptWeight_kept] at hK
            omega
          · show b.kept = ((rest ++ bk.reverse).map Held.keptWeight).sum
            simp only [keptWeight_shown, Nat.zero_add] at hK
            exact hK
        · show b.restarting = (rest ++ bk.reverse).any Held.restarts
          exact hR
      | repaint plan
        begun =>
        simp only [List.cons_append, List.map_cons, List.sum_cons, List.any_cons, weight_repaint,
          keptWeight_repaint, restarts_repaint, Bool.false_or, Nat.zero_add] at hW hK hR
        cases hstep : step plan with
        | none =>
          refine ⟨by simp [Outbox.commit, hstep, Box.pending, Box.shows, Box.held], ?_⟩
          intro b' hb'
          simp only [hstep] at hb'
          cases Option.some.inj hb'
          exact ⟨hW, hK, hR⟩
        | some p =>
          obtain ⟨chunk, next⟩ := p
          refine ⟨by simp [Outbox.commit, hstep, Box.pending, Box.shows, Box.held], ?_⟩
          intro b' hb'
          simp only [hstep] at hb'
          cases Option.some.inj hb'
          refine ⟨?_, ?_, ?_⟩
          · show b.weight = ((Held.repaint next true :: (rest ++ bk.reverse)).map Held.weight).sum
            simp only [List.map_cons, List.sum_cons, weight_repaint, Nat.zero_add]
            exact hW
          · show b.kept = ((Held.repaint next true :: (rest ++ bk.reverse)).map Held.keptWeight).sum
            simp only [List.map_cons, List.sum_cons, keptWeight_repaint, Nat.zero_add]
            exact hK
          · show b.restarting = (Held.repaint next true :: (rest ++ bk.reverse)).any Held.restarts
            simp only [List.any_cons, restarts_repaint, Bool.false_or]
            exact hR
      | restart
        since =>
        simp only [List.cons_append, List.map_cons, List.sum_cons, weight_restart,
          keptWeight_restart, Nat.zero_add] at hW hK
        cases at? with
        | none => simp [Outbox.commit]
        | some v =>
          cases hstep : step (Replay.start v) with
          | none =>
            refine ⟨by simp [Outbox.commit, hstep, Box.pending, Box.shows, Box.held, Box.count], ?_⟩
            intro b' hb'
            simp only [hstep] at hb'
            cases Option.some.inj hb'
            refine ⟨?_, ?_, ?_⟩
            · show
                b.weight = ((Held.mark (Box.count v) :: (rest ++ bk.reverse)).map Held.weight).sum
              simp only [List.map_cons, List.sum_cons, weight_mark, Nat.zero_add]
              exact hW
            · show
                b.kept = ((Held.mark (Box.count v) :: (rest ++ bk.reverse)).map Held.keptWeight).sum
              simp only [List.map_cons, List.sum_cons, keptWeight_mark, Nat.zero_add]
              exact hK
            · show
                (rest.any Held.restarts || bk.any Held.restarts) =
                  (Held.mark (Box.count v) :: (rest ++ bk.reverse)).any Held.restarts
              simp
          | some p =>
            obtain ⟨chunk, next⟩ := p
            refine ⟨by simp [Outbox.commit, hstep, Box.pending, Box.shows, Box.held, Box.count], ?_⟩
            intro b' hb'
            simp only [hstep] at hb'
            cases Option.some.inj hb'
            refine ⟨?_, ?_, ?_⟩
            · show
                b.weight =
                  ((Held.repaint next true :: Held.mark (Box.count v) :: (rest ++ bk.reverse)).map
                      Held.weight).sum
              simp only [List.map_cons, List.sum_cons, weight_repaint, weight_mark, Nat.zero_add]
              exact hW
            · show
                b.kept =
                  ((Held.repaint next true :: Held.mark (Box.count v) :: (rest ++ bk.reverse)).map
                      Held.keptWeight).sum
              simp only [List.map_cons, List.sum_cons, keptWeight_repaint, keptWeight_mark,
                Nat.zero_add]
              exact hK
            · show
                (rest.any Held.restarts || bk.any Held.restarts) =
                  (Held.repaint next true :: Held.mark (Box.count v) :: (rest ++ bk.reverse)).any
                    Held.restarts
              simp
  · have h1 : (!b.committed.isEmpty) = true := by
      revert hc
      cases b.committed.isEmpty <;> decide
    have hp : ¬b.pending.isEmpty = true := hc
    rw [ite_eq_right hp]
    unfold Box.fill
    rw [ite_eq_left h1]
    simp

theorem inv_fill (at? : Option Vt.Vt) (step : Replay.Plan → Option (List UInt8 × Replay.Plan))
    (b : Box) (hb : Inv b) : Inv ((b.fill at? step).getD b) := by
  cases h : b.fill at? step with
  | none => exact hb
  | some b' => exact (fill_eq at? step b hb).2 b' h

theorem inv_advance (b : Box) (n : Nat) (hb : Inv b) : Inv (b.advance n) :=
  ⟨hb.weight, hb.kept, hb.restarting⟩

/-- A write gets an outbox somewhere exactly when it committed or a fill commits a frame, whatever
step function streams a repaint. -/
theorem ready_eq (at? : Option Vt.Vt) (step : Replay.Plan → Option (List UInt8 × Replay.Plan))
    (b : Box) : b.ready at? = (!b.pending.isEmpty || (b.fill at? step).isSome) := by
  unfold Box.ready Box.fill Box.pending
  cases hc : b.committed.isEmpty
  · simp
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
    generalize Box.skipMarks b.front b.back = s
    rcases s with ⟨_ | ⟨x, rest⟩, bk⟩
    · rfl
    · cases x with
      | mark c => rfl
      | frame bytes shown => rfl
      | repaint plan begun => cases h : step plan <;> simp [h]
      | restart since =>
        cases at? with
        | none => rfl
        | some v => cases h : step (Replay.start v) <;> simp [h]

/-! ## Every outbox the daemon keeps -/

theorem reach_inv (cap : Nat) :
    ∀ (ops : List (Outbox.Op Vt.Vt Replay.Plan)) (b b' : Box),
      Inv b → Outbox.reach Linger.Session.outbox cap b ops = some b' → Inv b'
  | [], b, b', hb, h => by
    have e : b = b' := Option.some.inj h
    subst e
    exact hb
  | .send m :: ops, b, b', hb, h => reach_inv cap ops (b.send m) b' (inv_send b m hb) h
  | .repaint plan :: ops, b, b', hb, h =>
    reach_inv cap ops (b.repaint plan) b' (inv_repaint b plan) h
  | .mark v :: ops, b, b', hb, h => reach_inv cap ops (b.mark cap v) b' (inv_mark cap b v hb) h
  | .restart since :: ops, b, b', hb, h =>
    reach_inv cap ops (b.restart since) b' (inv_restart b since hb) h
  | .fill at? step :: ops, b, b', hb, h =>
    reach_inv cap ops ((b.fill at? step).getD b) b' (inv_fill at? step b hb) h
  | .write n :: ops, b, b', hb, h => reach_inv cap ops (b.advance n) b' (inv_advance b n hb) h

/-! ## The output an outbox holds -/

/-- What bounds the output an outbox holds, when the events at hand sent `run` bytes of output
since the last mark, and `P` is the most they sent between two marks before it: none while its
client is shown no output; while it holds a restart, at most the cap and `P`, and no output after
the restart; and else at most the cap and `run`. -/
structure Shown (cap : Nat) (b : Box) (run P : Nat) : Prop where
  inv : Inv b
  quiet : b.showing = false → (b.held.map Held.shownWeight).sum = 0
  held : b.held.any Held.restarts = true → (b.held.map Held.shownWeight).sum ≤ cap + P
  free : b.held.any Held.restarts = false → (b.held.map Held.shownWeight).sum ≤ cap + run
  after : ((b.held.dropWhile (!·.restarts)).map Held.shownWeight).sum = 0

theorem shown_send (cap : Nat) (b : Box) (m : Wire.Msg) (run P : Nat) (h : Shown cap b run P) :
    Shown cap (b.send m)
      (run + if Outbox.output m then (Linger.Session.wire.encode m).length else 0) P := by
  obtain ⟨hi, hq, hh, hf, ha⟩ := h
  have hsend := held_send b m hi
  have hshow := showing_send b m
  unfold Outbox.hold at hsend
  by_cases hdrop : (b.showing && Outbox.output m && b.held.any Held.restarts) = true
  · rw [ite_eq_left hdrop] at hsend
    refine ⟨inv_send b m hi, ?_, ?_, ?_, ?_⟩
    · rw [hsend, hshow]; exact hq
    · rw [hsend]; exact hh
    · rw [hsend]; intro hn; have := hf hn; omega
    · rw [hsend]; exact ha
  · rw [ite_eq_right hdrop] at hsend
    refine ⟨inv_send b m hi, ?_, ?_, ?_, ?_⟩
    · rw [hsend, hshow]
      intro hs
      simp [hs, hq hs]
    · rw [hsend]
      intro hany
      simp only [List.any_append, List.any_cons, List.any_nil, restarts_frame,
        Bool.or_false] at hany
      have hsome := hh hany
      have hnot : (b.showing && Outbox.output m) = false := by
        cases hx : (b.showing && Outbox.output m) <;> simp_all
      simp [hnot]
      omega
    · rw [hsend]
      intro hnone
      simp only [List.any_append, List.any_cons, List.any_nil, restarts_frame,
        Bool.or_false] at hnone
      have := hf hnone
      cases hx : (b.showing && Outbox.output m)
      · simp
        omega
      · have ho : Outbox.output m = true := by simp_all
        simp [ho, size_mk]
        omega
    · rw [hsend, List.dropWhile_append]
      split
      · simp
      · rename_i hemp
        have hyes : b.held.any Held.restarts = true := by
          have := isEmpty_dropWhile_restarts b.held
          cases hx : b.held.any Held.restarts <;> simp_all
        have hnot : (b.showing && Outbox.output m) = false := by
          cases hx : (b.showing && Outbox.output m) <;> simp_all
        simp [ha, hnot]

theorem shown_repaint (cap : Nat) (b : Box) (plan : Replay.Plan) (run P : Nat) :
    Shown cap (b.repaint plan) run P := by
  have hz : ((b.repaint plan).held.map Held.shownWeight).sum = 0 := by
    unfold Box.repaint
    rw [held_ofHeld]
    exact shownWeight_place _ rfl _
  refine ⟨inv_repaint b plan, fun _ => hz, fun _ => by omega, fun _ => by omega, ?_⟩
  exact Nat.eq_zero_of_le_zero (Nat.le_trans (sum_map_dropWhile_le _ _ _) (Nat.le_of_eq hz))

theorem shown_mark (cap : Nat) (b : Box) (v : Vt.Vt) (run P : Nat) (h : Shown cap b run P) :
    Shown cap (b.mark cap v) 0 (max P run) := by
  obtain ⟨hi, hq, hh, hf, ha⟩ := h
  by_cases hgate : (!b.showing || b.restarting) = true
  · have he : b.mark cap v = b := by
      unfold Box.mark
      rw [ite_eq_left hgate]
    rw [he]
    refine ⟨hi, hq, fun hany => ?_, fun hnone => ?_, ha⟩
    · have := hh hany
      omega
    · cases hs : b.showing
      · rw [hq hs]
        omega
      · rw [hs, hi.restarting, hnone] at hgate
        simp at hgate
  · have hs : b.showing = true := by
      cases hx : b.showing
      · rw [hx] at hgate
        simp at hgate
      · rfl
    have hr : b.restarting = false := by
      cases hx : b.restarting
      · rfl
      · rw [hx] at hgate
        simp at hgate
    have hnone : b.held.any Held.restarts = false := by rw [← hi.restarting, hr]
    by_cases hc : cap < b.committed.size + b.weight
    · have he :
        b.mark cap v =
          Box.ofHeld b.committed (Outbox.restartAt (b.held ++ [.mark (Box.count v)]))
            b.showing := by
        unfold Box.mark
        rw [ite_eq_right hgate, ite_eq_left hc]
      rw [he]
      refine ⟨inv_ofHeld _ _ _, ?_, ?_, ?_, ?_⟩
      · simp [Box.ofHeld, hs]
      · intro _
        rw [held_ofHeld]
        have h1 := shownWeight_restartAt (b.held ++ [.mark (Box.count v)])
        have h2 := hf hnone
        simp only [sum_map_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Held.shownWeight] at h1
        omega
      · intro hn
        rw [held_ofHeld, restarts_restartAt] at hn
        cases hn
      · rw [held_ofHeld]
        exact after_restartAt _
    · have hcap : (b.held.map Held.shownWeight).sum ≤ cap := by
        have := shownSum_le b.held
        rw [← hi.weight] at this
        omega
      by_cases hE : b.endsMarked = true
      · have he : b.mark cap v = b := by
          unfold Box.mark
          rw [ite_eq_right hgate, ite_eq_right hc, ite_eq_left hE]
        rw [he]
        exact ⟨hi, hq, (fun hany => by simp [hnone] at hany), (fun _ => by omega), ha⟩
      · have he : b.mark cap v = { b with back := .mark (Box.count v) :: b.back } := by
          unfold Box.mark
          rw [ite_eq_right hgate, ite_eq_right hc, ite_eq_right hE]
        have hheld :
          ({ b with back := .mark (Box.count v) :: b.back } : Box).held =
            b.held ++ [.mark (Box.count v)] := by
          simp [Box.held]
        rw [he]
        refine ⟨inv_snoc hi hheld rfl rfl (by simp), ?_, ?_, ?_, ?_⟩
        · intro hs'
          simp [hs] at hs'
        · intro hany
          rw [hheld] at hany
          simp [hnone] at hany
        · intro _
          rw [hheld, sum_map_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shownWeight_mark]
          omega
        · have hemp : (b.held.dropWhile (!·.restarts)).isEmpty = true := by
            rw [isEmpty_dropWhile_restarts, hnone]
            rfl
          rw [hheld, List.dropWhile_append, ite_eq_left hemp]
          simp

theorem shown_restart (cap : Nat) (b : Box) (since : Nat × Nat) (run P : Nat)
    (h : Shown cap b run P) : Shown cap (b.restart since) run (max P run) := by
  obtain ⟨hi, hq, hh, hf, ha⟩ := h
  by_cases hgate : (!b.showing || b.restarting) = true
  · have he : b.restart since = b := by
      unfold Box.restart
      rw [ite_eq_left hgate]
    rw [he]
    refine ⟨hi, hq, fun hany => ?_, fun hnone => ?_, ha⟩
    · have := hh hany
      omega
    · have := hf hnone
      omega
  · have hs : b.showing = true := by
      cases hx : b.showing
      · rw [hx] at hgate
        simp at hgate
      · rfl
    have hr : b.restarting = false := by
      cases hx : b.restarting
      · rfl
      · rw [hx] at hgate
        simp at hgate
    have hnone : b.held.any Held.restarts = false := by rw [← hi.restarting, hr]
    have he :
      b.restart since =
        { b with
          back := .restart (some since) :: b.back, restarting := true } := by
      unfold Box.restart
      rw [ite_eq_right hgate]
    have hheld :
      ({ b with
              back := .restart (some since) :: b.back, restarting := true } :
            Box).held =
        b.held ++ [.restart (some since)] := by
      simp [Box.held]
    rw [he]
    refine ⟨inv_snoc hi hheld rfl rfl (by simp), ?_, ?_, ?_, ?_⟩
    · intro hs'
      simp [hs] at hs'
    · intro _
      rw [hheld, sum_map_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shownWeight_restart]
      have := hf hnone
      omega
    · intro hn
      rw [hheld] at hn
      simp at hn
    · have hemp : (b.held.dropWhile (!·.restarts)).isEmpty = true := by
        rw [isEmpty_dropWhile_restarts, hnone]
        rfl
      rw [hheld, List.dropWhile_append, ite_eq_left hemp]
      simp

/-- What a commit leaves: the marks before the item it takes, which it then replaces with items
that are no output and no restart. -/
theorem commit_shape {V Plan : Type} (codec : Wire.Codec) (start : V → Plan) (count : V → Nat × Nat)
    (sized : V → Wire.Msg) (missed : Nat × Nat → V → Wire.Msg)
    (step : Plan → Option (List UInt8 × Plan)) (at? : Option V) :
    ∀ (l : List (Held Plan)) (c : ByteArray × List (Held Plan)),
      Outbox.commit codec start count sized missed step at? l = some c →
        ∃ pre x tl repl,
          l = pre ++ x :: tl ∧
            (∀ y ∈ pre, y.marks = true) ∧
            x.marks = false ∧
            c.2 = repl ++ tl ∧ (∀ y ∈ repl, y.shownWeight = 0 ∧ y.restarts = false)
  | [], _, h => by simp [Outbox.commit] at h
  | .frame bytes s :: rest, c, h => by
    simp only [Outbox.commit, Option.some.injEq] at h
    exact
      ⟨[], .frame bytes s, rest, [], by simp, by simp, rfl, by
        rw [← h]; rfl, by simp⟩
  | .mark k :: rest, c, h => by
    simp only [Outbox.commit] at h
    obtain ⟨pre, x, tl, repl, hl, hpre, hx, hc, hrepl⟩ :=
      commit_shape codec start count sized missed step at? rest c h
    refine ⟨.mark k :: pre, x, tl, repl, by simp [hl], ?_, hx, hc, hrepl⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · exact hpre y hy
  | .repaint plan b :: rest, c, h => by
    simp only [Outbox.commit] at h
    cases hs : step plan with
    | none =>
      rw [hs] at h
      simp only [Option.some.injEq] at h
      exact
        ⟨[], .repaint plan b, rest, [], by simp, by simp, rfl, by
          rw [← h]; rfl, by simp⟩
    | some p =>
      obtain ⟨chunk, next⟩ := p
      rw [hs] at h
      simp only [Option.some.injEq] at h
      refine
        ⟨[], .repaint plan b, rest, [.repaint next true], by simp, by simp, rfl, by
          rw [← h]; rfl, ?_⟩
      intro y hy
      simp at hy
      subst hy
      exact ⟨rfl, rfl⟩
  | .restart since :: rest, c, h => by
    simp only [Outbox.commit] at h
    cases at? with
    | none => simp at h
    | some v =>
      simp only at h
      cases hs : step (start v) with
      | none =>
        rw [hs] at h
        simp only [Option.some.injEq] at h
        refine
          ⟨[], .restart since, rest, [.mark (count v)], by simp, by simp, rfl, by
            rw [← h]; rfl, ?_⟩
        intro y hy
        simp at hy
        subst hy
        exact ⟨rfl, rfl⟩
      | some p =>
        obtain ⟨chunk, next⟩ := p
        rw [hs] at h
        simp only [Option.some.injEq] at h
        refine
          ⟨[], .restart since, rest, [.repaint next true, .mark (count v)], by simp, by simp, rfl,
            by
            rw [← h]; rfl, ?_⟩
        intro y hy
        simp at hy
        rcases hy with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem shown_fill (cap : Nat) (at? : Option Vt.Vt)
    (step : Replay.Plan → Option (List UInt8 × Replay.Plan)) (b : Box) (run P : Nat)
    (h : Shown cap b run P) : Shown cap ((b.fill at? step).getD b) run P := by
  cases hf : b.fill at? step with
  | none => exact h
  | some b' =>
    show Shown cap b' run P
    obtain ⟨hi, hq, hh, hfr, ha⟩ := h
    have heq := (fill_eq at? step b hi).1
    rw [hf] at heq
    have hc : commits step at? b.held = some (b'.pending, b'.held) ∧ b'.shows = b.shows := by
      by_cases hp : b.pending.isEmpty = true
      · rw [ite_eq_left hp] at heq
        cases hcm : commits step at? b.held with
        | none =>
          rw [hcm] at heq; simp at heq
        | some c =>
          rw [hcm] at heq
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨h1, h2, h3⟩ := heq
          exact ⟨by rw [h1, h3], h2⟩
      · rw [ite_eq_right hp] at heq
        simp at heq
    obtain ⟨hcm, hshows⟩ := hc
    obtain ⟨pre, x, tl, repl, hl, hpre, hx, hl', hrepl⟩ :=
      commit_shape _ _ _ _ _ step at? b.held _ hcm
    simp only at hl'
    have hpre0 : (pre.map Held.shownWeight).sum = 0 :=
      sum_map_zero pre fun y hy => shownWeight_of_marks (hpre y hy)
    have hprer : pre.any Held.restarts = false := by
      rw [List.any_eq_false]
      intro y hy
      simp [not_restarts_of_marks (hpre y hy)]
    have hrepl0 : (repl.map Held.shownWeight).sum = 0 :=
      sum_map_zero repl fun y hy => (hrepl y hy).1
    have hreplr : repl.any Held.restarts = false := by
      rw [List.any_eq_false]
      intro y hy
      simp [(hrepl y hy).2]
    have hsum : (b'.held.map Held.shownWeight).sum = (tl.map Held.shownWeight).sum := by
      rw [hl', sum_map_append, hrepl0, Nat.zero_add]
    have hle : (b'.held.map Held.shownWeight).sum ≤ (b.held.map Held.shownWeight).sum := by
      rw [hsum, hl, sum_map_append, hpre0]
      simp
    have hany' : b'.held.any Held.restarts = tl.any Held.restarts := by
      rw [hl', List.any_append, hreplr, Bool.false_or]
    have hany : b.held.any Held.restarts = (x.restarts || tl.any Held.restarts) := by
      rw [hl, List.any_append, hprer, Bool.false_or, List.any_cons]
    have hdrop :
      b.held.dropWhile (!·.restarts) =
        if x.restarts then x :: tl else tl.dropWhile (!·.restarts) := by
      rw [hl, List.dropWhile_append_of_pos]
      · cases hxr : x.restarts <;> simp [hxr]
      · intro y hy
        simp [not_restarts_of_marks (hpre y hy)]
    have hdrop' : b'.held.dropWhile (!·.restarts) = tl.dropWhile (!·.restarts) := by
      rw [hl', List.dropWhile_append_of_pos]
      intro y hy
      simp [(hrepl y hy).2]
    have hshowing : b'.showing = b.showing := hshows
    refine ⟨(fill_eq at? step b hi).2 b' hf, ?_, ?_, ?_, ?_⟩
    · intro hs
      rw [hshowing] at hs
      have := hq hs
      omega
    · intro h'
      rw [hany'] at h'
      have :=
        hh
          (by
            rw [hany, h']; simp)
      omega
    · intro h'
      rw [hany'] at h'
      cases hxr : x.restarts
      · have :=
          hfr
            (by
              rw [hany, h', hxr]; rfl)
        omega
      · have hz := ha
        rw [hdrop, ite_eq_left hxr] at hz
        simp only [List.map_cons, List.sum_cons] at hz
        rw [hsum]
        omega
    · rw [hdrop']
      cases hxr : x.restarts
      · have hxr' : ¬x.restarts = true := by simp [hxr]
        have hz := ha
        rw [hdrop, ite_eq_right hxr'] at hz
        exact hz
      · have hz := ha
        rw [hdrop, ite_eq_left hxr] at hz
        simp only [List.map_cons, List.sum_cons] at hz
        have htl : (tl.map Held.shownWeight).sum = 0 := by omega
        exact Nat.eq_zero_of_le_zero (Nat.le_trans (sum_map_dropWhile_le _ _ _) (Nat.le_of_eq htl))

theorem shown_advance (cap : Nat) (b : Box) (n : Nat) (run P : Nat) (h : Shown cap b run P) :
    Shown cap (b.advance n) run P := ⟨inv_advance b n h.inv, h.quiet, h.held, h.free, h.after⟩

theorem run_le_burst {V Plan : Type} (codec : Wire.Codec) :
    ∀ (run : Nat) (ops : List (Outbox.Op V Plan)), run ≤ Outbox.burst codec run ops
  | _, [] => Nat.le_refl _
  | run, .send m :: ops => by
    have := run_le_burst codec (run + if Outbox.output m then (codec.encode m).length else 0) ops
    simp only [Outbox.burst]
    omega
  | run, .mark _ :: ops => by
    simp only [Outbox.burst]
    omega
  | run, .repaint _ :: ops => by simpa [Outbox.burst] using run_le_burst codec run ops
  | run, .restart _ :: ops => by simpa [Outbox.burst] using run_le_burst codec run ops
  | run, .fill _ _ :: ops => by simpa [Outbox.burst] using run_le_burst codec run ops
  | run, .write _ :: ops => by simpa [Outbox.burst] using run_le_burst codec run ops

theorem reach_shown (cap : Nat) :
    ∀ (ops : List (Outbox.Op Vt.Vt Replay.Plan)) (b b' : Box) (run P : Nat),
      Shown cap b run P →
        Outbox.reach Linger.Session.outbox cap b ops = some b' →
        (b'.held.map Held.shownWeight).sum ≤ cap + max P (Outbox.burst Linger.Session.wire run ops)
  | [], b, b', run, P, hs, h => by
    have e : b = b' := Option.some.inj h
    subst e
    simp only [Outbox.burst]
    cases hx : b.held.any Held.restarts
    · have := hs.free hx
      omega
    · have := hs.held hx
      omega
  | .send m :: ops, b, b', run, P, hs, h => by
    have := reach_shown cap ops (b.send m) b' _ P (shown_send cap b m run P hs) h
    simpa [Outbox.burst] using this
  | .repaint plan :: ops, b, b', run, P, hs, h => by
    have := reach_shown cap ops (b.repaint plan) b' run P (shown_repaint cap b plan run P) h
    simpa [Outbox.burst] using this
  | .mark v :: ops, b, b', run, P, hs, h => by
    have := reach_shown cap ops (b.mark cap v) b' 0 (max P run) (shown_mark cap b v run P hs) h
    simp only [Outbox.burst]
    omega
  | .restart since :: ops, b, b', run, P, hs, h => by
    have :=
      reach_shown cap ops (b.restart since) b' run (max P run) (shown_restart cap b since run P hs)
        h
    have hle := run_le_burst Linger.Session.wire run ops
    simp only [Outbox.burst]
    omega
  | .fill at? step :: ops, b, b', run, P, hs, h => by
    have :=
      reach_shown cap ops ((b.fill at? step).getD b) b' run P (shown_fill cap at? step b run P hs) h
    simpa [Outbox.burst] using this
  | .write n :: ops, b, b', run, P, hs, h => by
    have := reach_shown cap ops (b.advance n) b' run P (shown_advance cap b n run P hs) h
    simpa [Outbox.burst] using this

/-! ## The headline -/

/-- **A client that falls behind is never cut** (`outbox_exact`): linger's outbox meets
`Outbox.Exact`. -/
theorem outbox_exact_holds :
    Outbox.Exact Linger.Session.outbox Linger.Session.wire Replay.start Vt.Vt.colCount
      Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  refine ⟨fun debt shows => ⟨rfl, rfl, rfl⟩, ?_⟩
  intro cap debt shows ops o h
  have hi : Inv o := reach_inv cap ops _ o (inv_owing debt shows) h
  refine
    ⟨fun m => ⟨o.send m, rfl, committed_send o m, showing_send o m, held_send o m hi⟩, fun plan =>
      ⟨rfl, rfl, held_ofHeld _ _ _⟩, fun v =>
      ⟨committed_mark cap o v, showing_mark cap o v, held_mark cap o v hi⟩, fun since =>
      ⟨committed_restart o since, showing_restart o since, held_restart o since hi⟩, fun at? step =>
      (fill_eq at? step o hi).1, fun n => ⟨rfl, rfl, rfl⟩, ?_, fun at? step => ready_eq at? step o,
      ?_, ?_⟩
  · simp only [Linger.Session.outbox, Box.busy, Box.pending, Box.held, List.any_append,
      List.any_reverse, Bool.or_assoc]
  · show decide (o.kept ≤ cap) = decide ((o.held.map Held.keptWeight).sum ≤ cap)
    rw [hi.kept]
  · have :=
      reach_shown cap ops _ o 0 0
        ⟨inv_owing debt shows, fun _ => rfl, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, rfl⟩ h
    rw [Nat.zero_max] at this
    exact this

/-! ## The wrong outboxes -/

/-- An outbox that cuts a client past the cap is not exact: a client shown nothing, owing nothing,
is cut by the first message under a cap of none. -/
theorem outbox_exact_rejects_cutting_holds :
    ¬Outbox.Exact (Outbox.cutsPast Linger.Session.wire Linger.Session.outbox) Linger.Session.wire
        Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  obtain ⟨o', hs, -⟩ := (h.2 0 .empty false [] (Box.owing .empty false) rfl).1 .done
  have hn :
    (Outbox.cutsPast Linger.Session.wire Linger.Session.outbox).send 0 (Box.owing .empty false)
        .done =
      none := by
    show
      (if
            0 <
              Outbox.owed Linger.Session.outbox (Box.owing .empty false) +
                (Linger.Session.wire.encode .done).length then
          none
        else Linger.Session.outbox.send 0 (Box.owing .empty false) .done) =
        none
    exact ite_eq_left (Nat.lt_of_lt_of_le (encode_length_pos .done) (Nat.le_add_left _ _))
  exact absurd (hn.symm.trans hs) (by simp)

/-- An outbox that drops all it holds past the cap is not exact: it drops the notice it holds. -/
theorem outbox_exact_rejects_dropping_notices_holds :
    ¬Outbox.Exact (Outbox.dropsHeld Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hm :=
    ((h.2 0 .empty true [.send .done] ((Box.owing .empty true).send .done) rfl).2.2.1
        (Vt.Vt.init 1 1)).2.2
  exact absurd (congrArg List.isEmpty hm) (by decide)

/-- An outbox that marks nothing is not exact: the end of the events at hand leaves it holding
nothing. -/
theorem outbox_exact_rejects_resuming_holds :
    ¬Outbox.Exact (Outbox.resumes Linger.Session.wire Linger.Session.outbox) Linger.Session.wire
        Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hm := ((h.2 0 .empty true [] (Box.owing .empty true) rfl).2.2.1 (Vt.Vt.init 1 1)).2.2
  exact absurd (congrArg List.isEmpty hm) (by decide)

/-- An outbox that marks under a cap as large as what it owes is not exact: past the cap, it
holds a mark and no restart. -/
theorem outbox_exact_rejects_hoarding_holds :
    ¬Outbox.Exact (Outbox.hoards Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hm := ((h.2 0 ⟨#[0]⟩ true [] (Box.owing ⟨#[0]⟩ true) rfl).2.2.1 (Vt.Vt.init 1 1)).2.2
  exact absurd (congrArg (fun l => l.any Held.restarts) hm) (by decide)

/-- An outbox under which the daemon reads every request is not exact: it reads past the cap. -/
theorem outbox_exact_rejects_reading_holds :
    ¬Outbox.Exact (Outbox.readsAll Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hr :=
    (h.2 0 .empty false [.send .done] ((Box.owing .empty false).send .done) rfl).2.2.2.2.2.2.2.2.1
  exact absurd hr (by decide)

/-- The outbox the uncounted kill reaches: its client shown output, a mark, output past a cap of
none, and the mark that restarts it from the first mark's counts. -/
abbrev uncountedBox (v : Vt.Vt) : Box :=
  Box.mark 0 ((Box.mark 0 (Box.owing .empty true) v).send (.output [])) v

theorem uncountedBox_held (v : Vt.Vt) :
    (uncountedBox v).held = [.restart (some (Box.count v))] := rfl

theorem uncounted_absurd (v : Vt.Vt)
    (h :
      Outbox.Exact
        (Outbox.uncounted Linger.Session.wire Vt.Vt.pushes Vt.Vt.takes Render.sbRows
          Linger.Session.outbox)
        Linger.Session.wire Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes
        Render.sbRows) :
    False := by
  have hf :=
    (h.2 0 .empty true [.mark v, .send (.output []), .mark v] (uncountedBox v) rfl).2.2.2.2.1
      (some v) (fun _ => none)
  have hi : Inv (uncountedBox v) :=
    reach_inv 0 [.mark v, .send (.output []), .mark v] _ _ (inv_owing .empty true) rfl
  have hr := (fill_eq (some v) (fun _ => none) (uncountedBox v) hi).1
  have key :
    ((((uncountedBox v).fill (some v) (fun _ => none)).map fun o' =>
            o'.advance
              (Linger.Session.wire.encode
                  (Outbox.missed Vt.Vt.pushes Vt.Vt.takes Render.sbRows (Box.count v)
                    v)).length).map
        fun o' => (o'.pending, o'.shows, o'.held)) =
      ((uncountedBox v).fill (some v) (fun _ => none)).map fun o' =>
        (o'.pending, o'.shows, o'.held) :=
    hf.trans hr.symm
  have hp : (uncountedBox v).pending.isEmpty = true := rfl
  rw [ite_eq_left hp, uncountedBox_held] at hr
  simp only [Outbox.commit, Option.map_some] at hr
  obtain ⟨o', ho', hF⟩ := Option.map_eq_some_iff.mp hr
  have hP :
    o'.pending =
      ByteArray.mk
        (Outbox.told Linger.Session.wire (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount)
            (Outbox.missed Vt.Vt.pushes Vt.Vt.takes Render.sbRows) (some (Box.count v))
            v).toArray :=
    congrArg Prod.fst hF
  rw [ho'] at key
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at key
  have hsz :
    (o'.pending.extract
          (Linger.Session.wire.encode
              (Outbox.missed Vt.Vt.pushes Vt.Vt.takes Render.sbRows (Box.count v) v)).length
          o'.pending.size).size =
      o'.pending.size :=
    congrArg ByteArray.size key.1
  rw [hP, ByteArray.size_extract, size_mk, Nat.min_self] at hsz
  simp only [Outbox.told, Option.elim_some, List.length_append] at hsz
  have := encode_length_pos (Outbox.missed Vt.Vt.pushes Vt.Vt.takes Render.sbRows (Box.count v) v)
  omega

/-- An outbox that tells a restart's client nothing of what it missed is not exact: once it
commits a restart's first frame, it owes no more than the terminal's size. -/
theorem outbox_exact_rejects_uncounted_holds :
    ¬Outbox.Exact
        (Outbox.uncounted Linger.Session.wire Vt.Vt.pushes Vt.Vt.takes Render.sbRows
          Linger.Session.outbox)
        Linger.Session.wire Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes
        Render.sbRows := uncounted_absurd (Vt.Vt.init 1 1)

/-- The outbox the unsized kill reaches: its client shown a repaint it has not begun, output past
a cap of none, and the mark that restarts it with no counts, in the repaint's place. -/
abbrev unsizedBox (v : Vt.Vt) : Box :=
  Box.mark 0 (((Box.owing .empty true).repaint (Replay.start v)).send (.output [])) v

theorem unsizedBox_held (v : Vt.Vt) : (unsizedBox v).held = [.restart none] := rfl

theorem unsized_absurd (v : Vt.Vt)
    (h :
      Outbox.Exact
        (Outbox.unsized Linger.Session.wire Vt.Vt.colCount Vt.Vt.rowCount Linger.Session.outbox)
        Linger.Session.wire Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes
        Render.sbRows) :
    False := by
  have hf :=
    (h.2 0 .empty true [.repaint (Replay.start v), .send (.output []), .mark v] (unsizedBox v)
          rfl).2.2.2.2.1
      (some v) (fun _ => none)
  have hi : Inv (unsizedBox v) :=
    reach_inv 0 [.repaint (Replay.start v), .send (.output []), .mark v] _ _ (inv_owing .empty true)
      rfl
  have hr := (fill_eq (some v) (fun _ => none) (unsizedBox v) hi).1
  have key :
    ((((unsizedBox v).fill (some v) (fun _ => none)).map fun o' =>
            o'.advance
              (Linger.Session.wire.encode
                  (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount v)).length).map
        fun o' => (o'.pending, o'.shows, o'.held)) =
      ((unsizedBox v).fill (some v) (fun _ => none)).map fun o' =>
        (o'.pending, o'.shows, o'.held) :=
    hf.trans hr.symm
  have hp : (unsizedBox v).pending.isEmpty = true := rfl
  rw [ite_eq_left hp, unsizedBox_held] at hr
  simp only [Outbox.commit, Option.map_some] at hr
  obtain ⟨o', ho', hF⟩ := Option.map_eq_some_iff.mp hr
  have hP :
    o'.pending =
      ByteArray.mk
        (Outbox.told Linger.Session.wire (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount)
            (Outbox.missed Vt.Vt.pushes Vt.Vt.takes Render.sbRows) none v).toArray :=
    congrArg Prod.fst hF
  rw [ho'] at key
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at key
  have hsz :
    (o'.pending.extract
          (Linger.Session.wire.encode (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount v)).length
          o'.pending.size).size =
      o'.pending.size :=
    congrArg ByteArray.size key.1
  rw [hP, ByteArray.size_extract, size_mk, Nat.min_self] at hsz
  simp only [Outbox.told, Option.elim_none, List.nil_append] at hsz
  have := encode_length_pos (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount v)
  omega

/-- An outbox that tells a restart's client nothing of the terminal's size is not exact: once it
commits the first frame of a restart in a repaint's place, it owes nothing. -/
theorem outbox_exact_rejects_unsized_holds :
    ¬Outbox.Exact
        (Outbox.unsized Linger.Session.wire Vt.Vt.colCount Vt.Vt.rowCount Linger.Session.outbox)
        Linger.Session.wire Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes
        Render.sbRows := unsized_absurd (Vt.Vt.init 1 1)

/-- An outbox that a restart leaves as it is is not exact: a client shown output, owing nothing,
holds no restart after one. -/
theorem outbox_exact_rejects_unrestarting_holds :
    ¬Outbox.Exact (Outbox.unrestarting Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hm := ((h.2 0 .empty true [] (Box.owing .empty true) rfl).2.2.2.1 (0, 0)).2.2
  exact absurd (congrArg List.isEmpty hm) (by decide)

/-- An outbox that a write gets somewhere whenever it owes anything is not exact: one that holds a
restart, the events at hand still running, is ready, and no fill commits a frame of it. -/
theorem outbox_exact_rejects_asking_while_owing_holds :
    ¬Outbox.Exact (Outbox.asksWhileOwing Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hr :=
    (h.2 0 .empty true [.restart (0, 0)] ((Box.owing .empty true).restart (0, 0))
          rfl).2.2.2.2.2.2.2.1
      none (fun _ => none)
  exact absurd hr (by decide)

/-- An outbox that a write gets somewhere only while it holds bytes it committed is not exact: one
that holds a message and committed nothing is not ready, and a fill commits the message. -/
theorem outbox_exact_rejects_asking_only_committed_holds :
    ¬Outbox.Exact (Outbox.asksOnlyCommitted Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hr :=
    (h.2 0 .empty true [.send .done] ((Box.owing .empty true).send .done) rfl).2.2.2.2.2.2.2.1 none
      (fun _ => none)
  exact absurd hr (by decide)

/-- An outbox that a write gets somewhere only once it wrote all it committed is not exact: one
that owes a debt is not ready. -/
theorem outbox_exact_rejects_asking_only_fresh_holds :
    ¬Outbox.Exact (Outbox.asksOnlyFresh Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hr := (h.2 0 ⟨#[0]⟩ true [] (Box.owing ⟨#[0]⟩ true) rfl).2.2.2.2.2.2.2.1 none (fun _ => none)
  exact absurd hr (by decide)

/-- linger's outbox's states are `Outbox.Box`'s. -/
theorem outbox_O : outbox.O = Outbox.Box := rfl

/-- linger's outbox begins owing a debt as `Outbox.Box.owing` does. -/
theorem outbox_owing : outbox.owing = Outbox.Box.owing := rfl

/-- linger's outbox holds a repaint as `Outbox.Box.repaint` does. -/
theorem outbox_repaint : outbox.repaint = Outbox.Box.repaint := rfl

/-- linger's outbox marks the session's terminal as `Outbox.Box.mark` does. -/
theorem outbox_mark : outbox.mark = Outbox.Box.mark := rfl

/-- linger's outbox restarts a client as `Outbox.Box.restart` does. -/
theorem outbox_restart : outbox.restart = Outbox.Box.restart := rfl

/-- linger's outbox commits its next frame as `Outbox.Box.fill` does. -/
theorem outbox_fill : outbox.fill = Outbox.Box.fill := rfl

/-- linger's outbox drops the bytes written as `Outbox.Box.advance` does. -/
theorem outbox_advance : outbox.advance = Outbox.Box.advance := rfl

/-- linger's outbox owes the bytes `Outbox.Box.pending` gives. -/
theorem outbox_pending : outbox.pending = Outbox.Box.pending := rfl

/-- linger's outbox owes output while `Outbox.Box.busy` says so. -/
theorem outbox_busy : outbox.busy = Outbox.Box.busy := rfl

/-- A write gets linger's outbox somewhere while `Outbox.Box.ready` says so. -/
theorem outbox_ready : outbox.ready = Outbox.Box.ready := rfl

/-- linger's outbox lets its connection be read while `Outbox.Box.reads` says so. -/
theorem outbox_reads : outbox.reads = Outbox.Box.reads := rfl

/-- linger's outbox holds the items `Outbox.Box.held` lists. -/
theorem outbox_held : outbox.held = Outbox.Box.held := rfl

/-- linger's outbox shows its client output while `Outbox.Box.shows` says so. -/
theorem outbox_shows : outbox.shows = Outbox.Box.shows := rfl

end Linger.Session.Outbox
