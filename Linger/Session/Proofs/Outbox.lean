module

import all Linger.Session.CoreCode.Outbox
import all Linger.Session.CoreCode.Wire
public import Linger.Session.CoreSpec
import Linger.Session.CoreSpec.Wrong

/-! # What the daemon owes a client, proved — `outbox_exact`

`Linger.Session.outbox` (`Linger/Session/CoreCode/Outbox.lean`) keeps what the daemon owes a
client. This module proves that it meets `Outbox.Exact`, which `outbox_exact` (`Challenge.lean`)
states, and that each wrong outbox of `Linger/Session/CoreSpec/Wrong.lean` does not.

An outbox keeps four things beside its items: how many bytes they owe, how many of those are
replies and notices, whether one of them is a restart, and whether a mark ends them. `Inv` says that
they are what the items hold, at every outbox the daemon keeps (`reach_inv`), so that what the
daemon asks of an outbox every round is what `Outbox.Exact` states of its items, and `aged_spec`
that how old what it owes is, which it looks for in its front alone, is what `Outbox.oldest` says of
them all. `Shown` carries the bound on the output an outbox holds through the operations
(`reach_shown`): while it holds a restart, the output before it is what it held when it was last
behind, and nothing after it is output; and else the output it holds is what it held at the last
mark, which was within the cap, and what the events at hand sent since. That what a client is owed
is never a second old, or it is drawn anew (`shown_in_time`), follows of any exact outbox
(`inTime_of_exact`). -/

namespace Linger.Session.Outbox

open Terminal

/-! ## Each kind of held item -/

theorem marks_frame {Plan : Type} (b : ByteArray) (s : Bool) :
    (Held.frame b s : Held Plan).marks = false := rfl

theorem marks_repaint {Plan : Type} (p : Plan) (g : Bool) : (Held.repaint p g).marks = false := rfl

theorem marks_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).marks = false := rfl

theorem marks_mark {Plan : Type} (c : Nat × Nat) (t : Nat) :
    (Held.mark c t : Held Plan).marks = true := rfl

theorem restarts_frame {Plan : Type} (b : ByteArray) (s : Bool) :
    (Held.frame b s : Held Plan).restarts = false := rfl

theorem restarts_repaint {Plan : Type} (p : Plan) (g : Bool) :
    (Held.repaint p g).restarts = false := rfl

theorem restarts_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).restarts = true := rfl

theorem restarts_mark {Plan : Type} (c : Nat × Nat) (t : Nat) :
    (Held.mark c t : Held Plan).restarts = false := rfl

theorem drops_frame {Plan : Type} (b : ByteArray) (s : Bool) :
    (Held.frame b s : Held Plan).drops = s := rfl

theorem drops_repaint {Plan : Type} (p : Plan) (g : Bool) : (Held.repaint p g).drops = !g := rfl

theorem drops_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).drops = true := rfl

theorem drops_mark {Plan : Type} (c : Nat × Nat) (t : Nat) :
    (Held.mark c t : Held Plan).drops = true := rfl

theorem starts_frame {Plan : Type} (b : ByteArray) (s : Bool) :
    (Held.frame b s : Held Plan).starts = false := rfl

theorem starts_repaint {Plan : Type} (p : Plan) (g : Bool) : (Held.repaint p g).starts = !g := rfl

theorem starts_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).starts = true := rfl

theorem starts_mark {Plan : Type} (c : Nat × Nat) (t : Nat) :
    (Held.mark c t : Held Plan).starts = true := rfl

theorem weight_frame {Plan : Type} (b : ByteArray) (s : Bool) :
    (Held.frame b s : Held Plan).weight = b.size := rfl

theorem weight_repaint {Plan : Type} (p : Plan) (g : Bool) : (Held.repaint p g).weight = 0 := rfl

theorem weight_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).weight = 0 := rfl

theorem weight_mark {Plan : Type} (c : Nat × Nat) (t : Nat) :
    (Held.mark c t : Held Plan).weight = 0 := rfl

theorem shownWeight_shown {Plan : Type} (b : ByteArray) :
    (Held.frame b true : Held Plan).shownWeight = b.size := rfl

theorem shownWeight_kept {Plan : Type} (b : ByteArray) :
    (Held.frame b false : Held Plan).shownWeight = 0 := rfl

theorem shownWeight_repaint {Plan : Type} (p : Plan) (g : Bool) :
    (Held.repaint p g).shownWeight = 0 := rfl

theorem shownWeight_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).shownWeight = 0 := rfl

theorem shownWeight_mark {Plan : Type} (c : Nat × Nat) (t : Nat) :
    (Held.mark c t : Held Plan).shownWeight = 0 := rfl

theorem keptWeight_kept {Plan : Type} (b : ByteArray) :
    (Held.frame b false : Held Plan).keptWeight = b.size := rfl

theorem keptWeight_shown {Plan : Type} (b : ByteArray) :
    (Held.frame b true : Held Plan).keptWeight = 0 := rfl

theorem keptWeight_repaint {Plan : Type} (p : Plan) (g : Bool) :
    (Held.repaint p g).keptWeight = 0 := rfl

theorem keptWeight_restart {Plan : Type} (s : Option (Nat × Nat)) :
    (Held.restart s : Held Plan).keptWeight = 0 := rfl

theorem keptWeight_mark {Plan : Type} (c : Nat × Nat) (t : Nat) :
    (Held.mark c t : Held Plan).keptWeight = 0 := rfl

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
theorem sum_map_dropWhile_marks {f : Item → Nat} (h : ∀ c t, f (.mark c t) = 0) :
    ∀ l : List Item, ((l.dropWhile Held.marks).map f).sum = (l.map f).sum
  | [] => rfl
  | .mark c t :: l => by
    rw [List.dropWhile_cons_of_pos (marks_mark _ _), sum_map_dropWhile_marks h l]
    simp [h c t]
  | .frame _ _ :: _ => by simp
  | .repaint _ _ :: _ => by simp
  | .restart _ :: _ => by simp

theorem any_dropWhile_marks (l : List Item) :
    (l.dropWhile Held.marks).any Held.restarts = l.any Held.restarts := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    cases y with
    | mark c t =>
      rw [List.dropWhile_cons_of_pos (marks_mark _ _), ih]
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
  rcases y with ⟨bytes, _ | _⟩ | ⟨plan, begun⟩ | since | ⟨counts, time⟩ <;> simp

theorem shownSum_le (l : List Item) : (l.map Held.shownWeight).sum ≤ (l.map Held.weight).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := shownWeight_le y
    omega

theorem shownWeight_of_keeps {y : Item} (h : (!y.drops) = true) : y.shownWeight = 0 := by
  rcases y with ⟨bytes, _ | _⟩ | ⟨plan, begun⟩ | since | ⟨counts, time⟩ <;> simp_all

theorem restarts_of_keeps {y : Item} (h : (!y.drops) = true) : y.restarts = false := by
  rcases y with ⟨bytes, _ | _⟩ | ⟨plan, begun⟩ | since | ⟨counts, time⟩ <;> simp_all

theorem restarts_of_not_starts {y : Item} (h : (!y.starts) = true) : y.restarts = false := by
  rcases y with ⟨bytes, _ | _⟩ | ⟨plan, begun⟩ | since | ⟨counts, time⟩ <;> simp_all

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

theorem restarts_restartAt {Plan : Type} (l : List (Held Plan)) :
    (Outbox.restartAt l).any Held.restarts = true := by simp [Outbox.restartAt]

theorem after_restartAt (l : List Item) :
    (((Outbox.restartAt l).dropWhile (!·.restarts)).map Held.shownWeight).sum = 0 := by
  unfold Outbox.restartAt
  rw [List.dropWhile_append_of_pos, dropWhile_restart]
  · simp only [List.map_cons, List.sum_cons, shownWeight_restart, Nat.zero_add]
    exact sum_map_filter_zero (fun y hy => shownWeight_of_keeps hy) _
  · intro y hy
    have hs : (!y.starts) = true := mem_takeWhile (p := fun x : Item => !x.starts) _ hy
    simp [restarts_of_not_starts hs]

/-! ## The mark that ends held items, and the oldest of what they owe -/

/-- A mark ends the items that follow one that is none when it ends all of them. -/
theorem ends_cons {x : Item} (hx : x.marks = false) (l : List Item) :
    (x :: l).getLast?.any Held.marks = l.getLast?.any Held.marks := by
  cases l with
  | nil => simp [hx]
  | cons y l => rw [List.getLast?_cons_cons]

/-- A mark ends the items a mark leads when it ends those after it, or nothing is after it. -/
theorem ends_mark (c : Nat × Nat) (t : Nat) (l : List Item) :
    (Held.mark c t :: l).getLast?.any Held.marks = (l.getLast?.any Held.marks || l.isEmpty) := by
  cases l with
  | nil => rfl
  | cons y l => simp [List.getLast?_cons_cons]

/-- The marks that lead held items, dropped, leave the mark that ends them where it is. -/
theorem ends_dropWhile {l : List Item} (h : l.dropWhile Held.marks ≠ []) :
    (l.dropWhile Held.marks).getLast?.any Held.marks = l.getLast?.any Held.marks := by
  conv =>
    rhs; rw [← List.takeWhile_append_dropWhile (p := Held.marks) (l := l)]
  rw [List.getLast?_append, List.getLast?_eq_some_getLast h, Option.some_or]

/-- What a front and a back hold is empty when both are. -/
theorem isEmpty_joined (front back : List Item) :
    (front ++ back.reverse).isEmpty = (front.isEmpty && back.isEmpty) := by cases front <;> simp

/-- What comes after held items changes nothing about when the oldest of what they owe ended. -/
theorem oldest_append {Plan : Type} {time : Nat} (r : List (Held Plan)) :
    ∀ (owes : Bool) (l : List (Held Plan)),
      Outbox.oldest owes l = some time → Outbox.oldest owes (l ++ r) = some time
  | _, [], h => by simp [Outbox.oldest] at h
  | true, .mark _ _ :: _, h => h
  | false, .mark _ _ :: l, h => oldest_append r false l h
  | _, .frame _ _ :: l, h => oldest_append r true l h
  | _, .repaint _ _ :: l, h => oldest_append r true l h
  | _, .restart _ :: l, h => oldest_append r true l h

/-- Held items that owe nothing before a mark owe nothing older than the mark that then joins
them. -/
theorem oldest_snoc_mark {Plan : Type} {c : Nat × Nat} {now time : Nat} :
    ∀ (owes : Bool) (l : List (Held Plan)),
      Outbox.oldest owes l = none → Outbox.oldest owes (l ++ [.mark c now]) = some time → time = now
  | true, [], _, h => (Option.some.inj h).symm
  | false, [], _, h => by simp [Outbox.oldest] at h
  | true, .mark _ _ :: _, hn, _ => by simp [Outbox.oldest] at hn
  | false, .mark _ _ :: l, hn, h => oldest_snoc_mark false l hn h
  | _, .frame _ _ :: l, hn, h => oldest_snoc_mark true l hn h
  | _, .repaint _ _ :: l, hn, h => oldest_snoc_mark true l hn h
  | _, .restart _ :: l, hn, h => oldest_snoc_mark true l hn h

/-- The look for the oldest of what an outbox owes finds what `Outbox.oldest` says of all it holds,
and changes only where the outbox holds it. -/
theorem aged_spec (b : Box) :
    b.aged.1 = Outbox.oldest (!b.committed.isEmpty) b.held ∧
      ∃ front back : List Item,
        b.aged.2 =
            { b with
              front, back } ∧
          front ++ back.reverse = b.held := by
  unfold Box.aged
  split
  · rename_i time h
    exact ⟨(oldest_append _ _ _ h).symm, b.front, b.back, rfl, rfl⟩
  · exact ⟨rfl, b.front ++ b.back.reverse, [], rfl, List.append_nil _⟩

/-! ## An outbox's counts are those of its items -/

/-- What an outbox's counts mean: how many bytes its items owe, how many of them are replies and
notices, whether one of them is a restart, and whether a mark ends them. -/
structure Inv (b : Box) : Prop where
  weight : b.weight = (b.held.map Held.weight).sum
  kept : b.kept = (b.held.map Held.keptWeight).sum
  restarting : b.restarting = b.held.any Held.restarts
  marked : b.marked = b.held.getLast?.any Held.marks

theorem held_ofHeld (p : ByteArray) (l : List Item) (s : Bool) : (Box.ofHeld p l s).held = l := by
  simp [Box.ofHeld, Box.held]

theorem inv_ofHeld (p : ByteArray) (l : List Item) (s : Bool) : Inv (Box.ofHeld p l s) :=
  ⟨by simp [Box.ofHeld, Box.held], by simp [Box.ofHeld, Box.held], by simp [Box.ofHeld, Box.held],
    by simp [Box.ofHeld, Box.held]⟩

theorem inv_owing (debt : ByteArray) (s : Bool) : Inv (Box.owing debt s) := ⟨rfl, rfl, rfl, rfl⟩

/-- An outbox whose items are another's and one more after them, with the counts of the one more
added, keeps its counts those of its items. -/
theorem inv_snoc {b b' : Box} {x : Item} (hb : Inv b) (hh : b'.held = b.held ++ [x])
    (hw : b'.weight = b.weight + x.weight) (hk : b'.kept = b.kept + x.keptWeight)
    (hr : b'.restarting = (b.restarting || x.restarts)) (hm : b'.marked = x.marks) : Inv b' :=
  ⟨by simp [hw, hh, hb.weight], by simp [hk, hh, hb.kept], by simp [hr, hh, hb.restarting], by
    simp [hm, hh]⟩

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
        hb (by simp [Box.held]) rfl (by cases (b.showing && Outbox.output m) <;> simp) (by simp) rfl

theorem inv_repaint (b : Box) (plan : Replay.Plan) : Inv (b.repaint plan) := inv_ofHeld _ _ _

/-- Whether an outbox is behind, as the end of the events at hand judges it, which looks for how old
what it owes is only once it owes more than a redraw takes, is what `Outbox.behind` says of what it
holds. -/
theorem behind_aged (limits : Limits) (now : Nat) (b : Box) (hb : Inv b) :
    Outbox.behind limits now (b.committed.size + b.weight)
        (if limits.redraw < b.committed.size + b.weight then b.aged else (none, b)).1 =
      Outbox.behind limits now (b.committed.size + (b.held.map Held.weight).sum)
        (Outbox.oldest (!b.committed.isEmpty) b.held) := by
  rw [← hb.weight]
  by_cases h : limits.redraw < b.committed.size + b.weight
  · rw [ite_eq_left h, (aged_spec b).1]
  · simp [Outbox.behind, h]

/-- What the end of the events at hand leaves of an outbox: the bytes it committed, its client shown
output or not, and what `Outbox.marked` says of what it holds, its counts those of its items. -/
theorem mark_spec (limits : Limits) (now : Nat) (b : Box) (v : Vt.Vt) (hb : Inv b) :
    (b.mark limits now v).committed = b.committed ∧
      (b.mark limits now v).showing = b.showing ∧
      (b.mark limits now v).held =
        (if b.showing = true then
          Outbox.marked
            (Outbox.behind limits now (b.committed.size + (b.held.map Held.weight).sum)
              (Outbox.oldest (!b.committed.isEmpty) b.held))
            now (Box.count v) b.held
        else b.held) ∧
      Inv (b.mark limits now v) := by
  by_cases hgate : (!b.showing || b.restarting) = true
  · have he : b.mark limits now v = b := by
      unfold Box.mark
      rw [ite_eq_left hgate]
    rw [he]
    refine ⟨rfl, rfl, ?_, hb⟩
    cases hs : b.showing
    · rfl
    · rw [hs, hb.restarting] at hgate
      simp only [Bool.not_true, Bool.false_or] at hgate
      rw [ite_eq_left rfl, Outbox.marked, ite_eq_left hgate]
  · have hs : b.showing = true := by
      cases hx : b.showing
      · simp [hx] at hgate
      · rfl
    have hr : ¬b.held.any Held.restarts = true := by
      rw [← hb.restarting]
      intro hx
      simp [hx] at hgate
    obtain ⟨front, back, ha, hfb⟩ :
      ∃ front back : List Item,
        (if limits.redraw < b.committed.size + b.weight then b.aged else (none, b)).2 =
            { b with
              front, back } ∧
          front ++ back.reverse = b.held :=
      by
      by_cases h : limits.redraw < b.committed.size + b.weight
      · rw [ite_eq_left h]
        exact (aged_spec b).2
      · rw [ite_eq_right h]
        exact ⟨b.front, b.back, rfl, rfl⟩
    unfold Box.mark
    rw [ite_eq_right hgate]
    dsimp only
    rw [behind_aged limits now b hb, ha, ite_eq_left hs]
    unfold Outbox.marked
    rw [ite_eq_right hr, ← hb.marked]
    split
    · exact ⟨rfl, rfl, held_ofHeld _ _ _, inv_ofHeld _ _ _⟩
    · split
      · refine ⟨rfl, rfl, hfb, ?_, ?_, ?_, ?_⟩
        · exact
            hb.weight.trans
              (by
                rw [← hfb]; rfl)
        · exact
            hb.kept.trans
              (by
                rw [← hfb]; rfl)
        · exact
            hb.restarting.trans
              (by
                rw [← hfb]; rfl)
        · exact
            hb.marked.trans
              (by
                rw [← hfb]; rfl)
      · have hheld :
          ({ b with
                  front
                  back := .mark (Box.count v) now :: back
                  marked := true } :
                Box).held =
            b.held ++ [.mark (Box.count v) now] := by
          rw [← hfb]
          show front ++ (Held.mark (Box.count v) now :: back).reverse = _
          rw [List.reverse_cons, List.append_assoc]
        exact ⟨rfl, rfl, hheld, inv_snoc hb hheld rfl rfl (by simp) rfl⟩

theorem inv_mark (limits : Limits) (now : Nat) (b : Box) (v : Vt.Vt) (hb : Inv b) :
    Inv (b.mark limits now v) := (mark_spec limits now b v hb).2.2.2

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
  · exact inv_snoc (x := .restart (some since)) hb (by simp [Box.held]) rfl rfl (by simp) rfl

/-! ## A fill commits what `Outbox.commit` says -/

/-- `Outbox.commit` passes the marks that lead what it is given. -/
theorem commit_dropWhile {V Plan : Type} (codec : Wire.Codec) (start : V → Plan)
    (count : V → Nat × Nat) (sized : V → Wire.Msg) (missed : Nat × Nat → V → Wire.Msg)
    (step : Plan → Option (List UInt8 × Plan)) (now : Nat) (at? : Option V) :
    ∀ l : List (Held Plan),
      Outbox.commit codec start count sized missed step now at? l =
        Outbox.commit codec start count sized missed step now at? (l.dropWhile Held.marks)
  | [] => rfl
  | .mark _ _ :: l => by
    rw [List.dropWhile_cons_of_pos (marks_mark _ _)]
    exact commit_dropWhile codec start count sized missed step now at? l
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
abbrev commits (step : Replay.Plan → Option (List UInt8 × Replay.Plan)) (now : Nat)
    (at? : Option Vt.Vt) : List Item → Option (ByteArray × List Item) :=
  Outbox.commit Linger.Session.wire Replay.start (Outbox.count Vt.Vt.pushes Vt.Vt.takes)
    (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount)
    (Outbox.missed Vt.Vt.pushes Vt.Vt.takes Render.sbRows) step now at?

theorem fill_eq (now : Nat) (at? : Option Vt.Vt)
    (step : Replay.Plan → Option (List UInt8 × Replay.Plan)) (b : Box) (hb : Inv b) :
    (b.fill now at? step).map (fun o' => (o'.pending, o'.shows, o'.held)) =
        (if b.pending.isEmpty = true then commits step now at? b.held else none).map
          (fun c => (c.1, b.shows, c.2)) ∧
      ∀ b', b.fill now at? step = some b' → Inv b' := by
  by_cases hc : b.committed.isEmpty = true
  · have hc' : ¬((!b.committed.isEmpty) = true) := by
      rw [hc]; decide
    have hp : b.pending.isEmpty = true := hc
    rw [ite_eq_left hp]
    unfold Box.fill
    rw [ite_eq_right hc']
    obtain ⟨hsk, hnil⟩ := skipMarks_spec b.front b.back
    have e1 :
      commits step now at? b.held =
        commits step now at?
          ((Box.skipMarks b.front b.back).1 ++ (Box.skipMarks b.front b.back).2.reverse) := by
      rw [hsk]
      exact commit_dropWhile _ _ _ _ _ _ _ _ _
    have hW :
      b.weight =
        (((Box.skipMarks b.front b.back).1 ++ (Box.skipMarks b.front b.back).2.reverse).map
            Held.weight).sum := by
      rw [hsk, sum_map_dropWhile_marks (f := Held.weight) (fun _ _ => rfl)]
      exact hb.weight
    have hK :
      b.kept =
        (((Box.skipMarks b.front b.back).1 ++ (Box.skipMarks b.front b.back).2.reverse).map
            Held.keptWeight).sum := by
      rw [hsk, sum_map_dropWhile_marks (f := Held.keptWeight) (fun _ _ => rfl)]
      exact hb.kept
    have hR :
      b.restarting =
        ((Box.skipMarks b.front b.back).1 ++ (Box.skipMarks b.front b.back).2.reverse).any
          Held.restarts := by
      rw [hsk, any_dropWhile_marks]
      exact hb.restarting
    have hE :
      ∀ x rest,
        (Box.skipMarks b.front b.back).1 = x :: rest →
          b.marked =
            ((Box.skipMarks b.front b.back).1 ++
                  (Box.skipMarks b.front b.back).2.reverse).getLast?.any
              Held.marks := by
      intro x rest h
      rw [hsk,
        ends_dropWhile
          (by
            rw [← hsk, h]; simp)]
      exact hb.marked
    have hhead : ∀ x rest, (Box.skipMarks b.front b.back).1 = x :: rest → x.marks = false :=
      fun x rest h =>
      dropWhile_head Held.marks (b.front ++ b.back.reverse) x
        (rest ++ (Box.skipMarks b.front b.back).2.reverse) (by rw [← hsk, h, List.cons_append])
    rw [e1]
    generalize Box.skipMarks b.front b.back = s at hnil hW hK hR hE hhead ⊢
    rcases s with ⟨_ | ⟨x, rest⟩, bk⟩
    · have hbk : bk = [] := hnil rfl
      subst hbk
      simp [Outbox.commit]
    · have hx := hhead x rest rfl
      replace hE := hE x rest rfl
      dsimp only at hW hK hR hE ⊢
      rw [List.cons_append, ends_cons hx] at hE
      cases x with
      | mark c t => simp at hx
      | frame bytes
        shown =>
        simp only [List.cons_append, List.map_cons, List.sum_cons, List.any_cons, weight_frame,
          restarts_frame, Bool.false_or] at hW hK hR
        refine ⟨by simp [Outbox.commit, Box.pending, Box.shows, Box.held], ?_⟩
        intro b' hb'
        cases Option.some.inj hb'
        refine ⟨?_, ?_, ?_, hE⟩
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
          exact ⟨hW, hK, hR, hE⟩
        | some p =>
          obtain ⟨chunk, next⟩ := p
          refine ⟨by simp [Outbox.commit, hstep, Box.pending, Box.shows, Box.held], ?_⟩
          intro b' hb'
          simp only [hstep] at hb'
          cases Option.some.inj hb'
          refine ⟨?_, ?_, ?_, hE.trans (ends_cons (marks_repaint next true) _).symm⟩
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
            refine ⟨?_, ?_, ?_, ?_⟩
            · show
                b.weight =
                  ((Held.mark (Box.count v) now :: (rest ++ bk.reverse)).map Held.weight).sum
              simp only [List.map_cons, List.sum_cons, weight_mark, Nat.zero_add]
              exact hW
            · show
                b.kept =
                  ((Held.mark (Box.count v) now :: (rest ++ bk.reverse)).map Held.keptWeight).sum
              simp only [List.map_cons, List.sum_cons, keptWeight_mark, Nat.zero_add]
              exact hK
            · show
                (rest.any Held.restarts || bk.any Held.restarts) =
                  (Held.mark (Box.count v) now :: (rest ++ bk.reverse)).any Held.restarts
              simp
            · show
                (b.marked || rest.isEmpty && bk.isEmpty) =
                  (Held.mark (Box.count v) now :: (rest ++ bk.reverse)).getLast?.any Held.marks
              rw [ends_mark, hE, isEmpty_joined]
          | some p =>
            obtain ⟨chunk, next⟩ := p
            refine ⟨by simp [Outbox.commit, hstep, Box.pending, Box.shows, Box.held, Box.count], ?_⟩
            intro b' hb'
            simp only [hstep] at hb'
            cases Option.some.inj hb'
            refine ⟨?_, ?_, ?_, ?_⟩
            · show
                b.weight =
                  ((Held.repaint next true ::
                          Held.mark (Box.count v) now :: (rest ++ bk.reverse)).map
                      Held.weight).sum
              simp only [List.map_cons, List.sum_cons, weight_repaint, weight_mark, Nat.zero_add]
              exact hW
            · show
                b.kept =
                  ((Held.repaint next true ::
                          Held.mark (Box.count v) now :: (rest ++ bk.reverse)).map
                      Held.keptWeight).sum
              simp only [List.map_cons, List.sum_cons, keptWeight_repaint, keptWeight_mark,
                Nat.zero_add]
              exact hK
            · show
                (rest.any Held.restarts || bk.any Held.restarts) =
                  (Held.repaint next true ::
                        Held.mark (Box.count v) now :: (rest ++ bk.reverse)).any
                    Held.restarts
              simp
            · show
                (b.marked || rest.isEmpty && bk.isEmpty) =
                  (Held.repaint next true ::
                        Held.mark (Box.count v) now :: (rest ++ bk.reverse)).getLast?.any
                    Held.marks
              rw [ends_cons (marks_repaint next true), ends_mark, hE, isEmpty_joined]
  · have h1 : (!b.committed.isEmpty) = true := by
      revert hc
      cases b.committed.isEmpty <;> decide
    have hp : ¬b.pending.isEmpty = true := hc
    rw [ite_eq_right hp]
    unfold Box.fill
    rw [ite_eq_left h1]
    simp

theorem inv_fill (now : Nat) (at? : Option Vt.Vt)
    (step : Replay.Plan → Option (List UInt8 × Replay.Plan)) (b : Box) (hb : Inv b) :
    Inv ((b.fill now at? step).getD b) := by
  cases h : b.fill now at? step with
  | none => exact hb
  | some b' => exact (fill_eq now at? step b hb).2 b' h

theorem inv_advance (b : Box) (n : Nat) (hb : Inv b) : Inv (b.advance n) :=
  ⟨hb.weight, hb.kept, hb.restarting, hb.marked⟩

/-- A write gets an outbox somewhere exactly when it committed or a fill commits a frame, whatever
step function streams a repaint. -/
theorem ready_eq (now : Nat) (at? : Option Vt.Vt)
    (step : Replay.Plan → Option (List UInt8 × Replay.Plan)) (b : Box) :
    b.ready at? = (!b.pending.isEmpty || (b.fill now at? step).isSome) := by
  unfold Box.ready Box.fill Box.pending
  cases hc : b.committed.isEmpty
  · simp
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
    generalize Box.skipMarks b.front b.back = s
    rcases s with ⟨_ | ⟨x, rest⟩, bk⟩
    · rfl
    · cases x with
      | mark c t => rfl
      | frame bytes shown => rfl
      | repaint plan begun => cases h : step plan <;> simp [h]
      | restart since =>
        cases at? with
        | none => rfl
        | some v => cases h : step (Replay.start v) <;> simp [h]

/-! ## Every outbox the daemon keeps -/

theorem reach_inv (limits : Limits) :
    ∀ (ops : List (Outbox.Op Vt.Vt Replay.Plan)) (b b' : Box),
      Inv b → Outbox.reach Linger.Session.outbox limits b ops = some b' → Inv b'
  | [], b, b', hb, h => by
    have e : b = b' := Option.some.inj h
    subst e
    exact hb
  | .send m :: ops, b, b', hb, h => reach_inv limits ops (b.send m) b' (inv_send b m hb) h
  | .repaint plan :: ops, b, b', hb, h =>
    reach_inv limits ops (b.repaint plan) b' (inv_repaint b plan) h
  | .mark now v :: ops, b, b', hb, h =>
    reach_inv limits ops (b.mark limits now v) b' (inv_mark limits now b v hb) h
  | .restart since :: ops, b, b', hb, h =>
    reach_inv limits ops (b.restart since) b' (inv_restart b since hb) h
  | .fill now at? step :: ops, b, b', hb, h =>
    reach_inv limits ops ((b.fill now at? step).getD b) b' (inv_fill now at? step b hb) h
  | .write n :: ops, b, b', hb, h => reach_inv limits ops (b.advance n) b' (inv_advance b n hb) h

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

theorem shown_mark (limits : Limits) (now : Nat) (b : Box) (v : Vt.Vt) (run P : Nat)
    (h : Shown limits.cap b run P) : Shown limits.cap (b.mark limits now v) 0 (max P run) := by
  obtain ⟨hi, hq, hh, hf, ha⟩ := h
  obtain ⟨-, hshow, hheld, hinv⟩ := mark_spec limits now b v hi
  cases hs : b.showing
  · rw [ite_eq_right (by simp [hs])] at hheld
    refine ⟨hinv, ?_, ?_, ?_, ?_⟩
    · rw [hheld]
      exact fun _ => hq hs
    · rw [hheld, hq hs]
      omega
    · rw [hheld, hq hs]
      omega
    · rw [hheld]
      exact ha
  · rw [ite_eq_left hs] at hheld
    unfold Outbox.marked at hheld
    have hquiet {n : Nat} : (b.mark limits now v).showing = false → n = 0 := by
      rw [hshow, hs]
      intro hx
      cases hx
    by_cases hany : b.held.any Held.restarts = true
    · rw [ite_eq_left hany] at hheld
      refine ⟨hinv, hquiet, ?_, ?_, ?_⟩
      · rw [hheld]
        have := hh hany
        omega
      · rw [hheld, hany]
        intro hx
        cases hx
      · rw [hheld]
        exact ha
    · have hnone : b.held.any Held.restarts = false := by simpa using hany
      rw [ite_eq_right hany] at hheld
      split at hheld
      · refine ⟨hinv, hquiet, ?_, ?_, ?_⟩
        · intro _
          rw [hheld]
          have h1 := shownWeight_restartAt (b.held ++ [.mark (Box.count v) now])
          have h2 := hf hnone
          simp only [sum_map_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            shownWeight_mark] at h1
          omega
        · rw [hheld, restarts_restartAt]
          intro hx
          cases hx
        · rw [hheld]
          exact after_restartAt _
      · rename_i hbehind
        have hcap : (b.held.map Held.shownWeight).sum ≤ limits.cap := by
          have hle := shownSum_le b.held
          have hnot : ¬limits.cap < b.committed.size + (b.held.map Held.weight).sum := fun hlt =>
            hbehind (by simp [Outbox.behind, hlt])
          omega
        split at hheld
        · refine ⟨hinv, hquiet, ?_, ?_, ?_⟩
          · rw [hheld, hnone]
            intro hx
            cases hx
          · rw [hheld]
            omega
          · rw [hheld]
            exact ha
        · refine ⟨hinv, hquiet, ?_, ?_, ?_⟩
          · rw [hheld]
            intro hx
            simp [hnone] at hx
          · rw [hheld, sum_map_append]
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
          back := .restart (some since) :: b.back, restarting := true, marked := false } := by
      unfold Box.restart
      rw [ite_eq_right hgate]
    have hheld :
      ({ b with
              back := .restart (some since) :: b.back, restarting := true, marked := false } :
            Box).held =
        b.held ++ [.restart (some since)] := by
      simp [Box.held]
    rw [he]
    refine ⟨inv_snoc hi hheld rfl rfl (by simp) rfl, ?_, ?_, ?_, ?_⟩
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
    (step : Plan → Option (List UInt8 × Plan)) (now : Nat) (at? : Option V) :
    ∀ (l : List (Held Plan)) (c : ByteArray × List (Held Plan)),
      Outbox.commit codec start count sized missed step now at? l = some c →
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
  | .mark k t :: rest, c, h => by
    simp only [Outbox.commit] at h
    obtain ⟨pre, x, tl, repl, hl, hpre, hx, hc, hrepl⟩ :=
      commit_shape codec start count sized missed step now at? rest c h
    refine ⟨.mark k t :: pre, x, tl, repl, by simp [hl], ?_, hx, hc, hrepl⟩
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
          ⟨[], .restart since, rest, [.mark (count v) now], by simp, by simp, rfl, by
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
          ⟨[], .restart since, rest, [.repaint next true, .mark (count v) now], by simp, by simp,
            rfl, by
            rw [← h]; rfl, ?_⟩
        intro y hy
        simp at hy
        rcases hy with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem shown_fill (cap now : Nat) (at? : Option Vt.Vt)
    (step : Replay.Plan → Option (List UInt8 × Replay.Plan)) (b : Box) (run P : Nat)
    (h : Shown cap b run P) : Shown cap ((b.fill now at? step).getD b) run P := by
  cases hf : b.fill now at? step with
  | none => exact h
  | some b' =>
    show Shown cap b' run P
    obtain ⟨hi, hq, hh, hfr, ha⟩ := h
    have heq := (fill_eq now at? step b hi).1
    rw [hf] at heq
    have hc : commits step now at? b.held = some (b'.pending, b'.held) ∧ b'.shows = b.shows := by
      by_cases hp : b.pending.isEmpty = true
      · rw [ite_eq_left hp] at heq
        cases hcm : commits step now at? b.held with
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
      commit_shape _ _ _ _ _ step now at? b.held _ hcm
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
    refine ⟨(fill_eq now at? step b hi).2 b' hf, ?_, ?_, ?_, ?_⟩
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
  | run, .mark _ _ :: ops => by
    simp only [Outbox.burst]
    omega
  | run, .repaint _ :: ops => by simpa [Outbox.burst] using run_le_burst codec run ops
  | run, .restart _ :: ops => by simpa [Outbox.burst] using run_le_burst codec run ops
  | run, .fill _ _ _ :: ops => by simpa [Outbox.burst] using run_le_burst codec run ops
  | run, .write _ :: ops => by simpa [Outbox.burst] using run_le_burst codec run ops

theorem reach_shown (limits : Limits) :
    ∀ (ops : List (Outbox.Op Vt.Vt Replay.Plan)) (b b' : Box) (run P : Nat),
      Shown limits.cap b run P →
        Outbox.reach Linger.Session.outbox limits b ops = some b' →
        (b'.held.map Held.shownWeight).sum ≤
          limits.cap + max P (Outbox.burst Linger.Session.wire run ops)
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
    have := reach_shown limits ops (b.send m) b' _ P (shown_send limits.cap b m run P hs) h
    simpa [Outbox.burst] using this
  | .repaint plan :: ops, b, b', run, P, hs, h => by
    have :=
      reach_shown limits ops (b.repaint plan) b' run P (shown_repaint limits.cap b plan run P) h
    simpa [Outbox.burst] using this
  | .mark now v :: ops, b, b', run, P, hs, h => by
    have :=
      reach_shown limits ops (b.mark limits now v) b' 0 (max P run)
        (shown_mark limits now b v run P hs) h
    simp only [Outbox.burst]
    omega
  | .restart since :: ops, b, b', run, P, hs, h => by
    have :=
      reach_shown limits ops (b.restart since) b' run (max P run)
        (shown_restart limits.cap b since run P hs) h
    have hle := run_le_burst Linger.Session.wire run ops
    simp only [Outbox.burst]
    omega
  | .fill now at? step :: ops, b, b', run, P, hs, h => by
    have :=
      reach_shown limits ops ((b.fill now at? step).getD b) b' run P
        (shown_fill limits.cap now at? step b run P hs) h
    simpa [Outbox.burst] using this
  | .write n :: ops, b, b', run, P, hs, h => by
    have := reach_shown limits ops (b.advance n) b' run P (shown_advance limits.cap b n run P hs) h
    simpa [Outbox.burst] using this

/-! ## The headline -/

/-- **A client that falls behind is never cut** (`outbox_exact`): linger's outbox meets
`Outbox.Exact`. -/
theorem outbox_exact_holds :
    Outbox.Exact Linger.Session.outbox Linger.Session.wire Replay.start Vt.Vt.colCount
      Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  refine ⟨fun debt shows => ⟨rfl, rfl, rfl⟩, ?_⟩
  intro limits debt shows ops o h
  have hi : Inv o := reach_inv limits ops _ o (inv_owing debt shows) h
  refine
    ⟨fun m => ⟨o.send m, rfl, committed_send o m, showing_send o m, held_send o m hi⟩, fun plan =>
      ⟨rfl, rfl, held_ofHeld _ _ _⟩, fun now v => ?_, fun since =>
      ⟨committed_restart o since, showing_restart o since, held_restart o since hi⟩,
      fun now at? step => (fill_eq now at? step o hi).1, fun n => ⟨rfl, rfl, rfl⟩, ?_,
      fun now at? step => ready_eq now at? step o, ?_, ?_⟩
  · obtain ⟨hc, hs, hh, -⟩ := mark_spec limits now o v hi
    exact ⟨hc, hs, hh⟩
  · simp only [Linger.Session.outbox, Box.busy, Box.pending, Box.held, List.any_append,
      List.any_reverse, Bool.or_assoc]
  · show decide (o.kept ≤ limits.cap) = decide ((o.held.map Held.keptWeight).sum ≤ limits.cap)
    rw [hi.kept]
  · have :=
      reach_shown limits ops _ o 0 0
        ⟨inv_owing debt shows, fun _ => rfl, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, rfl⟩ h
    rw [Nat.zero_max] at this
    exact this

/-- **What a client is owed is never a second old, or it is drawn anew**, of any exact outbox: the
end of the events at hand leaves one whose client is shown output with a restart, with no more than
a redraw takes, or with nothing of events that ended `staleMs` ago. -/
theorem inTime_of_exact {V Plan R : Type} {X : Outbox V Plan} {codec : Wire.Codec}
    {start : V → Plan} {cols rows pushes takes : V → Nat} {history : V → Array R}
    (h : Outbox.Exact X codec start cols rows pushes takes history) : Outbox.InTime X := by
  intro debt shows ops o now v hr hshow
  obtain ⟨hp, -, hh⟩ := (h.2 Outbox.limits debt shows ops o hr).2.2.1 now v
  rw [ite_eq_left hshow, Outbox.marked] at hh
  split at hh
  · rename_i hany
    exact .inl (by rw [hh, hany])
  · split at hh
    · exact .inl (by rw [hh, restarts_restartAt])
    · rename_i hbehind
      refine .inr ?_
      have hw : Outbox.owed X (X.mark Outbox.limits now o v) = Outbox.owed X o := by
        unfold Outbox.owed
        rw [hp, hh]
        split
        · rfl
        · simp
      rw [hw]
      by_cases hle : Outbox.owed X o ≤ Outbox.limits.redraw
      · exact .inl hle
      · refine .inr fun time ht => ?_
        have hlt : Outbox.limits.redraw < Outbox.owed X o := Nat.lt_of_not_le hle
        have hyoung :
          ¬(Outbox.oldest (!(X.pending o).isEmpty) (X.held o)).getD now + Outbox.limits.staleMs ≤
              now :=
          fun hold => hbehind (by simp [Outbox.behind, hlt, hold])
        rw [hh] at ht
        split at ht
        · rw [ht, Option.getD_some] at hyoung
          exact Nat.lt_of_not_le hyoung
        · cases hold : Outbox.oldest (!(X.pending o).isEmpty) (X.held o) with
          | none =>
            rw [oldest_snoc_mark _ _ hold ht]
            exact Nat.lt_add_of_pos_right (by decide)
          | some first =>
            rw [oldest_append _ _ _ hold] at ht
            rw [hold, Option.getD_some, Option.some.inj ht] at hyoung
            exact Nat.lt_of_not_le hyoung

/-- **What a client is owed is never a second old, or it is drawn anew** (`shown_in_time`). -/
theorem shown_in_time_holds : Outbox.InTime Linger.Session.outbox :=
  inTime_of_exact outbox_exact_holds

/-! ## The wrong outboxes -/

/-- An outbox that cuts a client past the cap is not exact: a client shown nothing, owing nothing,
is cut by the first message under a cap of none. -/
theorem outbox_exact_rejects_cutting_holds :
    ¬Outbox.Exact (Outbox.cutsPast Linger.Session.wire Linger.Session.outbox) Linger.Session.wire
        Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  obtain ⟨o', hs, -⟩ := (h.2 ⟨0, 0, 0⟩ .empty false [] (Box.owing .empty false) rfl).1 .done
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
    ((h.2 ⟨0, 0, 0⟩ .empty true [.send .done] ((Box.owing .empty true).send .done) rfl).2.2.1 0
        (Vt.Vt.init 1 1)).2.2
  exact absurd (congrArg List.isEmpty hm) (by decide)

/-- An outbox that marks nothing is not exact: the end of the events at hand leaves it holding
nothing. -/
theorem outbox_exact_rejects_resuming_holds :
    ¬Outbox.Exact (Outbox.resumes Linger.Session.wire Linger.Session.outbox) Linger.Session.wire
        Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hm :=
    ((h.2 ⟨0, 0, 0⟩ .empty true [] (Box.owing .empty true) rfl).2.2.1 0 (Vt.Vt.init 1 1)).2.2
  exact absurd (congrArg List.isEmpty hm) (by decide)

/-- An outbox that marks under limits as large as what it owes is not exact: past the cap, it
holds a mark and no restart. -/
theorem outbox_exact_rejects_hoarding_holds :
    ¬Outbox.Exact (Outbox.hoards Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hm :=
    ((h.2 ⟨0, 0, 0⟩ ⟨#[0]⟩ true [] (Box.owing ⟨#[0]⟩ true) rfl).2.2.1 0 (Vt.Vt.init 1 1)).2.2
  exact absurd (congrArg (fun l => l.any Held.restarts) hm) (by decide)

/-- An outbox that draws its client anew as soon as it owes more than a redraw takes is not exact:
within the cap, one that owes a byte of the events that just ended holds their mark and no
restart. -/
theorem outbox_exact_rejects_hasty_holds :
    ¬Outbox.Exact (Outbox.hasty Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hm :=
    ((h.2 ⟨1, 0, 1⟩ ⟨#[0]⟩ true [] (Box.owing ⟨#[0]⟩ true) rfl).2.2.1 0 (Vt.Vt.init 1 1)).2.2
  exact absurd (congrArg (fun l => l.any Held.restarts) hm) (by decide)

/-- An outbox under which the daemon reads every request is not exact: it reads past the cap. -/
theorem outbox_exact_rejects_reading_holds :
    ¬Outbox.Exact (Outbox.readsAll Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hr :=
    (h.2 ⟨0, 0, 0⟩ .empty false [.send .done] ((Box.owing .empty false).send .done)
        rfl).2.2.2.2.2.2.2.2.1
  exact absurd hr (by decide)

/-- The outbox the uncounted kill reaches: its client shown output, a mark, output past a cap of
none, and the mark that restarts it from the first mark's counts. -/
abbrev uncountedBox (v : Vt.Vt) : Box :=
  Box.mark ⟨0, 0, 0⟩ 0 ((Box.mark ⟨0, 0, 0⟩ 0 (Box.owing .empty true) v).send (.output [])) v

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
    (h.2 ⟨0, 0, 0⟩ .empty true [.mark 0 v, .send (.output []), .mark 0 v] (uncountedBox v)
          rfl).2.2.2.2.1
      0 (some v) (fun _ => none)
  have hi : Inv (uncountedBox v) :=
    reach_inv ⟨0, 0, 0⟩ [.mark 0 v, .send (.output []), .mark 0 v] _ _ (inv_owing .empty true) rfl
  have hr := (fill_eq 0 (some v) (fun _ => none) (uncountedBox v) hi).1
  have key :
    ((((uncountedBox v).fill 0 (some v) (fun _ => none)).map fun o' =>
            o'.advance
              (Linger.Session.wire.encode
                  (Outbox.missed Vt.Vt.pushes Vt.Vt.takes Render.sbRows (Box.count v)
                    v)).length).map
        fun o' => (o'.pending, o'.shows, o'.held)) =
      ((uncountedBox v).fill 0 (some v) (fun _ => none)).map fun o' =>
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
  Box.mark ⟨0, 0, 0⟩ 0 (((Box.owing .empty true).repaint (Replay.start v)).send (.output [])) v

theorem unsizedBox_held (v : Vt.Vt) : (unsizedBox v).held = [.restart none] := rfl

theorem unsized_absurd (v : Vt.Vt)
    (h :
      Outbox.Exact
        (Outbox.unsized Linger.Session.wire Vt.Vt.colCount Vt.Vt.rowCount Linger.Session.outbox)
        Linger.Session.wire Replay.start Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes
        Render.sbRows) :
    False := by
  have hf :=
    (h.2 ⟨0, 0, 0⟩ .empty true [.repaint (Replay.start v), .send (.output []), .mark 0 v]
          (unsizedBox v) rfl).2.2.2.2.1
      0 (some v) (fun _ => none)
  have hi : Inv (unsizedBox v) :=
    reach_inv ⟨0, 0, 0⟩ [.repaint (Replay.start v), .send (.output []), .mark 0 v] _ _
      (inv_owing .empty true) rfl
  have hr := (fill_eq 0 (some v) (fun _ => none) (unsizedBox v) hi).1
  have key :
    ((((unsizedBox v).fill 0 (some v) (fun _ => none)).map fun o' =>
            o'.advance
              (Linger.Session.wire.encode
                  (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount v)).length).map
        fun o' => (o'.pending, o'.shows, o'.held)) =
      ((unsizedBox v).fill 0 (some v) (fun _ => none)).map fun o' =>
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
  have hm := ((h.2 ⟨0, 0, 0⟩ .empty true [] (Box.owing .empty true) rfl).2.2.2.1 (0, 0)).2.2
  exact absurd (congrArg List.isEmpty hm) (by decide)

/-- An outbox that a write gets somewhere whenever it owes anything is not exact: one that holds a
restart, the events at hand still running, is ready, and no fill commits a frame of it. -/
theorem outbox_exact_rejects_asking_while_owing_holds :
    ¬Outbox.Exact (Outbox.asksWhileOwing Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hr :=
    (h.2 ⟨0, 0, 0⟩ .empty true [.restart (0, 0)] ((Box.owing .empty true).restart (0, 0))
          rfl).2.2.2.2.2.2.2.1
      0 none (fun _ => none)
  exact absurd hr (by decide)

/-- An outbox that a write gets somewhere only while it holds bytes it committed is not exact: one
that holds a message and committed nothing is not ready, and a fill commits the message. -/
theorem outbox_exact_rejects_asking_only_committed_holds :
    ¬Outbox.Exact (Outbox.asksOnlyCommitted Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hr :=
    (h.2 ⟨0, 0, 0⟩ .empty true [.send .done] ((Box.owing .empty true).send .done)
          rfl).2.2.2.2.2.2.2.1
      0 none (fun _ => none)
  exact absurd hr (by decide)

/-- An outbox that a write gets somewhere only once it wrote all it committed is not exact: one
that owes a debt is not ready. -/
theorem outbox_exact_rejects_asking_only_fresh_holds :
    ¬Outbox.Exact (Outbox.asksOnlyFresh Linger.Session.outbox) Linger.Session.wire Replay.start
        Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes Render.sbRows := by
  intro h
  have hr :=
    (h.2 ⟨0, 0, 0⟩ ⟨#[0]⟩ true [] (Box.owing ⟨#[0]⟩ true) rfl).2.2.2.2.2.2.2.1 0 none
      (fun _ => none)
  exact absurd hr (by decide)

/-- The limits of an outbox that waits for the cap however old what it owes is. -/
abbrev patientLimits : Limits := { Outbox.limits with redraw := Outbox.limits.cap }

/-- Under those limits, an outbox that owes no more than the cap is not behind, however old what it
owes is: the end of the events at hand marks it, unless a mark ends what it holds. -/
theorem mark_patient (now : Nat) (b : Box) (v : Vt.Vt) (hb : Inv b) (hs : b.showing = true)
    (hr : b.held.any Held.restarts = false)
    (hle : b.committed.size + (b.held.map Held.weight).sum ≤ Outbox.limits.cap) :
    (b.mark patientLimits now v).held =
      if b.held.getLast?.any Held.marks then b.held else b.held ++ [.mark (Box.count v) now] := by
  rw [(mark_spec patientLimits now b v hb).2.2.1]
  simp [hs, hr, Outbox.marked, Outbox.behind, Nat.not_lt.mpr hle]

theorem patient_absurd (debt : ByteArray) (v : Vt.Vt) (hsize : debt.size = 262145)
    (h : Outbox.InTime (Outbox.patient Linger.Session.outbox)) : False := by
  obtain ⟨hc, hs, -, hi⟩ := mark_spec patientLimits 0 (Box.owing debt true) v (inv_owing debt true)
  have hfirst : ((Box.owing debt true).mark patientLimits 0 v).held = [.mark (Box.count v) 0] :=
    mark_patient 0 (Box.owing debt true) v (inv_owing debt true) rfl rfl
      (by
        show debt.size + 0 ≤ 4194304
        omega)
  obtain ⟨hc', -, -, -⟩ := mark_spec patientLimits 1000 _ v hi
  have hagain :
    (((Box.owing debt true).mark patientLimits 0 v).mark patientLimits 1000 v).held =
      [.mark (Box.count v) 0] := by
    rw [mark_patient 1000 _ v hi hs
        (by
          rw [hfirst]; rfl)
        (by
          rw [hc, hfirst]
          show debt.size + 0 ≤ 4194304
          omega),
      hfirst]
    rfl
  rcases h debt true [.mark 0 v] ((Box.owing debt true).mark patientLimits 0 v) 1000 v rfl hs with
    hany | hle | hyoung
  · replace hany :
      (((Box.owing debt true).mark patientLimits 0 v).mark patientLimits 1000 v).held.any
          Held.restarts =
        true :=
      hany
    rw [hagain] at hany
    cases hany
  · replace hle :
      (((Box.owing debt true).mark patientLimits 0 v).mark patientLimits 1000 v).committed.size +
          ((((Box.owing debt true).mark patientLimits 0 v).mark patientLimits 1000 v).held.map
              Held.weight).sum ≤
        262144 :=
      hle
    rw [hc', hc, hagain] at hle
    have : debt.size + 0 ≤ 262144 := hle
    omega
  · replace hyoung :
      ∀ time : Nat,
        Outbox.oldest (!((Box.owing debt true).mark patientLimits 0 v).committed.isEmpty)
              (((Box.owing debt true).mark patientLimits 0 v).mark patientLimits 1000 v).held =
            some time →
          1000 < time + 1000 :=
      hyoung
    rw [hagain, hc] at hyoung
    have hfull : (!debt.isEmpty) = true := by simp [ByteArray.isEmpty, hsize]
    exact
      absurd
        (hyoung 0
          (by
            show Outbox.oldest (!debt.isEmpty) _ = _; rw [hfull]; rfl))
        (by decide)

/-- An outbox that waits for the cap, however old what it owes is, lets what it owes grow a second
old: one that owes a byte more than a redraw takes, marked as those events ended and again a second
later, holds no restart. -/
theorem shown_in_time_rejects_patient_holds :
    ¬Outbox.InTime (Outbox.patient Linger.Session.outbox) :=
  patient_absurd ⟨Array.replicate 262145 0⟩ (Vt.Vt.init 1 1) Array.size_replicate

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
