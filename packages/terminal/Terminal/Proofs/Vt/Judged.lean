module

import all Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Pushes
import all Terminal.Proofs.Vt.Relaid
import all Terminal.Proofs.Vt.Pads

/-! # A live terminal's rows end as the decoder's door judges them

Rows end as the door judges them (`Vt.endsJudged`) when each that does not end hard is as wide as
the row after it, each that ends padded keeps its pad before it, and the last ends hard
(`endsLoaded_iff`). Every state a live session holds has its ends judged
(`judged_of_liveReachable`). -/

namespace Terminal.Vt

/-! ## Rows as wide as the rows after them -/

/-- Each row of `L` that does not end hard is as wide as the row after it. -/
def WidthsBefore : List (Row × End) → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => (a.2 ≠ .hard → a.1.size = b.1.size) ∧ WidthsBefore (b :: l)

theorem widthsBefore_nil : WidthsBefore [] := trivial

theorem widthsBefore_single (a : Row × End) : WidthsBefore [a] := trivial

theorem widthsBefore_cons_cons {a b : Row × End} {l : List (Row × End)} :
    WidthsBefore (a :: b :: l) ↔ (a.2 ≠ .hard → a.1.size = b.1.size) ∧ WidthsBefore (b :: l) :=
  Iff.rfl

theorem WidthsBefore.tail {a : Row × End} {l : List (Row × End)} (h : WidthsBefore (a :: l)) :
    WidthsBefore l := by
  cases l with
  | nil => exact widthsBefore_nil
  | cons b l => exact (widthsBefore_cons_cons.mp h).2

theorem WidthsBefore.drop :
    ∀ (n : Nat) {L : List (Row × End)}, WidthsBefore L → WidthsBefore (L.drop n)
  | 0, _, h => h
  | _ + 1, [], _ => widthsBefore_nil
  | n + 1, _ :: _, h => WidthsBefore.drop n h.tail

/-- Rows side by side are as wide as the rows after them when each part is, and the first part's
last, when it does not end hard, is as wide as the second's first. -/
theorem widthsBefore_append :
    ∀ (A B : List (Row × End)),
      WidthsBefore (A ++ B) ↔
        WidthsBefore A ∧
          WidthsBefore B ∧ ∀ p ∈ A.getLast?, ∀ q ∈ B.head?, p.2 ≠ .hard → p.1.size = q.1.size
  | [], B => ⟨fun h => ⟨widthsBefore_nil, h, fun p hp => by simp at hp⟩, fun h => h.2.1⟩
  | [a], [] =>
    ⟨fun _ => ⟨widthsBefore_single a, widthsBefore_nil, fun _ _ q hq => by simp at hq⟩, fun _ =>
      widthsBefore_single a⟩
  | [a], b :: B => by
    show WidthsBefore (a :: b :: B) ↔ _
    rw [widthsBefore_cons_cons]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨widthsBefore_single a, h2, fun p hp q hq hne => ?_⟩
      have hp' : p = a := (Option.some.inj hp).symm
      have hq' : q = b := (Option.some.inj hq).symm
      subst hp' hq'
      exact h1 hne
    · rintro ⟨-, h2, h3⟩
      exact ⟨fun hne => h3 a (by simp) b (by simp) hne, h2⟩
  | a :: a' :: A, B => by
    show WidthsBefore (a :: a' :: (A ++ B)) ↔ _
    rw [widthsBefore_cons_cons, ← List.cons_append, widthsBefore_append (a' :: A) B,
      widthsBefore_cons_cons, List.getLast?_cons_cons]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem widthsBefore_of_size {c : Nat} :
    ∀ {L : List (Row × End)}, (∀ q ∈ L, q.1.size = c) → WidthsBefore L
  | [], _ => widthsBefore_nil
  | [a], _ => widthsBefore_single a
  | a :: b :: _, h =>
    widthsBefore_cons_cons.mpr
      ⟨fun _ =>
        (h a List.mem_cons_self).trans (h b (List.mem_cons_of_mem _ List.mem_cons_self)).symm,
        widthsBefore_of_size fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

theorem WidthsBefore.take {L : List (Row × End)} (h : WidthsBefore L) (n : Nat) :
    WidthsBefore (L.take n) := by
  rw [← List.take_append_drop n L] at h
  exact ((widthsBefore_append _ _).mp h).1

/-- Rows keep their widths before the rows after them once the last ends otherwise. -/
theorem WidthsBefore.setLast {L : List (Row × End)} (h : WidthsBefore L) (f : End → End) :
    WidthsBefore (L.dropLast ++ L.getLast?.toList.map fun p => (p.1, f p.2)) := by
  rcases List.eq_nil_or_concat L with hL | ⟨L', q, hL⟩
  · subst hL; exact widthsBefore_nil
  · subst hL
    simp only [List.concat_eq_append] at h
    simp only [List.concat_eq_append, List.dropLast_concat, List.getLast?_concat,
      Option.toList_some, List.map_cons, List.map_nil]
    have h' := (widthsBefore_append L' [q]).mp h
    refine (widthsBefore_append L' [(q.1, f q.2)]).mpr ⟨h'.1, widthsBefore_single _, ?_⟩
    intro p hp r hr hne
    rw [mem_head_single hr]
    exact h'.2.2 p hp q (by simp) hne

theorem WidthsBefore.unpadNewest {L : List (Row × End)} (h : WidthsBefore L) :
    WidthsBefore (Ref.unpadNewest L) := h.setLast Ref.unpadded

/-- The last of rows whose last ends otherwise is as wide as `c` when it does not end hard, if the
last was whenever its new end is not hard. -/
theorem last_setLast {L : List (Row × End)} {c : Nat} (f : End → End)
    (h : ∀ q ∈ L.getLast?, f q.2 ≠ .hard → q.1.size = c) :
    ∀ q ∈ (L.dropLast ++ L.getLast?.toList.map fun p => (p.1, f p.2)).getLast?,
      q.2 ≠ .hard → q.1.size = c := by
  intro r hr hne
  rcases List.eq_nil_or_concat L with hL | ⟨L', q, hL⟩
  · subst hL; simp at hr
  · subst hL
    simp only [List.concat_eq_append, List.dropLast_concat, List.getLast?_concat,
      Option.toList_some, List.map_cons, List.map_nil] at hr
    have hr' : r = (q.1, f q.2) := (Option.some.inj hr).symm
    subst hr'
    exact h q (by simp) hne

theorem ne_hard_of_unpadded {e : End} (h : Ref.unpadded e ≠ .hard) : e ≠ .hard := by
  cases e with
  | hard => exact (h rfl).elim
  | soft => exact nofun
  | padded => exact nofun

theorem mem_getLast?_of_newest {α : Type} {n : Nat} {L : List α} {q : α}
    (h : q ∈ (newest n L).getLast?) : q ∈ L.getLast? := by
  unfold newest at h
  rw [List.getLast?_drop] at h
  split at h
  · simp at h
  · exact h

/-- Rows equal to the newest rows of rows as wide as the rows after them are so too. -/
theorem widthsBefore_of_eq_newest {X L : List (Row × End)} {n : Nat} (hX : X = newest n L)
    (hL : WidthsBefore L) : WidthsBefore X := by
  subst hX
  unfold newest
  exact hL.drop _

/-! ## Rows as the door keeps them -/

theorem padsBefore_cons_cons {a b : Row × End} {l : List (Row × End)} :
    PadsBefore (a :: b :: l) ↔
      (a.2 = .padded → Ref.padsBefore a.1 b.1 = true) ∧ PadsBefore (b :: l) :=
  linked_cons_cons (R := fun a b => Ref.padsBefore a b = true)

/-- The door keeps an end before a row as it is when the row, ending other than hard, is as wide
as the row after it, and, ending padded, keeps its pad before it. -/
theorem loadedEnd_eq_iff (row next : Row) (e : End) :
    Ref.loadedEnd row next e = e ↔
      (e ≠ .hard → row.size = next.size) ∧ (e = .padded → Ref.padsBefore row next = true) := by
  cases e with
  | hard => exact ⟨fun _ => ⟨fun h => (h rfl).elim, nofun⟩, fun _ => rfl⟩
  | soft =>
    by_cases hs : row.size = next.size
    · simp [Ref.loadedEnd, hs]
    · simp [Ref.loadedEnd, hs]
  | padded =>
    by_cases hs : row.size = next.size
    · by_cases hp : Ref.padsBefore row next = true
      · simp [Ref.loadedEnd, hs, hp]
      · simp [Ref.loadedEnd, hs, hp]
    · simp [Ref.loadedEnd, hs]

/-- **Rows end as the door keeps them** when each that does not end hard is as wide as the row
after it, each that ends padded keeps its pad before it, and the last ends hard. -/
theorem endsLoaded_iff :
    ∀ L : List (Row × End),
      endsLoaded L = true ↔ WidthsBefore L ∧ PadsBefore L ∧ ∀ q ∈ L.getLast?, q.2 = .hard
  | [] =>
    ⟨fun _ =>
      ⟨widthsBefore_nil, linked_nil (fun a b => Ref.padsBefore a b = true), fun q hq => by
        simp at hq⟩,
      fun _ => rfl⟩
  | [r] => by
    rw [endsLoaded_cons]
    constructor
    · rintro ⟨h1, -⟩
      refine
        ⟨widthsBefore_single r, linked_single (fun a b => Ref.padsBefore a b = true) r, fun q hq =>
          ?_⟩
      rw [← Option.some.inj hq]
      exact h1
    · rintro ⟨-, -, hl⟩
      exact ⟨hl r (by simp), rfl⟩
  | r :: next :: rest => by
    rw [endsLoaded_cons, endsLoaded_iff (next :: rest), widthsBefore_cons_cons,
      padsBefore_cons_cons, List.getLast?_cons_cons]
    show (Ref.loadedEnd r.1 next.1 r.2 = r.2 ∧ _) ↔ _
    rw [loadedEnd_eq_iff]
    exact
      ⟨fun ⟨⟨hw, hp⟩, hw', hp', hl⟩ => ⟨⟨hw, hw'⟩, ⟨hp, hp'⟩, hl⟩, fun ⟨⟨hw, hw'⟩, ⟨hp, hp'⟩, hl⟩ =>
        ⟨⟨hw, hp⟩, hw', hp', hl⟩⟩

/-- The last entry of a linked list's first part, ending padded, stands in `R` to the second's
first. -/
theorem Linked.joint_head {R : Row → Row → Prop} {A B : List (Row × End)} (h : Linked R (A ++ B)) :
    ∀ p ∈ A.getLast?, p.2 = .padded → ∀ q ∈ B.head?, R p.1 q.1 := by
  intro p hp hpad q hq
  cases B with
  | nil => simp at hq
  | cons b B =>
    rw [← Option.some.inj hq]
    have h' : Linked R ((A ++ [b]) ++ B) := by rwa [List.append_assoc, List.singleton_append]
    exact h'.left.joint p hp hpad

theorem ended_ring (r : Ring) : ended r.toList r.endsList = historyOf r :=
  ended_eq_zip _ _ ((ring_toList_length r).trans (ring_endsList_length r).symm)

theorem size_of_mem_rowsEnded {g : Array Row} {es : Array End} {rows cols : Nat} {p : Pen}
    (hg : GridOk cols rows g) : ∀ q ∈ rowsEnded g es rows cols p, q.1.size = cols := by
  intro q hq
  unfold rowsEnded at hq
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
  have hy' := List.mem_range.mp hy
  show (g.getD y (blankRow cols p)).size = cols
  rw [getD_in (blankRow cols p) #[]
      (by
        rw [hg.1]; exact hy')]
  exact (rowOk_of_gridOk hg hy').size

theorem head_rowsEnded {g : Array Row} {es : Array End} {rows cols : Nat} {p : Pen}
    (h0 : 0 < rows) :
    (rowsEnded g es rows cols p).head? = some (g.getD 0 (blankRow cols p), endOf es rows 0) := by
  unfold rowsEnded
  exact head?_map_range _ h0

theorem getLast?_rowsEnded {g : Array Row} {es : Array End} {rows cols : Nat} {p : Pen}
    (h0 : 0 < rows) :
    (rowsEnded g es rows cols p).getLast? =
      some (g.getD (rows - 1) (blankRow cols p), endOf es rows (rows - 1)) := by
  unfold rowsEnded
  rw [List.getLast?_map, List.getLast?_range, ite_eq_right (by omega), Option.map_some]

theorem endOf_top (es : Array End) (rows : Nat) : endOf es rows (rows - 1) = .hard := by
  unfold endOf
  rw [ite_eq_right (by omega)]

theorem padsBefore_rowsEnded {g : Array Row} {es : Array End} {rows cols : Nat} {p : Pen}
    (hs : g.size = rows) : PadsBefore (rowsEnded g es rows cols p) ↔ ChainOk rows g es := by
  have hget :
    ∀ i,
      i < rows → (rowsEnded g es rows cols p).getD i default = (g.getD i #[], endOf es rows i) := by
    intro i hi
    unfold rowsEnded
    rw [getD_list_map_range _ hi, getD_in (g := g) (y := i) (blankRow cols p) #[] (by omega)]
  constructor
  · intro h y hy
    have hlt := endOf_lt hy
    have hp :=
      h y
        (by
          rw [length_rowsEnded]; exact hlt)
        (by
          rw [hget y (by omega)]; exact hy)
    rw [hget y (by omega), hget (y + 1) hlt] at hp
    exact hp
  · intro h i hi hp
    rw [length_rowsEnded] at hi
    have hp' : endOf es rows i = .padded := by
      rw [hget i (by omega)] at hp
      exact hp
    rw [hget i (by omega), hget (i + 1) hi]
    exact h i hp'

/-- **The rows of a screen after a history's end as the door keeps them** when the history's rows
are as wide as the rows after them, the newest, when it does not end hard, as wide as the screen,
and their padded ends, the screen's and the newest's before the screen's first row, keep their
pads. -/
theorem endsLoaded_rowsEnded {H : List (Row × End)} {g : Array Row} {es : Array End}
    {rows cols : Nat} {p : Pen} (hg : GridOk cols rows g) (h0 : 0 < rows) :
    endsLoaded (H ++ rowsEnded g es rows cols p) = true ↔
      WidthsBefore H ∧
        (∀ q ∈ H.getLast?, q.2 ≠ .hard → q.1.size = cols) ∧
        PadsBefore H ∧ ChainOk rows g es ∧ Joins H (g.getD 0 #[]) := by
  have h00 : g.getD 0 (blankRow cols p) = g.getD 0 #[] :=
    getD_in _ _
      (by
        rw [hg.1]; exact h0)
  have hS : (rowsEnded g es rows cols p).head? = some (g.getD 0 #[], endOf es rows 0) := by
    rw [head_rowsEnded h0, h00]
  have hs0 : (g.getD 0 #[], endOf es rows 0) ∈ (rowsEnded g es rows cols p).head? :=
    Option.mem_def.mpr hS
  have hsz := size_of_mem_rowsEnded (es := es) (p := p) hg
  have hlast : ∀ q ∈ (H ++ rowsEnded g es rows cols p).getLast?, q.2 = .hard := by
    intro q hq
    rw [List.getLast?_append, getLast?_rowsEnded h0, Option.some_or] at hq
    rw [← Option.some.inj hq]
    exact endOf_top es rows
  rw [endsLoaded_iff, widthsBefore_append]
  constructor
  · rintro ⟨⟨hw, -, hj⟩, hp, -⟩
    refine
      ⟨hw, fun q hq hne => (hj q hq _ hs0 hne).trans (hsz _ (List.mem_of_mem_head? hs0)),
        hp.linked.left.padsBefore, (padsBefore_rowsEnded hg.1).mp hp.linked.right.padsBefore,
        fun q hq hpad => hp.linked.joint_head q hq hpad _ hs0⟩
  · rintro ⟨hw, hwl, hp, hc, hj⟩
    refine
      ⟨⟨hw, widthsBefore_of_size hsz, fun q hq s hs hne =>
          (hwl q hq hne).trans (hsz s (List.mem_of_mem_head? hs)).symm⟩,
        ?_, hlast⟩
    refine
      (Linked.append hp.linked ((padsBefore_rowsEnded hg.1).mpr hc).linked fun q hq hpad s hs =>
          ?_).padsBefore
    rw [hS] at hs
    rw [← Option.some.inj hs]
    exact hj q hq hpad

/-- A screen's rows alone end as the door keeps them when their padded ends keep their pads. -/
theorem endsLoaded_screen {g : Array Row} {es : Array End} {rows cols : Nat} {p : Pen}
    (hg : GridOk cols rows g) (h0 : 0 < rows) :
    endsLoaded (rowsEnded g es rows cols p) = true ↔ ChainOk rows g es := by
  have h := endsLoaded_rowsEnded (H := []) (es := es) (p := p) hg h0
  rw [List.nil_append] at h
  rw [h]
  exact
    ⟨fun h' => h'.2.2.2.1, fun hc =>
      ⟨widthsBefore_nil, fun q hq => by simp at hq,
        linked_nil (fun a b => Ref.padsBefore a b = true), hc, fun q hq => by simp at hq⟩⟩

/-! ## Heads of laid-out rows -/

/-- A laid-out row keeps its head through a fit. -/
theorem fitHead_of_laid {row : Row} (h : Ref.laid row = true) : FitHead row := by
  intro h2
  have h2' : (row.getD 0 default).width = 2 := h2
  by_cases hs : 0 < row.size
  · have hl := (laid_iff row).mp h 0 hs
    unfold LaidAt at hl
    rw [ite_eq_right (show ¬(row.getD 0 default).width = 0 by omega)] at hl
    refine ⟨?_, (hl.2 h2').2⟩
    have hw : (Ref.glyphOf (row.getD 0 default)).width = 2 := by
      rw [← hl.1]; exact h2'
    unfold Ref.glyphOf at hw
    show
      Ref.glyphWidth (printableChar (row.getD 0 default).base)
          (Ref.keptMarks (printableChar (row.getD 0 default).base) (row.getD 0 default).marks) =
        2
    by_cases hp :
      Render.Printable (row.getD 0 default).base ∧ Ref.width (row.getD 0 default).base ≠ 0
    · rw [ite_eq_left hp] at hw
      unfold printableChar Render.scrub
      rw [ite_eq_left hp.1]
      exact hw
    · rw [ite_eq_right hp] at hw
      simp at hw
  · have he : row = #[] := Array.eq_empty_of_size_eq_zero (by omega)
    subst he
    exact absurd h2' (by decide)

/-- The rows of a laid-out history keep their heads through a fit. -/
theorem heads_of_laid {r : Ring} (h : ∀ x ∈ r.toList, Ref.laid x = true) : Heads (historyOf r) := by
  intro i hi _
  have hm : (historyOf r).getD (i + 1) default ∈ historyOf r := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hx : ((historyOf r).getD (i + 1) default).1 ∈ r.toList := by
    rw [← historyOf_fst r]
    exact List.mem_map_of_mem hm
  exact fitHead_of_laid (h _ hx)

/-! ## The widths of a live terminal's history -/

/-- The history's rows are as wide as the door keeps them before the main screen: at most
`sbCap`, each that does not end hard as wide as the row after it, and the newest, when it does not
end hard, as wide as the screen. -/
structure WidthsOk (v : Vt) : Prop where
  /-- The history holds `sbCap` rows at most. -/
  le : (historyOf v.sb).length ≤ sbCap
  /-- Each row of the history that does not end hard is as wide as the row after it. -/
  even : WidthsBefore (historyOf v.sb)
  /-- The history's newest row, when it does not end hard, is as wide as the screen. -/
  last : ∀ q ∈ (historyOf v.sb).getLast?, q.2 ≠ .hard → q.1.size = v.cols

namespace WidthsOk

/-- An operation that keeps the history and the screen's width keeps the history's widths. -/
theorem of_sb {v w : Vt} (h : WidthsOk v) (hsb : w.sb = v.sb) (hc : w.cols = v.cols) :
    WidthsOk w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hsb]; exact h.le
  · rw [hsb]; exact h.even
  · rw [hsb, hc]; exact h.last

theorem of_dims {v w : Vt} (h : WidthsOk v) (hsb : w.sb = v.sb) (hd : dims w = dims v) :
    WidthsOk w := h.of_sb hsb (congrArg Prod.fst hd)

/-- An empty history keeps its widths. -/
theorem of_empty {w : Vt} (hsb : w.sb = {}) : WidthsOk w := by
  have hH : historyOf w.sb = [] := by
    rw [hsb]; exact historyOf_empty
  refine ⟨?_, ?_, ?_⟩
  · rw [hH]; exact Nat.zero_le _
  · rw [hH]; exact widthsBefore_nil
  · rw [hH]; intro q hq; simp at hq

/-- Softening the history's newest row, when it ends padded, keeps its widths. -/
theorem soften {v w : Vt} (h : WidthsOk v) {b : Bool} (hsb : w.sb = v.sb.softenNewest b)
    (hb : b = true → v.sb.newestPadded = true) (hc : w.cols = v.cols) : WidthsOk w := by
  cases b with
  | false => exact h.of_sb (by rw [hsb, Ring.softenNewest_false]) hc
  | true =>
    have hH : historyOf w.sb = Ref.unpadNewest (historyOf v.sb) := by
      have hs := historyOf_softenNewest v.sb
      rw [hb rfl] at hs
      rw [hsb]
      exact hs
    refine ⟨?_, ?_, ?_⟩
    · rw [historyOf_length, hsb]
      show v.sb.data.size ≤ sbCap
      rw [← historyOf_length]
      exact h.le
    · rw [hH]; exact h.even.unpadNewest
    · rw [hH, hc]
      exact last_setLast Ref.unpadded fun q hq hne => h.last q hq (ne_hard_of_unpadded hne)

/-- Pushing a row as wide as the screen keeps the history's widths. -/
theorem push {v w : Vt} (h : WidthsOk v) {row : Row} {e : End} (hrow : row.size = v.cols)
    (hsb : w.sb = v.sb.push row e) (hc : w.cols = v.cols) : WidthsOk w := by
  have hle : v.sb.data.size ≤ sbCap := by
    rw [← historyOf_length]; exact h.le
  have hH : historyOf w.sb = newest sbCap (historyOf v.sb ++ [(row, e)]) := by
    rw [hsb, historyOf_push _ _ _ hle]
  refine ⟨?_, ?_, ?_⟩
  · rw [hH]; exact length_newest_le _ _
  · have hj :
      ∀ p ∈ (historyOf v.sb).getLast?,
        ∀ q ∈ [(row, e)].head?, p.2 ≠ .hard → p.1.size = q.1.size := by
      intro p hp q hq hne
      rw [h.last p hp hne, mem_head_single hq]
      exact hrow.symm
    exact
      widthsBefore_of_eq_newest hH
        ((widthsBefore_append _ _).mpr ⟨h.even, widthsBefore_single _, hj⟩)
  · rw [hH, hc, getLast?_newest_push _ _ (n := sbCap) (by decide)]
    intro q hq _
    rw [← Option.some.inj hq]
    exact hrow

/-- Rule A keeps the history's widths. -/
theorem unpadAbove {v : Vt} (h : WidthsOk v) (y : Nat) (on : Bool) : WidthsOk (v.unpadAbove y on) :=
  h.soften rfl
    (fun hb => by
      simp only [Bool.and_eq_true] at hb; exact hb.1.2)
    rfl

theorem scrollDownIn {v : Vt} (h : WidthsOk v) (t b : Nat) : WidthsOk (v.scrollDownIn t b) :=
  h.soften rfl
    (fun hb => by
      simp only [Bool.and_eq_true] at hb; exact hb.2)
    rfl

theorem scrollDown {v : Vt} (h : WidthsOk v) : WidthsOk v.scrollDown := h.scrollDownIn _ _

theorem clearPending {v : Vt} (h : WidthsOk v) : WidthsOk v.clearPending := h.of_sb rfl rfl

theorem carriageReturn {v : Vt} (h : WidthsOk v) : WidthsOk v.carriageReturn := h.of_sb rfl rfl

theorem backspace {v : Vt} (h : WidthsOk v) : WidthsOk v.backspace :=
  h.of_dims (Pushes.sb_backspace v) (dims_backspace v)

theorem tab {v : Vt} (h : WidthsOk v) : WidthsOk v.tab := h.of_dims (Pushes.sb_tab v) (dims_tab v)

theorem backTab {v : Vt} (h : WidthsOk v) : WidthsOk v.backTab :=
  h.of_dims (Pushes.sb_backTab v) (dims_backTab v)

theorem moveTo {v : Vt} (h : WidthsOk v) (x y : Nat) : WidthsOk (v.moveTo x y) :=
  h.of_dims (Pushes.sb_moveTo v x y) (dims_moveTo v x y)

theorem applySgr {v : Vt} (h : WidthsOk v) (ps : List (Nat × Bool)) :
    WidthsOk (v.applySgr ps) := h.of_dims (Pushes.sb_applySgr v ps) (dims_applySgr v ps)

theorem setModes {v : Vt} (h : WidthsOk v) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    WidthsOk (v.setModes priv ps on) :=
  h.of_dims (Pushes.sb_setModes v priv ps on) (dims_setModes v priv ps on)

theorem restoreMode {v : Vt} (h : WidthsOk v) (n : Nat) : WidthsOk (v.restoreMode n) :=
  h.of_dims (Pushes.sb_restoreMode v n) (dims_restoreMode v n)

theorem saveMode {v : Vt} (h : WidthsOk v) (n : Nat) : WidthsOk (v.saveMode n) :=
  h.of_dims (Pushes.sb_saveMode v n) (dims_saveMode v n)

theorem oscFinish {v : Vt} (h : WidthsOk v) (acc : Array UInt8) : WidthsOk (v.oscFinish acc) :=
  h.of_dims (Pushes.sb_oscFinish v acc) (dims_oscFinish v acc)

theorem foldl {α : Type} {f : Vt → α → Vt} (hf : ∀ w a, WidthsOk w → WidthsOk (f w a)) :
    ∀ (l : List α) {v : Vt}, WidthsOk v → WidthsOk (l.foldl f v)
  | [], _, h => h
  | a :: l, _, h => foldl hf l (hf _ a h)

theorem foldlR {α : Type} {f : Vt → α → Vt}
    (hf : ∀ w a, Renderable w → WidthsOk w → WidthsOk (f w a))
    (hg : ∀ w a, Renderable w → Renderable (f w a)) :
    ∀ (l : List α) {v : Vt}, Renderable v → WidthsOk v → WidthsOk (l.foldl f v)
  | [], _, _, h => h
  | a :: l, v, hr, h => foldlR hf hg l (hg v a hr) (hf v a hr h)

theorem repeatAtMost {f : Vt → Vt} (hf : ∀ w, WidthsOk w → WidthsOk (f w)) (cap count : Nat)
    {v : Vt} (h : WidthsOk v) : WidthsOk (v.repeatAtMost cap count f) :=
  foldl (fun w _ hw => hf w hw) _ h

/-! ### The scrolls -/

/-- A scroll up keeps the history's widths. -/
theorem scrollUpPush {v : Vt} (hr : Renderable v) (h : WidthsOk v) (t b : Nat) (a : Bool)
    (e : End) : WidthsOk (v.scrollUpPush t b a e) := by
  rw [scrollUpPush_eq]
  refine WidthsOk.unpadAbove ?_ _ _
  by_cases hp : (t == 0 && v.altGrid.isNone && a) = true
  · refine h.push (e := e) (rowOk_getRow hr t).size ?_ rfl
    unfold scrollRaw
    exact ite_eq_left hp
  · refine h.of_sb ?_ rfl
    unfold scrollRaw
    exact ite_eq_right hp

theorem scrollUpIn {v : Vt} (hr : Renderable v) (h : WidthsOk v) (t b : Nat) (a : Bool) :
    WidthsOk (v.scrollUpIn t b a) := scrollUpPush hr h t b a _

theorem scrollUp {v : Vt} (hr : Renderable v) (h : WidthsOk v) : WidthsOk v.scrollUp :=
  scrollUpIn hr h _ _ _

/-- DL's scroll keeps the history's widths. -/
theorem scrollUpIn_false {v : Vt} (h : WidthsOk v) (t b : Nat) :
    WidthsOk (v.scrollUpIn t b false) := by
  show WidthsOk (v.scrollUpPush t b false (v.rowEnd t))
  rw [scrollUpPush_eq]
  refine WidthsOk.unpadAbove ?_ _ _
  refine h.of_sb ?_ rfl
  unfold scrollRaw
  exact ite_eq_right (by simp)

theorem lineFeed {v : Vt} (hr : Renderable v) (h : WidthsOk v) : WidthsOk v.lineFeed := by
  have hrc := renderable_clearPending hr
  have hc := h.clearPending
  unfold Vt.lineFeed
  dsimp only
  split
  · exact scrollUp hrc hc
  · split
    · exact hc.of_sb rfl rfl
    · exact hc

theorem reverseIndex {v : Vt} (h : WidthsOk v) : WidthsOk v.reverseIndex := by
  have hc := h.clearPending
  unfold Vt.reverseIndex
  dsimp only
  split
  · exact hc.scrollDown
  · exact hc.of_sb rfl rfl

theorem insertLines {v : Vt} (h : WidthsOk v) (n : Nat) : WidthsOk (v.insertLines n) := by
  unfold Vt.insertLines
  split
  · exact h
  · exact (repeatAtMost (fun _ hw => hw.scrollDownIn _ _) _ _ h).carriageReturn

theorem deleteLines {v : Vt} (h : WidthsOk v) (n : Nat) : WidthsOk (v.deleteLines n) := by
  unfold Vt.deleteLines
  split
  · exact h
  · exact (repeatAtMost (fun _ hw => hw.scrollUpIn_false _ _) _ _ h).carriageReturn

/-! ### The erases -/

theorem eraseRowSpan {v : Vt} (h : WidthsOk v) (y a b : Nat) : WidthsOk (v.eraseRowSpan y a b) := by
  unfold Vt.eraseRowSpan
  dsimp only
  refine WidthsOk.unpadAbove ?_ _ _
  exact h.of_sb rfl rfl

theorem eraseLine {v : Vt} (h : WidthsOk v) (m : Nat) : WidthsOk (v.eraseLine m) := by
  unfold Vt.eraseLine
  split
  iterate 3 exact h.eraseRowSpan _ _ _
  exact h

/-- An erase of the screen keeps the history's widths. -/
theorem eraseScreen {v : Vt} (h : WidthsOk v) (m : Nat) : WidthsOk (v.eraseScreen m) := by
  unfold Vt.eraseScreen
  split
  · dsimp only
    refine foldl ?_ _ (h.eraseLine 0)
    intro _ _ hw
    exact hw.eraseRowSpan _ _ _
  · dsimp only
    refine foldl ?_ _ (h.eraseLine 1)
    intro _ _ hw
    exact hw.eraseRowSpan _ _ _
  · refine foldl ?_ _ h
    intro _ _ hw
    exact hw.eraseRowSpan _ _ _
  · exact of_empty rfl
  · exact h

theorem deleteChars {v : Vt} (h : WidthsOk v) (n : Nat) : WidthsOk (v.deleteChars n) := by
  unfold Vt.deleteChars
  dsimp only
  refine WidthsOk.unpadAbove ?_ _ _
  exact h.of_sb rfl rfl

theorem insertChars {v : Vt} (h : WidthsOk v) (n : Nat) : WidthsOk (v.insertChars n) := by
  unfold Vt.insertChars
  dsimp only
  refine WidthsOk.unpadAbove ?_ _ _
  exact h.of_sb rfl rfl

theorem eraseChars {v : Vt} (h : WidthsOk v) (n : Nat) : WidthsOk (v.eraseChars n) :=
  h.eraseRowSpan _ _ _

/-! ### Printing -/

/-- A wrap keeps the history's widths. -/
theorem wrapEnding {v : Vt} (hr : Renderable v) (h : WidthsOk v) (e : End) :
    WidthsOk (v.wrapEnding e) := by
  have hrc := renderable_carriageReturn hr
  have hc := h.carriageReturn
  have hl := lineFeed hrc hc
  unfold Vt.wrapEnding
  split
  · split
    · exact hl.of_sb rfl rfl
    · exact scrollUpPush hrc hc _ _ _ _
  · split
    · exact hl.of_sb rfl rfl
    · exact hl

theorem printWrap {v : Vt} (hr : Renderable v) (h : WidthsOk v) : WidthsOk v.printWrap := by
  unfold Vt.printWrap
  split
  · split
    · exact wrapEnding hr h _
    · exact h
  · exact h.clearPending

theorem printWideWrap {v : Vt} (hr : Renderable v) (h : WidthsOk v) (w : Nat) :
    WidthsOk (v.printWideWrap w) := by
  unfold Vt.printWideWrap
  split
  · have hm :
      Renderable
        ((v.putCell v.cursor.x v.cursor.y (Cell.erased v.pen)).mendRow v.cursor.x v.cursor.y) :=
      renderable_write_mend hr v.cursor.x v.cursor.y
        (fun u => u.putCell v.cursor.x v.cursor.y (Cell.erased v.pen))
        (gridOkExcept_putCell (gridOkExcept_of_gridOk _ hr.main) _ _ (cellOk_erased v.pen))
        (fun j hj _ => at_write_ne _ _ _ _ _ hj _) rfl rfl rfl rfl
    have hw :
      WidthsOk
        ((v.putCell v.cursor.x v.cursor.y (Cell.erased v.pen)).mendRow v.cursor.x v.cursor.y) :=
      h.of_sb (by rw [frame_mendRow, frame_putCell]) (by rw [frame_mendRow, frame_putCell])
    exact wrapEnding (renderable_unpadAbove hm _ _) (hw.unpadAbove _ _) _
  · exact h

/-- The end of a print keeps the history's widths, whatever character it keeps for REP. -/
theorem printEnd {u : Vt} {l : Option Char} (h : WidthsOk u) :
    WidthsOk { u.unpadAbove u.cursor.y with last := l } :=
  (h.unpadAbove u.cursor.y true).of_sb rfl rfl

/-- An early wrap keeps the history's widths. -/
theorem wrapEarly {v : Vt} (hr : Renderable v) (h : WidthsOk v) (p : Pen) :
    WidthsOk (v.wrapEarly p) := by
  have hm :
    Renderable ((v.putCell v.cursor.x v.cursor.y (Cell.erased p)).mendRow v.cursor.x v.cursor.y) :=
    renderable_write_mend hr v.cursor.x v.cursor.y
      (fun u => u.putCell v.cursor.x v.cursor.y (Cell.erased p))
      (gridOkExcept_putCell (gridOkExcept_of_gridOk _ hr.main) _ _ (cellOk_erased p))
      (fun j hj _ => at_write_ne _ _ _ _ _ hj _) rfl rfl rfl rfl
  have hw :
    WidthsOk ((v.putCell v.cursor.x v.cursor.y (Cell.erased p)).mendRow v.cursor.x v.cursor.y) :=
    h.of_sb (by rw [frame_mendRow, frame_putCell]) (by rw [frame_mendRow, frame_putCell])
  exact wrapEnding (renderable_unpadAbove hm _ _) (hw.unpadAbove _ _) _

/-- Laying a glyph two columns wide keeps the history's widths. -/
theorem layWide {v : Vt} (h : WidthsOk v) (g : Cell) : WidthsOk (v.layWide g) := by
  unfold Vt.layWide
  dsimp only
  split
  · refine WidthsOk.unpadAbove ?_ _ _
    exact h.of_sb rfl rfl
  · refine WidthsOk.unpadAbove ?_ _ _
    exact h.of_sb rfl rfl

/-- A mark that widens its glyph keeps the history's widths. -/
theorem printWiden {v : Vt} (hr : Renderable v) (h : WidthsOk v) (c : Char) :
    WidthsOk (v.printWiden c) := by
  have hc :
    Renderable
      { v with
        cursor :=
          { v.cursor with
            x := v.markCol, pending := false, armed := false } } :=
    renderable_congr hr rfl rfl rfl rfl rfl
  have hw :
    WidthsOk
      { v with
        cursor :=
          { v.cursor with
            x := v.markCol, pending := false, armed := false } } :=
    h.of_sb rfl rfl
  unfold Vt.printWiden
  dsimp only
  split
  · exact hw.layWide _
  · split
    · exact (wrapEarly hc hw _).layWide _
    · exact h

/-- Printing keeps the history's widths. -/
theorem print {v : Vt} (hr : Renderable v) (h : WidthsOk v) (ch : Char) :
    WidthsOk (v.print ch) := by
  have hj :
    WidthsOk
      (if v.widens (v.printChar ch) then v.printWiden (v.printChar ch)
      else v.printMark (v.printChar ch)) := by
    split
    · exact printWiden hr h _
    · exact h.of_sb (Pushes.sb_printMark v _) (by rw [frame_printMark])
  unfold Vt.print
  dsimp only
  split
  · split
    · exact hj.of_sb rfl rfl
    · exact hj
  · have hw := printWideWrap (renderable_printWrap hr) (printWrap hr h) (charWidth (v.printChar ch))
    exact
      printEnd
        (hw.of_sb (by rw [frame_printAdvance, frame_printPut, frame_printShift])
          (by rw [frame_printAdvance, frame_printPut, frame_printShift]))

theorem acceptChar {v : Vt} (hr : Renderable v) (h : WidthsOk v) (n : Nat) :
    WidthsOk (v.acceptChar n) := by
  unfold Vt.acceptChar
  split
  · exact h
  · split <;> exact print hr h _

/-! ### The parser -/

/-- Every dispatch keeps the history's widths. -/
theorem csiDispatch {v : Vt} (hr : Renderable v) (h : WidthsOk v) (s : CsiState) (final : UInt8) :
    WidthsOk (v.csiDispatch s final) := by
  unfold Vt.csiDispatch Vt.repeatAtMost
  split
  · exact h
  · split
    all_goals
      with_reducible
        first
        | exact h
        | exact foldl (fun _ _ hw => hw.tab) _ h
        |
          exact
            foldlR (fun _ _ hw hwh => scrollUp hw hwh) (fun _ _ hw => renderable_scrollUp hw) _ hr h
        | exact foldl (fun _ _ hw => hw.scrollDown) _ h
        | exact foldl (fun _ _ hw => hw.backTab) _ h
        | exact h.of_sb rfl rfl
        | exact (insertChars h _).clearPending
        | exact (deleteChars h _).clearPending
        | exact (eraseChars h _).clearPending
        | exact insertChars h _
        | exact moveTo h _ _
        | exact eraseScreen h _
        | exact eraseLine h _
        | exact insertLines h _
        | exact deleteLines h _
        | exact deleteChars h _
        | exact eraseChars h _
        |
          (split <;>
              with_reducible
                first
                | exact (eraseScreen h _).of_sb rfl rfl
                | exact eraseScreen h _
                | exact (eraseLine h _).of_sb rfl rfl
                | exact eraseLine h _)
        | exact setModes h _ _ _
        | exact applySgr h _
        |
          (split <;>
              with_reducible
                first
                | exact h.of_sb rfl rfl
                | exact h
                |
                  exact
                    foldlR (fun _ _ hw hwh => print hw hwh _) (fun _ _ hw => renderable_print hw _)
                      _ hr h)
        | ( dsimp only
            split
            · exact foldl (fun _ (p : Nat × Bool) hw => hw.restoreMode p.1) _ h
            · split
              · exact h.of_sb rfl rfl
              · exact h)
        | ( dsimp only
            split
            · exact foldl (fun _ (p : Nat × Bool) hw => hw.saveMode p.1) _ h
            · split
              · exact h.of_sb rfl rfl
              · exact h)
        | ( dsimp only
            split <;>
              with_reducible
                first
                | exact h.of_sb rfl rfl
                | exact h
                | exact foldl (fun _ _ hw => hw.scrollDown) _ h)

theorem ctl {v : Vt} (hr : Renderable v) (h : WidthsOk v) (b : UInt8) : WidthsOk (v.ctl b) := by
  unfold Vt.ctl
  split
  all_goals
    with_reducible
      first
      | exact h.of_sb rfl rfl
      | exact backspace h
      | exact tab h
      | exact lineFeed hr h
      | exact carriageReturn h
      | exact print hr h _

theorem cancel {v : Vt} (hr : Renderable v) (h : WidthsOk v) (b : UInt8) :
    WidthsOk (v.cancel b) := by
  unfold Vt.cancel
  refine ctl ?_ ?_ b
  · exact renderable_congr hr rfl rfl rfl rfl rfl
  · exact h.of_sb rfl rfl

theorem csiFinish {v : Vt} (hr : Renderable v) (h : WidthsOk v) (s : CsiState) (final : UInt8) :
    WidthsOk (v.csiFinish s final) := by
  unfold Vt.csiFinish
  exact (csiDispatch hr h _ _).of_sb rfl rfl

theorem stepGround {v : Vt} (hr : Renderable v) (h : WidthsOk v) (b : UInt8) :
    WidthsOk (v.stepGround b) := by
  unfold Vt.stepGround
  split
  · exact h.of_sb rfl rfl
  split
  · exact ctl hr h _
  split
  · exact h
  split
  · exact acceptChar hr h _
  split
  · dsimp only
    split
    · refine acceptChar ?_ ?_ _
      · exact renderable_congr hr rfl rfl rfl rfl rfl
      · exact h.of_sb rfl rfl
    · exact h.of_sb rfl rfl
  split
  · exact print hr h _
  split
  · exact h.of_sb rfl rfl
  split
  · exact h.of_sb rfl rfl
  split
  · exact h.of_sb rfl rfl
  · exact print hr h _

/-- After ESC, a byte keeps the history's widths. -/
theorem stepEsc {v : Vt} (hr : Renderable v) (h : WidthsOk v) (b : UInt8) :
    WidthsOk (v.stepEsc b) := by
  unfold Vt.stepEsc
  dsimp only
  split
  · exact cancel hr h _
  split
  · exact h.of_sb rfl rfl
  split
  all_goals
    with_reducible
      first
      | exact h
      | exact h.of_sb rfl rfl
      | exact (lineFeed hr h).of_sb rfl rfl
      | exact (lineFeed (renderable_carriageReturn hr) h.carriageReturn).of_sb rfl rfl
      | exact h.reverseIndex.of_sb rfl rfl
      | exact of_empty rfl
      | ( repeat' split
          all_goals
            first
            | exact h.of_sb rfl rfl
            | exact ctl hr h _)

theorem stepEscInter {v : Vt} (hr : Renderable v) (h : WidthsOk v) (i b : UInt8) :
    WidthsOk (v.stepEscInter i b) := by
  unfold Vt.stepEscInter
  dsimp only
  repeat' split
  all_goals
    first
    | exact h.of_sb rfl rfl
    | exact cancel hr h _
    | exact ctl hr h _

theorem stepCsi {v : Vt} (hr : Renderable v) (h : WidthsOk v) (s : CsiState) (b : UInt8) :
    WidthsOk (v.stepCsi s b) := by
  fun_cases Vt.stepCsi v s b
  all_goals
    with_reducible
      first
      | exact h.of_sb rfl rfl
      | exact csiFinish hr h _ _
      | exact h.of_dims (sb_csiInterEnd _ _ _) (dims_csiInterEnd _ _ _)
      | exact ctl hr h _
      | exact cancel hr h _

theorem oscEscape {v : Vt} (hr : Renderable v) (h : WidthsOk v) (acc : Array UInt8) (b : UInt8) :
    WidthsOk (v.oscEscape acc b) := by
  unfold Vt.oscEscape
  split
  · exact h.of_sb rfl rfl
  split
  · exact oscFinish h _
  split
  · exact h
  split
  · exact ctl hr h _
  · refine stepEsc ?_ ?_ _
    · exact renderable_congr hr rfl rfl rfl rfl rfl
    · exact h.of_sb rfl rfl

theorem stepOsc {v : Vt} (hr : Renderable v) (h : WidthsOk v) (acc : Array UInt8) (e : Bool)
    (b : UInt8) : WidthsOk (v.stepOsc acc e b) := by
  unfold Vt.stepOsc
  split
  · exact cancel hr h _
  split
  · exact oscEscape hr h _ _
  repeat' split
  all_goals
    with_reducible
      first
      | exact oscFinish h _
      | exact h.of_sb rfl rfl

theorem strEscape {v : Vt} (hr : Renderable v) (h : WidthsOk v) (sos : Bool) (b : UInt8) :
    WidthsOk (v.strEscape sos b) := by
  unfold Vt.strEscape
  split
  · exact h.of_sb rfl rfl
  split
  · exact h.of_sb rfl rfl
  split
  · exact h
  split
  · exact ctl hr h _
  · refine stepEsc ?_ ?_ _
    · exact renderable_congr hr rfl rfl rfl rfl rfl
    · exact h.of_sb rfl rfl

theorem stepStr {v : Vt} (hr : Renderable v) (h : WidthsOk v) (sos e : Bool) (b : UInt8) :
    WidthsOk (v.stepStr sos e b) := by
  unfold Vt.stepStr
  split
  · exact cancel hr h _
  split
  · exact strEscape hr h _ _
  repeat' split
  all_goals
    first
    | exact h.of_sb rfl rfl
    | exact ctl hr h _

theorem abortUtf8 {v : Vt} (hr : Renderable v) (h : WidthsOk v) (b : UInt8) :
    WidthsOk (v.abortUtf8 b) := by
  unfold Vt.abortUtf8
  split
  · refine print ?_ ?_ _
    · exact renderable_congr hr rfl rfl rfl rfl rfl
    · exact h.of_sb rfl rfl
  · exact h

/-- Settling REP's character after a step's arm keeps the history's widths. -/
theorem settle {w : Vt} (p : Bool) (h : WidthsOk w) : WidthsOk (Vt.settle p w) := h.of_sb rfl rfl

/-- **One byte keeps the history's widths.** -/
theorem step {v : Vt} (hr : Renderable v) (h : WidthsOk v) (b : UInt8) : WidthsOk (v.step b) := by
  have hr1 := renderable_resume hr b
  have h' : Renderable ((v.resume b).abortUtf8 b) := renderable_abortUtf8 hr1 b
  have hw' : WidthsOk ((v.resume b).abortUtf8 b) :=
    abortUtf8 hr1 (h.of_dims (Pushes.sb_resume v b) (dims_resume v b)) b
  unfold Vt.step
  dsimp only
  apply settle
  split
  all_goals
    with_reducible
      first
      | exact stepGround h' hw' _
      | exact stepEsc h' hw' _
      | exact stepEscInter h' hw' _ _
      | exact stepCsi h' hw' _ _
      | exact stepOsc h' hw' _ _ _
      | exact stepStr h' hw' _ _ _
      | exact hw'.of_sb rfl rfl

/-- …and so does output. -/
theorem feed {v : Vt} (hr : Renderable v) (h : WidthsOk v) (bytes : List UInt8) :
    WidthsOk (v.feed bytes) := by
  induction bytes generalizing v with
  | nil => exact h
  | cons b bs ih => exact ih (renderable_step hr b) (step hr h b)

/-! ### Resizing -/

theorem widthsBefore_resized {X : Ring} (h : WidthsBefore (historyOf X)) (c : Nat)
    (same taken : Bool) : WidthsBefore (historyOf (X.resized c same taken)) := by
  cases hC : (!same || (taken && (X.data.getD X.newestAt #[]).size != c))
  · rw [resized_keep hC]; exact h
  · rw [resized_harden hC, historyOf_hardenNewest]; exact h.setLast fun _ => .hard

theorem last_resized {X : Ring} {c : Nat} {same taken : Bool}
    (hkeep :
      same = true →
        (taken = true → (X.data.getD X.newestAt #[]).size = c) →
        ∀ q ∈ (historyOf X).getLast?, q.2 ≠ .hard → q.1.size = c) :
    ∀ q ∈ (historyOf (X.resized c same taken)).getLast?, q.2 ≠ .hard → q.1.size = c := by
  cases hC : (!same || (taken && (X.data.getD X.newestAt #[]).size != c))
  · rw [resized_keep hC]
    have hs : same = true := by
      cases same
      · simp at hC
      · rfl
    refine hkeep hs fun ht => ?_
    subst hs ht
    simpa using hC
  · rw [resized_harden hC, historyOf_hardenNewest]
    exact last_setLast (fun _ => .hard) fun _ _ hne => (hne rfl).elim

/-- The history a resize leaves, the newest `p` rows taken back onto the screen and the screen's
top `k` rows pushed, keeps its widths. -/
theorem widths_resized {sb : Ring} {g : Array Row} {es : Array End} {cols0 rows0 c k p : Nat}
    (hw : WidthsBefore (historyOf sb))
    (hl : ∀ q ∈ (historyOf sb).getLast?, q.2 ≠ .hard → q.1.size = cols0)
    (hsb : sb.data.size ≤ sbCap) (hgrid : GridOk cols0 rows0 g) (hk : k ≤ rows0)
    (hpk : 0 < p → k = 0) :
    (historyOf
            (((sb.dropNewest p).pushAll (topRows g es rows0 k)).resized c (decide (c = cols0))
              (decide (0 < p)))).length ≤
        sbCap ∧
      WidthsBefore
        (historyOf
          (((sb.dropNewest p).pushAll (topRows g es rows0 k)).resized c (decide (c = cols0))
            (decide (0 < p)))) ∧
      ∀
        q ∈
          (historyOf
              (((sb.dropNewest p).pushAll (topRows g es rows0 k)).resized c (decide (c = cols0))
                (decide (0 < p)))).getLast?,
        q.2 ≠ .hard → q.1.size = c := by
  have hB :
    ∀ q ∈ (List.range k).map (fun i => (g.getD i #[], endOf es rows0 i)), q.1.size = cols0 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact (rowOk_of_gridOk hgrid (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hk)).size
  have hP :
    historyOf ((sb.dropNewest p).pushAll (topRows g es rows0 k)) =
      newest sbCap
        ((historyOf sb).take (sb.data.size - p) ++
          (List.range k).map fun i => (g.getD i #[], endOf es rows0 i)) := by
    rw [historyOf_pushAll _ _ (dropNewest_size sb p hsb), historyOf_dropNewest,
      topRows_eq g es rows0 (Nat.le_trans hk (Nat.le_of_eq hgrid.1.symm))]
  have hjoin :
    ∀ a ∈ ((historyOf sb).take (sb.data.size - p)).getLast?,
      ∀ b ∈ ((List.range k).map fun i => (g.getD i #[], endOf es rows0 i)).head?,
        a.2 ≠ .hard → a.1.size = b.1.size := by
    intro a ha b hb hne
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; simp at hb
    · have hp0 : p = 0 := by
        rcases Nat.eq_zero_or_pos p with h0 | h0
        · exact h0
        · exact absurd (hpk h0) (by omega)
      rw [hp0, Nat.sub_zero, List.take_of_length_le (Nat.le_of_eq (historyOf_length sb))] at ha
      rw [hl a ha hne]
      exact (hB b (List.mem_of_mem_head? hb)).symm
  have hwP : WidthsBefore (historyOf ((sb.dropNewest p).pushAll (topRows g es rows0 k))) :=
    widthsBefore_of_eq_newest hP
      ((widthsBefore_append _ _).mpr ⟨hw.take _, widthsBefore_of_size hB, hjoin⟩)
  refine ⟨?_, widthsBefore_resized hwP c _ _, last_resized fun hs ht => ?_⟩
  · have hlen :
      (historyOf
            (((sb.dropNewest p).pushAll (topRows g es rows0 k)).resized c (decide (c = cols0))
              (decide (0 < p)))).length =
        (historyOf ((sb.dropNewest p).pushAll (topRows g es rows0 k))).length := by
      rw [historyOf_length, historyOf_length]
      rfl
    rw [hlen, hP]
    exact length_newest_le _ _
  · intro q hq hne
    have hc : c = cols0 := of_decide_eq_true hs
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · rw [hP, hp0, Nat.sub_zero, List.take_of_length_le (Nat.le_of_eq (historyOf_length sb))] at hq
      rw [hc]
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        simp only [List.range_zero, List.map_nil, List.append_nil] at hq
        exact hl q (mem_getLast?_of_newest hq) hne
      · rw [getLast?_newest_append _ _ (n := sbCap) (by decide)
            (by
              rw [List.length_map, List.length_range]; exact hk0)] at hq
        exact hB q (List.mem_of_mem_getLast? hq)
    · rw [historyOf_getLast?_fst _ q hq]
      exact ht (decide_eq_true hp0)

/-- **A resize keeps the history's widths.** -/
theorem resize {v : Vt} (hr : Renderable v) (hg : Good v) (h : WidthsOk v) (cols rows : Nat) :
    WidthsOk (v.resize cols rows) := by
  have hle : v.sb.data.size ≤ sbCap := by
    rw [← historyOf_length]; exact h.le
  unfold Vt.resize
  dsimp only
  by_cases hsame : clampDim cols = v.cols ∧ clampDim rows = v.rows
  · rw [ite_eq_left hsame]; exact h
  rw [ite_eq_right hsame]
  have hmin := Nat.min_le_left (clampDim rows - v.rows) v.sb.toList.length
  split
  · have hy := hg.curY
    obtain ⟨h1, h2, h3⟩ :=
      widths_resized (sb := v.sb) (g := v.grid) (es := v.ends) (cols0 := v.cols) (rows0 := v.rows)
        (c := clampDim cols) (k := v.cursor.y + 1 - clampDim rows) (p :=
        min (clampDim rows - v.rows) v.sb.toList.length) h.even h.last hle hr.main (by omega)
        (fun _ => by omega)
    exact ⟨h1, h2, h3⟩
  · next g s hv =>
      have hy := (hg.altCur g s hv).2
      obtain ⟨h1, h2, h3⟩ :=
        widths_resized (sb := v.sb) (g := g) (es := v.stashEnds) (cols0 := v.cols) (rows0 := v.rows)
          (c := clampDim cols) (k := s.cur.y + 1 - clampDim rows) (p :=
          min (clampDim rows - v.rows) v.sb.toList.length) h.even h.last hle (hr.alt g s hv)
          (by omega) (fun _ => by omega)
      exact ⟨h1, h2, h3⟩

/-- Forgetting partial parser state keeps the history's widths. -/
theorem quiesce {v : Vt} (h : WidthsOk v) : WidthsOk v.quiesce := h.of_sb rfl rfl

/-- `WidthsOk` holds of a fresh terminal. -/
theorem init (cols rows : Nat) : WidthsOk (Vt.init cols rows) := of_empty rfl

/-- `WidthsOk` holds of every state the door admits. -/
theorem ofDecoded {v : Vt} (hd : v.Decodable) : WidthsOk v := by
  refine WidthsOk.of_sb (v := v.quiesce) ?_ rfl rfl
  obtain ⟨hd, -⟩ := hd
  generalize v.quiesce = v at hd
  obtain ⟨-, hv, -⟩ := ofDecoded_eq_some hd
  have hl : v.laidOut = true := by
    rw [hv, laidOut_confine]; exact laidOut_fit _
  have hj := endsJudged_of_laidOut hl
  have hren := ofDecoded_renderable hd
  have hgd := ofDecoded_good hd
  have hle : (historyOf v.sb).length ≤ sbCap := by
    rw [historyOf_length]; exact hgd.sbLe
  unfold Vt.endsJudged at hj
  split at hj
  · rw [Bool.and_eq_true, ended_ring] at hj
    obtain ⟨hw, hwl, -⟩ := (endsLoaded_rowsEnded hren.main hgd.rowsPos).mp hj.1
    exact ⟨hle, hw, hwl⟩
  · next g s hs =>
      rw [Bool.and_eq_true, ended_ring] at hj
      obtain ⟨hw, hwl, -⟩ := (endsLoaded_rowsEnded (hren.alt g s hs) hgd.rowsPos).mp hj.2
      exact ⟨hle, hw, hwl⟩

end WidthsOk

/-- **Every state a live session can hold keeps its history's widths.** -/
theorem widthsOk_of_liveReachable {v : Vt} (h : LiveReachableVt v) : WidthsOk v := by
  induction h with
  | init c r => exact WidthsOk.init c r
  | feed hv bytes ih => exact ih.feed (renderable_of_liveReachable hv) bytes
  | resize hv c r ih =>
    exact ih.resize (renderable_of_liveReachable hv) (good_of_liveReachable hv) c r
  | quiesce _ ih => exact ih.quiesce
  | ofDecoded hd => exact WidthsOk.ofDecoded hd

/-! ## Ends a live terminal holds -/

/-- **Every state the decoder's door admits keeps every padded end** (`PadsOk`). -/
theorem padsOk_of_decodable (v : Vt) (hd : Vt.Decodable v) : PadsOk v := by
  suffices h : PadsOk v.quiesce by exact ⟨h.hist, h.heads, h.shown, h.joint, h.stash, h.kept⟩
  obtain ⟨hd, -⟩ := hd
  generalize v.quiesce = v at hd ⊢
  obtain ⟨-, hv, -⟩ := ofDecoded_eq_some hd
  have hl : v.laidOut = true := by
    rw [hv, laidOut_confine]; exact laidOut_fit _
  have hj := endsJudged_of_laidOut hl
  have hren := ofDecoded_renderable hd
  have hgd := ofDecoded_good hd
  have hheads := heads_of_laid (sb_laid_of_laidOut hl)
  unfold Vt.endsJudged at hj
  split at hj
  · next hn =>
      rw [Bool.and_eq_true, ended_ring] at hj
      obtain ⟨-, -, hp, hc, hjn⟩ := (endsLoaded_rowsEnded hren.main hgd.rowsPos).mp hj.1
      refine
        ⟨hp, hheads, hc, fun _ => hjn, fun _ _ hs => ?_, fun _ =>
          (endsLoaded_screen (hren.kept hn) hgd.rowsPos).mp hj.2⟩
      rw [hn] at hs
      exact nomatch hs
  · next g s hs =>
      rw [Bool.and_eq_true, ended_ring] at hj
      obtain ⟨-, -, hp, hc, hjn⟩ := (endsLoaded_rowsEnded (hren.alt g s hs) hgd.rowsPos).mp hj.2
      refine
        ⟨hp, hheads, (endsLoaded_screen hren.main hgd.rowsPos).mp hj.1, fun hn => ?_,
          fun g' s' hs' => ?_, fun hn => ?_⟩
      · rw [hs] at hn; exact nomatch hn
      · rw [hs] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, -⟩ := hs'
        exact ⟨hc, hjn⟩
      · rw [hs] at hn; exact nomatch hn

/-- A terminal whose screens are as wide as it, whose padded ends keep their pads and whose
history keeps its widths has its ends judged. -/
theorem judged_of {v : Vt} (hr : Renderable v) (hg : Good v) (hp : PadsOk v) (hw : WidthsOk v) :
    v.endsJudged = true := by
  unfold Vt.endsJudged
  split
  · next hn =>
      rw [Bool.and_eq_true, ended_ring]
      exact
        ⟨(endsLoaded_rowsEnded hr.main hg.rowsPos).mpr
            ⟨hw.even, hw.last, hp.hist, hp.shown, hp.joint hn⟩,
          (endsLoaded_screen (hr.kept hn) hg.rowsPos).mpr (hp.kept hn)⟩
  · next g s hs =>
      rw [Bool.and_eq_true, ended_ring]
      exact
        ⟨(endsLoaded_screen hr.main hg.rowsPos).mpr hp.shown,
          (endsLoaded_rowsEnded (hr.alt g s hs) hg.rowsPos).mpr
            ⟨hw.even, hw.last, hp.hist, (hp.stash g s hs).1, (hp.stash g s hs).2⟩⟩

/-- **Every state a live session can hold has its ends judged** as the decoder's door judges
them. -/
theorem judged_of_liveReachable {v : Vt} (h : LiveReachableVt v) : v.endsJudged = true :=
  judged_of (renderable_of_liveReachable h) (good_of_liveReachable h)
    (padsOk_of_liveReachable padsOk_of_decodable h) (widthsOk_of_liveReachable h)

end Terminal.Vt
