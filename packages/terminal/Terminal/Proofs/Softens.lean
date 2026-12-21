module

import all Terminal.CoreSpec
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Pushes
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.Pads
import all Terminal.Proofs.Vt.Judged
import all Terminal.Proofs.Vt.Rows
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.PendingAccumulator
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Conform.Screen
import all Terminal.Proofs.Conform
import all Terminal.Proofs.Render.Modes
import all Terminal.Proofs.Vt.Parser
import all Terminal.CoreSpec.Wrong

/-! # A padded end ends soft once its glyph goes

Proofs that each sequence of `Ref.Unpad`, fed to a live terminal between control sequences and
characters, leaves `R`, a row that ends padded, ending soft or padded before a glyph of two columns
at the head of `S`, the row its line runs on into (`Ref.Unpad.Unpadded`), and that each kind of
sequence softens `R` on some live terminal (`Ref.Unpad.Softens`). -/

namespace Terminal.Vt.Softens

open Terminal.Vt Terminal.Render

/-! ## How `R` ends -/

/-- `R` runs on into row `s`, `S`: the row above `s` ends soft, or padded before a glyph of two
columns at the head of `S`; for `s` the main screen's first row, shown, `R` is the history's
newest. -/
def SOk (u : Vt) (s : Nat) : Prop :=
  if s = 0 then
    u.altGrid.isNone = true ∧
      (u.historyEnds.getLast? = some .soft ∨
        u.historyEnds.getLast? = some .padded ∧ ((u.getRow 0).getD 0 default).width = 2)
  else
    u.rowEnd (s - 1) = .soft ∨ u.rowEnd (s - 1) = .padded ∧ ((u.getRow s).getD 0 default).width = 2

/-- `R`, the row above row `s`, or the history's newest for `s` the main screen's first row,
shown, does not end hard. -/
def SPre (u : Vt) (s : Nat) : Prop :=
  if s = 0 then
    u.altGrid.isNone = true ∧
      (u.historyEnds.getLast? = some .soft ∨ u.historyEnds.getLast? = some .padded)
  else u.rowEnd (s - 1) ≠ .hard

/-- `R` ends soft. -/
def SSoft (u : Vt) (s : Nat) : Prop :=
  if s = 0 then u.altGrid.isNone = true ∧ u.historyEnds.getLast? = some .soft
  else u.rowEnd (s - 1) = .soft

/-- What a step from `w` to `w'` keeps of `R` and `S`: how `R` ends, `S`'s cells, and for `s` the
main screen's first row, how the history's rows end and which screen is shown. -/
def Keeps (s : Nat) (w w' : Vt) : Prop :=
  (s ≠ 0 → w'.rowEnd (s - 1) = w.rowEnd (s - 1)) ∧
    w'.getRow s = w.getRow s ∧ (s = 0 → w'.historyEnds = w.historyEnds ∧ w'.altGrid = w.altGrid)

/-- What a step from `w` to `w'` keeps of `R`: how it ends. -/
def KeepsEnd (s : Nat) (w w' : Vt) : Prop :=
  (s ≠ 0 → w'.rowEnd (s - 1) = w.rowEnd (s - 1)) ∧
    (s = 0 → w'.historyEnds = w.historyEnds ∧ w'.altGrid = w.altGrid)

theorem Keeps.refl (s : Nat) (w : Vt) : Keeps s w w := ⟨fun _ => rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem Keeps.trans {s : Nat} {a b c : Vt} (h1 : Keeps s a b) (h2 : Keeps s b c) : Keeps s a c :=
  ⟨fun hs => (h2.1 hs).trans (h1.1 hs), h2.2.1.trans h1.2.1, fun hs =>
    ⟨(h2.2.2 hs).1.trans (h1.2.2 hs).1, (h2.2.2 hs).2.trans (h1.2.2 hs).2⟩⟩

theorem Keeps.toEnd {s : Nat} {a b : Vt} (h : Keeps s a b) : KeepsEnd s a b := ⟨h.1, h.2.2⟩

theorem KeepsEnd.refl (s : Nat) (w : Vt) : KeepsEnd s w w := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem KeepsEnd.trans {s : Nat} {a b c : Vt} (h1 : KeepsEnd s a b) (h2 : KeepsEnd s b c) :
    KeepsEnd s a c :=
  ⟨fun hs => (h2.1 hs).trans (h1.1 hs), fun hs =>
    ⟨(h2.2 hs).1.trans (h1.2 hs).1, (h2.2 hs).2.trans (h1.2 hs).2⟩⟩

theorem SOk.of {s : Nat} {w w' : Vt} (h : SOk w s) (k : Keeps s w w') : SOk w' s := by
  obtain ⟨k1, k2, k3⟩ := k
  unfold SOk at h ⊢
  by_cases hs : s = 0
  · rw [ite_eq_left hs] at h ⊢
    obtain ⟨k3a, k3b⟩ := k3 hs
    subst hs
    rw [k3a, k3b, k2]
    exact h
  · rw [ite_eq_right hs] at h ⊢
    rw [k1 hs, k2]
    exact h

theorem SPre.of {s : Nat} {w w' : Vt} (h : SPre w s) (k : KeepsEnd s w w') : SPre w' s := by
  obtain ⟨k1, k3⟩ := k
  unfold SPre at h ⊢
  by_cases hs : s = 0
  · rw [ite_eq_left hs] at h ⊢
    obtain ⟨k3a, k3b⟩ := k3 hs
    rw [k3a, k3b]
    exact h
  · rw [ite_eq_right hs] at h ⊢
    rw [k1 hs]
    exact h

theorem SSoft.of {s : Nat} {w w' : Vt} (h : SSoft w s) (k : KeepsEnd s w w') : SSoft w' s := by
  obtain ⟨k1, k3⟩ := k
  unfold SSoft at h ⊢
  by_cases hs : s = 0
  · rw [ite_eq_left hs] at h ⊢
    obtain ⟨k3a, k3b⟩ := k3 hs
    rw [k3a, k3b]
    exact h
  · rw [ite_eq_right hs] at h ⊢
    rw [k1 hs]
    exact h

theorem SSoft.ok {u : Vt} {s : Nat} (h : SSoft u s) : SOk u s := by
  unfold SSoft at h
  unfold SOk
  by_cases hs : s = 0
  · rw [ite_eq_left hs] at h ⊢
    exact ⟨h.1, .inl h.2⟩
  · rw [ite_eq_right hs] at h ⊢
    exact .inl h

theorem SOk.pre {u : Vt} {s : Nat} (h : SOk u s) : SPre u s := by
  unfold SOk at h
  unfold SPre
  by_cases hs : s = 0
  · rw [ite_eq_left hs] at h ⊢
    refine ⟨h.1, ?_⟩
    rcases h.2 with h2 | h2
    · exact .inl h2
    · exact .inr h2.1
  · rw [ite_eq_right hs] at h ⊢
    rcases h with h | ⟨h, -⟩ <;> rw [h] <;> exact fun h' => by cases h'

theorem SSoft.pre {u : Vt} {s : Nat} (h : SSoft u s) : SPre u s := h.ok.pre

/-- A step that moves only the cursor keeps `R` and `S`. -/
theorem keeps_cursor {v u : Vt} (c : Cursor) (h : u = { v with cursor := c }) (s : Nat) :
    Keeps s v u := by
  subst h
  exact ⟨fun _ => rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- A step that writes only the grid keeps how `R` ends. -/
theorem keepsEnd_grid {v u : Vt} (g : Array Row) (h : u = { v with grid := g }) (s : Nat) :
    KeepsEnd s v u := by
  subst h
  exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-! ## The history's newest row -/

/-- A history's newest row that ends other than hard is padded exactly when the ring says so. -/
theorem newestPadded_of_last (r : Ring) {e : End} (h : r.endsList.getLast? = some e)
    (he : e ≠ .hard) : r.newestPadded = (e == .padded) := by
  have h0 : r.data.size ≠ 0 := by
    intro h0
    have hnil : r.endsList = [] := List.eq_nil_of_length_eq_zero (by rw [ring_endsList_length, h0])
    rw [hnil] at h
    cases h
  rw [ring_endsList_getLast? r h0] at h
  have hE : r.endsArr.getD r.newestAt .hard = e := Option.some.inj h
  by_cases hsz : r.ends.size = r.data.size
  · have hA : r.endsArr = r.ends := ite_eq_left hsz
    rw [hA] at hE
    unfold Ring.newestPadded
    rw [hE]
    simp [hsz]
  · have hA : r.endsArr = Array.replicate r.data.size End.hard := ite_eq_right hsz
    rw [hA] at hE
    exfalso
    apply he
    rw [← hE]
    simp [Array.getD]

/-- Softening a ring's newest row when it ends padded leaves it ending soft. -/
theorem softenNewest_last (r : Ring) (h : r.newestPadded = true) :
    (r.softenNewest true).endsList.getLast? = some .soft := by
  unfold Ring.newestPadded at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hsz, hpad⟩ := h
  have hE : r.endsArr = r.ends := ite_eq_left hsz
  have h0 : r.data.size ≠ 0 := by
    intro h0
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hpad
    cases hpad
  have hs :
    r.softenNewest true =
      { data := r.data, start := r.start, ends := r.endsArr.setIfInBounds r.newestAt .soft } := by
    rw [hE]; rfl
  have hlt : r.data.size - 1 < r.endsList.length := by
    rw [ring_endsList_length]; omega
  rw [hs, ring_endsList_setNewest, List.getLast?_eq_getElem?, List.length_set, ring_endsList_length,
    List.getElem?_set_self hlt]

/-! ## Rule A -/

/-- A pad kept before a row says that row begins with a glyph of two columns. -/
theorem head_of_padsBefore {row next : Row} (h : Ref.padsBefore row next = true) :
    (next.getD 0 default).width = 2 := by
  unfold Ref.padsBefore at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.2

/-- Rule A at row `y` leaves every row but the one above it ending as it did. -/
theorem rowEnd_unpadAbove_ne (v : Vt) (y : Nat) (on : Bool) (j : Nat) (hj : j + 1 ≠ y) :
    (v.unpadAbove y on).rowEnd j = v.rowEnd j := by
  show
    endOf
        (if
            on && y != 0 && v.rowEnd (y - 1) == .padded &&
              !Ref.padsBefore (v.getRow (y - 1)) (v.getRow y) then
          setEndAt v.ends (y - 1) .soft
        else v.ends)
        v.rows j =
      endOf v.ends v.rows j
  split
  · rename_i hc
    have hy0 : y ≠ 0 := by
      intro h0
      subst h0
      simp at hc
    rw [endOf_setEndAt,
      ite_eq_right
        (fun h =>
          hj
            (by
              have := h.1; omega))]
  · rfl

/-- Rule A at the main screen's row 0, shown, softens the history's newest row as its condition
says. -/
theorem sb_unpadAbove_zero (w : Vt) (ha : w.altGrid.isNone = true) :
    (w.unpadAbove 0).sb =
      w.sb.softenNewest
        (w.sb.newestPadded && !Ref.padsBefore (w.sb.data.getD w.sb.newestAt #[]) (w.getRow 0)) := by
  show
    w.sb.softenNewest
        (true && 0 == 0 && w.altGrid.isNone && w.sb.newestPadded &&
          !Ref.padsBefore (w.sb.data.getD w.sb.newestAt #[]) (w.getRow 0)) =
      _
  rw [ha]
  rfl

/-- **Rule A at `S` leaves `R` running on into it**, when `R` does not end hard: soft, or padded
before a glyph of two columns. -/
theorem sOk_unpadAbove (w : Vt) (s : Nat) (h : SPre w s) : SOk (w.unpadAbove s) s := by
  unfold SPre at h
  unfold SOk
  by_cases hs : s = 0
  · subst hs
    rw [ite_eq_left rfl] at h ⊢
    obtain ⟨ha, hl⟩ := h
    refine ⟨ha, ?_⟩
    unfold Vt.historyEnds at hl ⊢
    rw [getRow_unpadAbove, sb_unpadAbove_zero w ha]
    rcases hl with hl | hl
    · have hp : w.sb.newestPadded = false := by
        rw [newestPadded_of_last _ hl (fun h' => by cases h')]
        rfl
      rw [hp, Bool.false_and, Ring.softenNewest_false]
      exact .inl hl
    · have hp : w.sb.newestPadded = true := by
        rw [newestPadded_of_last _ hl (fun h' => by cases h')]
        rfl
      rw [hp, Bool.true_and]
      cases hpb : Ref.padsBefore (w.sb.data.getD w.sb.newestAt #[]) (w.getRow 0)
      · exact .inl (softenNewest_last _ hp)
      · rw [Bool.not_true, Ring.softenNewest_false]
        exact .inr ⟨hl, head_of_padsBefore hpb⟩
  · rw [ite_eq_right hs] at h ⊢
    rw [getRow_unpadAbove]
    have hr :
      (w.unpadAbove s).rowEnd (s - 1) =
        endOf
          (if
              true && s != 0 && w.rowEnd (s - 1) == .padded &&
                !Ref.padsBefore (w.getRow (s - 1)) (w.getRow s) then
            setEndAt w.ends (s - 1) .soft
          else w.ends)
          w.rows (s - 1) :=
      rfl
    rw [hr]
    cases he : w.rowEnd (s - 1) with
    | hard => exact absurd he h
    | soft =>
      rw [ite_eq_right (by simp)]
      exact .inl he
    | padded =>
      cases hpb : Ref.padsBefore (w.getRow (s - 1)) (w.getRow s)
      · rw [ite_eq_left (by simp [hs]), endOf_setEndAt,
          ite_eq_left ⟨rfl, Conform.lt_of_rowEnd_padded he⟩]
        exact .inl rfl
      · rw [ite_eq_right (by simp)]
        exact .inr ⟨he, head_of_padsBefore hpb⟩

/-- Rule A at a row, then REP's character set, leaves `R` running on into it. -/
theorem sOk_unpadAbove_last (T : Vt) (y : Nat) (l : Option Char) (hy : T.cursor.y = y)
    (h : SPre T y) : SOk { T.unpadAbove T.cursor.y with last := l } y := by
  rw [hy]
  exact SOk.of (sOk_unpadAbove T y h) ⟨fun _ => rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-! ## A terminal that keeps every pad -/

/-- A pad kept before a grid's row `y`, read as no row where the grid has none, says the row
begins with a glyph of two columns. -/
theorem head_of_padsBefore_getD {g : Array Row} {row d : Row} {y : Nat}
    (h : Ref.padsBefore row (g.getD y #[]) = true) : ((g.getD y d).getD 0 default).width = 2 := by
  rw [Array.getD_eq_getD_getElem? (xs := g)] at h ⊢
  by_cases hy : y < g.size
  · rw [Array.getElem?_eq_getElem hy] at h ⊢
    exact head_of_padsBefore h
  · rw [Array.getElem?_eq_none (by omega)] at h
    exact absurd (head_of_padsBefore h) (by decide)

/-- **`R` runs on into `S` on a terminal that keeps every pad** (`PadsOk`), when `R` does not end
hard. -/
theorem sOk_of_padsOk {u : Vt} {s : Nat} (hp : PadsOk u) (h : SPre u s) : SOk u s := by
  unfold SPre at h
  unfold SOk
  by_cases hs : s = 0
  · subst hs
    rw [ite_eq_left rfl] at h ⊢
    obtain ⟨ha, hl⟩ := h
    refine ⟨ha, ?_⟩
    rcases hl with hl | hl
    · exact .inl hl
    · refine .inr ⟨hl, ?_⟩
      have hm : (historyOf u.sb).getLast?.map Prod.snd = some .padded := by
        rw [← List.getLast?_map, historyOf_snd]
        exact hl
      cases hq : (historyOf u.sb).getLast? with
      | none =>
        rw [hq] at hm
        cases hm
      | some q =>
        rw [hq] at hm
        exact
          head_of_padsBefore_getD
            (hp.joint (Option.isNone_iff_eq_none.mp ha) q hq (Option.some.inj hm))
  · rw [ite_eq_right hs] at h ⊢
    cases he : u.rowEnd (s - 1) with
    | hard => exact absurd he h
    | soft => exact .inl rfl
    | padded =>
      refine .inr ⟨rfl, ?_⟩
      have hc := hp.shown (s - 1) he
      rw [Nat.sub_add_cancel (by omega)] at hc
      exact head_of_padsBefore_getD hc

/-! ## A print -/

/-- No early wrap for a character of one column, or of two with room for it. -/
theorem printWideWrap_id (v : Vt) (w : Nat) (h : w ≠ 2 ∨ v.cursor.x + 1 < v.cols) :
    v.printWideWrap w = v := by
  unfold Vt.printWideWrap
  refine ite_eq_right fun hc => ?_
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h1, -⟩, h3⟩, -⟩ := hc
  rcases h with h | h <;> omega

/-- The cursor's advance after a print keeps how every other row ends. -/
theorem keepsEnd_printAdvance (v : Vt) (w s : Nat) (hs : s ≠ 0 → s - 1 ≠ v.cursor.y) :
    KeepsEnd s v (v.printAdvance w) := by
  refine ⟨fun hs0 => Conform.wide_rowEnd_advance v w (s - 1) (hs hs0), fun _ => ?_⟩
  have h := frame_printAdvance v w
  exact
    ⟨by
      rw [h]; rfl, by rw [h]⟩

/-- A mark at `S` (`Vt.printMark`) keeps how `R` ends. -/
theorem keepsEnd_printMark (W : Vt) (c : Char) : KeepsEnd W.cursor.y W (W.printMark c) := by
  refine ⟨fun hs => ?_, fun _ => ⟨?_, by rw [frame_printMark]⟩⟩
  · unfold Vt.printMark
    dsimp only
    split
    · rfl
    · split
      · exact endOf_setEndAt_ne W.ends W.rows W.cursor.y (W.cursor.y - 1) .soft (by omega)
      · rfl
  · show (W.printMark c).sb.endsList = W.sb.endsList
    rw [Pushes.sb_printMark]

/-- A glyph of two columns laid at `S` (`Vt.layWide`) leaves `R` running on into `S`. -/
theorem sOk_layWide (S : Vt) (g : Cell) (h : SPre S S.cursor.y) : SOk (S.layWide g) S.cursor.y := by
  unfold Vt.layWide
  dsimp only
  split
  · refine sOk_unpadAbove _ _ (SPre.of h ⟨fun hs => ?_, fun _ => ⟨rfl, rfl⟩⟩)
    split
    · exact endOf_setEndAt_ne S.ends S.rows S.cursor.y (S.cursor.y - 1) .soft (by omega)
    · rfl
  · exact sOk_unpadAbove _ _ (SPre.of h ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩)

/-- A regional indicator joins a flag (`Vt.joinsFlag`) with no wrap pending only past the first
column. -/
theorem x_of_joinsFlag {v : Vt} {c : Char} (hp : v.cursor.pending = false)
    (hj : v.joinsFlag c = true) : v.cursor.x ≠ 0 := by
  unfold Vt.joinsFlag at hj
  simp only [Bool.and_eq_true, hp, Bool.false_or, bne_iff_ne] at hj
  exact hj.1.1.2

/-- **A regional indicator that joins a flag at `S`** leaves `R` running on into `S`, on a terminal
that keeps every pad. -/
theorem sOk_join (W : Vt) (c : Char) (hp : W.cursor.pending = false) (hxc : W.cursor.x < W.cols)
    (hj : W.joinsFlag (W.printChar c) = true) (h : SPre W W.cursor.y) (hk : PadsOk (W.print c)) :
    SOk (W.print c) W.cursor.y := by
  have hm : (charWidth (W.printChar c) == 0 || W.joinsFlag (W.printChar c)) = true := by
    rw [hj, Bool.or_true]
  cases hwd : W.widens (W.printChar c) with
  | true =>
    have ht : W.markCol + 1 < W.cols := by
      have := Pushes.markCol_lt hp
      have := x_of_joinsFlag hp hj
      omega
    have hw : SOk (W.printWiden (W.printChar c)) W.cursor.y := by
      unfold Vt.printWiden
      dsimp only
      rw [ite_eq_left ht]
      exact sOk_layWide _ _ (SPre.of h ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩)
    rw [Pushes.print_widen_eq hm hwd]
    split
    · exact SOk.of hw ⟨fun _ => rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact hw
  | false =>
    have e :
      W.print c =
        if isFormatter (W.printChar c).toNat then { W.printMark (W.printChar c) with last := none }
        else W.printMark (W.printChar c) := by
      unfold Vt.print
      dsimp only
      rw [ite_eq_left hm, ite_eq_right (show ¬(W.widens (W.printChar c) = true) by simp [hwd])]
    have k : KeepsEnd W.cursor.y W (W.print c) := by
      rw [e]
      split
      · exact (keepsEnd_printMark W (W.printChar c)).trans ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
      · exact keepsEnd_printMark W (W.printChar c)
    exact sOk_of_padsOk hk (SPre.of h k)

/-- **A print at `S`**, of a character of one column, or of two with room for it, leaves `R`
running on into `S`, on a terminal that keeps every pad. -/
theorem sOk_print (W : Vt) (c : Char) (hc : Render.Printable c)
    (hw : Ref.width c = 1 ∨ Ref.width c = 2 ∧ W.cursor.x + 1 < W.cols)
    (hp : W.cursor.pending = false) (ha : W.cursor.armed = false) (hxc : W.cursor.x < W.cols)
    (h : SPre W W.cursor.y) (hk : PadsOk (W.print c)) : SOk (W.print c) W.cursor.y := by
  cases hj : W.joinsFlag (W.printChar c)
  case true => exact sOk_join W c hp hxc hj h hk
  have hcw :
    charWidth (W.printChar c) = 1 ∨ charWidth (W.printChar c) = 2 ∧ W.cursor.x + 1 < W.cols := by
    rcases hw with hw | ⟨hw, hx⟩
    · exact .inl (Conform.printChar_width W c hc hw)
    · refine .inr ⟨?_, hx⟩
      rw [Conform.printChar_high W c hc
          (by
            have := Conform.wide_high hw; omega)]
      exact hw
  have hw0 : charWidth (W.printChar c) ≠ 0 := by rcases hcw with h' | h' <;> omega
  have h1 : W.printWrap = W.clearPending := by
    unfold Vt.printWrap
    exact ite_eq_right (by simp [ha])
  have h2 : W.clearPending.printWideWrap (charWidth (W.printChar c)) = W.clearPending :=
    printWideWrap_id _ _
      (by
        rcases hcw with h' | h'
        · exact .inl (by omega)
        · exact .inr h'.2)
  rw [Pushes.print_eq rfl hw0 hj, h1, h2]
  refine sOk_unpadAbove_last _ _ _ ?_ ?_
  · rw [cursorY_printAdvance, Pushes.cursor_printPut, Pushes.cursor_printShift]
    rfl
  · refine SPre.of h ?_
    refine (keeps_cursor _ (frame_clearPending W) _).toEnd.trans ?_
    refine
      (keepsEnd_grid _ (frame_printShift W.clearPending (charWidth (W.printChar c))) _).trans ?_
    refine
      (keepsEnd_grid _ (frame_printPut _ (W.printChar c) (charWidth (W.printChar c))) _).trans ?_
    refine keepsEnd_printAdvance _ _ _ fun hs => ?_
    rw [Pushes.cursor_printPut, Pushes.cursor_printShift]
    show W.cursor.y - 1 ≠ W.cursor.y
    omega

/-! ## Erases and edits of `S` -/

/-- An erase of row `y`, rule A after it, leaves `R` running on into `y`. -/
theorem sOk_eraseRowSpan (v : Vt) (y a b : Nat) (h : SPre v y) : SOk (v.eraseRowSpan y a b) y := by
  rw [eraseRowSpan_eq]
  refine sOk_unpadAbove _ y (SPre.of h ⟨fun hs => ?_, fun _ => ⟨rfl, rfl⟩⟩)
  show
    endOf (if a ≤ v.cols - 1 ∧ v.cols - 1 < b then setEndAt v.ends y .hard else v.ends) v.rows
        (y - 1) =
      v.rowEnd (y - 1)
  split
  · rw [endOf_setEndAt, ite_eq_right (fun h' => absurd h'.1 (by omega))]
    rfl
  · rfl

/-- An erase of a row other than `S` and `R` keeps them. -/
theorem keeps_eraseRowSpan (v : Vt) (s z a b : Nat) (h1 : z ≠ s) (h2 : z + 1 ≠ s) :
    Keeps s v (v.eraseRowSpan z a b) := by
  rw [eraseRowSpan_eq]
  refine ⟨fun hs => ?_, ?_, fun hs => ⟨?_, rfl⟩⟩
  · rw [rowEnd_unpadAbove_ne _ _ _ _ (by omega)]
    show
      endOf (if a ≤ v.cols - 1 ∧ v.cols - 1 < b then setEndAt v.ends z .hard else v.ends) v.rows
          (s - 1) =
        v.rowEnd (s - 1)
    split
    · rw [endOf_setEndAt, ite_eq_right (fun h' => absurd h'.1 (by omega))]
      rfl
    · rfl
  · rw [getRow_unpadAbove]
    show (v.grid.setIfInBounds z _).getD s (blankRow v.cols v.pen) = v.grid.getD s _
    rw [getD_setIfInBounds', ite_eq_right (fun h' => h1 h'.1.symm)]
  · show (Vt.unpadAbove _ z).sb.endsList = v.sb.endsList
    rw [sb_unpadAbove_ne _ z true (by omega)]

/-- ICH at `S` leaves `R` running on into it. -/
theorem sOk_insertChars (v : Vt) (n : Nat) (h : SPre v v.cursor.y) :
    SOk (v.insertChars n) v.cursor.y := by
  refine sOk_unpadAbove _ v.cursor.y (SPre.of h ⟨fun hs => ?_, fun _ => ⟨rfl, rfl⟩⟩)
  show
    endOf
        (if v.cols ≤ v.cursor.x + min n (v.cols - v.cursor.x) then setEndAt v.ends v.cursor.y .hard
        else if v.rowEnd v.cursor.y = .padded then setEndAt v.ends v.cursor.y .soft else v.ends)
        v.rows (v.cursor.y - 1) =
      v.rowEnd (v.cursor.y - 1)
  split
  · rw [endOf_setEndAt, ite_eq_right (fun h' => absurd h'.1 (by omega))]
    rfl
  · split
    · rw [endOf_setEndAt, ite_eq_right (fun h' => absurd h'.1 (by omega))]
      rfl
    · rfl

/-- DCH at `S` leaves `R` running on into it. -/
theorem sOk_deleteChars (v : Vt) (n : Nat) (h : SPre v v.cursor.y) :
    SOk (v.deleteChars n) v.cursor.y := by
  refine sOk_unpadAbove _ v.cursor.y (SPre.of h ⟨fun hs => ?_, fun _ => ⟨rfl, rfl⟩⟩)
  show endOf (setEndAt v.ends v.cursor.y .hard) v.rows (v.cursor.y - 1) = v.rowEnd (v.cursor.y - 1)
  rw [endOf_setEndAt, ite_eq_right (fun h' => absurd h'.1 (by omega))]
  rfl

/-- ED 0 at `S` leaves `R` running on into it. -/
theorem sOk_eraseScreen0 (v : Vt) (h : SPre v v.cursor.y) : SOk (v.eraseScreen 0) v.cursor.y := by
  show
    SOk
      ((List.range ((v.eraseLine 0).rows - (v.eraseLine 0).cursor.y - 1)).foldl
        (fun v' i => v'.eraseRowSpan ((v.eraseLine 0).cursor.y + 1 + i) 0 v'.cols) (v.eraseLine 0))
      v.cursor.y
  have hc : (v.eraseLine 0).cursor.y = v.cursor.y := rfl
  exact
    invariant_foldl (fun w => SOk w v.cursor.y) _
      (fun acc i hacc => SOk.of hacc (keeps_eraseRowSpan acc _ _ _ _ (by omega) (by omega))) _ _
      (sOk_eraseRowSpan v _ _ _ h)

/-- ED 2 under a history whose newest row is `R` leaves it running on into the main screen's first
row. -/
theorem sOk_eraseScreen2 (v : Vt) (h : SPre v 0) (hr : 1 ≤ v.rows) : SOk (v.eraseScreen 2) 0 := by
  show SOk ((List.range v.rows).foldl (fun v' y => v'.eraseRowSpan y 0 v'.cols) v) 0
  obtain ⟨n, hn⟩ : ∃ n, v.rows = n + 1 := ⟨v.rows - 1, by omega⟩
  rw [hn, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  exact
    invariant_foldl (fun w => SOk w 0) _
      (fun acc i hacc => SOk.of hacc (keeps_eraseRowSpan acc 0 _ _ _ (by omega) (by omega))) _ _
      (sOk_eraseRowSpan v 0 0 v.cols h)

/-! ## Scrolls -/

/-- How a row ends after a scroll up, but the row rule A then reads. -/
theorem rowEnd_scrollUpPush_ne (v : Vt) (top bot : Nat) (a : Bool) (e : End) (y : Nat)
    (hy : y + 1 ≠ top) :
    (v.scrollUpPush top bot a e).rowEnd y =
      if y + 1 < v.rows then
        if top ≤ y ∧ y < bot then
          if y + 1 < bot then v.rowEnd (y + 1) else if a then Ref.unpadded (v.rowEnd bot) else .hard
        else if y = bot then .hard else v.rowEnd y
      else .hard := by
  unfold Vt.scrollUpPush
  dsimp only
  rw [rowEnd_unpadAbove_ne _ _ _ _ hy]
  exact Conform.endOf_endsBy _ _ _

/-- A scroll up of a region whose top is `S`, pushing no row into the history there, leaves `R`
running on into `S`. -/
theorem sOk_scrollUpPush (v : Vt) (top bot : Nat) (a : Bool) (e : End) (h : SPre v top)
    (htb : top ≤ bot) (hb : bot < v.rows) (ha : top = 0 → a = false) :
    SOk (v.scrollUpPush top bot a e) top := by
  have hon : (!(top == 0 && a)) = true := by
    by_cases ht : top = 0
    · rw [ha ht]; simp
    · simp [ht]
  unfold Vt.scrollUpPush
  dsimp only
  rw [hon]
  refine sOk_unpadAbove _ top (SPre.of h ⟨fun hs => ?_, fun hs => ⟨?_, rfl⟩⟩)
  · show endOf (endsBy v.rows _) v.rows (top - 1) = v.rowEnd (top - 1)
    rw [Conform.endOf_endsBy, ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  · show
      (if (top == 0 && v.altGrid.isNone && a) = true then v.sb.push (v.getRow top) e
          else v.sb).endsList =
        v.sb.endsList
    rw [ite_eq_right (by simp [ha hs])]

/-- A scroll up that keeps history leaves the row it moves up from the region's bottom, there
ending other than hard, ending soft. -/
theorem soft_scrollUpPush_bot (v : Vt) (top bot : Nat) (e : End) (h : v.rowEnd bot ≠ .hard)
    (htb : top < bot) (hb : bot < v.rows) :
    (v.scrollUpPush top bot true e).rowEnd (bot - 1) = .soft := by
  rw [rowEnd_scrollUpPush_ne _ _ _ _ _ _ (by omega), ite_eq_left (by omega),
    ite_eq_left (show top ≤ bot - 1 ∧ bot - 1 < bot by omega),
    ite_eq_right (show ¬(bot - 1 + 1 < bot) by omega), ite_eq_left rfl]
  cases he : v.rowEnd bot
  · exact absurd he h
  · rfl
  · rfl

/-- A scroll up moves a row of the region that ends soft up one, still ending soft. -/
theorem soft_scrollUpPush_up (v : Vt) (top bot : Nat) (a : Bool) (e : End) (r : Nat)
    (h : v.rowEnd (r + 1) = .soft) (htr : top ≤ r) (hrb : r + 1 < bot) (hb : bot < v.rows) :
    (v.scrollUpPush top bot a e).rowEnd r = .soft := by
  rw [rowEnd_scrollUpPush_ne _ _ _ _ _ _ (by omega), ite_eq_left (by omega),
    ite_eq_left ⟨htr, by omega⟩, ite_eq_left hrb]
  exact h

/-- A scroll down of a region whose top is `S` leaves `R` ending soft. -/
theorem sSoft_scrollDownIn (v : Vt) (top bot : Nat) (h : SPre v top) (hb : bot < v.rows) :
    SSoft (v.scrollDownIn top bot) top := by
  unfold SPre at h
  unfold SSoft
  by_cases hs : top = 0
  · subst hs
    rw [ite_eq_left rfl] at h ⊢
    obtain ⟨ha, hl⟩ := h
    have hsb : (v.scrollDownIn 0 bot).sb = v.sb.softenNewest v.sb.newestPadded := by
      show v.sb.softenNewest (0 == 0 && v.altGrid.isNone && v.sb.newestPadded) = _
      rw [ha]
      rfl
    refine ⟨ha, ?_⟩
    unfold Vt.historyEnds at hl ⊢
    rw [hsb]
    rcases hl with hl | hl
    · have hp : v.sb.newestPadded = false := by
        rw [newestPadded_of_last _ hl (fun h' => by cases h')]
        rfl
      rw [hp, Ring.softenNewest_false]
      exact hl
    · have hp : v.sb.newestPadded = true := by
        rw [newestPadded_of_last _ hl (fun h' => by cases h')]
        rfl
      rw [hp]
      exact softenNewest_last _ hp
  · rw [ite_eq_right hs] at h ⊢
    rw [Conform.rowEnd_scrollDownIn _ _ _ hb, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    cases he : v.rowEnd (top - 1)
    · exact absurd he h
    · rfl
    · rfl

/-- LF at the region's bottom scrolls it up. -/
theorem lineFeed_bot (v : Vt) (h : v.cursor.y = v.bot) : v.lineFeed = v.clearPending.scrollUp := by
  have hb : (v.clearPending.cursor.y == v.clearPending.bot) = true := beq_iff_eq.mpr h
  unfold Vt.lineFeed
  dsimp only
  rw [ite_eq_left hb]

/-- RI at the region's top scrolls it down. -/
theorem reverseIndex_top (v : Vt) (h : v.cursor.y = v.top) :
    v.reverseIndex = v.clearPending.scrollDown := by
  have hb : (v.clearPending.cursor.y == v.clearPending.top) = true := beq_iff_eq.mpr h
  unfold Vt.reverseIndex
  dsimp only
  rw [ite_eq_left hb]

/-! ## Repeats -/

/-- A property every step keeps holds after any number of steps. -/
theorem repeat_inv {f : Vt → Vt} {P : Vt → Prop} (hf : ∀ x, P x → P (f x)) :
    ∀ (k : Nat) (v : Vt), P v → P (Nat.repeat f k v)
  | 0, _, h => h
  | k + 1, v, h => hf _ (repeat_inv hf k v h)

/-- IL at `S`, in the region, leaves `R` ending soft. -/
theorem sSoft_insertLines (v : Vt) (n : Nat) (h : SPre v v.cursor.y) (hn : 1 ≤ n)
    (hin : v.top ≤ v.cursor.y ∧ v.cursor.y ≤ v.bot) (hb : v.bot < v.rows) :
    SSoft (v.insertLines n) v.cursor.y := by
  unfold Vt.insertLines
  rw [ite_eq_right
      (by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega),
    repeatAtMost_eq_repeat]
  obtain ⟨k, hk⟩ : ∃ k, min n (v.bot - v.cursor.y + 1) = k + 1 :=
    ⟨min n (v.bot - v.cursor.y + 1) - 1, by omega⟩
  rw [hk]
  refine SSoft.of ?_ (keeps_cursor _ (frame_carriageReturn _) _).toEnd
  have hP :=
    repeat_inv (f := fun w => w.scrollDownIn v.cursor.y v.bot) (P := fun w =>
      SPre w v.cursor.y ∧ w.rows = v.rows)
      (fun x hx =>
        ⟨(sSoft_scrollDownIn x _ _ hx.1
              (by
                rw [hx.2]; exact hb)).pre,
          hx.2⟩)
      k v ⟨h, rfl⟩
  exact
    sSoft_scrollDownIn _ _ _ hP.1
      (by
        rw [hP.2]; exact hb)

/-- DL at `S`, in the region, leaves `R` running on into it. -/
theorem sOk_deleteLines (v : Vt) (n : Nat) (h : SPre v v.cursor.y) (hn : 1 ≤ n)
    (hin : v.top ≤ v.cursor.y ∧ v.cursor.y ≤ v.bot) (hb : v.bot < v.rows) :
    SOk (v.deleteLines n) v.cursor.y := by
  unfold Vt.deleteLines
  rw [ite_eq_right
      (by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega),
    repeatAtMost_eq_repeat]
  obtain ⟨k, hk⟩ : ∃ k, min n (v.bot - v.cursor.y + 1) = k + 1 :=
    ⟨min n (v.bot - v.cursor.y + 1) - 1, by omega⟩
  rw [hk]
  refine SOk.of ?_ (keeps_cursor _ (frame_carriageReturn _) _)
  have hP :=
    repeat_inv (f := fun w => w.scrollUpIn v.cursor.y v.bot false) (P := fun w =>
      SPre w v.cursor.y ∧ w.rows = v.rows)
      (fun x hx =>
        ⟨(sOk_scrollUpPush x _ _ false _ hx.1 hin.2
              (by
                rw [hx.2]; exact hb)
              fun _ => rfl).pre,
          hx.2⟩)
      k v ⟨h, rfl⟩
  exact
    sOk_scrollUpPush _ _ _ false _ hP.1 hin.2
      (by
        rw [hP.2]; exact hb)
      fun _ => rfl

/-- SU, IND, LF or NEL at the region's bottom, its top `S` below the screen's first row, leaves
`R` running on into `S`, however often it scrolls. -/
theorem sOk_repeat_scrollUp (v : Vt) (k : Nat) (h : SPre v v.top) (ht : v.top ≠ 0)
    (htb : v.top ≤ v.bot) (hb : v.bot < v.rows) : SOk (Nat.repeat Vt.scrollUp (k + 1) v) v.top := by
  have hstep :
    ∀ x : Vt,
      SPre x v.top → x.top = v.top → x.bot = v.bot → x.rows = v.rows → SOk x.scrollUp v.top := by
    intro x hx h1 h2 h3
    show SOk (x.scrollUpPush x.top x.bot true (x.rowEnd x.top)) v.top
    rw [← h1] at hx ⊢
    exact
      sOk_scrollUpPush x x.top x.bot true _ hx (by omega) (by omega) fun h0 =>
        absurd (h1.symm.trans h0) ht
  have hP :=
    repeat_inv (f := Vt.scrollUp) (P := fun w =>
      SPre w v.top ∧ w.top = v.top ∧ w.bot = v.bot ∧ w.rows = v.rows)
      (fun x hx => ⟨(hstep x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2).pre, hx.2.1, hx.2.2.1, hx.2.2.2⟩) k v
      ⟨h, rfl, rfl, rfl⟩
  exact hstep _ hP.1 hP.2.1 hP.2.2.1 hP.2.2.2

/-- No step repeated leaves the state. -/
theorem repeat_zero (f : Vt → Vt) (v : Vt) : Nat.repeat f 0 v = v := rfl

/-- One more step repeated applies the step once more. -/
theorem repeat_succ (f : Vt → Vt) (k : Nat) (v : Vt) :
    Nat.repeat f (k + 1) v = f (Nat.repeat f k v) := rfl

/-- A scroll up of the region pushes into the history what its top row was. -/
theorem scrollUp_eq (x : Vt) : x.scrollUp = x.scrollUpPush x.top x.bot true (x.rowEnd x.top) := rfl

/-- A scroll up keeps the region and the screen's size. -/
theorem scrollUp_frame (x : Vt) :
    x.scrollUp.top = x.top ∧ x.scrollUp.bot = x.bot ∧ x.scrollUp.rows = x.rows := by
  rw [scrollUp_eq, frame_scrollUpPush]
  exact ⟨rfl, rfl, rfl⟩

/-- A scroll down keeps the region and the screen's size. -/
theorem scrollDown_frame (x : Vt) :
    x.scrollDown.top = x.top ∧ x.scrollDown.bot = x.bot ∧ x.scrollDown.rows = x.rows := by
  have h : x.scrollDown = x.scrollDownIn x.top x.bot := rfl
  rw [h, frame_scrollDownIn]
  exact ⟨rfl, rfl, rfl⟩

/-- Scrolls up keep the region and the screen's size. -/
theorem repeat_scrollUp_frame (v : Vt) (k : Nat) :
    (Nat.repeat Vt.scrollUp k v).top = v.top ∧
      (Nat.repeat Vt.scrollUp k v).bot = v.bot ∧ (Nat.repeat Vt.scrollUp k v).rows = v.rows :=
  repeat_inv (P := fun w => w.top = v.top ∧ w.bot = v.bot ∧ w.rows = v.rows)
    (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := scrollUp_frame x
      exact ⟨h1.trans hx.1, h2.trans hx.2.1, h3.trans hx.2.2⟩)
    k v ⟨rfl, rfl, rfl⟩

/-- Scrolls down keep the region and the screen's size. -/
theorem repeat_scrollDown_frame (v : Vt) (k : Nat) :
    (Nat.repeat Vt.scrollDown k v).top = v.top ∧
      (Nat.repeat Vt.scrollDown k v).bot = v.bot ∧ (Nat.repeat Vt.scrollDown k v).rows = v.rows :=
  repeat_inv (P := fun w => w.top = v.top ∧ w.bot = v.bot ∧ w.rows = v.rows)
    (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := scrollDown_frame x
      exact ⟨h1.trans hx.1, h2.trans hx.2.1, h3.trans hx.2.2⟩)
    k v ⟨rfl, rfl, rfl⟩

/-- SU of the region, scrolling `j + 1` times, moves its bottom row, ending other than hard, up
`j + 1` rows, ending soft. -/
theorem soft_repeat_scrollUp (v : Vt) (h : v.rowEnd v.bot ≠ .hard) (hb : v.bot < v.rows) (j : Nat)
    (hj : v.top + (j + 1) ≤ v.bot) :
    (Nat.repeat Vt.scrollUp (j + 1) v).rowEnd (v.bot - (j + 1)) = .soft := by
  induction j with
  | zero =>
    rw [repeat_succ, repeat_zero, scrollUp_eq]
    exact soft_scrollUpPush_bot v v.top v.bot _ h (by omega) hb
  | succ j ih =>
    rw [repeat_succ, scrollUp_eq]
    obtain ⟨h1, h2, h3⟩ := repeat_scrollUp_frame v (j + 1)
    have hr : v.bot - (j + 1 + 1) + 1 = v.bot - (j + 1) := by omega
    exact
      soft_scrollUpPush_up _ _ _ true _ (v.bot - (j + 1 + 1))
        (by
          rw [hr]; exact ih (by omega))
        (by omega) (by omega) (by omega)

/-- SD of a region whose top is `S`, scrolling at least once, leaves `R` ending soft. -/
theorem sSoft_repeat_scrollDown (v : Vt) (k : Nat) (h : SPre v v.top) (hb : v.bot < v.rows) :
    SSoft (Nat.repeat Vt.scrollDown (k + 1) v) v.top := by
  have hstep :
    ∀ x : Vt,
      SPre x v.top →
        x.top = v.top → x.bot = v.bot → x.rows = v.rows → SSoft x.scrollDown v.top := by
    intro x hx h1 h2 h3
    show SSoft (x.scrollDownIn x.top x.bot) v.top
    rw [← h1] at hx ⊢
    exact sSoft_scrollDownIn x x.top x.bot hx (by omega)
  have hP :=
    repeat_inv (f := Vt.scrollDown) (P := fun w =>
      SPre w v.top ∧ w.top = v.top ∧ w.bot = v.bot ∧ w.rows = v.rows)
      (fun x hx => ⟨(hstep x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2).pre, hx.2.1, hx.2.2.1, hx.2.2.2⟩) k v
      ⟨h, rfl, rfl, rfl⟩
  exact hstep _ hP.1 hP.2.1 hP.2.2.1 hP.2.2.2

/-! ## Steps that keep `R` and `S` -/

/-- Leaving a sequence for ground, REP's character cleared, keeps `R` and `S`. -/
theorem keeps_ground (s : Nat) (v : Vt) : Keeps s v { v with pstate := .ground, last := none } :=
  ⟨fun _ => rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem sOk_ground {u : Vt} {s : Nat} (h : SOk u s) :
    SOk { u with pstate := .ground, last := none } s :=
  SOk.of h (keeps_ground s u)

theorem sSoft_ground {u : Vt} {s : Nat} (h : SSoft u s) :
    SSoft { u with pstate := .ground, last := none } s :=
  SSoft.of h (keeps_ground s u).toEnd

theorem SPre.ne {v : Vt} {s : Nat} (h : SPre v s) (hs : s ≠ 0) : v.rowEnd (s - 1) ≠ .hard := by
  unfold SPre at h
  rwa [ite_eq_right hs] at h

/-! ## Where a sequence starts -/

/-- What a live terminal between sequences, origin mode off, gives a sequence of `Ref.Unpad`. -/
structure Start (v : Vt) : Prop where
  /-- The parser is in ground. -/
  ground : v.pstate = .ground
  /-- No UTF-8 sequence is pending. -/
  quiet : v.u8need = 0
  /-- Origin mode is off. -/
  absolute : v.modes.origin = false
  /-- The screen has a row. -/
  rowsPos : 1 ≤ v.rows
  /-- The screen has at most 1000 rows. -/
  rowsLe : v.rows ≤ 1000
  /-- The region's top is not below its bottom. -/
  topLe : v.top ≤ v.bot
  /-- The region's bottom is on the screen. -/
  botLt : v.bot < v.rows
  /-- The screen has a column. -/
  colsPos : 1 ≤ v.cols

theorem start_of {v : Vt} (hv : LiveReachableVt v) (between : v.atBoundary = true)
    (ho : v.modes.origin = false) : Start v := by
  have hg := good_of_liveReachable hv
  obtain ⟨h1, h2⟩ := Conform.boundary between
  exact ⟨h1, h2, ho, hg.rowsPos, hg.rowsLe, hg.topLe, hg.botLt, hg.colsPos⟩

/-! ## The bytes of a sequence, as the terminal reads them -/

/-- CUP, from a quiet ground state, moves the cursor and clears REP's character. -/
theorem cup_feed (v : Vt) (r c : Nat) (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (hr : r < 65535) (hc : c < 65535) :
    v.feed (Ref.Seq.bytes (.cup (r + 1) (c + 1))) = { v.moveTo c r with last := none } := by
  have hcup :
      Ref.Seq.bytes (.cup (r + 1) (c + 1)) = Render.csiNum2 (r + 1) (c + 1) 0x48 := by
    simp [Ref.Seq.bytes, Ref.csi, Ref.params, Render.csiNum2, Render.csiB, Conform.dec_eq_digits]
  rw [hcup, Render.cup_feed_eq (r + 1) (c + 1) (by omega) (by omega) (by omega) (by omega) hg hu,
    Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- CUP to a row's first column. -/
theorem cup_feed1 (v : Vt) (r : Nat) (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (hr : r < 65535) :
    v.feed (Ref.Seq.bytes (.cup (r + 1) 1)) = { v.moveTo 0 r with last := none } :=
  cup_feed v r 0 hg hu hr (by omega)

/-- CUP with origin mode off reaches the row it names, on the screen. -/
theorem moveTo_y (v : Vt) (x y : Nat) (ho : v.modes.origin = false) (hy : y < v.rows) :
    (v.moveTo x y).cursor.y = y := by
  simp only [Vt.moveTo, ho, Bool.false_eq_true, ↓reduceIte]
  omega

/-- IRM's set or reset, from a quiet ground state, sets its mode alone. -/
theorem irm_feed (w : Vt) (on : Bool) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (Ref.csi [4] (if on then 0x68 else 0x6C)) =
      { w with modes := { w.modes with insert := on }, last := none } := by
  rw [show Ref.csi [4] (if on then 0x68 else 0x6C) = Render.csiNum 4 (if on then 0x68 else 0x6C)
      by simp [Ref.csi, Ref.params, Conform.dec_eq_digits, Render.csiNum, Render.csiB]]
  exact Render.irm_feed_eq on hg hu

theorem irm_set_feed (w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (Ref.csi [4] 0x68) = { w with modes := { w.modes with insert := true }, last := none } :=
  irm_feed w true hg hu

theorem irm_reset_feed (w : Vt) (hg : w.pstate = .ground) (hu : w.u8need = 0) :
    w.feed (Ref.csi [4] 0x6C) =
      { w with modes := { w.modes with insert := false }, last := none } :=
  irm_feed w false hg hu

/-- A CSI with parameters, from a quiet ground state, is one dispatch of its parameters, each
capped at 65535. -/
theorem csi_codes_feed_sat {v : Vt} (codes : List Nat) (final : UInt8) (hne : codes ≠ [])
    (hcap : codes.length ≤ 30) (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E)
    (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    ∃ (t : CsiState) (p : PState),
      t.priv = 0 ∧
        t.ignore = false ∧
        t.params.toList = codes.map (fun n => (min n 65535, false)) ∧
        v.feed (Ref.csi codes final) =
          { Vt.csiDispatch { v with pstate := p } t final with
            pstate := .ground, last := none } := by
  rw [show Ref.csi codes final = 0x1B :: 0x5B :: (joinSemi codes ++ [final]) from by
      simp [Ref.csi, Conform.params_eq_joinSemi]]
  rw [feed_cons, feed_cons, csi_open_feed hg hu, feed_append]
  obtain ⟨s1, hframe⟩ :=
    csi_param_run_frame (joinSemi codes) (v := { v with pstate := .csi {} }) rfl hu
      (paramBytes_joinSemi codes)
  obtain ⟨s', hs', hhave, hsub, hpriv, hinter, hign, hsize, hpush⟩ :=
    csi_joinSemi_feed codes (v := { v with pstate := .csi {} }) rfl rfl rfl rfl hne
      (by simpa using hcap)
  have hid : s1 = s' := by
    rw [hframe] at hs'
    exact PState.csi.inj hs'
  rw [hid] at hframe
  rw [hframe, show ∀ (w : Vt), w.feed [final] = w.step final from fun _ => rfl]
  rw [csi_final_step_eq (v := { v with pstate := .csi s' }) (s := s') final rfl hu
      (by simpa using hinter) h1 h2]
  unfold Vt.csiFinish
  dsimp only
  rw [ite_eq_left hhave,
    ite_eq_right
      (by
        simp; omega)]
  refine ⟨_, _, by simpa using hpriv, by simpa using hign, ?_, rfl⟩
  rw [hpush]
  simp only [List.nil_append]

/-- A CSI of one parameter, from a quiet ground state, whatever the parameter: a dispatch of one
parameter, which reads as 1 at least where it defaults to 1. -/
theorem csi1_sat {v : Vt} (n : Nat) (final : UInt8) (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E)
    (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    ∃ (t : CsiState) (p : PState),
      t.priv = 0 ∧ t.ignore = false ∧ t.params.size ≤ 1 ∧ 1 ≤ t.arg 0 1 ∧
        v.feed (Ref.csi [n] final) =
          { Vt.csiDispatch { v with pstate := p } t final with
            pstate := .ground, last := none } := by
  obtain ⟨t, p, hp, hi, hpar, hf⟩ :=
    csi_codes_feed_sat [n] final (by simp) (by simp) h1 h2 hg hu
  have hpar' : t.params.toList = [(min n 65535, false)] := by simpa using hpar
  refine ⟨t, p, hp, hi, ?_, ?_, hf⟩
  · have hl := congrArg List.length hpar'
    simp at hl
    omega
  · rw [Conform.arg_first (rest := []) hpar' 1]
    split <;> omega

theorem dispatch_ich (X : Vt) (t : CsiState) (hi : t.ignore = false) (hpv : t.priv = 0) :
    X.csiDispatch t 0x40 = (X.insertChars (t.arg 0 1)).clearPending := by
  unfold Vt.csiDispatch
  exact ite_eq_right (by simp [hi, CsiState.takes, hpv])

theorem dispatch_dch (X : Vt) (t : CsiState) (hi : t.ignore = false) (hpv : t.priv = 0) :
    X.csiDispatch t 0x50 = (X.deleteChars (t.arg 0 1)).clearPending := by
  unfold Vt.csiDispatch
  exact ite_eq_right (by simp [hi, CsiState.takes, hpv])

theorem dispatch_ech (X : Vt) (t : CsiState) (hi : t.ignore = false) (hpv : t.priv = 0) :
    X.csiDispatch t 0x58 = (X.eraseChars (t.arg 0 1)).clearPending := by
  unfold Vt.csiDispatch
  exact ite_eq_right (by simp [hi, CsiState.takes, hpv])

theorem dispatch_il (X : Vt) (t : CsiState) (hi : t.ignore = false) (hpv : t.priv = 0) :
    X.csiDispatch t 0x4C = X.insertLines (t.arg 0 1) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (by simp [hi, CsiState.takes, hpv])

theorem dispatch_dl (X : Vt) (t : CsiState) (hi : t.ignore = false) (hpv : t.priv = 0) :
    X.csiDispatch t 0x4D = X.deleteLines (t.arg 0 1) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (by simp [hi, CsiState.takes, hpv])

theorem dispatch_su (X : Vt) (t : CsiState) (hi : t.ignore = false) (hpv : t.priv = 0) :
    X.csiDispatch t 0x53 = X.repeatAtMost (X.bot - X.top + 1) (t.arg 0 1) Vt.scrollUp := by
  unfold Vt.csiDispatch
  exact ite_eq_right (by simp [hi, CsiState.takes, hpv])

theorem dispatch_sd (X : Vt) (t : CsiState) (hi : t.ignore = false) (hpv : t.priv = 0)
    (hs : t.params.size ≤ 1) :
    X.csiDispatch t 0x54 = X.repeatAtMost (X.bot - X.top + 1) (t.arg 0 1) Vt.scrollDown := by
  unfold Vt.csiDispatch
  rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]
  exact ite_eq_left hs

theorem dispatch_el (X : Vt) (t : CsiState) (hi : t.ignore = false) (hpv : t.priv = 0) (m : Nat)
    (hm : m ≤ 2) (ha : ∀ d, t.arg 0 d = if m = 0 then d else m) :
    X.csiDispatch t 0x4B = (X.eraseLine m).clearPending := by
  have h0 : t.arg 0 0 = m := by
    rw [ha 0]
    split <;> omega
  unfold Vt.csiDispatch
  rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]
  show
    (if t.arg 0 0 ≤ 2 then (X.eraseLine (t.arg 0 0)).clearPending else X.eraseLine (t.arg 0 0)) =
      _
  rw [h0]
  exact ite_eq_left hm

theorem dispatch_ed (X : Vt) (t : CsiState) (hi : t.ignore = false) (hpv : t.priv = 0) (m : Nat)
    (hm : m ≤ 2) (ha : ∀ d, t.arg 0 d = if m = 0 then d else m) :
    X.csiDispatch t 0x4A = (X.eraseScreen m).clearPending := by
  have h0 : t.arg 0 0 = m := by
    rw [ha 0]
    split <;> omega
  unfold Vt.csiDispatch
  rw [ite_eq_right (by simp [hi, CsiState.takes, hpv])]
  show
    (if t.arg 0 0 ≤ 2 then (X.eraseScreen (t.arg 0 0)).clearPending
      else X.eraseScreen (t.arg 0 0)) =
      _
  rw [h0]
  exact ite_eq_left hm

/-- IND, from a quiet ground state: a line feed, back in ground. -/
theorem ind_feed (W : Vt) (hg : W.pstate = .ground) (hu : W.u8need = 0) :
    W.feed (Ref.Seq.bytes .ind) =
      { Vt.lineFeed { W with pstate := .esc } with pstate := .ground, last := none } := by
  rw [show Ref.Seq.bytes .ind = [0x1B, 0x44] from rfl,
    Conform.esc_feed_ground 0x44 hg hu rfl ((un_lineFeed { W with pstate := .esc }).trans hu)]
  rfl

/-- NEL, from a quiet ground state: a carriage return and a line feed, back in ground. -/
theorem nel_feed (W : Vt) (hg : W.pstate = .ground) (hu : W.u8need = 0) :
    W.feed (Ref.Seq.bytes .nel) =
      { Vt.lineFeed (Vt.carriageReturn { W with pstate := .esc }) with
        pstate := .ground, last := none } := by
  rw [show Ref.Seq.bytes .nel = [0x1B, 0x45] from rfl,
    Conform.esc_feed_ground 0x45 hg hu rfl
      (((un_lineFeed (Vt.carriageReturn { W with pstate := .esc })).trans
        (un_carriageReturn { W with pstate := .esc })).trans hu)]
  rfl

/-- RI, from a quiet ground state: a reverse index, back in ground. -/
theorem ri_feed (W : Vt) (hg : W.pstate = .ground) (hu : W.u8need = 0) :
    W.feed (Ref.Seq.bytes .ri) =
      { Vt.reverseIndex { W with pstate := .esc } with pstate := .ground, last := none } := by
  rw [show Ref.Seq.bytes .ri = [0x1B, 0x4D] from rfl,
    Conform.esc_feed_ground 0x4D hg hu rfl ((un_reverseIndex { W with pstate := .esc }).trans hu)]
  rfl

/-- LF, from a quiet ground state: a line feed. -/
theorem lf_feed (W : Vt) (hg : W.pstate = .ground) (hu : W.u8need = 0) :
    W.feed (Ref.Seq.bytes .lf) = { W.lineFeed with last := none } := by
  rw [show Ref.Seq.bytes .lf = [0x0A] from rfl, Conform.ctl_feed 0x0A (by decide) (by decide) hg hu]
  rfl

/-! ## What each operation leaves of `R`, the cursor at `S` -/

theorem sOk_eraseLine (X : Vt) (y m : Nat) (hm : m ≤ 2) (hy : X.cursor.y = y) (h : SPre X y) :
    SOk (X.eraseLine m) y := by
  subst hy
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
    exact sOk_eraseRowSpan X _ _ _ h

theorem sOk_eraseChars (X : Vt) (y n : Nat) (hy : X.cursor.y = y) (h : SPre X y) :
    SOk (X.eraseChars n) y := by
  subst hy
  exact sOk_eraseRowSpan X _ _ _ h

theorem sOk_insertChars' (X : Vt) (y n : Nat) (hy : X.cursor.y = y) (h : SPre X y) :
    SOk (X.insertChars n) y := by
  subst hy
  exact sOk_insertChars X n h

theorem sOk_deleteChars' (X : Vt) (y n : Nat) (hy : X.cursor.y = y) (h : SPre X y) :
    SOk (X.deleteChars n) y := by
  subst hy
  exact sOk_deleteChars X n h

theorem sOk_eraseScreen0' (X : Vt) (y : Nat) (hy : X.cursor.y = y) (h : SPre X y) :
    SOk (X.eraseScreen 0) y := by
  subst hy
  exact sOk_eraseScreen0 X h

theorem sSoft_insertLines' (X : Vt) (y n : Nat) (hy : X.cursor.y = y) (h : SPre X y)
    (hn : 1 ≤ n) (hin : X.top ≤ y ∧ y ≤ X.bot) (hb : X.bot < X.rows) :
    SSoft (X.insertLines n) y := by
  subst hy
  exact sSoft_insertLines X n h hn hin hb

theorem sOk_deleteLines' (X : Vt) (y n : Nat) (hy : X.cursor.y = y) (h : SPre X y)
    (hn : 1 ≤ n) (hin : X.top ≤ y ∧ y ≤ X.bot) (hb : X.bot < X.rows) :
    SOk (X.deleteLines n) y := by
  subst hy
  exact sOk_deleteLines X n h hn hin hb

theorem sOk_repeatAtMost_scrollUp (X : Vt) (a : Nat) (ha : 1 ≤ a) (h : SPre X X.top)
    (ht : X.top ≠ 0) (htb : X.top ≤ X.bot) (hb : X.bot < X.rows) :
    SOk (X.repeatAtMost (X.bot - X.top + 1) a Vt.scrollUp) X.top := by
  rw [repeatAtMost_eq_repeat]
  obtain ⟨k, hk⟩ : ∃ k, min a (X.bot - X.top + 1) = k + 1 :=
    ⟨min a (X.bot - X.top + 1) - 1, by omega⟩
  rw [hk]
  exact sOk_repeat_scrollUp X k h ht htb hb

theorem sSoft_repeatAtMost_scrollDown (X : Vt) (a : Nat) (ha : 1 ≤ a) (h : SPre X X.top)
    (hb : X.bot < X.rows) :
    SSoft (X.repeatAtMost (X.bot - X.top + 1) a Vt.scrollDown) X.top := by
  rw [repeatAtMost_eq_repeat]
  obtain ⟨k, hk⟩ : ∃ k, min a (X.bot - X.top + 1) = k + 1 :=
    ⟨min a (X.bot - X.top + 1) - 1, by omega⟩
  rw [hk]
  exact sSoft_repeat_scrollDown X k h hb

theorem lineFeed_top (Y : Vt) (hy : Y.cursor.y = Y.bot) (ht : Y.top ≠ 0) (htb : Y.top ≤ Y.bot)
    (hb : Y.bot < Y.rows) (h : SPre Y Y.top) : SOk Y.lineFeed Y.top := by
  rw [lineFeed_bot Y hy, scrollUp_eq]
  exact
    sOk_scrollUpPush Y.clearPending Y.top Y.bot true _
      (SPre.of h ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩) htb hb (fun h0 => absurd h0 ht)

theorem lineFeed_below (Y : Vt) (hy : Y.cursor.y = Y.bot) (htb : Y.top < Y.bot)
    (hb : Y.bot < Y.rows) (h : Y.rowEnd Y.bot ≠ .hard) : Y.lineFeed.rowEnd (Y.bot - 1) = .soft := by
  rw [lineFeed_bot Y hy, scrollUp_eq]
  exact soft_scrollUpPush_bot Y.clearPending Y.top Y.bot _ h htb hb

theorem ri_top (Y : Vt) (hy : Y.cursor.y = Y.top) (hb : Y.bot < Y.rows) (h : SPre Y Y.top) :
    SSoft Y.reverseIndex Y.top := by
  rw [reverseIndex_top Y hy]
  exact
    sSoft_scrollDownIn Y.clearPending Y.top Y.bot (SPre.of h ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩)
      hb

theorem lineFeed_cr_top (Y : Vt) (hy : Y.cursor.y = Y.bot) (ht : Y.top ≠ 0) (htb : Y.top ≤ Y.bot)
    (hb : Y.bot < Y.rows) (h : SPre Y Y.top) : SOk Y.carriageReturn.lineFeed Y.top :=
  lineFeed_top Y.carriageReturn hy ht htb hb (SPre.of h ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩)

theorem lineFeed_cr_below (Y : Vt) (hy : Y.cursor.y = Y.bot) (htb : Y.top < Y.bot)
    (hb : Y.bot < Y.rows) (h : Y.rowEnd Y.bot ≠ .hard) :
    Y.carriageReturn.lineFeed.rowEnd (Y.bot - 1) = .soft :=
  lineFeed_below Y.carriageReturn hy htb hb h

/-- A print at `S`, the cursor there, of a character of one column, or of two with room for it,
leaves `R` running on into `S`, on a terminal that keeps every pad, and the parser in ground, with
no UTF-8 sequence pending. -/
theorem print_at (W : Vt) (y : Nat) (c : Char) (hg : W.pstate = .ground) (hu : W.u8need = 0)
    (hy : W.cursor.y = y) (hp : W.cursor.pending = false) (ha : W.cursor.armed = false)
    (hxc : W.cursor.x < W.cols) (hc : Render.Printable c)
    (hw : Ref.width c = 1 ∨ Ref.width c = 2 ∧ W.cursor.x + 1 < W.cols) (h : SPre W y)
    (hk : PadsOk (W.feed (Ref.Seq.bytes (.print c)))) :
    SOk (W.feed (Ref.Seq.bytes (.print c))) y ∧
      (W.feed (Ref.Seq.bytes (.print c))).pstate = .ground ∧
        (W.feed (Ref.Seq.bytes (.print c))).u8need = 0 := by
  subst hy
  rw [show Ref.Seq.bytes (.print c) = String.utf8EncodeChar c from rfl,
    ← Render.utf8_eq_utf8EncodeChar, Render.utf8_feed_any_acc c hc hg hu] at hk ⊢
  by_cases hlt : c.toNat < 0x80
  · rw [ite_eq_left hlt] at hk ⊢
    exact ⟨sOk_print W c hc hw hp ha hxc h hk, (ps_print W c).trans hg, (un_print W c).trans hu⟩
  · rw [ite_eq_right hlt] at hk ⊢
    exact
      ⟨sOk_print { W with u8acc := 0 } c hc hw hp ha hxc h hk,
        (ps_print { W with u8acc := 0 } c).trans hg, (un_print { W with u8acc := 0 } c).trans hu⟩

/-- CUP to `S`, then a print there. -/
theorem cup_print (U : Vt) (y x : Nat) (c : Char) (hg : U.pstate = .ground) (hu : U.u8need = 0)
    (ho : U.modes.origin = false) (hy : y < U.rows) (hyl : y < 65535) (hx : x ≤ 1)
    (hc1 : 1 ≤ U.cols) (hc : Render.Printable c)
    (hw : Ref.width c = 1 ∨ Ref.width c = 2 ∧ x = 1 ∧ 3 ≤ U.cols) (h : SPre U y)
    (hk :
      PadsOk ((U.feed (Ref.Seq.bytes (.cup (y + 1) (x + 1)))).feed (Ref.Seq.bytes (.print c)))) :
    SOk ((U.feed (Ref.Seq.bytes (.cup (y + 1) (x + 1)))).feed (Ref.Seq.bytes (.print c))) y ∧
      ((U.feed (Ref.Seq.bytes (.cup (y + 1) (x + 1)))).feed (Ref.Seq.bytes (.print c))).pstate =
          .ground ∧
        ((U.feed (Ref.Seq.bytes (.cup (y + 1) (x + 1)))).feed (Ref.Seq.bytes (.print c))).u8need =
          0 := by
  rw [cup_feed U y x hg hu hyl (by omega)] at hk ⊢
  refine
    print_at { U.moveTo x y with last := none } y c hg hu (moveTo_y U x y ho hy) rfl rfl
      (show min x (U.cols - 1) < U.cols by omega) hc ?_
      (SPre.of h ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩) hk
  rcases hw with hw | ⟨hw, hx1, hc3⟩
  · exact .inl hw
  · refine .inr ⟨hw, ?_⟩
    show min x (U.cols - 1) + 1 < U.cols
    omega

/-! ## A dispatch from where CUP left the cursor -/

theorem cursor_pstate (V : Vt) (p : PState) :
    ({ V with pstate := p } : Vt).cursor.y = V.cursor.y :=
  rfl

theorem cursor_cup (v : Vt) (x y : Nat) (ho : v.modes.origin = false) (hy : y < v.rows) :
    ({ v.moveTo x y with last := none } : Vt).cursor.y = y :=
  moveTo_y v x y ho hy

theorem sPre_pstate (V : Vt) (s : Nat) (p : PState) (h : SPre V s) :
    SPre { V with pstate := p } s :=
  SPre.of h ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem sPre_cup (v : Vt) (x y s : Nat) (h : SPre v s) :
    SPre { v.moveTo x y with last := none } s :=
  SPre.of h ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem ed_pending (X : Vt) (y : Nat) (hy : X.cursor.y = y) (h : SPre X y) :
    SOk (X.eraseScreen 0).clearPending y :=
  SOk.of (sOk_eraseScreen0' X y hy h) (keeps_cursor _ (frame_clearPending (X.eraseScreen 0)) y)

theorem ech_pending (X : Vt) (y n : Nat) (hy : X.cursor.y = y) (h : SPre X y) :
    SOk (X.eraseChars n).clearPending y :=
  SOk.of (sOk_eraseChars X y n hy h) (keeps_cursor _ (frame_clearPending (X.eraseChars n)) y)

theorem ich_pending (X : Vt) (y n : Nat) (hy : X.cursor.y = y) (h : SPre X y) :
    SOk (X.insertChars n).clearPending y :=
  SOk.of (sOk_insertChars' X y n hy h) (keeps_cursor _ (frame_clearPending (X.insertChars n)) y)

theorem dch_pending (X : Vt) (y n : Nat) (hy : X.cursor.y = y) (h : SPre X y) :
    SOk (X.deleteChars n).clearPending y :=
  SOk.of (sOk_deleteChars' X y n hy h) (keeps_cursor _ (frame_clearPending (X.deleteChars n)) y)

/-! ## Each sequence, fed between sequences -/

theorem seq_print (v : Vt) (st : Start v) (y x : Nat) (c : Char) (hy : y < v.rows) (hx : x ≤ 1)
    (hc : Render.Printable c) (hw : Ref.width c = 1 ∨ Ref.width c = 2 ∧ x = 1 ∧ 3 ≤ v.cols)
    (h : SPre v y)
    (hk : PadsOk (v.feed (Ref.Seq.bytes (.cup (y + 1) (x + 1)) ++ Ref.Seq.bytes (.print c)))) :
    SOk (v.feed (Ref.Seq.bytes (.cup (y + 1) (x + 1)) ++ Ref.Seq.bytes (.print c))) y := by
  rw [feed_append] at hk ⊢
  exact
    (cup_print v y x c st.ground st.quiet st.absolute hy (by have := st.rowsLe; omega) hx
      st.colsPos hc hw h hk).1

theorem seq_insert (v : Vt) (st : Start v) (y x : Nat) (c : Char) (hy : y < v.rows) (hx : x ≤ 1)
    (hc : Render.Printable c) (hw : Ref.width c = 1 ∨ Ref.width c = 2 ∧ x = 1 ∧ 3 ≤ v.cols)
    (h : SPre v y)
    (hk :
      PadsOk
        (v.feed
          (Ref.csi [4] 0x68 ++ Ref.Seq.bytes (.cup (y + 1) (x + 1)) ++ Ref.Seq.bytes (.print c)))) :
    SOk
      (v.feed
        (Ref.csi [4] 0x68 ++ Ref.Seq.bytes (.cup (y + 1) (x + 1)) ++ Ref.Seq.bytes (.print c) ++
          Ref.csi [4] 0x6C))
      y := by
  rw [feed_append, feed_append, feed_append, irm_set_feed v st.ground st.quiet]
  rw [feed_append, feed_append, irm_set_feed v st.ground st.quiet] at hk
  obtain ⟨hs, hg2, hu2⟩ :=
    cup_print { v with modes := { v.modes with insert := true }, last := none } y x c st.ground
      st.quiet st.absolute hy (by have := st.rowsLe; omega) hx st.colsPos hc hw
      (SPre.of h ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩) hk
  rw [irm_reset_feed _ hg2 hu2]
  exact SOk.of hs ⟨fun _ => rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem seq_el (v : Vt) (st : Start v) (y x : Nat) (m : Fin 3) (hy : y < v.rows) (hx : x ≤ 1)
    (h : SPre v y) :
    SOk (v.feed (Ref.Seq.bytes (.cup (y + 1) (x + 1)) ++ Ref.Seq.bytes (.el m))) y := by
  have hm := m.isLt
  rw [feed_append, cup_feed v y x st.ground st.quiet (by have := st.rowsLe; omega) (by omega),
    show Ref.Seq.bytes (.el m) = Ref.csi [m.val] 0x4B from rfl]
  obtain ⟨t, p, hpv, hi, ha, hf⟩ :=
    Conform.csi1 (v := { v.moveTo x y with last := none }) m.val 0x4B (by omega) (by decide)
      (by decide) st.ground st.quiet
  rw [hf]
  refine sOk_ground ?_
  rw [dispatch_el _ t hi hpv m.val (by omega) ha]
  exact
    SOk.of
      (sOk_eraseLine { { v.moveTo x y with last := none } with pstate := p } y m.val (by omega)
        (moveTo_y v x y st.absolute hy) (SPre.of h ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩))
      (keeps_cursor _ (frame_clearPending _) _)

theorem seq_ed (v : Vt) (st : Start v) (y x : Nat) (hy : y < v.rows) (hx : x ≤ 1)
    (h : SPre v y) :
    SOk (v.feed (Ref.Seq.bytes (.cup (y + 1) (x + 1)) ++ Ref.Seq.bytes (.ed 0))) y := by
  rw [feed_append, cup_feed v y x st.ground st.quiet (by have := st.rowsLe; omega) (by omega),
    show Ref.Seq.bytes (.ed 0) = Ref.csi [0] 0x4A from rfl]
  obtain ⟨t, p, hpv, hi, ha, hf⟩ :=
    Conform.csi1 (v := { v.moveTo x y with last := none }) 0 0x4A (by omega) (by decide)
      (by decide) st.ground st.quiet
  rw [hf]
  refine sOk_ground ?_
  rw [dispatch_ed _ t hi hpv 0 (by omega) ha]
  refine ed_pending _ y ?_ ?_
  · exact (cursor_pstate _ p).trans (cursor_cup v x y st.absolute hy)
  · exact sPre_pstate _ y p (sPre_cup v x y y h)

theorem seq_ech (v : Vt) (st : Start v) (y x n : Nat) (hy : y < v.rows) (hx : x ≤ 1)
    (h : SPre v y) :
    SOk (v.feed (Ref.Seq.bytes (.cup (y + 1) (x + 1)) ++ Ref.Seq.bytes (.ech n))) y := by
  rw [feed_append, cup_feed v y x st.ground st.quiet (by have := st.rowsLe; omega) (by omega),
    show Ref.Seq.bytes (.ech n) = Ref.csi [n] 0x58 from rfl]
  obtain ⟨t, p, hpv, hi, -, -, hf⟩ :=
    csi1_sat (v := { v.moveTo x y with last := none }) n 0x58 (by decide) (by decide) st.ground
      st.quiet
  rw [hf]
  refine sOk_ground ?_
  rw [dispatch_ech _ t hi hpv]
  refine ech_pending _ y _ ?_ ?_
  · exact (cursor_pstate _ p).trans (cursor_cup v x y st.absolute hy)
  · exact sPre_pstate _ y p (sPre_cup v x y y h)

theorem seq_ich (v : Vt) (st : Start v) (y x n : Nat) (hy : y < v.rows) (hx : x ≤ 1)
    (h : SPre v y) :
    SOk (v.feed (Ref.Seq.bytes (.cup (y + 1) (x + 1)) ++ Ref.Seq.bytes (.ich n))) y := by
  rw [feed_append, cup_feed v y x st.ground st.quiet (by have := st.rowsLe; omega) (by omega),
    show Ref.Seq.bytes (.ich n) = Ref.csi [n] 0x40 from rfl]
  obtain ⟨t, p, hpv, hi, -, -, hf⟩ :=
    csi1_sat (v := { v.moveTo x y with last := none }) n 0x40 (by decide) (by decide) st.ground
      st.quiet
  rw [hf]
  refine sOk_ground ?_
  rw [dispatch_ich _ t hi hpv]
  refine ich_pending _ y _ ?_ ?_
  · exact (cursor_pstate _ p).trans (cursor_cup v x y st.absolute hy)
  · exact sPre_pstate _ y p (sPre_cup v x y y h)

theorem seq_dch (v : Vt) (st : Start v) (y x n : Nat) (hy : y < v.rows) (hx : x ≤ 1)
    (h : SPre v y) :
    SOk (v.feed (Ref.Seq.bytes (.cup (y + 1) (x + 1)) ++ Ref.Seq.bytes (.dch n))) y := by
  rw [feed_append, cup_feed v y x st.ground st.quiet (by have := st.rowsLe; omega) (by omega),
    show Ref.Seq.bytes (.dch n) = Ref.csi [n] 0x50 from rfl]
  obtain ⟨t, p, hpv, hi, -, -, hf⟩ :=
    csi1_sat (v := { v.moveTo x y with last := none }) n 0x50 (by decide) (by decide) st.ground
      st.quiet
  rw [hf]
  refine sOk_ground ?_
  rw [dispatch_dch _ t hi hpv]
  refine dch_pending _ y _ ?_ ?_
  · exact (cursor_pstate _ p).trans (cursor_cup v x y st.absolute hy)
  · exact sPre_pstate _ y p (sPre_cup v x y y h)

theorem seq_il (v : Vt) (st : Start v) (y n : Nat) (ht : v.top ≤ y) (hb : y ≤ v.bot)
    (h : SPre v y) :
    SSoft (v.feed (Ref.Seq.bytes (.cup (y + 1) 1) ++ Ref.Seq.bytes (.il n))) y := by
  have hy : y < v.rows := by have := st.botLt; omega
  rw [feed_append, cup_feed1 v y st.ground st.quiet (by have := st.rowsLe; omega),
    show Ref.Seq.bytes (.il n) = Ref.csi [n] 0x4C from rfl]
  obtain ⟨t, p, hpv, hi, -, ha1, hf⟩ :=
    csi1_sat (v := { v.moveTo 0 y with last := none }) n 0x4C (by decide) (by decide) st.ground
      st.quiet
  rw [hf]
  refine sSoft_ground ?_
  rw [dispatch_il _ t hi hpv]
  exact
    sSoft_insertLines' { { v.moveTo 0 y with last := none } with pstate := p } y _
      (moveTo_y v 0 y st.absolute hy) (SPre.of h ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩) ha1
      ⟨ht, hb⟩ st.botLt

theorem seq_dl (v : Vt) (st : Start v) (y n : Nat) (ht : v.top ≤ y) (hb : y ≤ v.bot)
    (h : SPre v y) :
    SOk (v.feed (Ref.Seq.bytes (.cup (y + 1) 1) ++ Ref.Seq.bytes (.dl n))) y := by
  have hy : y < v.rows := by have := st.botLt; omega
  rw [feed_append, cup_feed1 v y st.ground st.quiet (by have := st.rowsLe; omega),
    show Ref.Seq.bytes (.dl n) = Ref.csi [n] 0x4D from rfl]
  obtain ⟨t, p, hpv, hi, -, ha1, hf⟩ :=
    csi1_sat (v := { v.moveTo 0 y with last := none }) n 0x4D (by decide) (by decide) st.ground
      st.quiet
  rw [hf]
  refine sOk_ground ?_
  rw [dispatch_dl _ t hi hpv]
  exact
    sOk_deleteLines' { { v.moveTo 0 y with last := none } with pstate := p } y _
      (moveTo_y v 0 y st.absolute hy) (SPre.of h ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩) ha1
      ⟨ht, hb⟩ st.botLt

theorem seq_clear (v : Vt) (st : Start v) (h : SPre v 0) :
    SOk (v.feed (Ref.Seq.bytes (.ed 2))) 0 := by
  rw [show Ref.Seq.bytes (.ed 2) = Ref.csi [2] 0x4A from rfl]
  obtain ⟨t, p, hpv, hi, ha, hf⟩ :=
    Conform.csi1 (v := v) 2 0x4A (by omega) (by decide) (by decide) st.ground st.quiet
  rw [hf]
  refine sOk_ground ?_
  rw [dispatch_ed _ t hi hpv 2 (by omega) ha]
  exact
    SOk.of (sOk_eraseScreen2 { v with pstate := p } h st.rowsPos)
      (keeps_cursor _ (frame_clearPending _) _)

theorem seq_su_top (v : Vt) (st : Start v) (n : Nat) (ht : v.top ≠ 0) (h : SPre v v.top) :
    SOk (v.feed (Ref.Seq.bytes (.su n))) v.top := by
  rw [show Ref.Seq.bytes (.su n) = Ref.csi [n] 0x53 from rfl]
  obtain ⟨t, p, hpv, hi, -, ha1, hf⟩ :=
    csi1_sat (v := v) n 0x53 (by decide) (by decide) st.ground st.quiet
  rw [hf]
  refine sOk_ground ?_
  rw [dispatch_su _ t hi hpv]
  exact sOk_repeatAtMost_scrollUp { v with pstate := p } _ ha1 h ht st.topLe st.botLt

theorem seq_su_below (v : Vt) (st : Start v) (n : Nat) (htb : v.top + Ref.count n ≤ v.bot)
    (h : v.rowEnd v.bot ≠ .hard) :
    (v.feed (Ref.Seq.bytes (.su n))).rowEnd (v.bot - Ref.count n) = .soft := by
  have hcn : n ≤ Ref.count n := by
    unfold Ref.count
    split <;> omega
  have hn : n ≤ 65535 := by
    have := st.botLt
    have := st.rowsLe
    omega
  rw [show Ref.Seq.bytes (.su n) = Ref.csi [n] 0x53 from rfl]
  obtain ⟨t, p, hpv, hi, ha, hf⟩ :=
    Conform.csi1 (v := v) n 0x53 hn (by decide) (by decide) st.ground st.quiet
  rw [hf]
  show (Vt.csiDispatch { v with pstate := p } t 0x53).rowEnd (v.bot - Ref.count n) = .soft
  obtain ⟨j, hj⟩ : ∃ j, Ref.count n = j + 1 :=
    ⟨Ref.count n - 1, by
      unfold Ref.count
      split <;> omega⟩
  rw [dispatch_su _ t hi hpv, ha 1, Conform.count_eq, repeatAtMost_eq_repeat, hj]
  show
    (Nat.repeat Vt.scrollUp (min (j + 1) (v.bot - v.top + 1)) { v with pstate := p }).rowEnd
        (v.bot - (j + 1)) =
      .soft
  rw [show min (j + 1) (v.bot - v.top + 1) = j + 1 by omega]
  exact
    soft_repeat_scrollUp { v with pstate := p } h (by show v.bot < v.rows; exact st.botLt) j
      (by show v.top + (j + 1) ≤ v.bot; omega)

theorem seq_sd (v : Vt) (st : Start v) (n : Nat) (h : SPre v v.top) :
    SOk (v.feed (Ref.Seq.bytes (.sd n))) v.top := by
  rw [show Ref.Seq.bytes (.sd n) = Ref.csi [n] 0x54 from rfl]
  obtain ⟨t, p, hpv, hi, hs, ha1, hf⟩ :=
    csi1_sat (v := v) n 0x54 (by decide) (by decide) st.ground st.quiet
  rw [hf]
  refine sOk_ground ?_
  rw [dispatch_sd _ t hi hpv hs]
  exact (sSoft_repeatAtMost_scrollDown { v with pstate := p } _ ha1 h st.botLt).ok

theorem seq_ind_top (v : Vt) (st : Start v) (ht : v.top ≠ 0) (h : SPre v v.top) :
    SOk (v.feed (Ref.Seq.bytes (.cup (v.bot + 1) 1) ++ Ref.Seq.bytes .ind)) v.top := by
  rw [feed_append,
    cup_feed1 v v.bot st.ground st.quiet (by have := st.botLt; have := st.rowsLe; omega),
    ind_feed { v.moveTo 0 v.bot with last := none } st.ground st.quiet]
  exact
    sOk_ground
      (lineFeed_top { { v.moveTo 0 v.bot with last := none } with pstate := .esc }
        (moveTo_y v 0 v.bot st.absolute st.botLt) ht st.topLe st.botLt h)

theorem seq_ind_below (v : Vt) (st : Start v) (htb : v.top < v.bot)
    (h : v.rowEnd v.bot ≠ .hard) :
    (v.feed (Ref.Seq.bytes (.cup (v.bot + 1) 1) ++ Ref.Seq.bytes .ind)).rowEnd (v.bot - 1) =
      .soft := by
  rw [feed_append,
    cup_feed1 v v.bot st.ground st.quiet (by have := st.botLt; have := st.rowsLe; omega),
    ind_feed { v.moveTo 0 v.bot with last := none } st.ground st.quiet]
  exact
    lineFeed_below { { v.moveTo 0 v.bot with last := none } with pstate := .esc }
      (moveTo_y v 0 v.bot st.absolute st.botLt) htb st.botLt h

theorem seq_lf_top (v : Vt) (st : Start v) (ht : v.top ≠ 0) (h : SPre v v.top) :
    SOk (v.feed (Ref.Seq.bytes (.cup (v.bot + 1) 1) ++ Ref.Seq.bytes .lf)) v.top := by
  rw [feed_append,
    cup_feed1 v v.bot st.ground st.quiet (by have := st.botLt; have := st.rowsLe; omega),
    lf_feed { v.moveTo 0 v.bot with last := none } st.ground st.quiet]
  exact
    SOk.of
      (lineFeed_top { v.moveTo 0 v.bot with last := none }
        (moveTo_y v 0 v.bot st.absolute st.botLt) ht st.topLe st.botLt h)
      ⟨fun _ => rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem seq_lf_below (v : Vt) (st : Start v) (htb : v.top < v.bot)
    (h : v.rowEnd v.bot ≠ .hard) :
    (v.feed (Ref.Seq.bytes (.cup (v.bot + 1) 1) ++ Ref.Seq.bytes .lf)).rowEnd (v.bot - 1) =
      .soft := by
  rw [feed_append,
    cup_feed1 v v.bot st.ground st.quiet (by have := st.botLt; have := st.rowsLe; omega),
    lf_feed { v.moveTo 0 v.bot with last := none } st.ground st.quiet]
  exact
    lineFeed_below { v.moveTo 0 v.bot with last := none }
      (moveTo_y v 0 v.bot st.absolute st.botLt) htb st.botLt h

theorem seq_nel_top (v : Vt) (st : Start v) (ht : v.top ≠ 0) (h : SPre v v.top) :
    SOk (v.feed (Ref.Seq.bytes (.cup (v.bot + 1) 1) ++ Ref.Seq.bytes .nel)) v.top := by
  rw [feed_append,
    cup_feed1 v v.bot st.ground st.quiet (by have := st.botLt; have := st.rowsLe; omega),
    nel_feed { v.moveTo 0 v.bot with last := none } st.ground st.quiet]
  exact
    sOk_ground
      (lineFeed_cr_top { { v.moveTo 0 v.bot with last := none } with pstate := .esc }
        (moveTo_y v 0 v.bot st.absolute st.botLt) ht st.topLe st.botLt h)

theorem seq_nel_below (v : Vt) (st : Start v) (htb : v.top < v.bot)
    (h : v.rowEnd v.bot ≠ .hard) :
    (v.feed (Ref.Seq.bytes (.cup (v.bot + 1) 1) ++ Ref.Seq.bytes .nel)).rowEnd (v.bot - 1) =
      .soft := by
  rw [feed_append,
    cup_feed1 v v.bot st.ground st.quiet (by have := st.botLt; have := st.rowsLe; omega),
    nel_feed { v.moveTo 0 v.bot with last := none } st.ground st.quiet]
  exact
    lineFeed_cr_below { { v.moveTo 0 v.bot with last := none } with pstate := .esc }
      (moveTo_y v 0 v.bot st.absolute st.botLt) htb st.botLt h

theorem seq_ri (v : Vt) (st : Start v) (h : SPre v v.top) :
    SOk (v.feed (Ref.Seq.bytes (.cup (v.top + 1) 1) ++ Ref.Seq.bytes .ri)) v.top := by
  have htr : v.top < v.rows := by have := st.topLe; have := st.botLt; omega
  rw [feed_append, cup_feed1 v v.top st.ground st.quiet (by have := st.rowsLe; omega),
    ri_feed { v.moveTo 0 v.top with last := none } st.ground st.quiet]
  exact
    sOk_ground
      (ri_top { { v.moveTo 0 v.top with last := none } with pstate := .esc }
          (moveTo_y v 0 v.top st.absolute htr) st.botLt h).ok

/-! ## The claim's terms -/

theorem unpadded_of_sOk (k : Ref.Unpad) (v u : Vt) (hr : k.rise = 0)
    (h : SOk u (k.next (stick v))) :
    Ref.Unpad.Unpadded Vt.getRow Vt.rowEnd Vt.historyEnds stick k v u := by
  unfold Ref.Unpad.Unpadded
  unfold SOk at h
  rw [hr, Nat.sub_zero, Nat.sub_zero]
  split
  · rename_i hn
    rw [ite_eq_left hn] at h
    exact h.2
  · rename_i hn
    rw [ite_eq_right hn] at h
    exact h

theorem unpadded_below (k : Ref.Unpad) (v u : Vt) (hn : k.next (stick v) = v.bot + 1)
    (h : u.rowEnd (v.bot - k.rise) = .soft) :
    Ref.Unpad.Unpadded Vt.getRow Vt.rowEnd Vt.historyEnds stick k v u := by
  unfold Ref.Unpad.Unpadded
  rw [hn, ite_eq_right (by omega), Nat.add_sub_cancel]
  exact .inl h

theorem sPre_of_padded (k : Ref.Unpad) (v : Vt)
    (h : Ref.Unpad.Padded Vt.colCount Vt.rowCount Vt.rowEnd Vt.historyEnds Vt.getModes stick k v) :
    SPre v (k.next (stick v)) := by
  obtain ⟨-, -, h⟩ := h
  unfold SPre
  split
  · rename_i hs
    rw [ite_eq_left hs] at h
    obtain ⟨ha, hl⟩ := h
    have ha' : v.altGrid.isSome = false := ha
    refine ⟨?_, .inr hl⟩
    cases hg : v.altGrid with
    | none => rfl
    | some _ =>
      rw [hg] at ha'
      simp at ha'
  · rename_i hs
    rw [ite_eq_right hs] at h
    rw [h]
    exact fun h' => by cases h'

/-- **Each sequence of `Ref.Unpad` leaves `R` running on into `S`**, fed to a live terminal
between sequences where `R` ends padded: soft, or padded before a glyph of two columns. -/
theorem unpadded_feed (v : Vt) (k : Ref.Unpad) (hv : LiveReachableVt v)
    (between : v.atBoundary = true)
    (padded :
      Ref.Unpad.Padded Vt.colCount Vt.rowCount Vt.rowEnd Vt.historyEnds Vt.getModes stick k v) :
    Ref.Unpad.Unpadded Vt.getRow Vt.rowEnd Vt.historyEnds stick k v
      (v.feed (k.bytes (stick v))) := by
  have hpre := sPre_of_padded k v padded
  obtain ⟨ho, hfits, -⟩ := padded
  have st := start_of hv between ho
  have pk : ∀ bs, PadsOk (v.feed bs) := fun bs =>
    padsOk_of_liveReachable padsOk_of_decodable (.feed hv bs)
  cases k with
  | print y x c =>
    obtain ⟨hy, hc, hw⟩ :
        y < v.rows ∧ Render.Printable c ∧
          (Ref.width c = 1 ∧ x ≤ 1 ∨ Ref.width c = 2 ∧ x = 1 ∧ 3 ≤ v.cols) := hfits
    rcases hw with ⟨hw, hx⟩ | ⟨hw, hx, hc3⟩
    · exact
        unpadded_of_sOk (.print y x c) v _ rfl
          (seq_print v st y x c hy hx hc (.inl hw) hpre (pk _))
    · exact
        unpadded_of_sOk (.print y x c) v _ rfl
          (seq_print v st y x c hy (by omega) hc (.inr ⟨hw, hx, hc3⟩) hpre (pk _))
  | insert y x c =>
    obtain ⟨hy, hc, hw⟩ :
        y < v.rows ∧ Render.Printable c ∧
          (Ref.width c = 1 ∧ x ≤ 1 ∨ Ref.width c = 2 ∧ x = 1 ∧ 3 ≤ v.cols) := hfits
    rcases hw with ⟨hw, hx⟩ | ⟨hw, hx, hc3⟩
    · exact
        unpadded_of_sOk (.insert y x c) v _ rfl
          (seq_insert v st y x c hy hx hc (.inl hw) hpre (pk _))
    · exact
        unpadded_of_sOk (.insert y x c) v _ rfl
          (seq_insert v st y x c hy (by omega) hc (.inr ⟨hw, hx, hc3⟩) hpre (pk _))
  | el y x m =>
    obtain ⟨hy, hx⟩ : y < v.rows ∧ x ≤ 1 := hfits
    exact unpadded_of_sOk (.el y x m) v _ rfl (seq_el v st y x m hy hx hpre)
  | ed y x =>
    obtain ⟨hy, hx⟩ : y < v.rows ∧ x ≤ 1 := hfits
    exact unpadded_of_sOk (.ed y x) v _ rfl (seq_ed v st y x hy hx hpre)
  | ech y x n =>
    obtain ⟨hy, hx⟩ : y < v.rows ∧ x ≤ 1 := hfits
    exact unpadded_of_sOk (.ech y x n) v _ rfl (seq_ech v st y x n hy hx hpre)
  | ich y x n =>
    obtain ⟨hy, hx⟩ : y < v.rows ∧ x ≤ 1 := hfits
    exact unpadded_of_sOk (.ich y x n) v _ rfl (seq_ich v st y x n hy hx hpre)
  | dch y x n =>
    obtain ⟨hy, hx⟩ : y < v.rows ∧ x ≤ 1 := hfits
    exact unpadded_of_sOk (.dch y x n) v _ rfl (seq_dch v st y x n hy hx hpre)
  | il y n =>
    obtain ⟨ht, hb⟩ : v.top ≤ y ∧ y ≤ v.bot := hfits
    exact unpadded_of_sOk (.il y n) v _ rfl (seq_il v st y n ht hb hpre).ok
  | dl y n =>
    obtain ⟨ht, hb⟩ : v.top ≤ y ∧ y ≤ v.bot := hfits
    exact unpadded_of_sOk (.dl y n) v _ rfl (seq_dl v st y n ht hb hpre)
  | clear => exact unpadded_of_sOk .clear v _ rfl (seq_clear v st hpre)
  | su b n =>
    cases b
    · have ht : 0 < v.top := hfits
      exact unpadded_of_sOk (.su false n) v _ rfl (seq_su_top v st n (by omega) hpre)
    · obtain ⟨htb, -⟩ : v.top + Ref.count n ≤ v.bot ∧ v.bot + 1 < v.rows := hfits
      have he := SPre.ne (s := v.bot + 1) hpre (by omega)
      rw [Nat.add_sub_cancel] at he
      exact unpadded_below (.su true n) v _ rfl (seq_su_below v st n htb he)
  | ind b =>
    cases b
    · have ht : 0 < v.top := hfits
      exact unpadded_of_sOk (.ind false) v _ rfl (seq_ind_top v st (by omega) hpre)
    · obtain ⟨htb, -⟩ : v.top < v.bot ∧ v.bot + 1 < v.rows := hfits
      have he := SPre.ne (s := v.bot + 1) hpre (by omega)
      rw [Nat.add_sub_cancel] at he
      exact unpadded_below (.ind true) v _ rfl (seq_ind_below v st htb he)
  | lf b =>
    cases b
    · have ht : 0 < v.top := hfits
      exact unpadded_of_sOk (.lf false) v _ rfl (seq_lf_top v st (by omega) hpre)
    · obtain ⟨htb, -⟩ : v.top < v.bot ∧ v.bot + 1 < v.rows := hfits
      have he := SPre.ne (s := v.bot + 1) hpre (by omega)
      rw [Nat.add_sub_cancel] at he
      exact unpadded_below (.lf true) v _ rfl (seq_lf_below v st htb he)
  | nel b =>
    cases b
    · have ht : 0 < v.top := hfits
      exact unpadded_of_sOk (.nel false) v _ rfl (seq_nel_top v st (by omega) hpre)
    · obtain ⟨htb, -⟩ : v.top < v.bot ∧ v.bot + 1 < v.rows := hfits
      have he := SPre.ne (s := v.bot + 1) hpre (by omega)
      rw [Nat.add_sub_cancel] at he
      exact unpadded_below (.nel true) v _ rfl (seq_nel_below v st htb he)
  | sd n => exact unpadded_of_sOk (.sd n) v _ rfl (seq_sd v st n hpre)
  | ri => exact unpadded_of_sOk .ri v _ rfl (seq_ri v st hpre)

/-! ## Terminals each kind of sequence softens -/

/-- `ab`, then a glyph of two columns, which a screen three columns wide wraps early. -/
def wideBytes : List UInt8 := [0x61, 0x62, 0xE4, 0xB8, 0xAD]

/-- A screen of three rows whose first row ends padded before the glyph. -/
def sA : Vt := (Vt.init 3 3).feed wideBytes

/-- A screen of two rows whose history's newest row ends padded before the glyph, now the screen's
first. -/
def sB : Vt := (Vt.init 3 2).feed (wideBytes ++ [0x0A])

/-- `sA` with the region rows 2 and 3, its top the glyph's row. -/
def sC : Vt := (Vt.init 3 3).feed (wideBytes ++ Ref.csi [2, 3] 0x72)

/-- A screen of three rows whose second row ends padded before the glyph, with the region rows 1
and 2, the glyph's row below it. -/
def sD : Vt := (Vt.init 3 3).feed (Ref.csi [2, 1] 0x48 ++ wideBytes ++ Ref.csi [1, 2] 0x72)

theorem live_init3 (cols : Nat) (bs : List UInt8) : LiveReachableVt ((Vt.init cols 3).feed bs) :=
  .feed (.init cols 3) bs

theorem witness_row (w : Vt) (j : Ref.Unpad) (hl : LiveReachableVt w) (hb : w.atBoundary = true)
    (ho : w.modes.origin = false) (hf : j.Fits w.cols w.rows (stick w))
    (hn : j.next (stick w) ≠ 0) (he : w.rowEnd (j.next (stick w) - 1) = .padded)
    (hs : (w.feed (j.bytes (stick w))).rowEnd (j.next (stick w) - 1 - j.rise) = .soft) :
    LiveReachableVt w ∧ w.atBoundary = true ∧
      Ref.Unpad.Padded Vt.colCount Vt.rowCount Vt.rowEnd Vt.historyEnds Vt.getModes stick j w ∧
        Ref.Unpad.Softens Vt.rowEnd Vt.historyEnds stick j w (w.feed (j.bytes (stick w))) := by
  refine ⟨hl, hb, ⟨ho, hf, ?_⟩, ?_⟩
  · rw [ite_eq_right hn]
    exact he
  · unfold Ref.Unpad.Softens
    rw [ite_eq_right hn]
    exact hs

theorem witness_history (w : Vt) (j : Ref.Unpad) (hl : LiveReachableVt w)
    (hb : w.atBoundary = true) (ho : w.modes.origin = false)
    (hf : j.Fits w.cols w.rows (stick w)) (hn : j.next (stick w) = 0)
    (ha : (stick w).alt = false) (he : w.historyEnds.getLast? = some .padded)
    (hs : (w.feed (j.bytes (stick w))).historyEnds.getLast? = some .soft) :
    LiveReachableVt w ∧ w.atBoundary = true ∧
      Ref.Unpad.Padded Vt.colCount Vt.rowCount Vt.rowEnd Vt.historyEnds Vt.getModes stick j w ∧
        Ref.Unpad.Softens Vt.rowEnd Vt.historyEnds stick j w (w.feed (j.bytes (stick w))) := by
  refine ⟨hl, hb, ⟨ho, hf, ?_⟩, ?_⟩
  · rw [ite_eq_left hn]
    exact ⟨ha, he⟩
  · unfold Ref.Unpad.Softens
    rw [ite_eq_left hn]
    exact hs

theorem like_wide {c d : Char} (hc : Ref.width c = 2) (hd : (Ref.width d == 2) = true) :
    ((Ref.width c == 2) == (Ref.width d == 2)) = true := by
  have h0 : (Ref.width c == 2) = true := by simp [hc]
  exact beq_iff_eq.mpr (h0.trans hd.symm)

theorem like_narrow {c d : Char} (hc : ¬Ref.width c = 2) (hd : (Ref.width d == 2) = false) :
    ((Ref.width c == 2) == (Ref.width d == 2)) = true := by
  have h0 : (Ref.width c == 2) = false := by simp [hc]
  exact beq_iff_eq.mpr (h0.trans hd.symm)

/-- **Each kind of sequence of `Ref.Unpad` softens `R` on some live terminal** between sequences
where `R` ends padded. -/
theorem softens_some (c : Ref.Unpad) :
    ∃ (w : Vt) (j : Ref.Unpad),
      c.like j = true ∧ LiveReachableVt w ∧ w.atBoundary = true ∧
        Ref.Unpad.Padded Vt.colCount Vt.rowCount Vt.rowEnd Vt.historyEnds Vt.getModes stick j w ∧
          Ref.Unpad.Softens Vt.rowEnd Vt.historyEnds stick j w (w.feed (j.bytes (stick w))) := by
  cases c with
  | print y x c =>
    by_cases hw : Ref.width c = 2
    · exact
        ⟨sA, .print 1 1 '\u4E2D', like_wide hw (by decide +kernel),
          witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show 1 < sA.rows ∧ Render.Printable '\u4E2D' ∧
                (Ref.width '\u4E2D' = 1 ∧ 1 ≤ 1 ∨ Ref.width '\u4E2D' = 2 ∧ 1 = 1 ∧ 3 ≤ sA.cols) by
              decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    · exact
        ⟨sA, .print 1 0 'x', like_narrow hw (by decide +kernel),
          witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show 1 < sA.rows ∧ Render.Printable 'x' ∧
                (Ref.width 'x' = 1 ∧ 0 ≤ 1 ∨ Ref.width 'x' = 2 ∧ 0 = 1 ∧ 3 ≤ sA.cols) by
              decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | insert y x c =>
    by_cases hw : Ref.width c = 2
    · exact
        ⟨sA, .insert 1 1 '\u4E2D', like_wide hw (by decide +kernel),
          witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show 1 < sA.rows ∧ Render.Printable '\u4E2D' ∧
                (Ref.width '\u4E2D' = 1 ∧ 1 ≤ 1 ∨ Ref.width '\u4E2D' = 2 ∧ 1 = 1 ∧ 3 ≤ sA.cols) by
              decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
    · exact
        ⟨sA, .insert 1 0 'x', like_narrow hw (by decide +kernel),
          witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show 1 < sA.rows ∧ Render.Printable 'x' ∧
                (Ref.width 'x' = 1 ∧ 0 ≤ 1 ∨ Ref.width 'x' = 2 ∧ 0 = 1 ∧ 3 ≤ sA.cols) by
              decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | el y x m =>
    rcases m with ⟨_ | _ | _ | n, hm⟩
    · exact
        ⟨sA, .el 1 0 0, rfl,
          witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show 1 < sA.rows ∧ 0 ≤ 1 by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)⟩
    · exact
        ⟨sA, .el 1 0 1, rfl,
          witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show 1 < sA.rows ∧ 0 ≤ 1 by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)⟩
    · exact
        ⟨sA, .el 1 0 2, rfl,
          witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show 1 < sA.rows ∧ 0 ≤ 1 by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)⟩
    · omega
  | ed y x =>
    exact
      ⟨sA, .ed 1 0, rfl,
        witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
          (show 1 < sA.rows ∧ 0 ≤ 1 by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel)⟩
  | ech y x n =>
    exact
      ⟨sA, .ech 1 0 1, rfl,
        witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
          (show 1 < sA.rows ∧ 0 ≤ 1 by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel)⟩
  | ich y x n =>
    exact
      ⟨sA, .ich 1 0 1, rfl,
        witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
          (show 1 < sA.rows ∧ 0 ≤ 1 by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel)⟩
  | dch y x n =>
    exact
      ⟨sA, .dch 1 0 1, rfl,
        witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
          (show 1 < sA.rows ∧ 0 ≤ 1 by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel)⟩
  | il y n =>
    exact
      ⟨sA, .il 1 1, rfl,
        witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
          (show (stick sA).top ≤ 1 ∧ 1 ≤ (stick sA).bot by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel)⟩
  | dl y n =>
    exact
      ⟨sA, .dl 1 1, rfl,
        witness_row sA _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
          (show (stick sA).top ≤ 1 ∧ 1 ≤ (stick sA).bot by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel)⟩
  | clear =>
    exact
      ⟨sB, .clear, rfl,
        witness_history sB _ (.feed (.init 3 2) _) (by decide +kernel) (by decide +kernel)
          trivial rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | su b n =>
    cases b
    · exact
        ⟨sC, .su false 1, rfl,
          witness_row sC _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show 0 < (stick sC).top by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)⟩
    · exact
        ⟨sD, .su true 1, rfl,
          witness_row sD _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show (stick sD).top + Ref.count 1 ≤ (stick sD).bot ∧ (stick sD).bot + 1 < sD.rows by
              decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | ind b =>
    cases b
    · exact
        ⟨sC, .ind false, rfl,
          witness_row sC _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show 0 < (stick sC).top by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)⟩
    · exact
        ⟨sD, .ind true, rfl,
          witness_row sD _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show (stick sD).top < (stick sD).bot ∧ (stick sD).bot + 1 < sD.rows by
              decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | lf b =>
    cases b
    · exact
        ⟨sC, .lf false, rfl,
          witness_row sC _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show 0 < (stick sC).top by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)⟩
    · exact
        ⟨sD, .lf true, rfl,
          witness_row sD _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show (stick sD).top < (stick sD).bot ∧ (stick sD).bot + 1 < sD.rows by
              decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | nel b =>
    cases b
    · exact
        ⟨sC, .nel false, rfl,
          witness_row sC _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show 0 < (stick sC).top by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel)⟩
    · exact
        ⟨sD, .nel true, rfl,
          witness_row sD _ (live_init3 3 _) (by decide +kernel) (by decide +kernel)
            (show (stick sD).top < (stick sD).bot ∧ (stick sD).bot + 1 < sD.rows by
              decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | sd n =>
    exact
      ⟨sC, .sd 1, rfl,
        witness_row sC _ (live_init3 3 _) (by decide +kernel) (by decide +kernel) trivial
          (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  | ri =>
    exact
      ⟨sC, .ri, rfl,
        witness_row sC _ (live_init3 3 _) (by decide +kernel) (by decide +kernel) trivial
          (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-! ## What the claim's wrong parts miss -/

theorem next_of_like_su {j : Ref.Unpad} (s : Sticky) (h : (Ref.Unpad.su true 1).like j = true) :
    j.next s = s.bot + 1 := by
  cases j with
  | su b n =>
    cases b
    · cases h
    · rfl
  | _ => cases h

theorem next_of_like_clear {j : Ref.Unpad} (s : Sticky) (h : Ref.Unpad.clear.like j = true) :
    j.next s = 0 := by
  cases j with
  | clear => rfl
  | _ => cases h

/-- The early wrap's row, which a print at the glyph's row softens. -/
theorem padded_sA (re : Vt → Nat → End) (hs : Vt → List End) (he : re sA 0 = .padded) :
    Ref.Unpad.Padded Vt.colCount Vt.rowCount re hs Vt.getModes stick (.print 1 0 'x') sA := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · show 1 < sA.rows ∧ Render.Printable 'x' ∧
      (Ref.width 'x' = 1 ∧ 0 ≤ 1 ∨ Ref.width 'x' = 2 ∧ 0 = 1 ∧ 3 ≤ sA.cols)
    decide +kernel
  · rw [ite_eq_right (by decide)]
    exact he

theorem softHard_ne (f : Vt → Nat → End) (v : Vt) (y : Nat) : Ref.softHard f v y ≠ .soft := by
  unfold Ref.softHard
  split
  · exact fun h => by cases h
  · assumption

theorem historySoftHard_last (f : Vt → List End) (u : Vt) :
    (Ref.historySoftHard f u).getLast? ≠ some .soft := by
  unfold Ref.historySoftHard
  rw [List.getLast?_map]
  cases (f u).getLast? with
  | none => exact fun h => by cases h
  | some e =>
    intro h
    have h' : (if e = .soft then End.hard else e) = .soft := Option.some.inj h
    split at h'
    · cases h'
    · contradiction

theorem rejects_hardened :
    ¬∀ (v : Vt) (k : Ref.Unpad),
        Live Vt.init Vt.feed Vt.resize Vt.quiesce Vt.Decodable v →
          v.atBoundary = true →
            Ref.Unpad.Padded Vt.colCount Vt.rowCount (Ref.softHard Vt.rowEnd) Vt.historyEnds
                Vt.getModes stick k v →
              Ref.Unpad.Unpadded Vt.getRow (Ref.softHard Vt.rowEnd) Vt.historyEnds stick k v
                  (v.feed (k.bytes (stick v))) ∧
                ∀ c : Ref.Unpad,
                  ∃ (w : Vt) (j : Ref.Unpad),
                    c.like j = true ∧ Live Vt.init Vt.feed Vt.resize Vt.quiesce Vt.Decodable w ∧
                      w.atBoundary = true ∧
                        Ref.Unpad.Padded Vt.colCount Vt.rowCount (Ref.softHard Vt.rowEnd)
                            Vt.historyEnds Vt.getModes stick j w ∧
                          Ref.Unpad.Softens (Ref.softHard Vt.rowEnd) Vt.historyEnds stick j w
                            (w.feed (j.bytes (stick w))) := by
  intro h
  obtain ⟨w, j, hl, -, -, -, hs⟩ :=
    (h sA (.print 1 0 'x') (live_init3 3 _) (by decide +kernel)
        (padded_sA _ _ (by decide +kernel))).2 (.su true 1)
  unfold Ref.Unpad.Softens at hs
  rw [next_of_like_su (stick w) hl, ite_eq_right (by omega)] at hs
  exact softHard_ne _ _ _ hs

theorem rejects_history_hardened :
    ¬∀ (v : Vt) (k : Ref.Unpad),
        Live Vt.init Vt.feed Vt.resize Vt.quiesce Vt.Decodable v →
          v.atBoundary = true →
            Ref.Unpad.Padded Vt.colCount Vt.rowCount Vt.rowEnd
                (Ref.historySoftHard Vt.historyEnds) Vt.getModes stick k v →
              Ref.Unpad.Unpadded Vt.getRow Vt.rowEnd (Ref.historySoftHard Vt.historyEnds) stick k
                  v (v.feed (k.bytes (stick v))) ∧
                ∀ c : Ref.Unpad,
                  ∃ (w : Vt) (j : Ref.Unpad),
                    c.like j = true ∧ Live Vt.init Vt.feed Vt.resize Vt.quiesce Vt.Decodable w ∧
                      w.atBoundary = true ∧
                        Ref.Unpad.Padded Vt.colCount Vt.rowCount Vt.rowEnd
                            (Ref.historySoftHard Vt.historyEnds) Vt.getModes stick j w ∧
                          Ref.Unpad.Softens Vt.rowEnd (Ref.historySoftHard Vt.historyEnds) stick
                            j w (w.feed (j.bytes (stick w))) := by
  intro h
  obtain ⟨w, j, hl, -, -, -, hs⟩ :=
    (h sA (.print 1 0 'x') (live_init3 3 _) (by decide +kernel)
        (padded_sA _ _ (by decide +kernel))).2 .clear
  unfold Ref.Unpad.Softens at hs
  rw [ite_eq_left (next_of_like_clear (stick w) hl)] at hs
  exact historySoftHard_last _ _ hs

theorem rejects_padded :
    ¬∀ (v : Vt) (k : Ref.Unpad),
        Live Vt.init Vt.feed Vt.resize Vt.quiesce Vt.Decodable v →
          v.atBoundary = true →
            Ref.Unpad.Padded Vt.colCount Vt.rowCount (fun (_ : Vt) (_ : Nat) => End.padded)
                Vt.historyEnds Vt.getModes stick k v →
              Ref.Unpad.Unpadded Vt.getRow (fun (_ : Vt) (_ : Nat) => End.padded) Vt.historyEnds
                  stick k v (v.feed (k.bytes (stick v))) ∧
                ∀ c : Ref.Unpad,
                  ∃ (w : Vt) (j : Ref.Unpad),
                    c.like j = true ∧ Live Vt.init Vt.feed Vt.resize Vt.quiesce Vt.Decodable w ∧
                      w.atBoundary = true ∧
                        Ref.Unpad.Padded Vt.colCount Vt.rowCount
                            (fun (_ : Vt) (_ : Nat) => End.padded) Vt.historyEnds Vt.getModes
                            stick j w ∧
                          Ref.Unpad.Softens (fun (_ : Vt) (_ : Nat) => End.padded)
                            Vt.historyEnds stick j w (w.feed (j.bytes (stick w))) := by
  intro h
  obtain ⟨w, j, hl, -, -, -, hs⟩ :=
    (h sA (.print 1 0 'x') (live_init3 3 _) (by decide +kernel) (padded_sA _ _ rfl)).2
      (.su true 1)
  unfold Ref.Unpad.Softens at hs
  rw [next_of_like_su (stick w) hl, ite_eq_right (by omega)] at hs
  cases hs

theorem applies :
    ∃ (v : Vt) (k : Ref.Unpad) (_ : Live Vt.init Vt.feed Vt.resize Vt.quiesce Vt.Decodable v)
      (_ : v.atBoundary = true),
      Ref.Unpad.Padded Vt.colCount Vt.rowCount Vt.rowEnd Vt.historyEnds Vt.getModes stick k v :=
  ⟨sA, .print 1 0 'x', live_init3 3 _, by decide +kernel, padded_sA _ _ (by decide +kernel)⟩

end Terminal.Vt.Softens
