module

import all Terminal.CoreSpec
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Pushes
import all Terminal.Proofs.Vt.Resize
import all Terminal.Proofs.Vt.Unread
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Repeat
import all Terminal.Proofs.Conform
import all Terminal.Proofs.Reads
import all Terminal.Proofs.Later

/-! # How each step moves a history's counts

A terminal counts the rows pushed onto its history, the rows a grow took back from it and its
erasures whole. `Moved` reads a history against those counts: none went down, and the history less
as many of its newest rows as the pushes rose ends the history it was less as many as the takes
rose, so that it ends that history, less the rows taken back, followed by as many rows as were
pushed, as `Counted` states (`counted_of_moved`). `Moved` composes (`Moved.trans`), which is how
`Counted` holds across many steps. Every byte moves a history so and takes no row back (`Fed.step`),
`CSI 3 J` and `ESC c` among them, which erase it and count the erasure, and so does a resize
(`Moved.resize`), so every state a session's terminal passes through moves it (`moved_steps`).
`recounted` states how each step moves the counts, as `Recounted` does. -/

namespace Terminal.Vt

/-! ## A history less its newest rows -/

/-- A list less its newest `k` entries. -/
def lessNewest {α : Type} (l : List α) (k : Nat) : List α := l.take (l.length - k)

theorem lessNewest_zero {α : Type} (l : List α) : lessNewest l 0 = l := by simp [lessNewest]

theorem lessNewest_lessNewest {α : Type} (l : List α) (a b : Nat) :
    lessNewest (lessNewest l a) b = lessNewest l (a + b) := by
  unfold lessNewest
  rw [List.length_take, List.take_take]
  congr 1
  omega

theorem lessNewest_append {α : Type} (a b : List α) : lessNewest (a ++ b) b.length = a := by
  simp [lessNewest]

/-- A suffix less its newest entries is a suffix of the list less as many. -/
theorem suffix_lessNewest {α : Type} {a b : List α} (h : a <:+ b) (k : Nat) :
    lessNewest a k <:+ lessNewest b k := by
  obtain ⟨w, rfl⟩ := h
  unfold lessNewest
  by_cases hk : k ≤ a.length
  · refine ⟨w, ?_⟩
    rw [List.length_append, show w.length + a.length - k = w.length + (a.length - k) by omega,
      List.take_length_add_append]
  · rw [show a.length - k = 0 by omega, List.take_zero]
    exact List.nil_suffix

/-- The newest `n` entries of `a` followed by `b`, less as many as `b` holds, end `a`. -/
theorem lessNewest_newest {α : Type} (n : Nat) (a b : List α) {k : Nat} (hk : b.length = k) :
    lessNewest (newest n (a ++ b)) k <:+ a := by
  subst hk
  have h := suffix_lessNewest (List.drop_suffix ((a ++ b).length - n) (a ++ b)) b.length
  rwa [lessNewest_append] at h

/-- A list whose oldest entries but `n` end `b` ends `b` followed by `n` entries. -/
theorem exists_of_lessNewest {a b : List Row} {n : Nat} (h : lessNewest a n <:+ b) :
    ∃ added : List Row, added.length = n ∧ a <:+ b ++ added := by
  by_cases hn : n ≤ a.length
  · refine
      ⟨a.drop (a.length - n), by
        simp; omega, ?_⟩
    obtain ⟨w, hw⟩ := h
    refine ⟨w, ?_⟩
    rw [← hw]
    unfold lessNewest
    rw [List.append_assoc, List.take_append_drop]
  · refine
      ⟨List.replicate (n - a.length) #[] ++ a, by
        simp; omega, ?_⟩
    exact (List.suffix_append _ _).trans (List.suffix_append _ _)

/-! ## A history read against its counts -/

/-- The history `w` holds read against `v`'s and the counts of both: no count went down, `w`'s
history less as many of its newest rows as its pushes rose ends `v`'s less as many as its takes
rose, and a history none of whose counts moved is the one it was. -/
def Moved (v w : Vt) : Prop :=
  v.pushed ≤ w.pushed ∧
    v.taken ≤ w.taken ∧
    v.erased ≤ w.erased ∧
    lessNewest w.sb.toList (w.pushed - v.pushed) <:+ lessNewest v.sb.toList (w.taken - v.taken) ∧
    (counts w = counts v → w.sb.toList = v.sb.toList)

namespace Moved

theorem refl (v : Vt) : Moved v v := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_, fun _ => rfl⟩
  rw [Nat.sub_self, Nat.sub_self]
  exact List.suffix_refl _

theorem trans {u v w : Vt} (h₁ : Moved u v) (h₂ : Moved v w) : Moved u w := by
  obtain ⟨p1, t1, e1, s1, c1⟩ := h₁
  obtain ⟨p2, t2, e2, s2, c2⟩ := h₂
  refine ⟨Nat.le_trans p1 p2, Nat.le_trans t1 t2, Nat.le_trans e1 e2, ?_, fun hc => ?_⟩
  · have a := suffix_lessNewest s2 (v.pushed - u.pushed)
    have b := suffix_lessNewest s1 (w.taken - v.taken)
    rw [lessNewest_lessNewest, lessNewest_lessNewest] at a b
    rw [show w.pushed - u.pushed = w.pushed - v.pushed + (v.pushed - u.pushed) by omega,
      show w.taken - u.taken = v.taken - u.taken + (w.taken - v.taken) by omega]
    rw [Nat.add_comm (w.taken - v.taken) (v.pushed - u.pushed)] at a
    exact a.trans b
  · obtain ⟨hp, ht, he⟩ := counts_eq hc
    have hv : counts v = counts u := by
      show (v.pushed, v.taken, v.erased) = (u.pushed, u.taken, u.erased)
      rw [show v.pushed = u.pushed by omega, show v.taken = u.taken by omega,
        show v.erased = u.erased by omega]
    have hw : counts w = counts v := by
      show (w.pushed, w.taken, w.erased) = (v.pushed, v.taken, v.erased)
      rw [show w.pushed = v.pushed by omega, show w.taken = v.taken by omega,
        show w.erased = v.erased by omega]
    exact (c2 hw).trans (c1 hv)

end Moved

/-- `w` holds the history `v` holds moved by output: as `Moved` reads it, with no row taken
back. -/
def Fed (v w : Vt) : Prop := Moved v w ∧ w.taken = v.taken

namespace Fed

theorem refl (v : Vt) : Fed v v := ⟨Moved.refl v, rfl⟩

theorem trans {u v w : Vt} (h₁ : Fed u v) (h₂ : Fed v w) : Fed u w :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- A step that keeps the history's rows and its counts moves it so. -/
theorem of_same {v w : Vt} (hsb : w.sb.toList = v.sb.toList) (hc : counts w = counts v) :
    Fed v w := by
  obtain ⟨hp, ht, he⟩ := counts_eq hc
  refine ⟨⟨by omega, by omega, by omega, ?_, fun _ => hsb⟩, ht⟩
  rw [hp, ht, Nat.sub_self, Nat.sub_self, lessNewest_zero, lessNewest_zero, hsb]
  exact List.suffix_refl _

/-- A step that pushes rows onto the history and counts them moves it so. -/
theorem of_rows {v w : Vt} (hs : v.sb.data.size ≤ sbCap) (rows : List (Row × End))
    (hsb : w.sb.Like (v.sb.pushAll rows))
    (hc : counts w = (v.pushed + rows.length, v.taken, v.erased)) : Fed v w := by
  obtain ⟨hp, ht, he⟩ := counts_eq hc
  have hl : w.sb.toList = newest sbCap (v.sb.toList ++ rows.map Prod.fst) := by
    rw [hsb.toList, ring_toList_pushAll _ _ hs]
  refine ⟨⟨by omega, by omega, by omega, ?_, fun hcv => ?_⟩, ht⟩
  · rw [hp, ht, Nat.sub_self, lessNewest_zero, hl, Nat.add_sub_cancel_left]
    exact lessNewest_newest _ _ _ (List.length_map _)
  · obtain ⟨hp', -, -⟩ := counts_eq hcv
    have h0 : rows = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    rw [hl, List.map_nil, List.append_nil,
      newest_of_le
        (by
          rw [ring_toList_length]; exact hs)]

theorem of_pushed {n : Nat} {v x y : Vt} {r : Ring} (hs : v.sb.data.size ≤ sbCap)
    (h : Pushed n v r x y) : Fed v x :=
  let ⟨rows, _, hx, _, hc⟩ := h
  of_rows hs rows hx hc

/-- What `Pushes` says of an operation it moves the history as. -/
theorem of_pushes {f : Vt → Vt} {n : Nat} {v : Vt} (hs : v.sb.data.size ≤ sbCap)
    (h : Pushes f n v) : Fed v (f v) := of_pushed hs (h v.sb v.title v.bell (mice v) (counts v))

/-- A step that empties the history and counts the erasure moves it so. -/
theorem erase {v w : Vt} (hsb : w.sb.toList = [])
    (hc : counts w = (v.pushed, v.taken, v.erased + 1)) : Fed v w := by
  obtain ⟨hp, ht, he⟩ := counts_eq hc
  refine ⟨⟨by omega, by omega, by omega, ?_, fun hcv => ?_⟩, ht⟩
  · rw [hsb]
    unfold lessNewest
    rw [List.take_nil]
    exact List.nil_suffix
  · obtain ⟨-, -, he'⟩ := counts_eq hcv
    omega

theorem settle {v w : Vt} (p : Bool) (h : Fed v w) : Fed v (Vt.settle p w) :=
  h.trans (of_same rfl rfl)

/-! ## Every byte -/

theorem csiDispatch_ed3 (v : Vt) (s : CsiState) (hg : ¬(s.ignore || !s.takes 0x4A) = true)
    (h3 : s.arg 0 0 = 3) : v.csiDispatch s 0x4A = v.eraseScreen 3 := by
  unfold Vt.csiDispatch
  rw [ite_eq_right hg]
  show
    (if s.arg 0 0 ≤ 2 then (v.eraseScreen (s.arg 0 0)).clearPending
      else v.eraseScreen (s.arg 0 0)) =
      _
  rw [h3]
  rfl

/-- A dispatch moves the history, `ED 3` too, which erases it. -/
theorem csiDispatch {v : Vt} (h : Good v) (s : CsiState) (final : UInt8) :
    Fed v (v.csiDispatch s final) := by
  by_cases hd : final = 0x4A ∧ s.ignore = false ∧ s.arg 0 0 = 3
  · obtain ⟨rfl, -, h3⟩ := hd
    by_cases hg : (s.ignore || !s.takes 0x4A) = true
    · rw [show v.csiDispatch s 0x4A = v by
          unfold Vt.csiDispatch; rw [ite_eq_left hg]]
      exact refl v
    · rw [csiDispatch_ed3 v s hg h3]
      exact erase rfl rfl
  · have hs : v.sb.data.size ≤ sbCap := h.sbLe
    exact of_pushes hs (Pushes.csiDispatch h s final fun hf hi h3 => hd ⟨hf, hi, h3⟩)

theorem csiFinish {v : Vt} (h : Good v) (s : CsiState) (final : UInt8) :
    Fed v (v.csiFinish s final) := by
  unfold Vt.csiFinish
  dsimp only
  exact (csiDispatch h _ final).trans (of_same rfl rfl)

theorem stepCsi {v : Vt} (h : Good v) (s : CsiState) (b : UInt8) : Fed v (v.stepCsi s b) := by
  have hs : v.sb.data.size ≤ sbCap := h.sbLe
  unfold Vt.stepCsi
  dsimp only
  generalize fold b = c
  by_cases h1 : (c == 0x18 || c == 0x1A) = true
  · rw [ite_eq_left h1]
    exact of_pushes hs (Pushes.cancel v c)
  rw [ite_eq_right h1]
  by_cases h2 : 0x80 ≤ c
  · rw [ite_eq_left h2]
    exact of_same rfl rfl
  rw [ite_eq_right h2]
  repeat' split
  all_goals
    with_reducible
      first
      | exact of_same rfl rfl
      |
        exact
          of_same (congrArg Ring.toList (sb_csiInterEnd _ _ _)) (Pushes.counts_csiInterEnd _ _ _)
      | exact csiFinish h s c
      | exact of_pushes hs (Pushes.ctl v c)

/-- `ESC c` reads as RIS. -/
theorem stepEsc_ris (v : Vt) {b : UInt8} (hb : fold b = 0x63) :
    v.stepEsc b =
      { Vt.init v.cols v.rows with
        title := v.title, bell := v.bell, pushed := v.pushed, taken := v.taken,
        erased := v.erased + 1 } := by
  unfold Vt.stepEsc
  rw [hb]
  rfl

/-- After ESC, a byte moves the history, the `c` of RIS too, which erases it. -/
theorem stepEsc {v : Vt} (hs : v.sb.data.size ≤ sbCap) (b : UInt8) : Fed v (v.stepEsc b) := by
  by_cases hb : fold b = 0x63
  · rw [stepEsc_ris v hb]
    exact erase rfl rfl
  · exact of_pushes hs (Pushes.stepEsc v b hb)

theorem oscEscape {v : Vt} (hs : v.sb.data.size ≤ sbCap) (acc : Array UInt8) (b : UInt8) :
    Fed v (v.oscEscape acc b) := by
  unfold Vt.oscEscape
  split
  · exact of_same rfl rfl
  split
  · exact of_same (congrArg Ring.toList (Pushes.sb_oscFinish _ _)) (Pushes.counts_oscFinish _ _)
  split
  · exact refl v
  split
  · exact of_pushes hs (Pushes.ctl v b)
  · exact (of_same rfl rfl).trans (stepEsc (v := { v with pstate := .esc }) hs b)

theorem stepOsc {v : Vt} (hs : v.sb.data.size ≤ sbCap) (acc : Array UInt8) (e : Bool) (b : UInt8) :
    Fed v (v.stepOsc acc e b) := by
  unfold Vt.stepOsc
  split
  · exact of_pushes hs (Pushes.cancel v b)
  split
  · exact oscEscape hs acc _
  repeat' split
  all_goals
    first
    | exact of_same (congrArg Ring.toList (Pushes.sb_oscFinish _ _)) (Pushes.counts_oscFinish _ _)
    | exact of_same rfl rfl

theorem strEscape {v : Vt} (hs : v.sb.data.size ≤ sbCap) (sos : Bool) (b : UInt8) :
    Fed v (v.strEscape sos b) := by
  unfold Vt.strEscape
  split
  · exact of_same rfl rfl
  split
  · exact of_same rfl rfl
  split
  · exact refl v
  split
  · exact of_pushes hs (Pushes.ctl v b)
  · exact (of_same rfl rfl).trans (stepEsc (v := { v with pstate := .esc }) hs b)

theorem stepStr {v : Vt} (hs : v.sb.data.size ≤ sbCap) (sos e : Bool) (b : UInt8) :
    Fed v (v.stepStr sos e b) := by
  unfold Vt.stepStr
  split
  · exact of_pushes hs (Pushes.cancel v b)
  split
  · exact strEscape hs sos _
  split
  · exact of_same rfl rfl
  split
  · exact of_pushes hs (Pushes.ctl v b)
  · exact of_same rfl rfl

/-- **Every byte moves the history** of a terminal the emulator can reach, as its counts say, and
takes no row back: it pushes rows and counts them, or erases the history and counts the
erasure. -/
theorem step {v : Vt} (h : Good v) (b : UInt8) : Fed v (v.step b) := by
  have hr := Good.resume b h
  unfold Vt.step
  dsimp only
  refine (of_same (congrArg Ring.toList (Pushes.sb_resume v b)) (Pushes.counts_resume v b)).trans ?_
  generalize v.resume b = u at hr ⊢
  have ha := Good.abortUtf8 b hr
  have hu : u.sb.data.size ≤ sbCap := hr.sbLe
  refine (of_pushes hu (Pushes.abortUtf8 u b)).trans (settle _ ?_)
  generalize u.abortUtf8 b = a at ha ⊢
  have hs : a.sb.data.size ≤ sbCap := ha.sbLe
  split
  · exact of_pushes hs (Pushes.stepGround a b)
  · exact stepEsc hs b
  · exact of_pushes hs (Pushes.stepEscInter a _ b)
  · exact stepCsi ha _ b
  · exact stepOsc hs _ _ b
  · exact stepStr hs _ _ b
  · exact of_same rfl rfl

/-- **Output moves the history** of a terminal the emulator can reach, as its counts say, and
takes no row back. -/
theorem feed {v : Vt} (h : Good v) (bytes : List UInt8) : Fed v (v.feed bytes) := by
  induction bytes generalizing v with
  | nil => exact refl v
  | cons b bs ih =>
    rw [feed_cons]
    exact (step h b).trans (ih (Good.step b h))

end Fed

/-! ## A resize -/

/-- **A resize moves the history** of a terminal a repaint can reproduce, as its counts say. -/
theorem Moved.resize {v : Vt} (hg : Good v) (hr : Renderable v) (cols rows : Nat) :
    Moved v (v.resize cols rows) := by
  have hgs : v.grid.size = v.rows := hr.main.1
  have hy := hg.curY
  have hH : v.sb.toList.length ≤ sbCap := by
    rw [ring_toList_length]; exact hg.sbLe
  by_cases hsame : clampDim cols = v.cols ∧ clampDim rows = v.rows
  · rw [resize_same hsame]
    exact Moved.refl v
  generalize hu : v.resize cols rows = u
  unfold Vt.resize at hu
  dsimp only at hu
  rw [ite_eq_right hsame] at hu
  split at hu
  · subst hu
    have hk :
      (v.grid.toList.take (v.cursor.y + 1 - clampDim rows)).length =
        v.cursor.y + 1 - clampDim rows := by
      rw [List.length_take, Array.length_toList, hgs]
      omega
    refine ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_refl _, ?_, fun hc => ?_⟩
    · dsimp only
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, toList_resized,
        toList_pushAll_dropNewest hg, topRows_fst]
      exact lessNewest_newest _ _ _ hk
    · obtain ⟨hp, ht, -⟩ := counts_eq hc
      dsimp only at hp ht ⊢
      rw [toList_resized, toList_pushAll_dropNewest hg, topRows_fst,
        show v.cursor.y + 1 - clampDim rows = 0 by omega,
        show min (clampDim rows - v.rows) v.sb.toList.length = 0 by omega, List.take_zero,
        Nat.sub_zero, List.take_length, List.append_nil, newest_of_le hH]
  · next g s _ =>
      subst hu
      refine ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_refl _, ?_, fun hc => ?_⟩
      · dsimp only
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, toList_resized,
          toList_pushAll_dropNewest hg]
        exact lessNewest_newest _ _ _ (List.length_map _)
      · obtain ⟨hp, ht, -⟩ := counts_eq hc
        dsimp only at hp ht ⊢
        have h0 :=
          List.eq_nil_of_length_eq_zero
            (show (topRows g v.stashEnds v.rows (s.cur.y + 1 - clampDim rows)).length = 0 by omega)
        rw [toList_resized, toList_pushAll_dropNewest hg, h0,
          show min (clampDim rows - v.rows) v.sb.toList.length = 0 by omega, List.map_nil,
          Nat.sub_zero, List.take_length, List.append_nil, newest_of_le hH]

theorem Moved.quiesce (v : Vt) : Moved v v.quiesce := (Fed.of_same rfl rfl).1

/-- **Every state a session's terminal passes through moves its history**, as its counts say, and
is one a live session can hold. -/
theorem moved_steps {v w : Vt} (hv : LiveReachableVt v)
    (hw : Steps Vt.feed Vt.resize Vt.quiesce v w) : LiveReachableVt w ∧ Moved v w := by
  induction hw with
  | refl => exact ⟨hv, Moved.refl v⟩
  | feed _ bytes ih =>
    obtain ⟨hl, hm⟩ := ih
    exact ⟨.feed hl bytes, hm.trans (Fed.feed (good_of_liveReachable hl) bytes).1⟩
  | resize _ cols rows ih =>
    obtain ⟨hl, hm⟩ := ih
    exact
      ⟨.resize hl cols rows,
        hm.trans
          (Moved.resize (good_of_liveReachable hl) (renderable_of_liveReachable hl) cols rows)⟩
  | quiesce _ ih =>
    obtain ⟨hl, hm⟩ := ih
    exact ⟨.quiesce hl, hm.trans (Moved.quiesce _)⟩

/-- A history moved as its counts say is counted (`Counted`). -/
theorem counted_of_moved {v w : Vt} (h : Moved v w) :
    Counted Vt.scrollback Vt.pushes Vt.takes Vt.erases v w := by
  obtain ⟨hp, ht, he, hs, hc⟩ := h
  exact ⟨hp, ht, he, exists_of_lessNewest hs, fun h1 h2 h3 => hc (Prod.ext h1 (Prod.ext h2 h3))⟩

/-! ## How each step moves the counts -/

/-- Output in which the erase scan finds no erase request pushes rows, the same onto the history
of every terminal alike, and counts them. -/
theorem feed_pushed {v : Vt} (h : Good v) {scan : EraseScan} (ht : Tracks scan v)
    (bytes : List UInt8) (hb : scan.finds bytes = false) (r : Ring) (t : String) (bl : Bool)
    (m c : Nat × Nat × Nat) :
    ∃ rows : List (Row × End),
      (v.feed bytes).sb.Like (v.sb.pushAll rows) ∧
        ((alike v r t bl m c).feed bytes).sb.Like (r.pushAll rows) ∧
        counts (v.feed bytes) = (v.pushed + rows.length, v.taken, v.erased) := by
  induction bytes generalizing v scan r t bl m c with
  | nil => exact ⟨[], .refl _, .refl _, rfl⟩
  | cons b bs
    ih =>
    simp only [EraseScan.finds, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
    obtain ⟨⟨hnot, hnot'⟩, hrest⟩ := hb
    have hsafe : ∀ s, csiOf v.pstate = some s → fold b = 0x4A → ¬Grows.Dangerous s := by
      intro s hs hJ hd
      apply hnot
      obtain ⟨three, hscan, hthree⟩ := ht.1 s hs
      exact ⟨by rw [hscan, hthree hd], hJ⟩
    obtain ⟨rb, -, eb, ab, cb⟩ :=
      Pushes.step h b hsafe (fun he hc => hnot' ⟨ht.2 he, hc⟩) r t bl m c
    have he :=
      eq_alike (x := (alike v r t bl m c).step b) (y := v.step b)
        (by rw [respects_step b (alike v r t bl m c), readable_alike, ← respects_step b v])
    obtain ⟨rs, es, as, cs⟩ :=
      ih (Good.step b h) (tracks_step ht b) hrest ((alike v r t bl m c).step b).sb
        ((alike v r t bl m c).step b).title ((alike v r t bl m c).step b).bell
        (mice ((alike v r t bl m c).step b)) (counts ((alike v r t bl m c).step b))
    obtain ⟨p1, t1, e1⟩ := counts_eq cb
    refine ⟨rb ++ rs, ?_, ?_, ?_⟩
    · rw [feed_cons, Ring.pushAll_append]
      exact es.trans (eb.pushAll rs)
    · rw [feed_cons, congrArg (fun w => (w.feed bs).sb) he, Ring.pushAll_append]
      exact as.trans (ab.pushAll rs)
    · rw [feed_cons, cs, p1, t1, e1, List.length_append, Nat.add_assoc]

/-- Feeding a character's UTF-8 `k` times prints it `k` times, between sequences and characters
with no character's bytes pending. -/
theorem prints_feed {u : Vt} {c : Char} (hc : Render.Printable c) (hg : u.pstate = .ground)
    (hu : u.u8need = 0) (ha : u.u8acc = 0) (k : Nat) :
    u.feed (Ref.prints c k) = Nat.repeat (·.print c) k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [show Ref.prints c (k + 1) = String.utf8EncodeChar c ++ Ref.prints c k by
        simp [Ref.prints, List.replicate_succ],
      feed_append, ← Render.utf8_eq_utf8EncodeChar, Render.utf8_feed c hc hg hu ha,
      ih ((ps_print u c).trans hg) ((un_print u c).trans hu) ((ua_print u c).trans ha),
      Render.repeat_succ']

/-- RIS, `ESC c`, between sequences and characters, counts an erasure and pushes nothing. -/
theorem ris_counts {v : Vt} (hb : v.atBoundary = true) :
    counts (v.feed [0x1B, 0x63]) = (v.pushed, v.taken, v.erased + 1) := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).mp hb
  rw [show v.feed [(0x1B : UInt8), 0x63] = (v.step 0x1B).step 0x63 from rfl,
    Render.esc_step_eq hg hu, step_of_esc (v := { v with pstate := .esc }) 0x63 rfl,
    Render.abortUtf8_of_uz (v := { v with pstate := .esc }) 0x63 hu]
  rfl

/-- **How a resize moves the counts**: it keeps a boundary and the erasures, takes back as many
rows as `Resized` takes back and, on the main screen, pushes as many as leave its top, and on the
alternate screen the rows the history shows it pushed. -/
theorem resize_counts {v : Vt} (hg : Good v) (cols rows : Nat) :
    Vt.atBoundary (v.resize cols rows) = Vt.atBoundary v ∧
      Vt.erases (v.resize cols rows) = Vt.erases v ∧
      ((stick v).alt = false →
        Vt.takes (v.resize cols rows) =
            Vt.takes v +
              min (Vt.rowCount (v.resize cols rows) - Vt.rowCount v) (Vt.scrollback v).length ∧
          Vt.pushes (v.resize cols rows) =
            Vt.pushes v + ((Vt.cursorPos v).2 + 1 - Vt.rowCount (v.resize cols rows))) ∧
      ((stick v).alt = true →
        Vt.takes (v.resize cols rows) =
            Vt.takes v +
              min (Vt.rowCount (v.resize cols rows) - Vt.rowCount v) (Vt.scrollback v).length ∧
          ∃ added : List Row,
            Vt.scrollback (v.resize cols rows) =
                newest sbCap
                  ((Vt.scrollback v).take
                      ((Vt.scrollback v).length -
                        min (Vt.rowCount (v.resize cols rows) - Vt.rowCount v)
                          (Vt.scrollback v).length) ++
                    added) ∧
              Vt.pushes (v.resize cols rows) = Vt.pushes v + added.length) := by
  have hy := hg.curY
  have hH : v.sb.toList.length ≤ sbCap := by
    rw [ring_toList_length]; exact hg.sbLe
  by_cases hsame : clampDim cols = v.cols ∧ clampDim rows = v.rows
  · rw [resize_same hsame]
    refine ⟨rfl, rfl, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, [], ?_, rfl⟩⟩
    · simp [Vt.takes, Vt.rowCount]
    · simp only [Vt.pushes, Vt.cursorPos, Vt.rowCount]
      omega
    · simp [Vt.takes, Vt.rowCount]
    · simp only [Nat.sub_self, Nat.zero_min, Nat.sub_zero, List.take_length, List.append_nil]
      exact (newest_of_le hH).symm
  generalize hu : v.resize cols rows = u
  unfold Vt.resize at hu
  dsimp only at hu
  rw [ite_eq_right hsame] at hu
  split at hu
  · next hv =>
      subst hu
      have halt : (stick v).alt = false := by simp [stick, hv]
      refine ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd (halt.symm.trans h) (by decide)⟩
  · next g s hv =>
      subst hu
      have halt : (stick v).alt = true := by simp [stick, hv]
      refine
        ⟨rfl, rfl, fun h => absurd (halt.symm.trans h) (by decide), fun _ =>
          ⟨rfl, _, (toList_resized _ _ _ _).trans (toList_pushAll_dropNewest hg _ _), ?_⟩⟩
      rw [List.length_map]
      rfl

/-- **How each step moves the counts** of a terminal a live session can hold, as `Recounted`
states it. -/
theorem recounted {v : Vt} (hv : LiveReachableVt v) :
    Recounted sbCap Vt.colCount Vt.rowCount Vt.cursorPos Vt.scrollback stick Vt.atBoundary
      Vt.repeats Vt.feed Vt.resize Vt.quiesce Vt.pushes Vt.takes Vt.erases v := by
  have good := good_of_liveReachable hv
  refine
    ⟨fun bytes => (Fed.feed good bytes).2, fun hb =>
      ⟨fun bytes he => ?_, fun c n hl hn => ?_, ?_, ?_, ?_, ?_⟩, fun cols rows =>
      resize_counts good cols rows, rfl, rfl, rfl⟩
  · obtain ⟨rows, hx, hy, hc⟩ :=
      feed_pushed good (tracks_ground ((atBoundary_iff v).mp hb).1 .outside) bytes he {} v.title
        v.bell (mice v) (v.pushed, v.taken, v.erased + 1)
    obtain ⟨p1, -, e1⟩ := counts_eq hc
    refine
      ⟨e1, rows.map Prod.fst, ?_, by
        rw [List.length_map]; exact p1, fun lead => ?_⟩
    · show (v.feed bytes).sb.toList = _
      rw [hx.toList, ring_toList_pushAll _ _ good.sbLe]
      rfl
    · have e :
        (Vt.feed
              { v with
                sb := {}, last := none, erased := v.erased + 1 }
              bytes).sb =
          ((alike v {} v.title v.bell (mice v) (v.pushed, v.taken, v.erased + 1)).feed
              bytes).sb := by
        rcases lead with hr | hr
        · exact
            sb_of_unrep
              (feed_unrep bytes .ground
                { v with
                  sb := {}, last := none, erased := v.erased + 1 }
                (alike v {} v.title v.bell (mice v) (v.pushed, v.taken, v.erased + 1))
                ((atBoundary_iff v).mp hb).1 rfl hr)
        · rw [eq_of_unrep (x :=
              { v with
                sb := {}, last := none, erased := v.erased + 1 })
              (y := alike v {} v.title v.bell (mice v) (v.pushed, v.taken, v.erased + 1)) rfl
              hr.symm]
      show (v.feed (Ref.eraseSaved ++ bytes)).sb.toList = _
      rw [feed_append, Conform.feed_eraseSaved hb, e, hy.toList,
        ring_toList_pushAll {} rows (by decide)]
      rfl
  · have hl' : v.last = some c := hl
    have hpr := ((repeatable_iff c).mp (good.lastOk c hl')).1
    obtain ⟨hg0, hu0⟩ := (atBoundary_iff v).mp hb
    rw [Reads.rep_seq hb hn, prints_feed hpr hg0 hu0 (u8Ok_of_liveReachable hv hu0),
      show
        Reads.repeats v (Ref.count n) = v.repeatAtMost (v.cols * v.rows) (Ref.count n) (·.print c)
        by
        unfold Reads.repeats; rw [hl'],
      repeatAtMost_eq_repeat]
    exact ⟨rfl, rfl⟩
  · exact congrArg (·.2.2) (ris_counts hb)
  · exact congrArg Prod.fst (ris_counts hb)
  · rw [Conform.feed_eraseSaved hb]
    rfl
  · rw [Conform.feed_eraseSaved hb]
    rfl

end Terminal.Vt
