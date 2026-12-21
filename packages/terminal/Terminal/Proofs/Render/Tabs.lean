module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Render.Grid

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # The tab ruler, restored

The tab-ruler ladder, built on the projection-preservation support in
`Terminal.Proofs.Render.Keeps`: `restore_tabs_any`. -/

namespace Terminal.Render

open Terminal.Vt

/-! ## The tab ruler — `restore_tabs_any`

`tabsAnsi` emits the ruler unconditionally, because a client is not a reset terminal and
nothing else in a restore stream clears a tab stop; a `tabsAnsi` that skipped the default
ruler would make `restore_tabs_any` **false**. No theorem covers the window title, the DECSC
slot, the alternate screen's stash or the wrap-pending flag; fixtures check them.

`tabs` is an `Array Bool` of size `cols`, not a scalar, so it does not fold into
`stick`; the shape is therefore array equality via size-and-pointwise (`Array.ext`,
the same route `grid_eq_of_cells` takes) rather than a transform algebra. And it
needs no transform algebra: the only transform in the stream is inside `tabsAnsi`
itself, so a *preservation* predicate (`Fixes (·.tabs)`) plus one fold lemma is the
whole story. -/

theorem psBlind_tabs : PsBlind (fun v : Vt => v.tabs) := fun _ _ _ => rfl

/-! ### The ruler is untouched by everything the tail emits

`Vt.tabs` moves only under `TBC` (a CSI `g`), `HTS` (an **ESC** `H`), `RIS` and
`Vt.resize`. The tail after `tabsAnsi` emits none of them — note that `0x48` is
`HTS` only as an *ESC* final; as a CSI final it is `CUP`, which is why `savedAnsi`
and `cursorAnsi` are safe. That distinction is load-bearing: the existing
`keeps_escSeq` admits `0x48` (HTS writes no *cell*), and copying its byte list
verbatim here would give a **false** lemma. -/

theorem tabs_csiDispatch_cup (v : Vt) (s : CsiState) : (v.csiDispatch s 0x48).tabs = v.tabs := by
  rw [frame_csiDispatch_cup]

theorem tabs_csiDispatch_sgr (v : Vt) (s : CsiState) : (v.csiDispatch s 0x6D).tabs = v.tabs := by
  rw [frame_csiDispatch_sgr]

theorem tabs_moveTo (v : Vt) (x y : Nat) : (v.moveTo x y).tabs = v.tabs := by rw [frame_moveTo]

theorem tabs_toAlt (v : Vt) : v.toAlt.tabs = v.tabs := by rw [frame_toAlt]

theorem tabs_toMain (v : Vt) : v.toMain.tabs = v.tabs := by rw [frame_toMain]

theorem tabs_enterAlt (v : Vt) : v.enterAlt.tabs = v.tabs := by rw [frame_enterAlt]

theorem tabs_leaveAltClear (v : Vt) : v.leaveAltClear.tabs = v.tabs := by rw [frame_leaveAltClear]

theorem tabs_leaveAlt (v : Vt) : v.leaveAlt.tabs = v.tabs := by rw [frame_leaveAlt]

theorem tabs_saveCursor (v : Vt) : v.saveCursor.tabs = v.tabs := rfl

theorem tabs_restoreCursor (v : Vt) : v.restoreCursor.tabs = v.tabs := rfl

/-- **A mode set never touches the ruler** — unconditionally, for any mode number.
`setMode`'s only non-`modes` arms are `enterAlt`/`leaveAlt`/`moveTo`/the DECSC slot,
and none of them writes `tabs`. This is where the ruler's claim is *simpler* than
the grid's: `keeps_modeSet` has to exclude `47`/`1047`/`1049` (they swap the grid)
and therefore needs the digit bridge to identify the emitted number with the parsed
one, and `restore_modes_any` needs the mouse allowlist. The ruler needs neither. -/
theorem tabs_setMode (v : Vt) (priv : Bool) (n : Nat) (on : Bool) :
    (v.setMode priv n on).tabs = v.tabs := by
  unfold Vt.setMode
  repeat' split
  all_goals
    try
      simp only [tabs_moveTo, tabs_toAlt, tabs_toMain, tabs_enterAlt, tabs_leaveAltClear,
        tabs_leaveAlt, tabs_saveCursor, tabs_restoreCursor]

theorem tabs_setModes (v : Vt) (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    (v.setModes priv ps on).tabs = v.tabs :=
  setModes_invariant (fun w => w.tabs = v.tabs) priv on ps
    (fun w p _ h => (tabs_setMode w priv p.1 on).trans h) v rfl

theorem tabs_csiDispatch_sm (v : Vt) (s : CsiState) : (v.csiDispatch s 0x68).tabs = v.tabs := by
  by_cases hi : (s.ignore || !s.takes 0x68) = true
  · rw [csiDispatch_skipped _ hi]
  · unfold Vt.csiDispatch
    rw [ite_eq_right hi]
    exact tabs_setModes v _ _ true

theorem tabs_csiDispatch_rm (v : Vt) (s : CsiState) : (v.csiDispatch s 0x6C).tabs = v.tabs := by
  by_cases hi : (s.ignore || !s.takes 0x6C) = true
  · rw [csiDispatch_skipped _ hi]
  · unfold Vt.csiDispatch
    rw [ite_eq_right hi]
    exact tabs_setModes v _ _ false

theorem tabs_oscFinish (v : Vt) (acc : Array UInt8) : (v.oscFinish acc).tabs = v.tabs := by
  rw [frame_oscFinish]

/-- `ESC x` for the singles the tail emits. **`0x48` is deliberately absent**: as an
ESC final it is `HTS`, which sets a stop at the cursor — the one escape in this
family that moves the ruler. `0x63` (`RIS`) is absent for the same reason, and no
linger stream emits it anyway. -/
theorem fixes_tabs_escSeq (b : UInt8) (hb : b = 0x37 ∨ b = 0x3D ∨ b = 0x3E ∨ b = 0x5C) :
    Fixes (fun v : Vt => v.tabs) (escSeq b) := by
  intro v hg hu
  rw [show escSeq b = [0x1B] ++ [b] from rfl]
  rw [show ∀ (w : Vt), w.feed ([0x1B] ++ [b]) = (w.step 0x1B).step b from fun w => by
      simp [Vt.feed]]
  rw [esc_step_eq hg hu, step_of_esc_quiet b rfl (by simpa using hu)]
  rcases hb with h | h | h | h <;> subst h <;> show _ ∧ _ ∧ _ <;>
    unfold Vt.stepEsc Vt.saveCursor <;>
    rw [fold_of_lt (by decide)] <;>
    dsimp only <;>
    exact ⟨rfl, by simpa using hu, rfl⟩

theorem fixes_tabs_escCharset (i x : UInt8) (hi : i = 0x28 ∨ i = 0x29) (hlo : 0x30 ≤ x)
    (hhi : x ≤ 0x7E) : Fixes (fun v : Vt => v.tabs) (escCharset i x) := by
  intro v hg hu
  rw [charset_feed_eq i x hi hlo hhi hg hu]
  split <;> exact ⟨hg, hu, rfl⟩

/-- `SO` and `SI` change only the shift state. -/
theorem fixes_tabs_shift (on : Bool) :
    Fixes (fun v : Vt => v.tabs) [if on then 0x0E else 0x0F] := by
  intro v hg hu
  rw [shift_feed_eq on hg hu]
  exact ⟨hg, hu, rfl⟩

/-- A mode set (`CSI ? n h/l`) leaves the ruler alone for **any** `n`. Contrast
`keeps_modeSet`, which needs the digit bridge to know `n ∉ {47, 1047, 1049}`. -/
theorem fixes_tabs_modeSet (n : Nat) (on : Bool) : Fixes (fun v : Vt => v.tabs) (modeSet n on) := by
  unfold modeSet
  cases on
  · exact fixes_csiPriv psBlind_tabs n 0x6C (by decide) (by decide) tabs_csiDispatch_rm
  · exact fixes_csiPriv psBlind_tabs n 0x68 (by decide) (by decide) tabs_csiDispatch_sm

theorem fixes_tabs_irm (on : Bool) :
    Fixes (fun v : Vt => v.tabs) (csiNum 4 (if on then 0x68 else 0x6C)) := by
  cases on
  · exact fixes_csiNum psBlind_tabs 4 0x6C (by decide) (by decide) tabs_csiDispatch_rm
  · exact fixes_csiNum psBlind_tabs 4 0x68 (by decide) (by decide) tabs_csiDispatch_sm

/-- **The mode replay leaves the ruler alone**, with no allowlist and no digit
bridge — `tabs_setMode` holds for every mode number, so every branch is the same
one-liner. -/
theorem fixes_tabs_modesAnsi (v : Vt) : Fixes (fun v : Vt => v.tabs) (modesAnsi v) :=
  (Fixes.streamPred _).modesAnsi v (fun n on _ => fixes_tabs_modeSet n on)
    (fun _ => fixes_tabs_modeSet _ _) (fixes_tabs_modeSet 6 _) (fixes_tabs_escSeq 0x3D (by decide))
    (fixes_tabs_escSeq 0x3E (by decide)) fixes_tabs_irm (fixes_shapeAnsi (fun _ _ _ => rfl) _)

theorem fixes_tabs_titleAnsi (v : Vt) : Fixes (fun v : Vt => v.tabs) (titleAnsi v) := by
  unfold titleAnsi
  exact fixes_osc psBlind_tabs _ tabs_oscFinish

theorem fixes_tabs_charsetAnsi (v : Vt) : Fixes (fun v : Vt => v.tabs) (charsetAnsi v) :=
  (Fixes.streamPred _).charsetAnsi
    (fun _ _ hi hx => fixes_tabs_escCharset _ _ hi (by grind) (by grind)) (fixes_tabs_shift true) v

theorem fixes_tabs_cursorAnsi (v : Vt) : Fixes (fun v : Vt => v.tabs) (cursorAnsi v) :=
  (Fixes.streamPred _).cursorAnsi
    (fun _ _ => fixes_csiNum2 psBlind_tabs _ _ 0x48 (by decide) (by decide) tabs_csiDispatch_cup) v

/-! ### The ruler, rebuilt from a cleared one

`tabsAnsi` clears every stop (`TBC 3`) and then sets the ones the session holds, one
`CHA`+`HTS` pair each. On the array side that is a fold of `setIfInBounds` over the
filtered index list, and this says the fold reproduces the session's ruler exactly.
Array equality is size-and-pointwise (`Array.ext`), the route `grid_eq_of_cells`
takes — the size half is needed internally anyway, since the cleared ruler is an
`Array.replicate`, so a pointwise-only claim would be weaker for no saving. -/

/-- A stop that reads back `true` is in range: out of range `getD` returns the
default, which is `false`. This is what lets the monotonicity step below avoid a
size side condition. -/
theorem getD_true_lt {a : Array Bool} {j : Nat} (h : a.getD j false = true) : j < a.size := by
  rcases Nat.lt_or_ge j a.size with hlt | hge
  · exact hlt
  · exfalso
    rw [Array.getD, dite_eq_right (by omega)] at h
    exact absurd h (by decide)

theorem size_foldl_setTab :
    ∀ (l : List Nat) (a : Array Bool), (l.foldl (fun b i => b.setIfInBounds i true) a).size = a.size
  | [], _ => rfl
  | i :: is, a => by rw [List.foldl_cons, size_foldl_setTab is, Array.size_setIfInBounds]

/-- Setting stops never clears one: a stop already set survives the rest of the fold.
Needed because the head write of `foldl_setTab_mem` has to outlive the tail. -/
theorem foldl_setTab_mono :
    ∀ (l : List Nat) (a : Array Bool) (j : Nat),
      a.getD j false = true → (l.foldl (fun b i => b.setIfInBounds i true) a).getD j false = true
  | [], _, _, h => h
  | i :: is, a, j, h => by
    rw [List.foldl_cons]
    refine foldl_setTab_mono is _ j ?_
    by_cases hij : j = i
    · rw [hij,
        getD_set_self a i true false
          (by
            rw [← hij]; exact getD_true_lt h)]
    · rw [getD_set_ne a i j true false hij]; exact h

theorem foldl_setTab_mem :
    ∀ (l : List Nat) (a : Array Bool) (j : Nat),
      j ∈ l → j < a.size → (l.foldl (fun b i => b.setIfInBounds i true) a).getD j false = true
  | [], _, _, h, _ => absurd h (by simp)
  | i :: is, a, j, hmem, hsz => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with h | h
    · rw [h]
      exact
        foldl_setTab_mono is _ i
          (getD_set_self a i true false
            (by
              rw [← h]; exact hsz))
    · exact
        foldl_setTab_mem is _ j h
          (by
            rw [Array.size_setIfInBounds]; exact hsz)

theorem foldl_setTab_not_mem :
    ∀ (l : List Nat) (a : Array Bool) (j : Nat),
      j ∉ l → (l.foldl (fun b i => b.setIfInBounds i true) a).getD j false = a.getD j false
  | [], _, _, _ => rfl
  | i :: is, a, j, h => by
    rw [List.foldl_cons, foldl_setTab_not_mem is _ j (fun hm => h (List.mem_cons.mpr (Or.inr hm)))]
    exact getD_set_ne a i j true false (fun he => h (List.mem_cons.mpr (Or.inl he)))

/-- **The ruler is rebuilt exactly.** Clearing every stop and then setting the ones
the session holds gives back the session's ruler — provided it is `cols` long, which
is what makes a stop at an index outside `range cols` impossible. -/
theorem tabs_rebuilt {t : Array Bool} {cols : Nat} (hsz : t.size = cols) :
    ((List.range cols).filter (fun i => t.getD i false)).foldl
        (fun (a : Array Bool) i => a.setIfInBounds i true) (Array.replicate cols false) =
      t := by
  apply Array.ext
  · rw [size_foldl_setTab, Array.size_replicate, hsz]
  · intro j hj _
    have hjc : j < cols := by
      rw [size_foldl_setTab, Array.size_replicate] at hj; exact hj
    have hjt : j < t.size := by
      rw [hsz]; exact hjc
    -- both sides through `getD`, where the fold lemmas live
    rw [← getD_lt' _ j false hj, ← getD_lt' t j false hjt]
    by_cases hstop : t.getD j false = true
    · exact
        (foldl_setTab_mem _ _ j (List.mem_filter.mpr ⟨List.mem_range.mpr hjc, hstop⟩)
              (by
                rw [Array.size_replicate]; exact hjc)).trans
          hstop.symm
    · have hf : t.getD j false = false := by
        rcases Bool.eq_false_or_eq_true (t.getD j false) with h | h
        · exact absurd h hstop
        · exact h
      rw [foldl_setTab_not_mem _ _ j (fun hm => hstop (List.mem_filter.mp hm).2), hf,
        getD_lt' _ j false
          (by
            rw [Array.size_replicate]; exact hjc),
        Array.getElem_replicate]

/-! ### The clear, the stops, and the fold

`tabsAnsi` is `TBC 3` followed by one `CHA`+`HTS` pair per stop. Both halves get a
**state equation**, because what they do to the ruler is the claim rather than a
frame around it.

The clear asks only `pstate = .ground` of the receiver — no `u8need = 0`. The
leading `ESC` of `CSI 3 g` aborts a half-decoded character by itself
(`un_abortUtf8_esc`), and nothing about the ruler rides on the bytes it discards.
That is the same argument `SMap` makes for the sticky bundle, and it is what keeps
the ruler's claim free of the `paint_entry`/`U8Ok` apparatus the grid's needs: the
paint ends in glyph bytes, so `u8need = 0` right after it is expensive, and here it
is simply not required. -/

theorem tabs_abortUtf8 (v : Vt) (b : UInt8) : (v.abortUtf8 b).tabs = v.tabs := by
  unfold Vt.abortUtf8
  split
  · exact congrArg OffScreen.tabs (off_print _ _)
  · rfl

theorem cols_abortUtf8 (v : Vt) (b : UInt8) : (v.abortUtf8 b).cols = v.cols := by
  unfold Vt.abortUtf8
  split
  · exact cols_print _ _
  · rfl

theorem tabs_cellText (c : Cell) {v : Vt} (hg : v.pstate = .ground) :
    (v.feed (cellText c)).tabs = v.tabs :=
  proj_cellText (π := (·.tabs)) (fun w c => congrArg OffScreen.tabs (off_print w c))
    (fun _ _ _ => rfl) (fun _ _ => rfl) c hg

/-- The leading ESC aborts any partial glyph before the pen replay preserves tabs. -/
theorem tabs_penSgr_of_ground (p : Pen) {v : Vt} (hg : v.pstate = .ground) :
    (v.feed (penSgr p)).pstate = .ground ∧
      (v.feed (penSgr p)).u8need = 0 ∧ (v.feed (penSgr p)).tabs = v.tabs := by
  have he : penSgr p = 0x1B :: (penSgr p).drop 1 := by simp [penSgr, sgrOf, csiB]
  have hf : v.feed (penSgr p) = (v.abortUtf8 0x1B).feed (penSgr p) := by
    rw [he]
    exact feed_esc_of_abort v _ hg
  rw [hf]
  have h :=
    fixes_penSgr psBlind_tabs p tabs_csiDispatch_sgr (v.abortUtf8 0x1B)
      ((ps_abortUtf8 _ _).trans hg) (un_abortUtf8_esc v)
  exact ⟨h.1, h.2.1, h.2.2.trans (tabs_abortUtf8 _ _)⟩

/-- The leading ESC aborts any partial glyph before a mode set preserves tabs. -/
theorem tabs_modeSet_of_ground (n : Nat) (on : Bool) {v : Vt} (hg : v.pstate = .ground) :
    (v.feed (modeSet n on)).pstate = .ground ∧
      (v.feed (modeSet n on)).u8need = 0 ∧ (v.feed (modeSet n on)).tabs = v.tabs := by
  have he : modeSet n on = 0x1B :: (modeSet n on).drop 1 := by simp [modeSet, csiPriv, csiB]
  have hf : v.feed (modeSet n on) = (v.abortUtf8 0x1B).feed (modeSet n on) := by
    rw [he]
    exact feed_esc_of_abort v _ hg
  rw [hf]
  have h :=
    fixes_tabs_modeSet n on (v.abortUtf8 0x1B) ((ps_abortUtf8 _ _).trans hg) (un_abortUtf8_esc v)
  exact ⟨h.1, h.2.1, h.2.2.trans (tabs_abortUtf8 _ _)⟩

/-- The held cell's repaint between its pen and the pen restored preserves tabs (`heldText`). -/
theorem fixes_tabs_heldText (cur : Cursor) (cell : Cell) (pen : Pen) :
    Fixes (fun v : Vt => v.tabs) (penSgr cell.pen ++ heldText cur cell ++ penSgr pen) := by
  intro v hg hu
  have hp := fixes_penSgr psBlind_tabs cell.pen tabs_csiDispatch_sgr v hg hu
  rw [feed_append, feed_append]
  unfold heldText
  split
  · have ht := tabs_cellText cell hp.1
    have hq := tabs_penSgr_of_ground pen (ends_cellText cell _ hp.1)
    exact ⟨hq.1, hq.2.1, hq.2.2.trans (ht.trans hp.2.2)⟩
  · rw [feed_append, feed_append]
    have h7 := fixes_tabs_modeSet 7 false _ hp.1 hp.2.1
    have ht := tabs_cellText cell h7.1
    have h7' := tabs_modeSet_of_ground 7 true (ends_cellText cell _ h7.1)
    have hq := tabs_penSgr_of_ground pen h7'.1
    exact ⟨hq.1, hq.2.1, hq.2.2.trans (h7'.2.2.trans (ht.trans (h7.2.2.trans hp.2.2)))⟩

/-- Reprinting the pending glyph preserves tabs without a grid or decoder invariant. -/
theorem fixes_tabs_pendingAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (row : Nat)
    (pen : Pen) : Fixes (fun v : Vt => v.tabs) (pendingAnsi cols grid cur row pen) := by
  let cells := grid.getD cur.y #[]
  let x := if (cells.at cur.x).width == 0 then cur.x - 1 else cur.x
  let cell := cellFit (cells.at x)
  change
    Fixes (fun v : Vt => v.tabs)
      (if
          cur.pending && cur.y < grid.size && cur.x < cells.size && cur.x + 1 == cols &&
            cell.width != 0 &&
            x + cell.width == cols then
        csiNum2 row (x + 1) 0x48 ++ penSgr cell.pen ++ heldText cur cell ++ penSgr pen
      else [])
  split
  · intro v hg hu
    rw [show ∀ a b c d : Bytes, a ++ b ++ c ++ d = a ++ (b ++ c ++ d) from fun _ _ _ _ => by
        simp only [List.append_assoc],
      feed_append]
    have hc :=
      fixes_csiNum2 psBlind_tabs row (x + 1) 0x48 (by decide) (by decide) tabs_csiDispatch_cup v hg
        hu
    have hh := fixes_tabs_heldText cur cell pen _ hc.1 hc.2.1
    exact ⟨hh.1, hh.2.1, hh.2.2.trans hc.2.2⟩
  · exact Fixes.nil _

/-- Reprinting the pending glyph on the receiver's row preserves tabs. -/
theorem fixes_tabs_pendingColAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (pen : Pen) :
    Fixes (fun v : Vt => v.tabs) (pendingColAnsi cols grid cur pen) := by
  let cells := grid.getD cur.y #[]
  let x := if (cells.at cur.x).width == 0 then cur.x - 1 else cur.x
  let cell := cellFit (cells.at x)
  change
    Fixes (fun v : Vt => v.tabs)
      (if
          cur.pending && cur.y < grid.size && cur.x < cells.size && cur.x + 1 == cols &&
            cell.width != 0 &&
            x + cell.width == cols then
        csiNum (x + 1) 0x47 ++ penSgr cell.pen ++ heldText cur cell ++ penSgr pen
      else [])
  split
  · intro v hg hu
    rw [show ∀ a b c d : Bytes, a ++ b ++ c ++ d = a ++ (b ++ c ++ d) from fun _ _ _ _ => by
        simp only [List.append_assoc],
      feed_append]
    have hc :=
      fixes_csiNum psBlind_tabs (x + 1) 0x47 (by decide) (by decide)
        (fun w t => by rw [frame_csiDispatch_cha]) v hg hu
    have hh := fixes_tabs_heldText cur cell pen _ hc.1 hc.2.1
    exact ⟨hh.1, hh.2.1, hh.2.2.trans hc.2.2⟩
  · exact Fixes.nil _

/-- A cursor brought back from its slot preserves tabs. -/
theorem fixes_tabs_outsideAnsi (v : Vt) : Fixes (fun v : Vt => v.tabs) (outsideAnsi v) :=
  (Fixes.streamPred _).outsideAnsi
    (fun w hg hu => by
      rw [decrc_feed_eq w hg hu]
      exact ⟨hg, hu, rfl⟩)
    (fun _ hf => by
      rcases hf with rfl | rfl
      · exact fixes_tabs_modeSet 47 true
      · exact fixes_tabs_modeSet 47 false)
    (fun n =>
      fixes_csiNum psBlind_tabs n 0x41 (by decide) (by decide) fun w t => by
        rw [frame_csiDispatch_cuu])
    (fun n =>
      fixes_csiNum psBlind_tabs n 0x42 (by decide) (by decide) fun w t => by
        rw [frame_csiDispatch_cud])
    (fun n =>
      fixes_csiNum psBlind_tabs n 0x47 (by decide) (by decide) fun w t => by
        rw [frame_csiDispatch_cha])
    (fun on => fixes_tabs_modeSet 7 on)
    (fun _ hf => by
      rcases hf with rfl | rfl
      · exact fixes_tabs_irm true
      · exact fixes_tabs_irm false)
    (fun _ _ hi hx => fixes_tabs_escCharset _ _ hi (by grind) (by grind)) (fixes_tabs_shift true)
    (fixes_tabs_shift false) (fun p => fixes_penSgr psBlind_tabs p tabs_csiDispatch_sgr)
    fixes_tabs_pendingColAnsi v

theorem fixes_tabs_cursorPendingAnsi (v : Vt) :
    Fixes (fun v : Vt => v.tabs) (cursorPendingAnsi v) := by
  unfold cursorPendingAnsi
  split
  · refine Fixes.append ?_ (fixes_penSgr psBlind_tabs _ tabs_csiDispatch_sgr)
    refine Fixes.append ?_ (fixes_tabs_charsetAnsi v)
    refine Fixes.append ?_ (fixes_tabs_irm _)
    refine Fixes.append ?_ (fixes_tabs_modeSet 7 _)
    refine Fixes.append ?_ (fixes_tabs_pendingAnsi _ _ _ _ _)
    refine Fixes.append ?_ (fixes_tabs_shift false)
    refine Fixes.append ?_ (fixes_tabs_escCharset 0x29 0x42 (by decide) (by decide) (by decide))
    refine Fixes.append ?_ (fixes_tabs_escCharset 0x28 0x42 (by decide) (by decide) (by decide))
    exact (fixes_tabs_modeSet 7 true).append (fixes_tabs_irm false)
  · exact fixes_tabs_outsideAnsi v

/-- Every stage after the tab ruler, including the active cursor's pending-wrap repair,
preserves it. -/
theorem fixes_tabs_pending_tail (v : Vt) :
    Fixes (fun v : Vt => v.tabs)
      (titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++ penSgr v.pen ++ cursorAnsi v ++
        cursorPendingAnsi v) := by
  refine Fixes.append ?_ (fixes_tabs_cursorPendingAnsi v)
  refine Fixes.append ?_ (fixes_tabs_cursorAnsi v)
  refine Fixes.append ?_ (fixes_penSgr psBlind_tabs v.pen tabs_csiDispatch_sgr)
  refine Fixes.append ?_ (fixes_tabs_charsetAnsi v)
  exact (fixes_tabs_titleAnsi v).append (fixes_tabs_modesAnsi v)

/-- `CSI 3 g` (TBC 3) as a state equation: it clears every stop and REP's character, a
sequence's, and touches nothing else. -/
theorem tbc3_feed_eq {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed (csiNum 3 0x67) =
      { v with
        tabs := Array.replicate v.cols false, last := none } := by
  rw [show csiNum 3 0x67 = [0x1B, 0x5B] ++ (digits 3 ++ [(0x67 : UInt8)]) from by
      simp [csiNum, csiB],
    feed_append, keeps_csi_open hg hu,
    csi_digits_tail_eq 3 0x67 (by decide) (by decide) (v := { v with pstate := .csi {} }) rfl hu rfl
      rfl (by decide)]
  change
    { v with
        tabs := Array.replicate v.cols false, pstate := .ground, last := none } =
      _
  rw [hg]

/-- **The clear grounds the ruler from any receiver**, whatever its decoder was
holding. -/
theorem tbc3_clears {u : Vt} (hg : u.pstate = .ground) :
    (u.feed (csiNum 3 0x67)).tabs = Array.replicate u.cols false ∧
      (u.feed (csiNum 3 0x67)).cols = u.cols ∧
      (u.feed (csiNum 3 0x67)).pstate = .ground ∧ (u.feed (csiNum 3 0x67)).u8need = 0 := by
  have hshape : u.feed (csiNum 3 0x67) = (u.abortUtf8 0x1B).feed (csiNum 3 0x67) := by
    rw [show csiNum 3 0x67 = 0x1B :: (0x5B :: (digits 3 ++ [(0x67 : UInt8)])) from by
        simp [csiNum, csiB]]
    exact feed_esc_of_abort u _ hg
  rw [hshape,
    tbc3_feed_eq
      (by
        rw [ps_abortUtf8]; exact hg)
      (un_abortUtf8_esc u)]
  exact
    ⟨by rw [cols_abortUtf8], cols_abortUtf8 u 0x1B, by
      rw [ps_abortUtf8]; exact hg, un_abortUtf8_esc u⟩

/-- `ESC H` (HTS) as a state equation: it sets a stop at the cursor and clears REP's
character, a sequence's. -/
theorem hts_feed_eq {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    v.feed (escSeq 0x48) =
      { v with
        tabs := v.tabs.setIfInBounds v.cursor.x true, last := none } := by
  rw [show escSeq 0x48 = [0x1B] ++ [(0x48 : UInt8)] from rfl]
  rw [show ∀ (w : Vt), w.feed ([0x1B] ++ [(0x48 : UInt8)]) = (w.step 0x1B).step 0x48 from fun w =>
      by simp [Vt.feed]]
  rw [esc_step_eq hg hu, step_of_esc_quiet (0x48 : UInt8) rfl (by simpa using hu)]
  have h :
    Vt.stepEsc { v with pstate := .esc } 0x48 =
      { v with tabs := v.tabs.setIfInBounds v.cursor.x true } := by
    show
      ({ ({ v with pstate := .esc } : Vt) with
            tabs :=
              ({ v with pstate := .esc } : Vt).tabs.setIfInBounds
                ({ v with pstate := .esc } : Vt).cursor.x true,
            pstate := .ground } :
          Vt) =
        { v with tabs := v.tabs.setIfInBounds v.cursor.x true }
    rw [hg]
  rw [h]
  exact settle_false (by exact hg) (by exact hu)

/-- **The stops, as one array fold.** Each `CHA` parks the cursor on its column and
the `HTS` after it sets the stop there, so the whole run *is* `setIfInBounds` folded
over the stop list.

The cursor is deliberately **not** part of the carried invariant: `CHA` establishes
it and `HTS` consumes it inside a single iteration, so the loop carries only
`ground`, a quiesced decoder, `cols` and the ruler. That is what makes this simpler
than `Matches`, which has to tie the cursor to the grid *across* iterations.

Each stop must be a column, and its `CHA` parameter off the parser's 65535 clamp: the stops
need no bound on the width beyond that, so the hand-back's every eight columns hold up to
65536 columns (`leave_tabs`). -/
theorem hts_run :
    ∀ (ss : List Nat) (u : Vt),
      u.pstate = .ground →
        u.u8need = 0 →
        (∀ i ∈ ss, i < u.cols ∧ i + 1 < 65535) →
        (u.feed (ss.flatMap (fun i => csiNum (i + 1) 0x47 ++ escSeq 0x48))).tabs =
            ss.foldl (fun (t : Array Bool) i => t.setIfInBounds i true) u.tabs ∧
          (u.feed (ss.flatMap (fun i => csiNum (i + 1) 0x47 ++ escSeq 0x48))).cols = u.cols ∧
          (u.feed (ss.flatMap (fun i => csiNum (i + 1) 0x47 ++ escSeq 0x48))).pstate = .ground ∧
          (u.feed (ss.flatMap (fun i => csiNum (i + 1) 0x47 ++ escSeq 0x48))).u8need = 0
  | [], u, hg, hu, _ => ⟨rfl, rfl, hg, hu⟩
  | i :: is, u, hg, hu, hmem => by
    obtain ⟨hi, hlt⟩ : i < u.cols ∧ i + 1 < 65535 := hmem i (by simp)
    -- `CHA (i+1)` parks the cursor on column `i`; only the cursor moves
    have hcha : u.feed (csiNum (i + 1) 0x47) = { u.setCol i with last := none } := by
      rw [cha_feed_eq (i + 1) hg hu (by omega) hlt, show i + 1 - 1 = i from by omega]
    have hx : ({ u.setCol i with last := none } : Vt).cursor.x = i := by
      show min i (u.cols - 1) = i
      omega
    -- …then `HTS` sets the stop the cursor is on
    have hhts :
      Vt.feed { u.setCol i with last := none } (escSeq 0x48) =
        { u.setCol i with
          tabs := u.tabs.setIfInBounds i true, last := none } := by
      rw [hts_feed_eq
          (by
            rw [frame_setCol]; exact hg)
          (by
            rw [frame_setCol]; exact hu),
        hx, show ({ u.setCol i with last := none } : Vt).tabs = u.tabs from by rw [frame_setCol]]
    rw [List.flatMap_cons, feed_append, feed_append, hcha, hhts, List.foldl_cons]
    obtain ⟨h1, h2, h3, h4⟩ :=
      hts_run is
        { u.setCol i with
          tabs := u.tabs.setIfInBounds i true, last := none }
        (by
          show (u.setCol i).pstate = _; rw [frame_setCol]; exact hg)
        (by
          show (u.setCol i).u8need = _; rw [frame_setCol]; exact hu)
        (fun j hj =>
          ⟨by
            show j < (u.setCol i).cols
            rw [frame_setCol]
            exact (hmem j (by simp [hj])).1, (hmem j (by simp [hj])).2⟩)
    refine ⟨h1, ?_, h3, h4⟩
    rw [h2]
    show (u.setCol i).cols = u.cols
    rw [frame_setCol]

/-- `restore`, split at the tab ruler: the head that grounds the receiver, the clear,
the stops, and the tail that leaves the ruler alone. -/
theorem restore_tabs_split (v : Vt) :
    restore v =
      (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v ++ savedAnsi v ++
          regionAnsi v) ++
        (csiNum 3 0x67 ++
          ((((List.range v.cols).filter (fun i => v.tabs.getD i false)).flatMap
              (fun i => csiNum (i + 1) 0x47 ++ escSeq 0x48)) ++
            (titleAnsi v ++ modesAnsi v ++ charsetAnsi v ++ penSgr v.pen ++ cursorAnsi v ++
              cursorPendingAnsi v))) := by
  unfold restore restoreBody tabsAnsi
  simp only [List.append_assoc]

/-- **Restore installs the tab ruler.** For any receiver of the session's width, `restore`
installs the session's tab ruler.

`Good w` is what `dims_feed` needs of the receiver (the paint contains the byte
`0x63`, so the cheaper `dims_feed_ne_ris` does not apply), and it is also where the
`CHA` bound comes from: the largest emitted parameter — one more than the last column
— must stay off the parser's 65535 clamp, and `Good.colsLe` caps `w.cols` at 1000,
which `hcols` transports to `v.cols`. `hvtabs` is the one hypothesis on the session
that `Good`/`Renderable` do not already give: a ruler longer than `cols` could hold a
stop no `range cols` walk would ever emit, so it is asked for rather than assumed. Every
live terminal has it (`tabsOk_of_liveReachable`), and linger's checkpoint decoder checks it
(`load_tabsOk`). -/
theorem restore_tabs_any (v w : Vt) (hgood : Good w) (hcols : w.cols = v.cols)
    (hvtabs : v.tabs.size = v.cols) : (w.feed (restore v)).tabs = v.tabs := by
  have hub : v.cols < 65535 := by
    have := hgood.colsLe; rw [hcols] at this; omega
  rw [restore_tabs_split, feed_append, feed_append, feed_append]
  -- the head grounds any receiver and cannot change its width
  have hhg :
    (w.feed
          (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v ++ savedAnsi v ++
            regionAnsi v)).pstate =
      .ground := by
    rw [feed_append, feed_append]
    exact ends_regionAnsi v _ (ends_savedAnsi v _ (paint_grounds v w))
  have hhc :
    (w.feed
          (prologueAnsi v ++ csiNum 0 0x6D ++ cleanAnsi ++ screensAnsi v ++ savedAnsi v ++
            regionAnsi v)).cols =
      v.cols := by
    rw [← dims_fst, dims_feed _ hgood, dims_fst]; exact hcols
  -- the clear, then the stops
  obtain ⟨hct, hcc, hcg, hcu⟩ := tbc3_clears hhg
  obtain ⟨hrt, -, hrg, hru⟩ :=
    hts_run ((List.range v.cols).filter (fun i => v.tabs.getD i false)) _ hcg hcu
      (fun i hi => by
        have := List.mem_range.mp (List.mem_filter.mp hi).1
        rw [hcc, hhc]
        exact ⟨this, by omega⟩)
  -- the tail leaves the ruler alone, so the fold's value is the answer
  obtain ⟨-, -, htl⟩ := fixes_tabs_pending_tail v _ hrg hru
  -- `Fixes` is parameterised by the projection, so destructuring it leaves a
  -- beta-redex where the goal has the field applied; `dsimp` lines them up.
  dsimp only at htl
  rw [htl, hrt, hct, hhc]
  exact tabs_rebuilt hvtabs

/-- Non-vacuity: a real 80×24 session satisfies every hypothesis, so the ruler claim
is not vacuously true. -/
example : ((Vt.init 80 24).feed (restore (Vt.init 80 24))).tabs = (Vt.init 80 24).tabs :=
  restore_tabs_any _ _ (good_init 80 24) rfl (size_defaultTabs _)

/-! ## The hand-back's tab stops — `leave_tabs`

The hand-back writes its stops between a head that grounds the receiver and a tail that leaves
the ruler alone, so its ruler is the one the stops build: the clear, then a stop every eight
columns. -/

/-- The hand-back's writes before its tab stops: ST, the margins off, the visit to the alternate
screen, with kitty's keyboard flags popped there, the end of a hyperlink and the four colours'
resets (`leave_parts`). -/
def leaveHead : Bytes :=
  escSeq 0x5C ++ modeSet 69 false ++ modeSet 1049 true ++ csiPriv 5 0x57 ++ Keys.pop.bytes ++
    modeSet 1049 false ++
    Write.unlink.bytes ++
    (Write.colourReset 104).bytes ++
    (Write.colourReset 110).bytes ++
    (Write.colourReset 111).bytes ++
    (Write.colourReset 112).bytes

/-- The hand-back's writes after its tab stops (`leave_parts`). -/
def leaveTail : Bytes :=
  csiNum 4 0x6C ++ modeSet 12 false ++ shapeAnsi 0 ++ shapeAnsi 7 ++ modeSet 25 true ++
    modeSet 2004 false ++
    modeSet 9 false ++
    modeSet 1000 false ++
    modeSet 1001 false ++
    modeSet 1002 false ++
    modeSet 1003 false ++
    modeSet 1005 false ++
    modeSet 1006 false ++
    modeSet 1015 false ++
    modeSet 1016 false ++
    modeSet 1004 false ++
    modeSet 1 false ++
    escSeq 0x3E ++
    Keys.reset.bytes ++
    Keys.pop.bytes ++
    modeSet 5 false ++
    modeSet 6 false ++
    modeSet 7 true ++
    modeSet 2026 false ++
    csiPlain 0x72 ++
    escCharset 0x28 0x42 ++
    escCharset 0x29 0x42 ++
    [0x0F] ++
    csiNum2 999 1 0x48 ++
    csiNum 0 0x6D ++
    defaultTitleAnsi

/-- The hand-back, split at its tab stops. -/
theorem leave_parts (width : Nat) :
    leaveAnsi width = leaveHead ++ (tabStops width).flatMap Write.bytes ++ leaveTail :=
  leave_chunks width

/-- The head grounds any receiver, with nothing half-decoded: it ends in ST. -/
theorem leaveHead_grounds (w : Vt) :
    (w.feed leaveHead).pstate = .ground ∧ (w.feed leaveHead).u8need = 0 := by
  unfold leaveHead
  rw [feed_append]
  exact colourReset_grounds _ 112

/-- The head keeps the receiver's width: it holds no `RIS`. -/
theorem leaveHead_cols (w : Vt) : (w.feed leaveHead).cols = w.cols :=
  congrArg (·.1) (dims_feed_ne_ris leaveHead (by decide +kernel))

/-- The tail keeps the receiver's width: it holds no `RIS`. -/
theorem leaveTail_cols (w : Vt) : (w.feed leaveTail).cols = w.cols :=
  congrArg (·.1) (dims_feed_ne_ris leaveTail (by decide +kernel))

/-- DECSTBM with no parameters leaves the ruler alone. -/
theorem fixes_tabs_stbm : Fixes (fun v : Vt => v.tabs) (csiPlain 0x72) := by
  rw [show csiPlain 0x72 = csiB ++ [] ++ [0x72] from by simp [csiPlain]]
  exact
    fixes_csi_seq_plain psBlind_tabs [] 0x72 ParamBytes.nil (by decide) (by decide)
      (fun w t hp => by rw [frame_csiDispatch_stbm w t hp])

/-- The empty title leaves the ruler alone. -/
theorem fixes_tabs_defaultTitleAnsi : Fixes (fun v : Vt => v.tabs) defaultTitleAnsi := by
  intro v hg _
  rw [defaultTitleAnsi_feed hg]
  exact ⟨rfl, un_abortUtf8_esc v, tabs_abortUtf8 v 0x1B⟩

/-- **The tail leaves the ruler alone.** -/
theorem fixes_tabs_leaveTail : Fixes (fun v : Vt => v.tabs) leaveTail := by
  unfold leaveTail
  refine Fixes.append ?_ fixes_tabs_defaultTitleAnsi
  refine
    Fixes.append ?_ (fixes_csiNum psBlind_tabs 0 0x6D (by decide) (by decide) tabs_csiDispatch_sgr)
  refine
    Fixes.append ?_
      (fixes_csiNum2 psBlind_tabs 999 1 0x48 (by decide) (by decide) tabs_csiDispatch_cup)
  refine Fixes.append ?_ (fixes_tabs_shift false)
  refine Fixes.append ?_ (fixes_tabs_escCharset 0x29 0x42 (by decide) (by decide) (by decide))
  refine Fixes.append ?_ (fixes_tabs_escCharset 0x28 0x42 (by decide) (by decide) (by decide))
  refine Fixes.append ?_ fixes_tabs_stbm
  refine Fixes.append ?_ (fixes_tabs_modeSet 2026 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 7 true)
  refine Fixes.append ?_ (fixes_tabs_modeSet 6 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 5 false)
  refine
    Fixes.append ?_
      (Vt.Marked.fixes_marked _ (fun _ => rfl) (k := 0x3C) (final := 0x75) (by decide) (by decide)
        [99] (by decide) (by decide))
  refine
    Fixes.append ?_
      (Vt.Marked.fixes_marked _ (fun _ => rfl) (k := 0x3E) (final := 0x6D) (by decide) (by decide)
        [4] (by decide) (by decide))
  refine Fixes.append ?_ (fixes_tabs_escSeq 0x3E (by decide))
  refine Fixes.append ?_ (fixes_tabs_modeSet 1 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 1004 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 1016 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 1015 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 1006 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 1005 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 1003 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 1002 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 1001 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 1000 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 9 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 2004 false)
  refine Fixes.append ?_ (fixes_tabs_modeSet 25 true)
  refine Fixes.append ?_ (fixes_shape7 fun _ _ _ => rfl)
  refine Fixes.append ?_ (fixes_shapeAnsi (fun _ _ _ => rfl) 0)
  exact (fixes_tabs_irm false).append (fixes_tabs_modeSet 12 false)

/-- **The tab stops, written at the receiver's width**, from ground with nothing half-decoded:
a stop every eight columns and no other, the width kept. Every `CHA` parameter is at most
65529 on a receiver at most 65536 columns wide, off the parser's 65535 clamp (`hts_run`). A
width of 0 writes DECST8C alone, which the model reads as nothing, and leaves no column to
claim. -/
theorem tabStops_run (u : Vt) (width : Nat) (hg : u.pstate = .ground) (hu : u.u8need = 0)
    (hw : u.cols = width) (hc : width ≤ 65536) :
    (u.feed ((tabStops width).flatMap Write.bytes)).cols = u.cols ∧
      (u.feed ((tabStops width).flatMap Write.bytes)).pstate = .ground ∧
      (u.feed ((tabStops width).flatMap Write.bytes)).u8need = 0 ∧
      ∀ i,
        i < width →
          (u.feed ((tabStops width).flatMap Write.bytes)).tabs.getD i false =
            (i % 8 == 0 && i != 0) := by
  rw [tabStops_bytes]
  by_cases h0 : width = 0
  · rw [ite_eq_left h0, List.nil_append]
    obtain ⟨g, un, hcols⟩ := fixes_decst8c (π := fun v : Vt => v.cols) (fun _ _ _ => rfl) u hg hu
    exact ⟨hcols, g, un, fun i hi => absurd hi (by omega)⟩
  · rw [ite_eq_right h0, feed_append, feed_append]
    obtain ⟨hct, hcc, hcg, hcu⟩ := tbc3_clears hg
    obtain ⟨hrt, hrc, hrg, hru⟩ :=
      hts_run ((List.range width).filter fun i => i % 8 == 0 && i != 0) _ hcg hcu
        (fun i hi => by
          obtain ⟨hr, hp⟩ := List.mem_filter.mp hi
          have hiw := List.mem_range.mp hr
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hp
          obtain ⟨hp8, -⟩ := hp
          rw [hcc, hw]
          exact ⟨hiw, by omega⟩)
    obtain ⟨hdg, hdu, hdt⟩ := fixes_decst8c psBlind_tabs _ hrg hru
    obtain ⟨-, -, hdc⟩ := fixes_decst8c (π := fun v : Vt => v.cols) (fun _ _ _ => rfl) _ hrg hru
    dsimp only at hdt hdc
    refine ⟨by rw [hdc, hrc, hcc], hdg, hdu, fun i hi => ?_⟩
    rw [hdt, hrt, hct, hw]
    by_cases hm : (i % 8 == 0 && i != 0) = true
    · rw [hm]
      exact
        foldl_setTab_mem _ _ i (List.mem_filter.mpr ⟨List.mem_range.mpr hi, hm⟩)
          (by
            rw [Array.size_replicate]; exact hi)
    · have hf : (i % 8 == 0 && i != 0) = false := by
        cases hb : (i % 8 == 0 && i != 0)
        · rfl
        · exact absurd hb hm
      rw [hf, foldl_setTab_not_mem _ _ i (fun hmem => hm (List.mem_filter.mp hmem).2),
        getD_lt' _ i false
          (by
            rw [Array.size_replicate]; exact hi),
        Array.getElem_replicate]

/-- **The hand-back's tab stops.** On a receiver at most 65536 columns wide, the hand-back written
at its width leaves a stop every eight columns and no other, the width kept and the parser at a
boundary. A parameter is capped at 65535, so `CHA` cannot reach a column past 65534: on a wider
receiver each stop past it is set at 65534 instead. -/
theorem leave_tabs (w : Vt) (hc : w.cols ≤ 65536) :
    (w.feed (leaveAnsi w.cols)).cols = w.cols ∧
      (w.feed (leaveAnsi w.cols)).pstate = .ground ∧
      (w.feed (leaveAnsi w.cols)).u8need = 0 ∧
      ∀ i, i < w.cols → (w.feed (leaveAnsi w.cols)).tabs.getD i false = (i % 8 == 0 && i != 0) := by
  rw [leave_parts, feed_append, feed_append]
  obtain ⟨hg1, hu1⟩ := leaveHead_grounds w
  have hc1 := leaveHead_cols w
  obtain ⟨hc2, hg2, hu2, ht2⟩ := tabStops_run (w.feed leaveHead) w.cols hg1 hu1 hc1 hc
  obtain ⟨hg3, hu3, ht3⟩ := fixes_tabs_leaveTail _ hg2 hu2
  dsimp only at ht3
  refine ⟨by rw [leaveTail_cols, hc2, hc1], hg3, hu3, fun i hi => ?_⟩
  rw [ht3]
  exact ht2 i hi

end Terminal.Render
