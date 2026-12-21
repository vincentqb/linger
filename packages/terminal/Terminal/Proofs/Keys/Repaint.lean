module

import all Terminal.CoreSpec.Keys
import all Terminal.Proofs.Keys
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Render.Ends
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Replay
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Joined
import all Terminal.Proofs.Refit

/-! # What a repaint makes of the keys

A repaint (`Render.synced`), read from a boundary between sequences, acts on the keys as its lead
does, then, for a session on its alternate screen, as its switch to that screen and the pop of its
keyboard flags there do (`acts_synced`). For a session on its main screen, the paint of the
alternate screen it keeps shows that screen and then the main one again (`acts_keptAnsi`). The
DECRC that brings back a cursor outside the scroll region from the other screen's slot shows that
screen and then the session's again (`acts_anchorAnsi`), which leaves the keys the screens' paint
left (`outsideEffect_of_onAlt`), and every other stage it writes leaves the keys. Its lead shows
the main screen and quiets the keys there (`acts_lead`), so that keys arrive as legacy bytes on the
screen the session shows (`synced_quiets`). The plans the kills of that headline read a repaint
through stop at a title's text (`init_plan`, `altCell_plan`). -/

namespace Terminal.Keys

open Terminal.Render

/-! ## The repaint -/

/-- Bytes that leave the keys, a boundary to a boundary, in a row leave them. -/
theorem Acts.join {a b : List UInt8} (ha : Acts id a) (hb : Acts id b) : Acts id (a ++ b) :=
  (ha.append hb).congr fun _ => rfl

/-- Bytes that leave the keys are a stream predicate. -/
theorem acts_id_streamPred : StreamPred (Acts id) := ⟨Acts.nil, Acts.join⟩

/-- Bytes but ESC, read between sequences, leave the keys there. -/
theorem acts_text {bs : List UInt8} (h : ∀ b ∈ bs, b ≠ 0x1B) : Acts id bs := by
  intro k
  induction bs with
  | nil => rfl
  | cons b bs
    ih =>
    have hs : step (k, .ground) b = (k, .ground) := by simp [step, h b (by simp)]
    simp only [run, List.foldl_cons, hs]
    exact ih fun x hx => h x (by simp [hx])

/-- A control sequence without a marker, of bytes from SP to `;` but `!`, leaves the keys. -/
theorem acts_plain {body : List UInt8} {final : UInt8}
    (hb : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3B ∧ b ≠ 0x21) (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) :
    Acts id (csiB ++ body ++ [final]) := by
  have e :=
    acts_csi (body := body) (fun b hb' => ⟨(hb b hb').1, UInt8.le_trans (hb b hb').2.1 (by decide)⟩)
      h1 h2
  rw [show csiB ++ body ++ [final] = 0x1B :: 0x5B :: (body ++ [final]) by simp [csiB]]
  refine e.congr fun k => csi_plain (fun b hh => ?_) (fun ⟨hs, _⟩ => ?_) k
  · cases body with
    | nil => simp at hh
    | cons c cs =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      exact UInt8.lt_of_le_of_lt (hb _ (by simp)).2.1 (by decide)
  · exact (hb 0x21 (by simp [hs])).2.2 rfl

/-- A control sequence of parameters leaves the keys. -/
theorem acts_params {params : List UInt8} {final : UInt8} (hp : ParamBytes params)
    (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) : Acts id (csiB ++ params ++ [final]) :=
  acts_plain
    (fun b hb =>
      ⟨UInt8.le_trans (by decide) (hp b hb).1, (hp b hb).2, fun e => by
        have := (hp b hb).1
        subst e
        contradiction⟩)
    h1 h2

theorem acts_csiNum (n : Nat) {final : UInt8} (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) :
    Acts id (csiNum n final) := acts_params (paramBytes_digits n) h1 h2

theorem acts_csiNum2 (a b : Nat) {final : UInt8} (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) :
    Acts id (csiNum2 a b final) := by
  have : csiNum2 a b final = csiB ++ (digits a ++ [0x3B] ++ digits b) ++ [final] := by
    simp [csiNum2, List.append_assoc]
  rw [this]
  exact acts_params (paramBytes_digits2 a b) h1 h2

/-- The clean slate, `CUP 9999;9999`, `ED 1` and `CUP`, leaves the keys. -/
theorem acts_cleanAnsi : Acts id cleanAnsi := by
  unfold cleanAnsi csiPlain
  exact
    ((acts_csiNum2 9999 9999 (final := 0x48) (by decide) (by decide)).join
          (acts_csiNum 1 (final := 0x4A) (by decide) (by decide))).join
      (acts_params (final := 0x48) ParamBytes.nil (by decide) (by decide))

/-- No mode but 47, 1047 and 1049 switches the screen. -/
theorem screenMode_some {n : Nat} (h47 : n ≠ 47) (h1047 : n ≠ 1047) (h1049 : n ≠ 1049) :
    screenMode (some n) = false := by simp [screenMode, h47, h1047, h1049]

/-- A private mode's set or reset leaves the keys, when the mode does not switch the screen. -/
theorem acts_csiPriv (n : Nat) {final : UInt8} (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E)
    (hn : screenMode (some n) = false) : Acts id (csiPriv n final) := by
  have e : csiPriv n final = (Render.Write.csi true [n] [] final).bytes := by
    simp [csiPriv, csiB, Render.Write.bytes, Vt.Ref.params, Vt.Conform.dec_eq_digits]
  rw [e]
  refine (acts_write (w := .csi true [n] [] final) ⟨by simp, h1, h2⟩).congr fun k => ?_
  rw [effect_mode [n] final (by simp [hn])]

theorem acts_modeSet (n : Nat) (on : Bool) (hn : screenMode (some n) = false) :
    Acts id (modeSet n on) := by cases on <;> exact acts_csiPriv n (by decide) (by decide) hn

/-- DECSET 1049 shows the alternate screen. -/
theorem acts_altScreen : Acts (fun k => { k with onAlt := true }) (csiPriv 1049 0x68) := by
  have e : csiPriv 1049 0x68 = (Render.Write.csi true [1049] [] 0x68).bytes := by
    simp [csiPriv, csiB, Render.Write.bytes, Vt.Ref.params, Vt.Conform.dec_eq_digits]
  rw [e]
  refine (acts_write (w := .csi true [1049] [] 0x68) (by decide)).congr fun k => ?_
  rw [show (0x68 : UInt8) = if true then 0x68 else 0x6C from rfl, effect_screen true]

/-- DECRST 1049 shows the main screen. -/
theorem acts_mainScreen : Acts (fun k => { k with onAlt := false }) (modeSet 1049 false) := by
  have e : modeSet 1049 false = (Render.Write.csi true [1049] [] 0x6C).bytes := by
    simp [modeSet, csiPriv, csiB, Render.Write.bytes, Vt.Ref.params, Vt.Conform.dec_eq_digits]
  rw [e]
  refine (acts_write (w := .csi true [1049] [] 0x6C) (by decide)).congr fun k => ?_
  rw [show (0x6C : UInt8) = if false then 0x68 else 0x6C from rfl, effect_screen false]

/-- DECSET 47 shows the alternate screen and DECRST 47 the main one, switching the stack in
effect. -/
theorem effect_screen47 (on : Bool) :
    effect (.csi true [47] [] (if on then 0x68 else 0x6C)) = fun k => { k with onAlt := on } := by
  funext k
  cases on <;> simp [effect, csi_private, params_ref, screenMode]

/-- DECSET 47 shows the alternate screen. -/
theorem acts_show47 : Acts (fun k => { k with onAlt := true }) (csiPriv 47 0x68) := by
  have e : csiPriv 47 0x68 = (Render.Write.csi true [47] [] 0x68).bytes := by
    simp [csiPriv, csiB, Render.Write.bytes, Vt.Ref.params, Vt.Conform.dec_eq_digits]
  rw [e]
  refine (acts_write (w := .csi true [47] [] 0x68) (by decide)).congr fun k => ?_
  rw [show (0x68 : UInt8) = if true then 0x68 else 0x6C from rfl, effect_screen47 true]

/-- DECRST 47 shows the main screen. -/
theorem acts_hide47 : Acts (fun k => { k with onAlt := false }) (modeSet 47 false) := by
  have e : modeSet 47 false = (Render.Write.csi true [47] [] 0x6C).bytes := by
    simp [modeSet, csiPriv, csiB, Render.Write.bytes, Vt.Ref.params, Vt.Conform.dec_eq_digits]
  rw [e]
  refine (acts_write (w := .csi true [47] [] 0x6C) (by decide)).congr fun k => ?_
  rw [show (0x6C : UInt8) = if false then 0x68 else 0x6C from rfl, effect_screen47 false]

/-- `CSI < 99 u` pops the shown screen's stack. -/
theorem acts_pop : Acts (State.onShown (Stack.pop 99)) pop.bytes :=
  (acts_write (w := pop) (by decide)).congr fun k => by rw [effect_pop]

theorem acts_escSeq (f : UInt8) (hf : f = 0x37 ∨ f = 0x3D ∨ f = 0x48 ∨ f = 0x3E ∨ f = 0x5C) :
    Acts id (escSeq f) := by
  intro k
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [escSeq, escB, run, step]

/-- DECRC leaves the keys. -/
theorem acts_decrc : Acts id (escSeq 0x38) := by
  intro k
  simp [escSeq, escB, run, step]

theorem acts_escCharset (i x : UInt8) (hi : i = 0x28 ∨ i = 0x29) (hx : x = 0x30 ∨ x = 0x42) :
    Acts id (escCharset i x) := by
  intro k
  rcases hi with rfl | rfl <;> rcases hx with rfl | rfl <;> simp [escCharset, escB, run, step]

theorem acts_shapeAnsi (n : Nat) : Acts id (shapeAnsi n) := by
  have : shapeAnsi n = csiB ++ (digits n ++ [0x20]) ++ [0x71] := by
    simp [shapeAnsi, List.append_assoc]
  rw [this]
  refine acts_plain (fun b hb => ?_) (by decide) (by decide)
  rcases List.mem_append.mp hb with h | h
  · have := paramBytes_digits n b h
    refine ⟨UInt8.le_trans (by decide) this.1, this.2, fun e => ?_⟩
    have := this.1
    subst e
    contradiction
  · simp only [List.mem_singleton] at h
    subst h
    exact ⟨by decide, by decide, by decide⟩

/-- An OSC 2 of text with no control leaves the keys. -/
theorem acts_osc2 (cs : List Char) :
    Acts id (escB ++ [0x5D, 0x32, 0x3B] ++ utf8s cs ++ [0x07]) := by
  intro k
  rw [show
      escB ++ [0x5D, 0x32, 0x3B] ++ utf8s cs ++ [0x07] =
        [0x1B, 0x5D, 0x32, 0x3B] ++ (utf8s cs ++ [0x07])
      by simp [escB],
    run_append]
  have h1 : run k .ground [0x1B, 0x5D, 0x32, 0x3B] = (k, .str) := by simp [run, step]
  rw [h1, run_append, run_str k _ fun b hb => (utf8s_no_ctl cs b hb).1]
  simp [run, step]

theorem acts_utf8s (cs : List Char) : Acts id (utf8s cs) := acts_text (utf8s_no_esc cs)

theorem acts_utf8_safe (ch : Char) : Acts id (utf8 (safeChar ch)) :=
  acts_text fun b hb e => by
    have := (utf8_no_ctl (safeChar ch) (safeChar_ge ch).1 (safeChar_ge ch).2 b hb).1
    subst e
    contradiction

theorem acts_cellText (c : Vt.Cell) : Acts id (cellText c) := by
  unfold cellText
  exact (acts_utf8_safe _).join (acts_utf8s _)

theorem acts_sgrOf (codes : List Nat) : Acts id (sgrOf codes) :=
  acts_params (paramBytes_joinSemi codes) (by decide) (by decide)

theorem acts_penSgr (p : Vt.Pen) : Acts id (penSgr p) := by
  unfold penSgr
  have hc : ∀ c isFg, Acts id (sgrColorSeq c isFg) := by
    intro c isFg
    unfold sgrColorSeq
    split
    · exact Acts.nil
    · exact acts_sgrOf _
  exact ((acts_sgrOf _).join (hc _ _)).join (hc _ _)

theorem acts_crlf : Acts id [0x0D, 0x0A] := acts_text (by decide)

theorem acts_rowAnsi (row : Vt.Row) (p : Vt.Pen) : Acts id (rowAnsi row p).1 :=
  acts_id_streamPred.rowAnsi acts_penSgr acts_utf8_safe acts_utf8s row p

/-- The cells a row holds back, each written at its column in its pen, leave the keys. -/
theorem acts_heldAnsi (row : Vt.Row) (p : Vt.Pen) : Acts id (heldAnsi row p).1 :=
  acts_id_streamPred.heldAnsi (fun n => acts_csiNum n (by decide) (by decide)) acts_penSgr
    acts_cellText row p

/-- A row's paint, the row with the cells it holds back blank and then those cells, leaves the
keys. -/
theorem acts_rowPaint (row : Vt.Row) (p : Vt.Pen) : Acts id (rowPaint row p).1 :=
  acts_id_streamPred.rowPaint acts_penSgr acts_utf8_safe acts_utf8s
    (fun n => acts_csiNum n (by decide) (by decide)) row p

theorem acts_gridAnsi (grid : Array Vt.Row) : Acts id (gridAnsi grid) :=
  acts_id_streamPred.gridAnsi (acts_csiNum 0 (by decide) (by decide))
    (acts_params ParamBytes.nil (by decide) (by decide)) acts_crlf acts_rowPaint grid

theorem acts_historyPaint (ls : List (Vt.Row × Vt.End)) :
    Acts id (csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint ls {})) :=
  acts_id_streamPred.historyPaint (acts_csiNum 0 (by decide) (by decide))
    (acts_params ParamBytes.nil (by decide) (by decide)) acts_crlf acts_rowPaint ls

theorem acts_scrollbackAnsi (v : Vt.Vt) : Acts id (scrollbackAnsi v) := by
  unfold scrollbackAnsi
  refine
    ((Acts.join ?_ (acts_csiNum 4 (by decide) (by decide))).join
          (acts_modeSet 6 false (by decide))).join
      (acts_modeSet 7 true (by decide))
  exact
    acts_id_streamPred.ite (fun _ => Acts.nil) fun _ =>
      ((acts_csiNum 3 (by decide) (by decide)).join (acts_historyPaint _)).join
        (acts_text (crlfRun_no_1B _))

/-- A save with the saved character sets around it acts as the save. -/
theorem acts_charsetsAround (s : Vt.Saved) {f : State → State} {save : List UInt8}
    (h : Acts f save) : Acts f (charsetsAround s save) := by
  unfold charsetsAround
  split
  · have hd := acts_escCharset
    have h0 : Acts id (if s.g0Line then escCharset 0x28 0x30 else []) :=
      acts_id_streamPred.ite (fun _ => hd _ _ (.inl rfl) (.inl rfl)) fun _ => Acts.nil
    have h1 : Acts id (if s.g1Line then escCharset 0x29 0x30 else []) :=
      acts_id_streamPred.ite (fun _ => hd _ _ (.inr rfl) (.inl rfl)) fun _ => Acts.nil
    have h2 : Acts id (if s.shiftOut then [0x0E] else []) :=
      acts_id_streamPred.ite (fun _ => acts_text (by decide)) fun _ => Acts.nil
    exact
      ((((((h0.join h1).join h2).append h).append (hd _ _ (.inl rfl) (.inr rfl))).append
                (hd _ _ (.inr rfl) (.inr rfl))).append
            (acts_text (bs := [0x0F]) (by decide))).congr
        fun _ => rfl
  · exact h

theorem acts_pendingAnsi (cols : Nat) (grid : Array Vt.Row) (cur : Vt.Cursor) (row : Nat)
    (pen : Vt.Pen) : Acts id (pendingAnsi cols grid cur row pen) :=
  acts_id_streamPred.pendingAnsi (fun _ _ => acts_csiNum2 _ _ (by decide) (by decide)) acts_penSgr
    acts_cellText (fun on => acts_modeSet 7 on (by decide)) cols grid cur row pen

theorem acts_parkAnsi (cols : Nat) (grid : Array Vt.Row) (s : Vt.Saved) :
    Acts id (parkAnsi cols grid s) :=
  acts_id_streamPred.parkAnsi (acts_modeSet 6 true (by decide)) acts_penSgr
    (fun _ _ => acts_csiNum2 _ _ (by decide) (by decide)) acts_pendingAnsi cols grid s

theorem acts_originOffAnsi (s : Vt.Saved) : Acts id (originOffAnsi s) :=
  acts_id_streamPred.originOffAnsi (acts_modeSet 6 false (by decide)) s

/-- A slot's park and save, with the cells its row holds back erased before them and written
after them, leaves the keys. -/
theorem acts_slotAnsi (cols : Nat) (grid : Array Vt.Row) (s : Vt.Saved) {save : List UInt8}
    (h : Acts id (charsetsAround s save)) : Acts id (slotAnsi cols grid s save) :=
  acts_id_streamPred.slotAnsi acts_parkAnsi acts_originOffAnsi
    (fun _ _ => acts_csiNum2 _ _ (by decide) (by decide)) (acts_csiNum 2 (by decide) (by decide))
    acts_heldAnsi cols grid s h

/-- The paint of the alternate screen a session keeps shows that screen and then the main one:
`?47h` and `?47l` around stages that leave the keys. -/
theorem acts_keptAnsi (v : Vt.Vt) : Acts (fun k => { k with onAlt := false }) (keptAnsi v) := by
  unfold keptAnsi
  exact
    (((((acts_show47.append (acts_csiNum 0 (by decide) (by decide))).append acts_cleanAnsi).append
                  (acts_gridAnsi _)).append
              (acts_slotAnsi _ _ _ (acts_charsetsAround _ (acts_escSeq 0x37 (by decide))))).append
          acts_hide47).congr
      fun _ => rfl

/-- What the screens' paint makes of the keys: on the alternate screen, the switch to it, then
the pop of its stack; on the main screen, the kept alternate screen's switches, which leave the
main screen shown. -/
def screensEffect (alt : Bool) (k : State) : State :=
  if alt then ({ k with onAlt := true } : State).onShown (Stack.pop 99)
  else { k with onAlt := false }

/-- The screens' paint leaves the screen it paints last shown. -/
theorem screensEffect_onAlt (alt : Bool) (k : State) : (screensEffect alt k).onAlt = alt := by
  cases alt <;> simp [screensEffect, State.onShown]

theorem acts_screensAnsi (v : Vt.Vt) : Acts (screensEffect (Vt.stick v).alt) (screensAnsi v) := by
  unfold screensAnsi
  refine ((acts_scrollbackAnsi v).append ?_).congr fun _ => rfl
  split
  next heq =>
    refine ((acts_keptAnsi v).append (acts_gridAnsi _)).congr fun k => ?_
    simp [screensEffect, Vt.stick, heq]
  next mainGrid ms
    heq =>
    have hs := acts_charsetsAround ms (acts_altScreen.append acts_pop)
    refine
      (((((acts_gridAnsi mainGrid).append (acts_parkAnsi _ _ _)).append hs).append
                (acts_originOffAnsi _)).append
            (acts_gridAnsi _)).congr
        fun k => ?_
    simp [screensEffect, Vt.stick, heq]

theorem acts_savedAnsi (v : Vt.Vt) : Acts id (savedAnsi v) :=
  acts_id_streamPred.savedAnsi
    (fun _ _ s => acts_slotAnsi _ _ _ (acts_charsetsAround s (acts_escSeq 0x37 (by decide)))) v

theorem acts_regionAnsi (v : Vt.Vt) : Acts id (regionAnsi v) :=
  acts_id_streamPred.regionAnsi (fun _ _ => acts_csiNum2 _ _ (by decide) (by decide)) v

theorem acts_tabsAnsi (v : Vt.Vt) : Acts id (tabsAnsi v) :=
  acts_id_streamPred.tabsAnsi (acts_csiNum 3 (by decide) (by decide))
    (fun n => acts_csiNum n (by decide) (by decide)) (acts_escSeq 0x48 (by decide)) v

theorem acts_charsetAnsi (v : Vt.Vt) : Acts id (charsetAnsi v) :=
  acts_id_streamPred.charsetAnsi (fun _ _ hi hx => acts_escCharset _ _ hi hx)
    (acts_text (by decide)) v

theorem acts_titleAnsi (v : Vt.Vt) : Acts id (titleAnsi v) := by
  unfold titleAnsi
  exact acts_osc2 _

theorem acts_irm (on : Bool) : Acts id (csiNum 4 (if on then 0x68 else 0x6C)) := by
  cases on <;> exact acts_csiNum 4 (by decide) (by decide)

theorem acts_modesAnsi (v : Vt.Vt) : Acts id (modesAnsi v) := by
  refine
    acts_id_streamPred.modesAnsi v
      (fun n on h => acts_modeSet n on (screenMode_some (by omega) (by omega) (by omega)))
      (fun h => acts_modeSet _ _ ?_) (acts_modeSet 6 _ (by decide)) (acts_escSeq 0x3D (by decide))
      (acts_escSeq 0x3E (by decide)) acts_irm (acts_shapeAnsi _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact screenMode_some (by omega) (by omega) (by omega)

theorem acts_cursorAnsi (v : Vt.Vt) : Acts id (cursorAnsi v) :=
  acts_id_streamPred.cursorAnsi (fun _ _ => acts_csiNum2 _ _ (by decide) (by decide)) v

theorem acts_pendingColAnsi (cols : Nat) (grid : Array Vt.Row) (cur : Vt.Cursor) (pen : Vt.Pen) :
    Acts id (pendingColAnsi cols grid cur pen) :=
  acts_id_streamPred.pendingColAnsi (fun n => acts_csiNum n (by decide) (by decide)) acts_penSgr
    acts_cellText (fun on => acts_modeSet 7 on (by decide)) cols grid cur pen

/-- What the DECRC of the slot that keeps a cursor outside the scroll region makes of the keys:
nothing for the slot of the screen shown, and else the session's screen shown after the other's. -/
def anchorEffect (v : Vt.Vt) (k : State) : State :=
  if Vt.Vt.anchors v.top v.bot v.cursor.y v.saved then k else { k with onAlt := v.altGrid.isSome }

theorem acts_anchorAnsi (v : Vt.Vt) : Acts (anchorEffect v) (anchorAnsi v) := by
  unfold anchorAnsi
  by_cases h : Vt.Vt.anchors v.top v.bot v.cursor.y v.saved = true
  · rw [ite_eq_left h]
    exact acts_decrc.congr fun k => by simp [anchorEffect, h]
  · rw [ite_eq_right h]
    cases hg : v.altGrid with
    | none =>
      exact
        ((acts_show47.append acts_decrc).append acts_hide47).congr fun k => by
          simp [anchorEffect, h, hg]
    | some p =>
      exact
        ((acts_hide47.append acts_decrc).append acts_show47).congr fun k => by
          simp [anchorEffect, h, hg]

theorem acts_outsideMove (v : Vt.Vt) : Acts id (outsideMove v) := by
  unfold outsideMove outsideFinish
  refine
    Acts.join (Acts.join (Acts.join ?_ (acts_csiNum _ (by decide) (by decide))) ?_)
      (acts_charsetAnsi v)
  · exact
      acts_id_streamPred.rowMoveAnsi (fun n => acts_csiNum n (by decide) (by decide))
        (fun n => acts_csiNum n (by decide) (by decide)) _ _
  · refine acts_id_streamPred.ite (fun _ => ?_) fun _ => acts_text (by decide)
    refine
      Acts.join
        (Acts.join (Acts.join ?_ (acts_pendingColAnsi _ _ _ _)) (acts_modeSet 7 _ (by decide)))
        (acts_irm _)
    refine Acts.join ?_ (acts_text (bs := [0x0F]) (by decide))
    refine Acts.join ?_ (acts_escCharset 0x29 0x42 (by decide) (by decide))
    refine Acts.join ?_ (acts_escCharset 0x28 0x42 (by decide) (by decide))
    exact (acts_modeSet 7 true (by decide)).join (acts_irm false)

/-- What a repaint's final stage makes of the keys: its DECRC's, for a cursor outside the scroll
region under origin mode (`outsideRegion`), and nothing otherwise. -/
def outsideEffect (v : Vt.Vt) (k : State) : State := if outsideRegion v then anchorEffect v k else k

theorem acts_outsideAnsi (v : Vt.Vt) : Acts (outsideEffect v) (outsideAnsi v) := by
  rw [outsideAnsi_eq]
  by_cases h : outsideRegion v = true
  · rw [ite_eq_left h]
    exact
      ((acts_anchorAnsi v).append ((acts_outsideMove v).join (acts_penSgr _))).congr fun k => by
        simp [outsideEffect, h]
  · rw [ite_eq_right h]
    exact Acts.nil.congr fun k => by simp [outsideEffect, h]

/-- The final stage leaves keys that show the session's screen. -/
theorem outsideEffect_of_onAlt (v : Vt.Vt) {k : State} (h : k.onAlt = v.altGrid.isSome) :
    outsideEffect v k = k := by
  unfold outsideEffect anchorEffect
  rw [← h]
  split <;> (try split) <;> rfl

theorem acts_cursorPendingAnsi (v : Vt.Vt) : Acts (outsideEffect v) (cursorPendingAnsi v) := by
  by_cases hout : outsideRegion v = true
  · rw [cursorPendingAnsi_of_outside hout]
    exact acts_outsideAnsi v
  refine Acts.congr (f := id) ?_ fun k => by simp [outsideEffect, hout]
  unfold cursorPendingAnsi
  refine acts_id_streamPred.ite (fun _ => ?_) fun _ => ?_
  rotate_left
  · rw [outsideAnsi_nil (by simpa using hout)]
    exact Acts.nil
  refine Acts.join ?_ (acts_penSgr _)
  refine Acts.join ?_ (acts_charsetAnsi _)
  refine Acts.join ?_ (acts_irm _)
  refine Acts.join ?_ (acts_modeSet 7 _ (by decide))
  refine Acts.join ?_ (acts_pendingAnsi _ _ _ _ _)
  refine Acts.join ?_ (acts_text (bs := [0x0F]) (by decide))
  refine Acts.join ?_ (acts_escCharset 0x29 0x42 (by decide) (by decide))
  refine Acts.join ?_ (acts_escCharset 0x28 0x42 (by decide) (by decide))
  exact (acts_modeSet 7 true (by decide)).join (acts_irm false)

theorem acts_syncBegin : Acts id syncBegin := by
  rw [show syncBegin = csiPriv 2026 0x68 by decide +kernel]
  exact acts_csiPriv 2026 (by decide) (by decide) (by decide)

theorem acts_syncEnd : Acts id syncEnd := by
  rw [show syncEnd = csiPriv 2026 0x6C by decide +kernel]
  exact acts_csiPriv 2026 (by decide) (by decide) (by decide)

/-! ## The lead and the whole repaint -/

/-- What a repaint's lead makes of the keys: the main screen shown, modifyOtherKeys at the
person's own and the main screen's stack empty. -/
def leadEffect (k : State) : State :=
  { k with
    onAlt := false, level := k.resource, main := Stack.pop 99 k.main }

/-- **A repaint's lead quiets the keys on the main screen**, which it shows. -/
theorem acts_lead : Acts leadEffect (lead.flatMap Write.bytes) := by
  have h := acts_writes (ws := lead) (by decide)
  refine h.congr fun k => ?_
  simp [lead, leadEffect, effect_mode, effect_esc, effect_reset, effect_pop, effect_mainScreen,
    effect_unlink, screenMode, State.onShown]

theorem acts_prologue (v : Vt.Vt) : Acts leadEffect (prologueAnsi v) := by
  unfold prologueAnsi
  refine
    ((((((acts_lead.append (acts_csiNum 4 (by decide) (by decide))).append
                            (acts_modeSet 6 false (by decide))).append
                        (acts_modeSet 7 true (by decide))).append
                    (acts_csiNum2 1 v.rows (by decide) (by decide))).append
                (acts_escCharset 0x28 0x42 (by decide) (by decide))).append
            (acts_escCharset 0x29 0x42 (by decide) (by decide))).append
        (acts_text (bs := [0x0F]) (by decide)) |>.congr
      fun _ => rfl

/-- What a repaint makes of the keys: its lead's, then, on the alternate screen, its switch's and
its pop's, and on the main screen the kept screen's switches, which leave it shown. -/
theorem acts_restore (v : Vt.Vt) :
    Acts (fun k => screensEffect (Vt.stick v).alt (leadEffect k)) (restore v) := by
  unfold restore restoreBody
  refine
    (((((((((((((acts_prologue v).append (acts_csiNum 0 (by decide) (by decide))).append
                                                  acts_cleanAnsi).append
                                              (acts_screensAnsi v)).append
                                          (acts_savedAnsi v)).append
                                      (acts_regionAnsi v)).append
                                  (acts_tabsAnsi v)).append
                              (acts_titleAnsi v)).append
                          (acts_modesAnsi v)).append
                      (acts_charsetAnsi v)).append
                  (acts_penSgr _)).append
              (acts_cursorAnsi v)).append
          (acts_cursorPendingAnsi v)).congr
      fun k => outsideEffect_of_onAlt v (screensEffect_onAlt (Vt.stick v).alt (leadEffect k))

theorem acts_synced (v : Vt.Vt) :
    Acts (fun k => screensEffect (Vt.stick v).alt (leadEffect k)) (synced v) :=
  ((acts_syncBegin.append (acts_restore v)).append acts_syncEnd).congr fun _ => rfl

/-- **A repaint leaves the keys legacy on the screen the session shows**, whatever keys the
terminal had, read from a boundary between sequences. -/
theorem synced_quiets (v : Vt.Vt) : QuietsOn (Vt.stick v).alt (synced v) := by
  intro k
  rw [(acts_synced v).after_eq k]
  cases (Vt.stick v).alt <;>
    simp [screensEffect, leadEffect, Legacy, State.stack, State.onShown, top_pop99]

end Terminal.Keys

namespace Terminal.Replay

open Terminal.Vt

/-- A terminal of one cell on its alternate screen. -/
def altCell : Vt := (Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x34, 0x39, 0x68]

/-- The first thirteen steps of a fresh cell's repaint reach its title's text. -/
theorem init_plan :
    planAfter next 4096 13 (start (Vt.init 1 1)) =
      { parts := [.text (Vt.init 1 1).title.toSlice, .bytes (afterTitle (Vt.init 1 1))],
        pending := [] } := by
  decide +kernel

/-- The first thirteen steps of `altCell`'s repaint reach its title's text. -/
theorem altCell_plan :
    planAfter next 4096 13 (start altCell) =
      { parts := [.text altCell.title.toSlice, .bytes (afterTitle altCell)], pending := [] } := by
  decide +kernel

end Terminal.Replay
