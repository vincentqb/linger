module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Unread
import all Terminal.Proofs.Vt.Blind
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Modes
import all Terminal.Proofs.Render.PendingAccumulator
import all Terminal.Proofs.Render.Shows
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Hidden
public import Terminal.CoreSpec.Classes

/-! # A repaint restores its terminal, read through its accessors

`Terminal.Proofs.Render.Shows` gives what a live receiver of a repaint holds; this module reads it
as `Terminal.Vt.Restores` states it and carries it through what clients are shown of later output.

What XTSAVE saved: the repaint saves and restores no mode of its receiver's (`synced_slots`), each
of its stages keeping the receiver's slots from a boundary (`Spared`), and neither does what
clients are shown of any output but a RIS, which empties them (`slots_visible`), whatever the
terminal it is shown of: a token shown as written or rewritten, the characters clients are shown
for a REP, and a restatement, made of modes' sets and resets (`spared_restated`).

Later output: a program's terminal fed any output, and a client bare alike fed what clients are
shown of it (`Stream.visible`), stay bare alike (`lockstep`), token by token as the scanner cuts
them: a token shown as written or rewritten (`written_bare`, `rewritten_bare`), REP, shown, for
each row it takes, as `Stream.repShown` writes the row's prints of the character it repeats
(`rep_bare`), a client that holds any character for REP too (`rep_carries`), a token restated
(`restates_bare`), and one withheld, owned or XTSAVE, shown as nothing (`saves_bare`,
`hidden_bare`). A restatement reads as its token does (`restated_calm`): XTRESTORE as the modes it
restores, from the slots the client holds (`restores_calm`), and an encodings' reset as the modes
it resets (`resets_calm`).

`synced_restores` assembles `Terminal.Vt.Restores` for the repaint of a terminal that re-arms
(`Terminal.Vt.Rearms`) as one synchronized update, and `restores` for the repaint streamed at any
positive budget. -/

namespace Terminal.Render

open Terminal.Vt

local macro "u8" : tactic =>
  `(tactic|
    ((try
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj,
              UInt8.reduceToNat, ne_eq, beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true,
              decide_eq_true_eq, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
              decide_eq_false_iff_not, Bool.not_eq_true, not_and, not_or] at *) <;>
        omega))

/-- A dispatch of any final byte but XTSAVE's keeps what XTSAVE saved, whatever the collector:
the dispatch reads no intermediate byte. -/
theorem slots_csiDispatch_ne (s : CsiState) {final : UInt8} (hf : final ≠ 0x73) :
    KeepsSlots (·.csiDispatch s final) := fun v =>
  (congrArg (fun x : Vt => x.slots)
        (show v.csiDispatch s final = v.csiDispatch { s with inter := 0 } final by
          unfold Vt.csiDispatch; rfl)).trans
    (slots_csiDispatch { s with inter := 0 } final (fun _ _ e => absurd e hf) rfl v)

/-! ## The repaint keeps what XTSAVE saved in its receiver -/

/-- From ground, `bs` returns to ground with nothing half-decoded and keeps what XTSAVE saved. -/
abbrev Spared (bs : Bytes) : Prop := Fixes (fun v : Vt => v.slots) bs

/-- What XTSAVE saved is blind to the parser state. -/
theorem psBlind_slots : PsBlind (fun v : Vt => v.slots) := fun _ _ _ => rfl

/-- Output that keeps what XTSAVE saved is closed under the repaint's combinators. -/
theorem Spared.streamPred : StreamPred Spared := Fixes.streamPred _

/-- A dispatch of a final byte but XTSAVE's keeps what XTSAVE saved (`slots_csiDispatch_ne`). -/
theorem slots_ne (w : Vt) (t : CsiState) {f : UInt8} (hf : f ≠ 0x73) :
    (w.csiDispatch t f).slots = w.slots := slots_csiDispatch_ne t hf w

/-- A control sequence of one parameter and a final byte but XTSAVE's keeps what XTSAVE saved, -/
theorem spared_csiNum (n : Nat) {f : UInt8} (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E) (hf : f ≠ 0x73) :
    Spared (csiNum n f) := fixes_csiNum psBlind_slots n f h1 h2 fun w t => slots_ne w t hf

/-- …so does one of two parameters, -/
theorem spared_csiNum2 (a b : Nat) {f : UInt8} (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E) (hf : f ≠ 0x73) :
    Spared (csiNum2 a b f) := fixes_csiNum2 psBlind_slots a b f h1 h2 fun w t => slots_ne w t hf

/-- …and one of a private parameter. -/
theorem spared_csiPriv (n : Nat) {f : UInt8} (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E) (hf : f ≠ 0x73) :
    Spared (csiPriv n f) := fixes_csiPriv psBlind_slots n f h1 h2 fun w t => slots_ne w t hf

/-- A DEC private mode's set or reset keeps what XTSAVE saved. -/
theorem spared_modeSet (n : Nat) (on : Bool) : Spared (modeSet n on) :=
  Spared.streamPred.modeSet
    (fun _ hf =>
      spared_csiPriv n (by rcases hf with rfl | rfl <;> decide)
        (by rcases hf with rfl | rfl <;> decide) (by rcases hf with rfl | rfl <;> decide))
    on

/-- The pop of kitty's keyboard flags, `CSI < 99 u`, keeps what XTSAVE saved. -/
theorem spared_pop : Spared Keys.pop.bytes :=
  Vt.Marked.fixes_marked _ (fun _ => rfl) (k := 0x3C) (final := 0x75) (by decide) (by decide) [99]
    (by decide) (by decide)

/-- The insert mode's set or reset keeps what XTSAVE saved. -/
theorem spared_irm (on : Bool) : Spared (csiNum 4 (if on then 0x68 else 0x6C)) :=
  Spared.streamPred.irm
    (fun _ hf =>
      spared_csiNum 4 (by rcases hf with rfl | rfl <;> decide)
        (by rcases hf with rfl | rfl <;> decide) (by rcases hf with rfl | rfl <;> decide))
    on

/-- An escape sequence the repaint writes keeps what XTSAVE saved. -/
theorem spared_escSeq (b : UInt8) (hb : b = 0x37 ∨ b = 0x3D ∨ b = 0x3E ∨ b = 0x5C ∨ b = 0x48) :
    Spared (escSeq b) := by
  intro v hg hu
  rw [show escSeq b = [0x1B] ++ [b] from rfl]
  rw [show ∀ (w : Vt), w.feed ([0x1B] ++ [b]) = (w.step 0x1B).step b from fun _ => rfl]
  rw [esc_step_eq hg hu, step_of_esc_quiet b rfl (by simpa using hu)]
  rcases hb with h | h | h | h | h <;> subst h <;> show _ ∧ _ ∧ _ <;>
    unfold Vt.stepEsc Vt.saveCursor <;>
    rw [fold_of_lt (by decide)] <;>
    dsimp only <;>
    exact ⟨rfl, by simpa using hu, rfl⟩

/-- A charset designation keeps what XTSAVE saved. -/
theorem spared_escCharset (i x : UInt8) (hi : i = 0x28 ∨ i = 0x29) (hlo : 0x30 ≤ x)
    (hhi : x ≤ 0x7E) : Spared (escCharset i x) := fun v hg hu => by
  rw [charset_feed_eq i x hi hlo hhi hg hu]
  split <;> exact ⟨hg, hu, rfl⟩

/-- A shift keeps what XTSAVE saved. -/
theorem spared_shift (on : Bool) : Spared [if on then 0x0E else 0x0F] := fun v hg hu => by
  rw [shift_feed_eq on hg hu]
  exact ⟨hg, hu, rfl⟩

/-- A pen replay keeps what XTSAVE saved. -/
theorem spared_penSgr (p : Pen) : Spared (penSgr p) :=
  fixes_penSgr psBlind_slots p fun w t => slots_ne w t (by decide)

/-- Printing a character keeps what XTSAVE saved. -/
theorem slots_print (w : Vt) (c : Char) : (w.print c).slots = w.slots := (bare_print c).keeps w

/-- A character the repaint writes as text keeps what XTSAVE saved, -/
theorem spared_utf8_safe (ch : Char) : Spared (utf8 (safeChar ch)) := by
  intro w hg hu
  obtain ⟨hg', hu'⟩ := utf8_feed_ground_need (safeChar ch) (safeChar_printable ch) hg hu
  exact
    ⟨hg', hu',
      proj_glyph_run slots_print (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ hg fun b hb =>
        (utf8_no_ctl _ (safeChar_ge ch).1 (safeChar_ge ch).2 b hb).1⟩

/-- …so do the marks it writes after it, -/
theorem spared_utf8s (cs : List Char) : Spared (utf8s cs) := by
  intro w hg hu
  obtain ⟨hg', hu'⟩ := utf8s_feed_ground_need cs hg hu
  exact
    ⟨hg', hu',
      proj_glyph_run slots_print (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ hg fun b hb =>
        (utf8s_no_ctl cs b hb).1⟩

/-- …and so does a cell's text. -/
theorem spared_cellText (c : Cell) : Spared (cellText c) :=
  Spared.streamPred.append (spared_utf8_safe (baseGlyph c.base)) (spared_utf8s c.marks)

/-- A line break keeps what XTSAVE saved, -/
theorem spared_crlf : Spared [0x0D, 0x0A] := by
  intro w hg hu
  rw [crlf_feed hg hu]
  refine
    ⟨by
      rw [ps_lineFeed]; exact hg, by
      rw [un_lineFeed]; exact hu, ?_⟩
  exact (bare_lineFeed.keeps _).trans (bare_carriageReturn.keeps _)

/-- …and so do line breaks. -/
theorem spared_crlfs : ∀ n : Nat, Spared (List.replicate n crlfB).flatten
  | 0 => Spared.streamPred.nil
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons]
    exact Spared.streamPred.append spared_crlf (spared_crlfs n)

/-- The cursor's return home keeps what XTSAVE saved. -/
theorem spared_home : Spared (csiB ++ [0x48]) := by
  have h :=
    fixes_csi_seq psBlind_slots [] 0x48 ParamBytes.nil (by decide) (by decide) fun w t =>
      slots_ne w t (by decide)
  rwa [List.append_nil] at h

/-- The clean slate, `CUP 9999;9999`, `ED 1` and `CUP`, keeps what XTSAVE saved. -/
theorem spared_cleanAnsi : Spared cleanAnsi := by
  unfold cleanAnsi csiPlain
  exact
    Spared.streamPred.append3 (spared_csiNum2 9999 9999 (by decide) (by decide) (by decide))
      (spared_csiNum 1 (by decide) (by decide) (by decide)) spared_home

/-- A grid's paint keeps what XTSAVE saved. -/
theorem spared_gridAnsi (g : Array Row) : Spared (gridAnsi g) :=
  Spared.streamPred.gridAnsi (spared_csiNum 0 (by decide) (by decide) (by decide)) spared_home
    spared_crlf
    (fun row p =>
      Spared.streamPred.rowPaint spared_penSgr spared_utf8_safe spared_utf8s
        (fun n => spared_csiNum n (by decide) (by decide) (by decide)) row p)
    g

/-- The paint of a history push keeps what XTSAVE saved. -/
theorem spared_historyPaint (ls : List (Row × End)) :
    Spared (csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint ls {})) :=
  Spared.streamPred.historyPaint (spared_csiNum 0 (by decide) (by decide) (by decide)) spared_home
    spared_crlf
    (fun row p =>
      Spared.streamPred.rowPaint spared_penSgr spared_utf8_safe spared_utf8s
        (fun n => spared_csiNum n (by decide) (by decide) (by decide)) row p)
    ls

/-- The title's replay keeps what XTSAVE saved. -/
theorem spared_titleAnsi (v : Vt) : Spared (titleAnsi v) := by
  unfold titleAnsi
  exact fixes_osc psBlind_slots _ fun w acc => (bare_oscFinish acc).keeps w

/-- The charsets' replay keeps what XTSAVE saved. -/
theorem spared_charsetAnsi (v : Vt) : Spared (charsetAnsi v) :=
  Spared.streamPred.charsetAnsi
    (fun _ _ hi hx =>
      spared_escCharset _ _ hi (by rcases hx with h | h <;> subst h <;> decide)
        (by rcases hx with h | h <;> subst h <;> decide))
    (spared_shift true) v

/-- A cursor position keeps what XTSAVE saved. -/
theorem spared_cup (a b : Nat) : Spared (csiNum2 a b 0x48) :=
  spared_csiNum2 a b (by decide) (by decide) (by decide)

/-- The modes' replay keeps what XTSAVE saved: it sets modes and saves none. -/
theorem spared_modesAnsi (v : Vt) : Spared (modesAnsi v) :=
  Spared.streamPred.modesAnsi v (fun n on _ => spared_modeSet n on) (fun _ => spared_modeSet _ _)
    (spared_modeSet 6 _) (spared_escSeq 0x3D (by decide)) (spared_escSeq 0x3E (by decide))
    spared_irm (fixes_shapeAnsi (fun _ _ _ => rfl) _)

/-- A deferred wrap's stage keeps what XTSAVE saved. -/
theorem spared_pendingAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (row : Nat) (pen : Pen) :
    Spared (pendingAnsi cols grid cur row pen) :=
  Spared.streamPred.pendingAnsi spared_cup spared_penSgr spared_cellText (spared_modeSet 7) cols
    grid cur row pen

/-- A parked cursor's stage keeps what XTSAVE saved. -/
theorem spared_parkAnsi (cols : Nat) (grid : Array Row) (s : Saved) :
    Spared (parkAnsi cols grid s) :=
  Spared.streamPred.parkAnsi (spared_modeSet 6 true) spared_penSgr spared_cup spared_pendingAnsi
    cols grid s

/-- Charsets around a stage that keeps what XTSAVE saved keep it too. -/
theorem spared_charsetsAround (s : Saved) {save : Bytes} (hsave : Spared save) :
    Spared (charsetsAround s save) :=
  Spared.streamPred.charsetsAround
    (fun _ _ hi hx =>
      spared_escCharset _ _ hi (by rcases hx with h | h <;> subst h <;> decide)
        (by rcases hx with h | h <;> subst h <;> decide))
    (spared_shift true) (spared_shift false) s hsave

/-- Origin mode's reset around a saved cursor keeps what XTSAVE saved. -/
theorem spared_originOffAnsi (s : Saved) : Spared (originOffAnsi s) :=
  Spared.streamPred.originOffAnsi (spared_modeSet 6 false) s

/-- A slot's park and save keeps what XTSAVE saved when the save does. -/
theorem spared_slotAnsi (cols : Nat) (grid : Array Row) (s : Saved) {save : Bytes}
    (hsave : Spared save) : Spared (slotAnsi cols grid s save) :=
  Spared.streamPred.slotAnsi spared_parkAnsi spared_originOffAnsi spared_cup
    (spared_csiNum 2 (by decide) (by decide) (by decide))
    (fun row pen =>
      Spared.streamPred.heldAnsi (fun n => spared_csiNum n (by decide) (by decide) (by decide))
        spared_penSgr spared_cellText row pen)
    cols grid s (spared_charsetsAround s hsave)

/-- The DECSC slot's replay keeps what XTSAVE saved. -/
theorem spared_savedAnsi (v : Vt) : Spared (savedAnsi v) :=
  Spared.streamPred.savedAnsi
    (fun cols grid s => spared_slotAnsi cols grid s (spared_escSeq 0x37 (by decide))) v

/-- The kept alternate screen's stage keeps what XTSAVE saved. -/
theorem spared_keptAnsi (v : Vt) : Spared (keptAnsi v) :=
  Spared.streamPred.keptAnsi
    (fun _ hf =>
      spared_csiPriv 47 (by rcases hf with rfl | rfl <;> decide)
        (by rcases hf with rfl | rfl <;> decide) (by rcases hf with rfl | rfl <;> decide))
    (spared_csiNum 0 (by decide) (by decide) (by decide)) spared_cleanAnsi spared_gridAnsi
    (fun cols grid s => spared_slotAnsi cols grid s (spared_escSeq 0x37 (by decide))) v

/-- The screens' paint keeps what XTSAVE saved. -/
theorem spared_screensAnsi (v : Vt) : Spared (screensAnsi v) := by
  unfold screensAnsi scrollbackAnsi
  refine Spared.streamPred.append ?_ ?_
  · refine Spared.streamPred.append ?_ (spared_modeSet 7 true)
    refine Spared.streamPred.append ?_ (spared_modeSet 6 false)
    refine Spared.streamPred.append ?_ (spared_csiNum 4 (by decide) (by decide) (by decide))
    refine Spared.streamPred.ite (fun _ => Spared.streamPred.nil) fun _ => ?_
    exact
      Spared.streamPred.append3 (spared_csiNum 3 (by decide) (by decide) (by decide))
        (spared_historyPaint _) (spared_crlfs _)
  · split
    · exact Spared.streamPred.append (spared_keptAnsi v) (spared_gridAnsi _)
    · exact
        Spared.streamPred.append
          (Spared.streamPred.append4 (spared_gridAnsi _) (spared_parkAnsi _ _ _)
            (spared_charsetsAround _
              (Spared.streamPred.append (spared_csiPriv 1049 (by decide) (by decide) (by decide))
                spared_pop))
            (spared_originOffAnsi _))
          (spared_gridAnsi _)

/-- DECRC keeps what XTSAVE saved. -/
theorem spared_decrc : Spared (escSeq 0x38) := fun v hg hu => by
  rw [decrc_feed_eq v hg hu]
  exact ⟨hg, hu, rfl⟩

/-- The deferred wrap's re-arm on the cursor's row keeps what XTSAVE saved. -/
theorem spared_pendingColAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (pen : Pen) :
    Spared (pendingColAnsi cols grid cur pen) :=
  Spared.streamPred.pendingColAnsi (fun n => spared_csiNum n (by decide) (by decide) (by decide))
    spared_penSgr spared_cellText (spared_modeSet 7) cols grid cur pen

/-- A cursor outside the scroll region, brought back from its slot, keeps what XTSAVE saved. -/
theorem spared_outsideAnsi (v : Vt) : Spared (outsideAnsi v) :=
  Spared.streamPred.outsideAnsi spared_decrc
    (fun _ hf =>
      spared_csiPriv 47 (by rcases hf with rfl | rfl <;> decide)
        (by rcases hf with rfl | rfl <;> decide) (by rcases hf with rfl | rfl <;> decide))
    (fun n => spared_csiNum n (by decide) (by decide) (by decide))
    (fun n => spared_csiNum n (by decide) (by decide) (by decide))
    (fun n => spared_csiNum n (by decide) (by decide) (by decide)) (spared_modeSet 7)
    (fun _ hf =>
      spared_csiNum 4 (by rcases hf with rfl | rfl <;> decide)
        (by rcases hf with rfl | rfl <;> decide) (by rcases hf with rfl | rfl <;> decide))
    (fun _ _ hi hx =>
      spared_escCharset _ _ hi (by rcases hx with h | h <;> subst h <;> decide)
        (by rcases hx with h | h <;> subst h <;> decide))
    (spared_shift true) (spared_shift false) spared_penSgr spared_pendingColAnsi v

/-- The cursor's deferred wrap keeps what XTSAVE saved. -/
theorem spared_cursorPendingAnsi (v : Vt) : Spared (cursorPendingAnsi v) := by
  unfold cursorPendingAnsi
  split
  · refine Spared.streamPred.append ?_ (spared_penSgr _)
    refine Spared.streamPred.append ?_ (spared_charsetAnsi _)
    refine Spared.streamPred.append ?_ (spared_irm _)
    refine Spared.streamPred.append ?_ (spared_modeSet 7 _)
    refine Spared.streamPred.append ?_ (spared_pendingAnsi _ _ _ _ _)
    refine Spared.streamPred.append ?_ (spared_shift false)
    refine
      Spared.streamPred.append ?_ (spared_escCharset 0x29 0x42 (by decide) (by decide) (by decide))
    refine
      Spared.streamPred.append ?_ (spared_escCharset 0x28 0x42 (by decide) (by decide) (by decide))
    exact Spared.streamPred.append (spared_modeSet 7 true) (spared_irm false)
  · exact spared_outsideAnsi v

/-- The repaint is its lead, which grounds any receiver, then what follows it. -/
theorem restore_lead (v : Vt) :
    restore v =
      lead.flatMap Write.bytes ++
        (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true ++ csiNum2 1 v.rows 0x72 ++
          escCharset 0x28 0x42 ++
          escCharset 0x29 0x42 ++
          [0x0F] ++
          csiNum 0 0x6D ++
          cleanAnsi ++
          screensAnsi v ++
          savedAnsi v ++
          regionAnsi v ++
          tabsAnsi v ++
          titleAnsi v ++
          modesAnsi v ++
          charsetAnsi v ++
          penSgr v.pen ++
          cursorAnsi v ++
          cursorPendingAnsi v) := by
  simp only [restore, restoreBody, prologueAnsi, List.append_assoc]

/-- The bytes of the writes between a repaint's lead and its history lines. -/
theorem historyHead_bytes (rows : Nat) :
    (historyHead rows).flatMap Write.bytes =
      csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true ++ csiNum2 1 rows 0x72 ++
        escCharset 0x28 0x42 ++
        escCharset 0x29 0x42 ++
        [0x0F] ++
        csiNum 0 0x6D ++
        cleanAnsi ++
        csiNum 3 0x4A ++
        (csiNum 0 0x6D ++ (csiB ++ [0x48])) := by
  simp [historyHead, Write.bytes, Ref.params, Conform.dec_eq_digits, csiNum, csiNum2, csiPriv,
    modeSet, escCharset, escB, cleanAnsi, csiPlain, csiB]

/-- A repaint of a terminal whose history it replays starts with its lead, the writes of its
history head and its history lines. -/
theorem synced_history (v : Vt) (retained : (sbRows v).isEmpty = false) :
    syncBegin ++ lead.flatMap Write.bytes ++ (historyHead v.rowCount).flatMap Write.bytes ++
        historyLines rowPaint (sbLines v) {} <+:
      synced v := by
  rw [synced, restore_lead, historyHead_bytes, show v.rowCount = v.rows from rfl]
  unfold screensAnsi scrollbackAnsi
  rw [retained]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
  generalize historyLines rowPaint (sbLines v) {} = H
  simp only [List.prefix_append_right_inj]
  exact List.prefix_append _ _

/-- Everything the repaint writes after its lead keeps what XTSAVE saved. -/
theorem spared_after_lead (v : Vt) :
    Spared
      (csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true ++ csiNum2 1 v.rows 0x72 ++
        escCharset 0x28 0x42 ++
        escCharset 0x29 0x42 ++
        [0x0F] ++
        csiNum 0 0x6D ++
        cleanAnsi ++
        screensAnsi v ++
        savedAnsi v ++
        regionAnsi v ++
        tabsAnsi v ++
        titleAnsi v ++
        modesAnsi v ++
        charsetAnsi v ++
        penSgr v.pen ++
        cursorAnsi v ++
        cursorPendingAnsi v) := by
  refine Spared.streamPred.append ?_ (spared_cursorPendingAnsi v)
  refine Spared.streamPred.append ?_ (Spared.streamPred.cursorAnsi spared_cup v)
  refine Spared.streamPred.append ?_ (spared_penSgr _)
  refine Spared.streamPred.append ?_ (spared_charsetAnsi v)
  refine Spared.streamPred.append ?_ (spared_modesAnsi v)
  refine Spared.streamPred.append ?_ (spared_titleAnsi v)
  refine
    Spared.streamPred.append ?_
      (Spared.streamPred.tabsAnsi (spared_csiNum 3 (by decide) (by decide) (by decide))
        (fun n => spared_csiNum n (by decide) (by decide) (by decide))
        (spared_escSeq 0x48 (by decide)) v)
  refine
    Spared.streamPred.append ?_
      (Spared.streamPred.regionAnsi
        (fun a b => spared_csiNum2 a b (by decide) (by decide) (by decide)) v)
  refine Spared.streamPred.append ?_ (spared_savedAnsi v)
  refine Spared.streamPred.append ?_ (spared_screensAnsi v)
  refine Spared.streamPred.append ?_ spared_cleanAnsi
  refine Spared.streamPred.append ?_ (spared_csiNum 0 (by decide) (by decide) (by decide))
  refine Spared.streamPred.append ?_ (spared_shift false)
  refine
    Spared.streamPred.append ?_ (spared_escCharset 0x29 0x42 (by decide) (by decide) (by decide))
  refine
    Spared.streamPred.append ?_ (spared_escCharset 0x28 0x42 (by decide) (by decide) (by decide))
  refine Spared.streamPred.append ?_ (spared_csiNum2 1 _ (by decide) (by decide) (by decide))
  refine Spared.streamPred.append ?_ (spared_modeSet 7 true)
  exact
    Spared.streamPred.append (spared_csiNum 4 (by decide) (by decide) (by decide))
      (spared_modeSet 6 false)

/-- **The repaint keeps what XTSAVE saved in any receiver**: it saves no mode itself. -/
theorem restore_slots_any (v w : Vt) : (w.feed (restore v)).slots = w.slots := by
  rw [restore_lead, feed_append]
  obtain ⟨hg, hu⟩ := lead_grounds w
  exact
    (spared_after_lead v _ hg hu).2.2.trans
      (slots_feed (lead.flatMap Write.bytes) w (sparesFeed_of_fold (by decide +kernel)))

/-- Setting the modes keeps what XTSAVE saved. -/
theorem slots_modes (u : Vt) (m : Modes) : ({ u with modes := m } : Vt).slots = u.slots := rfl

/-- …and so does the repaint as one synchronized update. -/
theorem synced_slots (v w : Vt) : (w.feed (synced v)).slots = w.slots := by
  rw [feed_synced, slots_modes, restore_slots_any]
  exact slots_feed syncBegin w (sparesFeed_of_fold (by decide))

/-- Two terminals bare alike stay so under what reads nothing `bare` blanks. -/
theorem Bare.congr {f : Vt → Vt} (hf : Bare f) {x y : Vt} (h : bare x = bare y) :
    bare (f x) = bare (f y) := by rw [(hf x).1, (hf y).1, h]

/-- …and so they do under what reads nothing `bare` blanks, whatever it makes of what XTSAVE
saved. -/
theorem BareAlike.congr {f : Vt → Vt} (hf : BareAlike f) {x y : Vt} (h : bare x = bare y) :
    bare (f x) = bare (f y) := by rw [hf x, hf y, h]

/-- A control sequence the terminal acts on with no intermediate byte that is REP, with no private
marker, or XTRESTORE or XTSAVE, with `?`, is neither shown as written nor rewritten. -/
theorem csiVerdict_untame {body : Bytes} {f : UInt8} (hi : (Stream.Csi.read body).inters = [])
    (hf :
      (f = 0x62 ∧ (Stream.Csi.read body).marker = none) ∨
        ((f = 0x72 ∨ f = 0x73) ∧ (Stream.Csi.read body).marker = some 0x3F)) :
    (Stream.csiVerdict body f).written = false ∧ ∀ b, Stream.csiVerdict body f ≠ .rewrites b := by
  unfold Stream.csiVerdict
  dsimp only
  generalize Stream.Csi.read body = c at hi hf ⊢
  split
  · exact ⟨rfl, fun _ h => nomatch h⟩
  rcases hf with ⟨rfl, hm⟩ | ⟨hf, hm⟩
  · simp [hm, hi, Stream.plainVerdict, Stream.Verdict.written]
  · rcases hf with rfl | rfl <;> simp [hm, hi, Stream.decVerdict, Stream.Verdict.written]

/-- A control sequence shown as written or rewritten is tame as the terminal collects it. -/
theorem tame_of_verdict {body : Bytes} {f : UInt8}
    (h : (Stream.csiVerdict body f).written = true ∨ ∃ b, Stream.csiVerdict body f = .rewrites b) :
    Tame (Mediation.toVt (body.foldl Stream.Csi.Collect.step {})) f := by
  intro _ hi
  have hk := Mediation.kept_fold body Mediation.kept_init
  have hm : (Stream.Csi.read body).marker = (body.foldl Stream.Csi.Collect.step {}).marker :=
    Mediation.close_marker _
  have hin : (Stream.Csi.read body).inters = [] := by
    have e := Mediation.interOf_zero hk.2
    rw [show Mediation.interOf (body.foldl Stream.Csi.Collect.step {}).inters = 0 from hi] at e
    exact (Mediation.close_inters _).trans (List.isEmpty_iff.mp e.symm)
  have absurd' :
    (Stream.csiVerdict body f).written = false ∧ (∀ b, Stream.csiVerdict body f ≠ .rewrites b) →
      False :=
    fun ⟨hw, hr⟩ => by
    rcases h with h | ⟨b, h⟩
    · rw [hw] at h
      cases h
    · exact hr b h
  refine
    ⟨fun hf hp => absurd' (csiVerdict_untame (f := f) hin (.inl ⟨hf, ?_⟩)), fun hf hp =>
      absurd' (csiVerdict_untame (f := f) hin (.inr ⟨hf, ?_⟩))⟩
  · rw [hm]
    exact Hidden.getD_none hk.1 hp
  · rw [hm]
    revert hp
    show (body.foldl Stream.Csi.Collect.step {}).marker.getD 0 = 0x3F → _
    cases (body.foldl Stream.Csi.Collect.step {}).marker with
    | none =>
      intro e; cases e
    | some m =>
      intro e; simp only [Option.getD_some] at e; rw [e]

/-- `ESC [`, bytes from space to `?` and a final byte the collector they leave dispatches tamely
is tame output from any terminal. -/
theorem tameFeed_csi (v : Vt) {body : Bytes} (hbody : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) {f : UInt8}
    (hf : f < 0xA0) (h : Tame (Mediation.toVt (body.foldl Stream.Csi.Collect.step {})) f) :
    TameFeed v ([0x1B, 0x5B] ++ body ++ [f]) := by
  rw [tameFeed_append]
  refine ⟨tameFeed_of_fold fun b hb => ?_, ?_⟩
  · rcases List.mem_append.mp hb with hb | hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> decide
    · have hb' := hbody b hb
      rw [fold_of_lt (by u8)]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> u8
  · rw [show ([0x1B, 0x5B] : Bytes) = [Mediation.ESC, 0x5B] from rfl,
      Mediation.feed_body_toVt v body hbody]
    refine ⟨⟨fun s hs => ?_, fun he => ?_⟩, trivial⟩
    · rw [resume_of (fun p e => by cases e)] at hs
      cases hs
      rw [fold_of_lt hf]
      exact h
    · rw [resume_of (fun p e => by cases e)] at he
      cases he

/-- A long control sequence rewritten is tame as the terminal collects it. -/
theorem tame_of_long {body : Bytes} {f : UInt8}
    (h : ∃ b, Stream.longVerdict (Stream.Csi.read body) f = .rewrites b) :
    Tame (Mediation.toVt (body.foldl Stream.Csi.Collect.step {})) f := by
  intro _ hi
  have hk := Mediation.kept_fold body Mediation.kept_init
  have hm : (Stream.Csi.read body).marker = (body.foldl Stream.Csi.Collect.step {}).marker :=
    Mediation.close_marker _
  have hin : (Stream.Csi.read body).inters = [] := by
    have e := Mediation.interOf_zero hk.2
    rw [show Mediation.interOf (body.foldl Stream.Csi.Collect.step {}).inters = 0 from hi] at e
    exact (Mediation.close_inters _).trans (List.isEmpty_iff.mp e.symm)
  obtain ⟨s1, s2, -⟩ := Mediation.read_spelling body
  have absurd' :
    ((f = 0x62 ∧ (Stream.Csi.read body).marker = none) ∨
        ((f = 0x72 ∨ f = 0x73) ∧ (Stream.Csi.read body).marker = some 0x3F)) →
      False := by
    intro hf
    obtain ⟨b, hb⟩ := h
    have hu :=
      csiVerdict_untame (body := (Stream.Csi.read body).spelling) (f := f) (s2.trans hin)
        (by
          rw [s1]; exact hf)
    unfold Stream.longVerdict at hb
    split at hb
    · cases hb
    rw [hu.1] at hb
    exact hu.2 b hb
  refine ⟨fun hf hp => absurd' (.inl ⟨hf, ?_⟩), fun hf hp => absurd' (.inr ⟨hf, ?_⟩)⟩
  · rw [hm]
    exact Hidden.getD_none hk.1 hp
  · rw [hm]
    revert hp
    show (body.foldl Stream.Csi.Collect.step {}).marker.getD 0 = 0x3F → _
    cases (body.foldl Stream.Csi.Collect.step {}).marker with
    | none =>
      intro e; cases e
    | some m =>
      intro e; simp only [Option.getD_some] at e; rw [e]

/-- Two terminals bare alike are between sequences and characters alike. -/
theorem boundary_of_bare {x y : Vt} (h : bare x = bare y) (hb : x.atBoundary = true) :
    y.atBoundary = true := (congrArg Vt.atBoundary h).symm.trans hb

/-- Two terminals bare alike are as wide, -/
theorem bare_cols {x y : Vt} (h : bare x = bare y) : x.cols = y.cols :=
  (congrArg VtRec.cols h : (bare x).cols = (bare y).cols)

/-- …as tall, -/
theorem bare_rows {x y : Vt} (h : bare x = bare y) : x.rows = y.rows :=
  (congrArg VtRec.rows h : (bare x).rows = (bare y).rows)

/-- …and hold the same partial character. -/
theorem bare_u8acc {x y : Vt} (h : bare x = bare y) : x.u8acc = y.u8acc :=
  (congrArg VtRec.u8acc h : (bare x).u8acc = (bare y).u8acc)

/-- Two terminals bare alike, the first between sequences and characters, stay so under a printable
ASCII character, -/
theorem written_text {x y : Vt} (hb : x.atBoundary = true) (h : bare x = bare y) (c : Char)
    (ok : (Stream.Token.text c).Ok) :
    bare (x.feed (Stream.Token.text c).bytes) = bare (y.feed (Stream.Token.text c).bytes) := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  obtain ⟨hg', hu'⟩ := Conform.boundary (boundary_of_bare h hb)
  obtain ⟨h1, h2⟩ := ok
  have hb' : (UInt8.ofNat c.toNat).toNat = c.toNat := by
    simp [UInt8.toNat_ofNat']; omega
  have q1 : 0x20 ≤ UInt8.ofNat c.toNat := by
    simp [UInt8.le_iff_toNat_le, hb']; omega
  have q2 : UInt8.ofNat c.toNat < 0x7F := by
    simp [UInt8.lt_iff_toNat_lt, hb']; omega
  rw [Stream.Token.bytes, Conform.print_feed _ q1 q2 hg hu, Conform.print_feed _ q1 q2 hg' hu']
  exact Bare.congr (bare_acceptChar _) h

/-- …under a C0 control the mediator shows as written, -/
theorem written_control {x y : Vt} (hb : x.atBoundary = true) (h : bare x = bare y) (b : UInt8)
    (ok : (Stream.Token.control b).Ok) (hw : (Stream.Token.control b).unowned.written = true) :
    bare (x.feed (Stream.Token.control b).bytes) =
      bare (y.feed (Stream.Token.control b).bytes) := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  obtain ⟨hg', hu'⟩ := Conform.boundary (boundary_of_bare h hb)
  rcases ok with ⟨h1, h2⟩ | rfl
  · rw [Stream.Token.bytes, Conform.ctl_feed b h1 h2 hg hu, Conform.ctl_feed b h1 h2 hg' hu']
    exact Bare.congr ((bare_ctl b).set_last none) h
  · cases hw

/-- …under a control sequence shown as written or rewritten, -/
theorem written_csi {x y : Vt} (h : bare x = bare y) (m : Option UInt8) (ps : List Nat) (f : UInt8)
    (ok : (Stream.Token.csi m ps f).Ok)
    (hw :
      (Stream.csiVerdict (m.toList ++ Ref.params ps) f).written = true ∨
        ∃ b, Stream.csiVerdict (m.toList ++ Ref.params ps) f = .rewrites b) :
    bare (x.feed (Stream.Token.csi m ps f).bytes) =
      bare (y.feed (Stream.Token.csi m ps f).bytes) := by
  obtain ⟨hm, -, -, -, h2⟩ := ok
  have hbody := Hidden.refParams_bytes hm ps
  have e :
    (Stream.Token.csi m ps f).bytes = [0x1B, 0x5B] ++ (m.toList ++ Ref.params ps) ++ [f] := by
    simp [Stream.Token.bytes]
  rw [e]
  exact
    bare_feed _ h
      (tameFeed_csi x (fun b hb => ⟨UInt8.le_trans (by decide) (hbody b hb).1, (hbody b hb).2⟩)
        (by u8) (tame_of_verdict hw))

/-- …under an OSC string, -/
theorem written_osc {x y : Vt} (hb : x.atBoundary = true) (h : bare x = bare y) (pl : Bytes)
    (st : Bool) (ok : (Stream.Token.osc pl st).Ok) :
    bare (x.feed (Stream.Token.osc pl st).bytes) =
      bare (y.feed (Stream.Token.osc pl st).bytes) := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  obtain ⟨hg', hu'⟩ := Conform.boundary (boundary_of_bare h hb)
  rw [Conform.osc_token_feed hg hu pl st ok, Conform.osc_token_feed hg' hu' pl st ok]
  exact Bare.congr (((bare_setPstate _).comp (bare_oscFinish _)).set_last none) h

/-- …under a DCS, SOS, PM or APC string, -/
theorem written_str {x y : Vt} (hb : x.atBoundary = true) (h : bare x = bare y) (i : UInt8)
    (d : Bytes) (ok : (Stream.Token.str i d).Ok) :
    bare (x.feed (Stream.Token.str i d).bytes) = bare (y.feed (Stream.Token.str i d).bytes) := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  obtain ⟨hg', hu'⟩ := Conform.boundary (boundary_of_bare h hb)
  obtain ⟨hi, hd⟩ := ok
  have hs :
    ∀ {w : Vt},
      w.pstate = .ground →
        w.u8need = 0 → ∃ sos, w.feed [0x1B, i] = { w with pstate := .str sos false } := by
    intro w hg hu
    rw [Conform.esc_feed i hg hu]
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨s1, e1⟩ := hs hg hu
  obtain ⟨s2, e2⟩ := hs hg' hu'
  rw [Stream.Token.bytes, Conform.str_feed [0x1B, i] d hg hu hd e1,
    Conform.str_feed [0x1B, i] d hg' hu' hd e2]
  exact Bare.congr (fun _ => ⟨rfl, rfl⟩) h

/-- …under an escape sequence, -/
theorem written_esc {x y : Vt} (hb : x.atBoundary = true) (h : bare x = bare y) (f : UInt8) :
    bare (x.feed (Stream.Token.esc f).bytes) = bare (y.feed (Stream.Token.esc f).bytes) := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  obtain ⟨hg', hu'⟩ := Conform.boundary (boundary_of_bare h hb)
  rw [Stream.Token.bytes, Conform.esc_feed f hg hu, Conform.esc_feed f hg' hu', bare_settle false,
    bare_settle false]
  exact BareAlike.congr (Bare.then (bare_setPstate _) (bareAlike_stepEsc f)) h

/-- …under a control sequence the scanner kept as bytes, -/
theorem written_seq {x y : Vt} (h : bare x = bare y) (ps is : Bytes) (f : UInt8)
    (ok : (Stream.Token.seq ps is f).Ok)
    (hw :
      (Stream.csiVerdict (ps ++ is) f).written = true ∨
        (∃ b, Stream.csiVerdict (ps ++ is) f = .rewrites b) ∨
        ∃ b, Stream.longVerdict (Stream.Csi.read (ps ++ is)) f = .rewrites b) :
    bare (x.feed (Stream.Token.seq ps is f).bytes) =
      bare (y.feed (Stream.Token.seq ps is f).bytes) := by
  obtain ⟨hps, -, his, -, h2⟩ := ok
  have hbody : ∀ b ∈ ps ++ is, 0x20 ≤ b ∧ b ≤ 0x3F := fun b hb => by
    rcases List.mem_append.mp hb with hb | hb
    · exact ⟨UInt8.le_trans (by decide) (hps b hb).1, (hps b hb).2⟩
    · exact his b hb
  have ht : Tame (Mediation.toVt ((ps ++ is).foldl Stream.Csi.Collect.step {})) f := by
    rcases hw with hw | hw | hw
    · exact tame_of_verdict (.inl hw)
    · exact tame_of_verdict (.inr hw)
    · exact tame_of_long hw
  rw [Mediation.seq_bytes]
  exact bare_feed _ h (tameFeed_csi x hbody (by u8) ht)

/-- …under a G0 designation, -/
theorem written_g0 {x y : Vt} (hb : x.atBoundary = true) (h : bare x = bare y) {fb : UInt8}
    (hf1 : 0x30 ≤ fb) (hf2 : fb ≤ 0x7E) :
    bare (x.feed [0x1B, 0x28, fb]) = bare (y.feed [0x1B, 0x28, fb]) := by
  rw [Hidden.g0_feed hb hf1 hf2, Hidden.g0_feed (boundary_of_bare h hb) hf1 hf2]
  exact
    Bare.congr (f := fun v : Vt =>
      { v with
        g0Line := fb == 0x30, last := none })
      (fun _ => ⟨rfl, rfl⟩) h

/-- …under a G1 designation, -/
theorem written_g1 {x y : Vt} (hb : x.atBoundary = true) (h : bare x = bare y) {fb : UInt8}
    (hf1 : 0x30 ≤ fb) (hf2 : fb ≤ 0x7E) :
    bare (x.feed [0x1B, 0x29, fb]) = bare (y.feed [0x1B, 0x29, fb]) := by
  rw [Hidden.g1_feed hb hf1 hf2, Hidden.g1_feed (boundary_of_bare h hb) hf1 hf2]
  exact
    Bare.congr (f := fun v : Vt =>
      { v with
        g1Line := fb == 0x30, last := none })
      (fun _ => ⟨rfl, rfl⟩) h

/-- …and under a character from U+00A0. -/
theorem written_char {x y : Vt} (hb : x.atBoundary = true) (h : bare x = bare y) (c : Char)
    (ok : (Stream.Token.char c).Ok) (hc : ¬c.toNat < 0xA0) :
    bare (x.feed (Stream.Token.char c).bytes) = bare (y.feed (Stream.Token.char c).bytes) := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  obtain ⟨hg', hu'⟩ := Conform.boundary (boundary_of_bare h hb)
  rw [Stream.Token.bytes, (Mediation.char_at hg hu c ok).2, (Mediation.char_at hg' hu' c ok).2,
    ite_eq_right hc, ite_eq_right hc]
  exact
    Bare.congr
      ((show
            Bare
              (fun v : Vt =>
                { v with
                  u8need := 0, u8acc := 0 })
            from fun _ => ⟨rfl, rfl⟩).comp
        (bare_print c))
      h

/-- A verdict lowered from a C1 control is never shown as written. -/
theorem lowered_unwritten (b : Bytes) (v : Stream.Verdict) : (v.lowered b).written = false := by
  unfold Stream.Verdict.lowered
  split
  · rfl
  · rename_i h
    exact Bool.eq_false_iff.mpr h

/-- Two terminals bare alike, the first between sequences and characters, stay so under an escape
sequence with an intermediate byte shown as written. -/
theorem written_escSeq {x y : Vt} (hb : x.atBoundary = true) (h : bare x = bare y) (is : Bytes)
    (f : UInt8) (ok : (Stream.Token.escSeq is f).Ok)
    (hw : (Stream.escSeqVerdict is f).written = true) :
    bare (x.feed (Stream.Token.escSeq is f).bytes) =
      bare (y.feed (Stream.Token.escSeq is f).bytes) := by
  obtain ⟨-, -, hf1, hf2⟩ := ok
  show bare (x.feed ([0x1B] ++ is ++ [f])) = bare (y.feed ([0x1B] ++ is ++ [f]))
  unfold Stream.escSeqVerdict at hw
  split at hw
  all_goals try (cases hw; done)
  · exact written_g0 hb h hf1 hf2
  · exact written_g0 hb h hf1 hf2
  · exact written_g1 hb h hf1 hf2
  · exact written_g1 hb h hf1 hf2

/-- A character the mediator shows as written is from U+00A0. -/
theorem char_hi {c : Char} (hw : (Stream.charVerdict c).written = true) : ¬c.toNat < 0xA0 := by
  intro hc
  unfold Stream.charVerdict at hw
  rw [ite_eq_left hc] at hw
  cases hw

/-- **Two terminals bare alike, between sequences and characters, stay so under a token the
mediator shows as written.** -/
theorem written_bare {x y : Vt} (hb : x.atBoundary = true) (h : bare x = bare y) :
    ∀ (t : Stream.Token),
      t.Ok → t.unowned.written = true → bare (x.feed t.bytes) = bare (y.feed t.bytes)
  | .text c, ok, _ => written_text hb h c ok
  | .control b, ok, hw => written_control hb h b ok hw
  | .csi m ps f, ok, hw => written_csi h m ps f ok (.inl hw)
  | .osc pl st, ok, _ => written_osc hb h pl st ok
  | .str i d, ok, _ => written_str hb h i d ok
  | .esc f, _, _ => written_esc hb h f
  | .raised t _, _, hw => by
    have hw' : (t.unowned.lowered t.bytes).written = true := hw
    rw [lowered_unwritten] at hw'
    cases hw'
  | .seq ps is f, ok, hw => by
    apply written_seq h ps is f ok
    have hw' :
      (if 2 + ps.length + is.length ≤ Mediation.csiCap then Stream.csiVerdict (ps ++ is) f
          else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f).written =
        true :=
      hw
    split at hw'
    · exact .inl hw'
    · rw [Mediation.longVerdict_unwritten] at hw'
      cases hw'
  | .escSeq is f, ok, hw => written_escSeq hb h is f ok hw
  | .char c, ok, hw => written_char hb h c ok (char_hi hw)
  | .stray _, _, hw => by cases hw

/-- Clearing a quiet decoder changes nothing. -/
theorem with_u8 {v : Vt} (hu : v.u8need = 0) (ha : v.u8acc = 0) :
    ({ v with
          u8need := 0, u8acc := 0 } :
        Vt) =
      v := by
  cases v
  cases hu
  cases ha
  rfl

/-- SUB, which a terminal prints as U+2426, leaves the terminal bare as a client bare alike is left
by CAN then U+2426, -/
theorem rewritten_sub {x y : Vt} (hb : x.atBoundary = true) (hxa : x.u8acc = 0)
    (h : bare x = bare y) :
    bare (x.feed (Stream.Token.control 0x1A).bytes) =
      bare (y.feed ([0x18] ++ String.utf8EncodeChar '␦')) := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  obtain ⟨hg', hu'⟩ := Conform.boundary (boundary_of_bare h hb)
  have hya : y.u8acc = 0 := (bare_u8acc h).symm.trans hxa
  rw [Stream.Token.bytes, Conform.ctl_feed 0x1A (by decide) (by decide) hg hu, Vt.feed_append,
    Conform.ctl_feed 0x18 (by decide) (by decide) hg' hu']
  have h18 : y.ctl 0x18 = y := rfl
  have h1A : x.ctl 0x1A = x.print '␦' := rfl
  rw [h18, h1A, ← utf8_eq_utf8EncodeChar,
    utf8_feed (v := { y with last := none }) '␦' (by decide) hg' hu' hya]
  exact
    Bare.congr (f := fun v : Vt => v.print '␦') (bare_print '␦') (x := x) (y :=
      { y with last := none }) h

/-- …and a stray byte, which a terminal prints as U+FFFD, as one left by U+FFFD. -/
theorem rewritten_stray {x y : Vt} (hb : x.atBoundary = true) (hxa : x.u8acc = 0)
    (h : bare x = bare y) (c : UInt8) (ok : (Stream.Token.stray c).Ok) :
    bare (x.feed (Stream.Token.stray c).bytes) = bare (y.feed [0xEF, 0xBF, 0xBD]) := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  obtain ⟨hg', hu'⟩ := Conform.boundary (boundary_of_bare h hb)
  have hya : y.u8acc = 0 := (bare_u8acc h).symm.trans hxa
  rw [show ([0xEF, 0xBF, 0xBD] : List UInt8) = String.utf8EncodeChar '�' by decide, ←
    utf8_eq_utf8EncodeChar, utf8_feed '�' (by decide) hg' hu' hya,
    show (Stream.Token.stray c).bytes = [c] from rfl, Mediation.stray_feed hg hu c ok]
  exact Bare.congr (bare_print '�') h

/-- A control sequence token's bytes. -/
theorem csi_bytes (m : Option UInt8) (ps : List Nat) (f : UInt8) :
    (Stream.Token.csi m ps f).bytes = [0x1B, 0x5B] ++ (m.toList ++ Ref.params ps) ++ [f] := by
  simp [Stream.Token.bytes]

/-- **Two terminals bare alike, between sequences and characters, stay so under a token the
mediator rewrites**, the one fed the token and the other what it is rewritten to. -/
theorem rewritten_bare {x y : Vt} (hb : x.atBoundary = true) (hxa : x.u8acc = 0)
    (h : bare x = bare y) :
    ∀ (t : Stream.Token),
      t.Ok → ∀ b, t.unowned = .rewrites b → bare (x.feed t.bytes) = bare (y.feed b)
  | .text _, _, _, hr => by cases hr
  | .control c, _, b, hr => by
    change Stream.controlVerdict c = _ at hr
    unfold Stream.controlVerdict at hr
    split at hr
    all_goals try (cases hr; done)
    injection hr with hr
    subst hr
    exact rewritten_sub hb hxa h
  | .csi m ps f, ok, b, hr => by
    have hy := boundary_of_bare h hb
    have ok' := ok
    obtain ⟨hm, -, -, h1, h2⟩ := ok'
    have e :=
      Hidden.csi_rw hy (is := []) (Hidden.refParams_bytes hm ps) (by simp) (by simp) h1 h2
        (by
          rw [List.append_nil]; exact hr)
    rw [e, List.append_nil, ← csi_bytes]
    exact written_csi h m ps f ok (.inr ⟨b, hr⟩)
  | .osc p st, ok, b, hr => by
    simp only [Stream.Token.unowned] at hr
    split at hr
    · exact (Mediation.osc_rewrites hr).elim
    · next hs =>
        injection hr with hr
        subst hr
        rw [(Hidden.clip_kept hb ok (Mediation.shown_ne hs)).1,
          (Hidden.clip_kept (boundary_of_bare h hb) ok (Mediation.shown_ne hs)).2]
        exact h
  | .str .., _, _, hr => (Mediation.str_rewrites hr).elim
  | .esc f, _, _, hr => by
    change Stream.escVerdict f = _ at hr
    unfold Stream.escVerdict at hr
    split at hr <;> cases hr
  | .raised t i, ok, b, hr => by
    have hr' : t.unowned.lowered t.bytes = .rewrites b := hr
    rw [Mediation.raised_feed x t i ok]
    unfold Stream.Verdict.lowered at hr'
    split at hr'
    · rename_i hw
      injection hr' with hr'
      subst hr'
      exact written_bare hb h t ok.1 hw
    · exact rewritten_bare hb hxa h t ok.1 b hr'
  | .seq ps is f, ok, b, hr => by
    have hy := boundary_of_bare h hb
    have ok' := ok
    obtain ⟨hps, hi1, his, h1, h2⟩ := ok'
    have hr' :
      (if 2 + ps.length + is.length ≤ Mediation.csiCap then Stream.csiVerdict (ps ++ is) f
        else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
        .rewrites b :=
      hr
    split at hr'
    · rw [Hidden.csi_rw hy hps hi1 his h1 h2 hr', ← Mediation.seq_bytes]
      exact written_seq h ps is f ok (.inr (.inl ⟨b, hr'⟩))
    · rw [Hidden.long_rw hy hps hi1 his h1 h2 hr', ← Mediation.seq_bytes]
      exact written_seq h ps is f ok (.inr (.inr ⟨b, hr'⟩))
  | .escSeq is f, ok, b, hr => by
    obtain ⟨-, -, hf1, hf2⟩ := ok
    have hy := boundary_of_bare h hb
    change Stream.escSeqVerdict is f = _ at hr
    unfold Stream.escSeqVerdict at hr
    split at hr
    all_goals try (cases hr; done)
    · rename_i h30 h42
      injection hr with hr
      subst hr
      show bare (x.feed [0x1B, 0x28, f]) = bare (y.feed [0x1B, 0x28, 0x42])
      rw [Hidden.g0_feed hb hf1 hf2, Hidden.g0_feed hy (by decide) (by decide),
        show (f == 0x30) = false from beq_eq_false_iff_ne.2 (fun e => h30 e)]
      exact
        Bare.congr (f := fun v : Vt =>
          { v with
            g0Line := false, last := none })
          (fun _ => ⟨rfl, rfl⟩) h
    · rename_i h30 h42
      injection hr with hr
      subst hr
      show bare (x.feed [0x1B, 0x29, f]) = bare (y.feed [0x1B, 0x29, 0x42])
      rw [Hidden.g1_feed hb hf1 hf2, Hidden.g1_feed hy (by decide) (by decide),
        show (f == 0x30) = false from beq_eq_false_iff_ne.2 (fun e => h30 e)]
      exact
        Bare.congr (f := fun v : Vt =>
          { v with
            g1Line := false, last := none })
          (fun _ => ⟨rfl, rfl⟩) h
  | .char c, _, _, hr => by
    change Stream.charVerdict c = _ at hr
    unfold Stream.charVerdict at hr
    repeat' split at hr
    all_goals cases hr
  | .stray c, ok, b, hr => by
    injection hr with hr
    subst hr
    exact rewritten_stray hb hxa h c ok

/-- XTSAVE's saves change nothing `bare` keeps, -/
theorem bare_saveModes :
    ∀ (ps : List (Nat × Bool)) (v : Vt), bare (ps.foldl (fun w p => w.saveMode p.1) v) = bare v
  | [], _ => rfl
  | p :: ps, v => (bare_saveModes ps (v.saveMode p.1)).trans rfl

/-- …and neither does XTSAVE's dispatch. -/
theorem bare_dispatch_save (s : CsiState) (hp : s.priv = 0x3F) (v : Vt) :
    bare (v.csiDispatch s 0x73) = bare v := by
  unfold Vt.csiDispatch
  split
  · rfl
  · show bare (if s.priv == 0x3F then _ else _) = _
    rw [hp]
    exact bare_saveModes _ v

/-- **XTSAVE, from a boundary, changes nothing but what XTSAVE saved.** -/
theorem saves_bare {x : Vt} (hb : x.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    {ss : List Ref.Seq} (h : t.unowned = .saves ss) : bare (x.feed t.bytes) = bare x := by
  obtain ⟨hok, e⟩ := Reads.saves_flat hb t ok h
  obtain ⟨vs, rfl⟩ := Reads.saves_one t h
  rw [e, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hl : vs.length ≤ 30 := (hok _ List.mem_cons_self).1
  have hmk : ∀ x ∈ (some (0x3F : UInt8)), 0x3C ≤ x ∧ x ≤ 0x3F := by simp
  have hsp := Mediation.read_csi hmk hl
  show bare (x.feed ([0x1B, 0x5B] ++ ((some (0x3F : UInt8)).toList ++ Ref.params vs) ++ [0x73])) = _
  rw [Reads.feed_csi hb (Hidden.refParams_bytes hmk vs) (by decide) (by decide)]
  have hp : (Reads.col ((some (0x3F : UInt8)).toList ++ Ref.params vs)).priv = 0x3F := by
    rw [Reads.col_priv, hsp.1]
    rfl
  obtain ⟨hg, -⟩ := Conform.boundary hb
  have e2 := congrArg (fun z : Vt => { z with pstate := PState.ground }) (bare_dispatch_save _ hp x)
  exact e2.trans (congrArg bare (with_ps hg))

/-- **A token withheld or owned, or VS16 the terminal drops, from a boundary, changes nothing a
repaint restores.** -/
theorem hidden_bare {x : Vt} (hx : LiveReachableVt x) (hb : x.atBoundary = true) (t : Stream.Token)
    (ok : t.Ok)
    (hidden :
      t.verdict = .withheld ∨
        t.verdict = .owned ∨
        t.verdict = .widens ∧
          Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes x = true) :
    bare (x.feed t.bytes) = bare x := by
  have e := Hidden.ignores_feed hx hb t ok hidden
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  obtain ⟨hg', hu'⟩ := Conform.boundary (Mediation.token_vt hb t ok).2
  rw [Conform.del_feed hg' hu', Conform.del_feed hg hu] at e
  have e2 := congrArg bare e
  exact e2

/-- A token repeats at least once. -/
theorem repCount_pos : ∀ t : Stream.Token, 1 ≤ t.repCount
  | .csi _ ps _ => by
    show 1 ≤ Ref.count _
    unfold Ref.count
    split <;> omega
  | .seq _ _ _ => by
    show 1 ≤ Ref.count _
    unfold Ref.count
    split <;> omega
  | .raised t _ => repCount_pos t
  | .text _ | .control _ | .osc _ _ | .str _ _ | .esc _ | .escSeq _ _ | .char _ | .stray _ =>
    Nat.le_refl 1

/-- A printable character a print draws is a regional indicator exactly when it is one. -/
theorem regional_printChar (w : Vt) {c : Char} (hp : Render.Printable c) :
    Ref.regional (w.printChar c) = Ref.regional c := by
  rw [Conform.printChar_charset w c hp]
  split
  · exact Ref.regional_decGraphic c
  · rfl

/-- A printable regional indicator is drawn as itself in either character set. -/
theorem printChar_regional (w : Vt) {c : Char} (hp : Render.Printable c)
    (hr : Ref.regional c = true) : w.printChar c = c := by
  rw [Conform.printChar_charset w c hp]
  split
  · exact Ref.decGraphic_regional hr
  · rfl

/-- A character REP may repeat, printed where it joins no flag (`Vt.joinsFlag`), is the one REP
repeats once printed. -/
theorem print_last_placed (w : Vt) {c : Char} (hc : Vt.repeatable c = true)
    (hj : w.joinsFlag (w.printChar c) = false) : (w.print c).last = some c := by
  obtain ⟨hp, hw⟩ := (repeatable_iff c).1 hc
  have hpw : charWidth (w.printChar c) ≠ 0 := by
    rw [Conform.printChar_charset w c hp]
    split
    · rw [charWidth_decGraphic]
      exact hw
    · exact hw
  unfold Vt.print
  dsimp only
  rw [ite_eq_right (by simpa [hj] using hpw)]
  show (if Vt.repeatable (printableChar c) = true then some (printableChar c) else none) = some c
  rw [Conform.printableChar_of c hp, ite_eq_left hc]

/-- A character REP may repeat that is no regional indicator is the one REP repeats once printed:
it joins no flag. -/
theorem print_last_rep (w : Vt) {c : Char} (hc : Vt.repeatable c = true)
    (hr : Ref.regional c = false) : (w.print c).last = some c :=
  print_last_placed w hc
    (joinsFlag_of_regional ((regional_printChar w ((repeatable_iff c).1 hc).1).trans hr))

/-- On a terminal a repaint reproduces, a regional indicator that joins a flag (`Vt.joinsFlag`)
widens nothing (`Vt.widens`): the regional indicator it joins takes two columns. -/
theorem widens_joined {w : Vt} (hR : Renderable w) {c : Char} (hj : w.joinsFlag c = true) :
    w.widens c = false := by
  obtain ⟨-, hb, hm⟩ := joined_of_joinsFlag hj
  have hne : (w.getCell w.markCol w.cursor.y).width ≠ 1 := by
    intro h1
    have e := (cellOk_getCell hR w.markCol w.cursor.y).width (by omega)
    rw [hm, glyphWidth_nil, width_regional hb, h1] at e
    exact absurd e (by decide)
  unfold Vt.widens
  simp [hne]

/-- On a terminal a repaint reproduces, a regional indicator that joins a flag (`Vt.joinsFlag`)
marks the regional indicator it joins (`Vt.printMark`). -/
theorem print_joined {w : Vt} (hR : Renderable w) {c : Char} (hp : Render.Printable c)
    (hr : Ref.regional c = true) (hj : w.joinsFlag c = true) : w.print c = w.printMark c := by
  unfold Vt.print
  dsimp only
  rw [printChar_regional w hp hr, ite_eq_left (by simp [hj]),
    ite_eq_right
      (show ¬isFormatter c.toNat = true by
        unfold isFormatter
        rw [Ref.formatting_regional hr]
        decide),
    ite_eq_right (by simp [widens_joined hR hj])]

/-- On a terminal a repaint reproduces, the glyph a mark joins (`Vt.markCol`) takes a column. -/
theorem markCol_width {w : Vt} (hR : Renderable w) :
    (w.getCell w.markCol w.cursor.y).width ≠ 0 := by
  have hp := (rowOk_getRow hR w.cursor.y).pairs
  unfold Vt.markCol
  dsimp only
  generalize (if w.cursor.pending = true then w.cursor.x else w.cursor.x - 1) = X
  by_cases h : ((w.getCell X w.cursor.y).width == 0 && X != 0) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    have e := ((hp X).2 h.1).2
    show ((w.getRow w.cursor.y).at (X - 1)).width ≠ 0
    rw [e]
    decide
  · rw [ite_eq_right h]
    intro h0
    have e := ((hp X).2 h0).1
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at h
    exact e (h h0)

/-- On a terminal a repaint reproduces, a character after a regional indicator that joined a flag
(`Vt.joinsFlag`) joins no flag: the glyph it would join holds a mark. -/
theorem joinsFlag_marked {w : Vt} (hR : Renderable w) (hy : w.cursor.y < w.rows)
    (hx : w.cursor.x < w.cols) {c d : Char} (hj : w.joinsFlag c = true) :
    (w.printMark c).joinsFlag d = false := by
  obtain ⟨-, -, hm⟩ := joined_of_joinsFlag hj
  have hrow := rowOk_getRow hR w.cursor.y
  have hgs : w.cursor.y < w.grid.size := by
    rw [hR.main.1]
    exact hy
  have hX : w.markCol < (w.getRow w.cursor.y).size := by
    rw [hrow.size]
    exact Nat.lt_of_le_of_lt (Pushes.markCol_le w) hx
  have hg : (w.printMark c).grid = (PendingGlyph.markState w w.markCol w.cursor.y [c]).grid := by
    unfold Vt.printMark
    dsimp only
    rw [ite_eq_right
        (by
          rw [hm]; decide),
      hm, List.nil_append]
    show ((PendingGlyph.markState w w.markCol w.cursor.y [c]).mendRow w.markCol w.cursor.y).grid = _
    rw [PendingGlyph.markState_mend [c] hgs hX hrow.pairs (markCol_width hR)]
  have hc : (w.printMark c).cols = w.cols := by rw [frame_printMark]
  have hpn : (w.printMark c).pen = w.pen := by rw [frame_printMark]
  have hcell :
    ∀ j k,
      (w.printMark c).getCell j k =
        (PendingGlyph.markState w w.markCol w.cursor.y [c]).getCell j k := by
    intro j k
    show
      _ =
        ((PendingGlyph.markState w w.markCol w.cursor.y [c]).grid.getD k
              (blankRow w.cols w.pen)).getD
          j default
    unfold Vt.getCell Vt.getRow
    rw [hg, hc, hpn]
  have hcur := Pushes.cursor_printMark w c
  have hmc : (w.printMark c).markCol = w.markCol := by
    unfold Vt.markCol
    simp only [hcell, hcur, PendingGlyph.markState_width w _ _ _ _ hgs hX]
  unfold Vt.joinsFlag
  simp only [hcell, hmc, hcur, PendingGlyph.markState_at w _ _ _ hgs hX, List.isEmpty_cons,
    Bool.and_false]

/-- **A regional indicator REP may repeat, printed twice, is the one REP repeats**, on a terminal
a repaint reproduces: of two prints one takes a cell. -/
theorem print_twice_last {w : Vt} (hR : Renderable w) (hy : w.cursor.y < w.rows)
    (hx : w.cursor.x < w.cols) {c : Char} (hc : Vt.repeatable c = true)
    (hr : Ref.regional c = true) : ((w.print c).print c).last = some c := by
  obtain ⟨hp, -⟩ := (repeatable_iff c).1 hc
  cases hj : w.joinsFlag c with
  | false =>
    have h1 :=
      print_last_placed w hc
        (by
          rw [printChar_regional w hp hr]; exact hj)
    cases hj' : (w.print c).joinsFlag c with
    | false =>
      exact
        print_last_placed _ hc
          (by
            rw [printChar_regional _ hp hr]; exact hj')
    | true =>
      rw [print_joined (renderable_print hR c) hp hr hj', frame_printMark]
      exact h1
  | true =>
    rw [print_joined hR hp hr hj]
    exact
      print_last_placed _ hc
        (by
          rw [printChar_regional _ hp hr]
          exact joinsFlag_marked hR hy hx hj)

/-- Repeating a step no times leaves the terminal as it is. -/
theorem repeat_zero (f : Vt → Vt) (a : Vt) : Nat.repeat f 0 a = a := rfl

/-- Repeating after one step is repeating once more. -/
theorem repeat_succ' (f : Vt → Vt) :
    ∀ (k : Nat) (a : Vt), Nat.repeat f k (f a) = Nat.repeat f (k + 1) a
  | 0, _ => rfl
  | k + 1, a => congrArg f (repeat_succ' f k a)

/-- Repeating `b` times, then `a` times, is repeating `b + a` times. -/
theorem repeat_add (f : Vt → Vt) :
    ∀ (a b : Nat) (z : Vt), Nat.repeat f a (Nat.repeat f b z) = Nat.repeat f (b + a) z
  | 0, _, _ => rfl
  | a + 1, b, z => congrArg f (repeat_add f a b z)

/-- Two terminals bare alike stay so under any number of steps that read nothing `bare` blanks. -/
theorem bare_nrepeat {f : Vt → Vt} (hf : Bare f) :
    ∀ (k : Nat) {x y : Vt}, bare x = bare y → bare (Nat.repeat f k x) = bare (Nat.repeat f k y)
  | 0, _, _, h => h
  | k + 1, _, _, h => Bare.congr hf (bare_nrepeat hf k h)

/-- Printing keeps the terminal between sequences, -/
theorem ps_repeat_print (c : Char) :
    ∀ (k : Nat) {x : Vt}, x.pstate = .ground → (Nat.repeat (·.print c) k x).pstate = .ground
  | 0, _, h => h
  | k + 1, _, h => (ps_print _ c).trans (ps_repeat_print c k h)

/-- …expecting no continuation byte, -/
theorem un_repeat_print (c : Char) :
    ∀ (k : Nat) {x : Vt}, x.u8need = 0 → (Nat.repeat (·.print c) k x).u8need = 0
  | 0, _, h => h
  | k + 1, _, h => (un_print _ c).trans (un_repeat_print c k h)

/-- …holding no partial character, -/
theorem ua_repeat_print (c : Char) :
    ∀ (k : Nat) {x : Vt}, x.u8acc = 0 → (Nat.repeat (·.print c) k x).u8acc = 0
  | 0, _, h => h
  | k + 1, _, h => (ua_print _ c).trans (ua_repeat_print c k h)

/-- …and of the terminal's size, -/
theorem dims_repeat_print (c : Char) :
    ∀ (k : Nat) (x : Vt), dims (Nat.repeat (·.print c) k x) = dims x
  | 0, _ => rfl
  | k + 1, x => (dims_print _ c).trans (dims_repeat_print c k x)

/-- …in its bounds, -/
theorem good_repeat_print (c : Char) :
    ∀ (k : Nat) {x : Vt}, Good x → Good (Nat.repeat (·.print c) k x)
  | 0, _, h => h
  | k + 1, _, h => Good.print c (good_repeat_print c k h)

/-- …and one a repaint reproduces. -/
theorem renderable_repeat_print (c : Char) :
    ∀ (k : Nat) {x : Vt}, Renderable x → Renderable (Nat.repeat (·.print c) k x)
  | 0, _, h => h
  | k + 1, _, h => renderable_print (renderable_repeat_print c k h) c

/-- A character REP may repeat, written as `Stream.repShown` writes `m` prints of it, fed between
sequences and characters with room for every print to a terminal bare as one a repaint reproduces
in its bounds, leaves it bare as the character printed as many times does. -/
theorem piece_bare {c : Char} (hc : Vt.repeatable c = true) {x z : Vt} (hG : Good x)
    (hR : Renderable x) (hxz : bare x = bare z) (hg : z.pstate = .ground) (hu : z.u8need = 0)
    (ha : z.u8acc = 0) {m : Nat} (hm : 1 ≤ m) (hcap : m ≤ z.cols * z.rows) (hmax : m ≤ 65536) :
    bare (z.feed (Stream.repShown c m)) = bare (Nat.repeat (·.print c) m z) := by
  obtain ⟨hp, -⟩ := (repeatable_iff c).1 hc
  have hsc : Render.scrub c = c := by
    unfold Render.scrub
    rw [ite_eq_left hp]
  have hcz : ∀ w : Vt, (w.print c).cols * (w.print c).rows = w.cols * w.rows := by
    intro w
    have hr' : (w.print c).rows = w.rows := congrArg Prod.snd (dims_print w c)
    rw [cols_print, hr']
  unfold Stream.repShown
  rw [hsc, Vt.feed_append, ← utf8_eq_utf8EncodeChar, utf8_feed c hp hg hu ha]
  by_cases hrc : Ref.regional c = true
  · rw [ite_eq_left hrc]
    by_cases h2 : 2 ≤ m
    · rw [ite_eq_left h2, Vt.feed_append,
        utf8_feed c hp ((ps_print z c).trans hg) ((un_print z c).trans hu)
          ((ua_print z c).trans ha)]
      by_cases h3 : 3 ≤ m
      · rw [ite_eq_left h3, show Ref.csi [m - 2] 0x62 = (Ref.Seq.rep (m - 2)).bytes from rfl]
        have hby : ((z.print c).print c).atBoundary = true :=
          (atBoundary_iff _).2
            ⟨((ps_print _ c).trans (ps_print z c)).trans hg,
              ((un_print _ c).trans (un_print z c)).trans hu⟩
        rw [Reads.rep_seq hby (n := m - 2) (by omega)]
        have hc2 : Ref.count (m - 2) = m - 2 := by
          unfold Ref.count
          rw [ite_eq_right (by omega)]
        rw [hc2]
        unfold Reads.repeats
        have hzR : Renderable z :=
          renderable_congr hR (congrArg VtRec.grid hxz : (bare x).grid = (bare z).grid).symm
            (bare_cols hxz).symm (bare_rows hxz).symm
            (congrArg VtRec.altGrid hxz : (bare x).altGrid = (bare z).altGrid).symm
            (congrArg VtRec.altKept hxz : (bare x).altKept = (bare z).altKept).symm
        have hcur : x.cursor = z.cursor :=
          (congrArg VtRec.cursor hxz : (bare x).cursor = (bare z).cursor)
        have hzy : z.cursor.y < z.rows := by
          rw [← hcur, ← bare_rows hxz]
          exact hG.curY
        have hzx : z.cursor.x < z.cols := by
          rw [← hcur, ← bare_cols hxz]
          exact hG.curX
        rw [print_twice_last hzR hzy hzx hc hrc]
        show
          bare
              {
                ((z.print c).print c).repeatAtMost
                  (((z.print c).print c).cols * ((z.print c).print c).rows) (m - 2) (·.print c) with
                pstate := .ground, last := none } =
            _
        rw [repeatAtMost_eq_repeat, hcz, hcz, show min (m - 2) (z.cols * z.rows) = m - 2 by omega,
          repeat_succ', repeat_succ', show m - 2 + 1 + 1 = m by omega]
        have e := congrArg bare (with_ps (ps_repeat_print c m hg))
        exact e
      · rw [ite_eq_right h3, Vt.feed_nil, show m = 0 + 1 + 1 by omega, ← repeat_succ', ←
          repeat_succ', repeat_zero]
    · rw [ite_eq_right h2, ite_eq_right (show ¬3 ≤ m by omega), List.nil_append, Vt.feed_nil,
        show m = 0 + 1 by omega, ← repeat_succ', repeat_zero]
  · rw [ite_eq_right hrc]
    by_cases h2 : 2 ≤ m
    · rw [ite_eq_left h2, show Ref.csi [m - 1] 0x62 = (Ref.Seq.rep (m - 1)).bytes from rfl]
      have hby : (z.print c).atBoundary = true :=
        (atBoundary_iff _).2 ⟨(ps_print z c).trans hg, (un_print z c).trans hu⟩
      rw [Reads.rep_seq hby (n := m - 1) (by omega)]
      have hc1 : Ref.count (m - 1) = m - 1 := by
        unfold Ref.count
        rw [ite_eq_right (by omega)]
      rw [hc1]
      unfold Reads.repeats
      rw [print_last_rep z hc (by simpa using hrc)]
      show
        bare
            {
              (z.print c).repeatAtMost ((z.print c).cols * (z.print c).rows) (m - 1)
                (·.print c) with
              pstate := .ground, last := none } =
          _
      rw [repeatAtMost_eq_repeat, hcz, show min (m - 1) (z.cols * z.rows) = m - 1 by omega,
        repeat_succ', show m - 1 + 1 = m by omega]
      have e := congrArg bare (with_ps (ps_repeat_print c m hg))
      exact e
    · rw [ite_eq_right h2, Vt.feed_nil, show m = 0 + 1 by omega, ← repeat_succ', repeat_zero]

/-- Runs of prints of a character REP may repeat, each written as `Stream.repShown` writes it, fed
between sequences and characters with room for every print to a terminal bare as one a repaint
reproduces in its bounds, leave it bare as the character printed as many times in all does. -/
theorem pieces_bare {c : Char} (hc : Vt.repeatable c = true) :
    ∀ (rs : List Nat) {x z : Vt},
      Good x →
        Renderable x →
        bare x = bare z →
        z.pstate = .ground →
        z.u8need = 0 →
        z.u8acc = 0 →
        (∀ m ∈ rs, 1 ≤ m) →
        rs.sum ≤ z.cols * z.rows →
        rs.sum ≤ 65536 →
        bare (z.feed (rs.flatMap (Stream.repShown c))) = bare (Nat.repeat (·.print c) rs.sum z)
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | m :: rs, x, z, hG, hR, hxz, hg, hu, ha, hpos, hcap, hmax => by
    rw [List.sum_cons] at hcap hmax
    have hm : 1 ≤ m := hpos m List.mem_cons_self
    have hP := piece_bare hc hG hR hxz hg hu ha hm (by omega) (by omega)
    have hNd := dims_repeat_print c m z
    generalize hz1 : z.feed (Stream.repShown c m) = z1 at hP
    have h1g : z1.pstate = .ground :=
      (congrArg VtRec.pstate hP : (bare z1).pstate = _).trans (ps_repeat_print c m hg)
    have h1u : z1.u8need = 0 :=
      (congrArg VtRec.u8need hP : (bare z1).u8need = _).trans (un_repeat_print c m hu)
    have h1a : z1.u8acc = 0 := (bare_u8acc hP).trans (ua_repeat_print c m ha)
    have h1c : z1.cols * z1.rows = z.cols * z.rows := by
      rw [bare_cols hP, bare_rows hP]
      exact congrArg (fun d : Nat × Nat => d.1 * d.2) hNd
    have hx1 : bare (Nat.repeat (·.print c) m x) = bare z1 :=
      (bare_nrepeat (bare_print c) m hxz).trans hP.symm
    rw [List.flatMap_cons, Vt.feed_append, hz1,
      pieces_bare hc rs (good_repeat_print c m hG) (renderable_repeat_print c m hR) hx1 h1g h1u h1a
        (fun m' h' => hpos m' (List.mem_cons_of_mem _ h'))
        (by
          rw [h1c]; omega)
        (by omega),
      List.sum_cons, ← repeat_add (·.print c) rs.sum m z]
    exact bare_nrepeat (bare_print c) rs.sum hP

/-- **REP, from a boundary, leaves the terminal bare as a client bare alike is left once shown,
for each row the terminal's REP takes, the row's prints of the character the terminal repeats as
`Stream.repShown` writes them.** -/
theorem rep_bare {x y : Vt} (hx : LiveReachableVt x) (hb : x.atBoundary = true)
    (h : bare x = bare y) (t : Stream.Token) (ok : t.Ok) (hr : t.verdict = .repeated) :
    bare (x.feed t.bytes) =
      bare (y.feed (Mediation.repSeen x x.last t.repCount (x.colCount * x.rowCount))) := by
  obtain ⟨hok, e⟩ := Reads.repeats_feed hb t ok hr
  have hn : t.repCount ≤ 65535 := hok
  have hpos := repCount_pos t
  rw [e, Reads.rep_seq hb hn]
  have hcount : Ref.count t.repCount = t.repCount := by
    unfold Ref.count
    rw [ite_eq_right (by omega)]
  rw [hcount]
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  obtain ⟨hg', hu'⟩ := Conform.boundary (boundary_of_bare h hb)
  have hya : y.u8acc = 0 := (bare_u8acc h).symm.trans (u8Ok_of_liveReachable hx hu)
  have hgood := good_of_liveReachable hx
  unfold Reads.repeats
  cases hl : x.last with
  | none =>
    show
      bare
          { x with
            pstate := .ground, last := none } =
        bare y
    have e1 : bare { x with pstate := .ground } = bare x := congrArg bare (with_ps hg)
    exact e1.trans h
  | some c =>
    have hc : Vt.repeatable c = true := hgood.lastOk c hl
    have hcy : x.cols * x.rows = y.cols * y.rows := by rw [bare_cols h, bare_rows h]
    obtain ⟨hsum, hruns⟩ :=
      Mediation.repRuns_sum Vt.feed Vt.colCount Vt.cursorPos Vt.getModes x c
        (min t.repCount (x.cols * x.rows))
    show
      bare
          { x.repeatAtMost (x.cols * x.rows) t.repCount (·.print c) with
            pstate := .ground, last := none } =
        bare
          (y.feed
            ((Stream.repRuns Vt.feed Vt.colCount Vt.cursorPos Vt.getModes x (some c)
                  (min t.repCount (x.cols * x.rows))).flatMap
              (Stream.repShown c)))
    rw [pieces_bare hc _ hgood (renderable_of_liveReachable hx) h hg' hu' hya hruns
        (by
          rw [hsum, ← hcy]; omega)
        (by
          rw [hsum]; omega),
      hsum, repeatAtMost_eq_repeat]
    have e1 :
      bare { Nat.repeat (·.print c) (min t.repCount (x.cols * x.rows)) x with pstate := .ground } =
        bare (Nat.repeat (·.print c) (min t.repCount (x.cols * x.rows)) x) :=
      congrArg bare (with_ps (ps_repeat_print c _ hg))
    exact e1.trans (bare_nrepeat (bare_print c) _ h)

/-- **A client shown a REP shows what the terminal shows, whatever character it holds for REP
itself.** A client between sequences and characters that holds what the terminal holds but REP's
character, which a client holds as it likes after a repaint, none as xterm 414, VTE 0.84.3 and
tmux 3.8a hold one, the last character it printed as Ghostty 1.4.0 and kitty 0.51.1 hold one, or
a mark of no width as tmux holds one, shows the screen the terminal shows once the terminal is fed
a REP and the client what clients are shown of it: in each row the terminal's REP takes, the
character, which it holds then, or a regional indicator twice, of which one print takes a cell,
then a REP of the row's other prints, which never wraps, so that a client whose REP stops at the
line's end, as VTE's and tmux's do, draws what one whose REP wraps, as Ghostty's and kitty's do,
draws. -/
theorem rep_carries {v y : Vt} (hv : LiveReachableVt v) (between : v.atBoundary = true)
    (held : y.atBoundary = true) (same : y.feed [0x7F] = v.feed [0x7F]) (t : Stream.Token)
    (ok : t.Ok) (repeated : t.verdict = .repeated) :
    Shows Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos stick (v.feed t.bytes)
      (y.feed (Mediation.feed v .ground t.bytes).visible) := by
  obtain ⟨hg, hu⟩ := Conform.boundary between
  obtain ⟨hg', hu'⟩ := Conform.boundary held
  have h : bare v = bare y := by
    have e := congrArg bare same
    rw [Conform.del_feed hg' hu', Conform.del_feed hg hu] at e
    exact e.symm
  obtain ⟨vis, e1, -, -, -, -, e3⟩ := Mediation.token_sent v t ok
  have hvis : (Mediation.feed v .ground t.bytes).visible = vis := congrArg Mediation.Told.visible e1
  rw [hvis, e3 between repeated]
  exact shows_bare (rep_bare hv between h t ok repeated).symm

/-- **A token neither REP, restated nor VS16, from a boundary, leaves the terminal bare as a client
bare alike is left once shown it.** -/
theorem other_bare {x y : Vt} (hx : LiveReachableVt x) (hb : x.atBoundary = true)
    (h : bare x = bare y) (t : Stream.Token) (ok : t.Ok) (h1 : t.verdict ≠ .repeated)
    (h2 : ∀ r, t.verdict ≠ .restates r) (h3 : t.verdict ≠ .widens) :
    bare (x.feed t.bytes) = bare (y.feed t.shown) := by
  have hxa : x.u8acc = 0 := u8Ok_of_liveReachable hx (Conform.boundary hb).2
  unfold Stream.Token.shown
  cases hv : t.verdict with
  | reads ss =>
    show bare (x.feed t.bytes) = bare (y.feed t.bytes)
    exact
      written_bare hb h t ok
        (by
          rw [Reads.unowned_of hv (fun e => nomatch e)]; rfl)
  | erasesSaved =>
    show bare (x.feed t.bytes) = bare (y.feed t.bytes)
    exact
      written_bare hb h t ok
        (by
          rw [Reads.unowned_of hv (fun e => nomatch e)]; rfl)
  | inert =>
    show bare (x.feed t.bytes) = bare (y.feed t.bytes)
    exact
      written_bare hb h t ok
        (by
          rw [Reads.unowned_of hv (fun e => nomatch e)]; rfl)
  | departs w =>
    show bare (x.feed t.bytes) = bare (y.feed t.bytes)
    exact
      written_bare hb h t ok
        (by
          rw [Reads.unowned_of hv (fun e => nomatch e)]; rfl)
  | rewrites b => exact rewritten_bare hb hxa h t ok b (Reads.unowned_of hv (fun e => nomatch e))
  | repeated => exact absurd hv h1
  | restates r => exact absurd hv (h2 r)
  | widens => exact absurd hv h3
  | saves ss =>
    show bare (x.feed t.bytes) = bare y
    exact (saves_bare hb t ok (Reads.unowned_of hv (fun e => nomatch e))).trans h
  | withheld =>
    show bare (x.feed t.bytes) = bare y
    exact (hidden_bare hx hb t ok (.inl hv)).trans h
  | owned =>
    show bare (x.feed t.bytes) = bare y
    exact (hidden_bare hx hb t ok (.inr (.inl hv))).trans h

/-- **VS16, from a boundary, leaves the terminal bare as a client bare alike is left once shown what
clients are shown of it**: nothing when the terminal drops it, else itself. -/
theorem widens_bare {x y : Vt} (hx : LiveReachableVt x) (hb : x.atBoundary = true)
    (h : bare x = bare y) (t : Stream.Token) (ok : t.Ok) (hw : t.verdict = .widens) :
    bare (x.feed t.bytes) =
      bare
        (y.feed
          (if Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes x then []
          else t.bytes)) := by
  by_cases hd : Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes x = true
  · rw [ite_eq_left hd]
    exact (hidden_bare hx hb t ok (.inr (.inr ⟨hw, hd⟩))).trans h
  · rw [ite_eq_right hd]
    obtain rfl := Mediation.widens_char ok hw
    exact written_char hb h '\uFE0F' ok (by decide)

/-- **The program's terminal and a client's stay bare alike under any output**, the program's
terminal fed it and the client what clients are shown of it, from terminals bare alike, the
program's between sequences and characters, given that a restated token keeps them so. -/
theorem lockstep
    (hrs :
      ∀ {x y : Vt},
        LiveReachableVt x →
          LiveReachableVt y →
          x.atBoundary = true →
          bare x = bare y →
          ∀ (t : Stream.Token),
            t.Ok →
              ∀ r,
                t.verdict = .restates r →
                  bare (x.feed t.bytes) = bare (y.feed (r.bytes x.getModes x.getSlots))) :
    ∀ (ts : List Stream.Token) {x y : Vt},
      (∀ t ∈ ts, t.Ok) →
        LiveReachableVt x →
        LiveReachableVt y →
        x.atBoundary = true →
        bare x = bare y →
        bare (x.feed (ts.flatMap Stream.Token.bytes)) =
          bare
            (y.feed
              (Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
                Vt.getSlots Vt.repeats x ts))
  | [], _, _, _, _, _, _, h => h
  | t :: ts, x, y, hok, hx, hy, hb, h => by
    have ht := hok t List.mem_cons_self
    have hts : ∀ t' ∈ ts, t'.Ok := fun t' ht' => hok t' (List.mem_cons_of_mem _ ht')
    obtain ⟨-, hb'⟩ := Mediation.token_vt hb t ht
    rw [List.flatMap_cons, Vt.feed_append]
    by_cases hr : t.verdict = .repeated
    · rw [Mediation.visible_rep x ts hr, Vt.feed_append]
      exact lockstep hrs ts hts (Live.feed hx _) (Live.feed hy _) hb' (rep_bare hx hb h t ht hr)
    by_cases hs : ∃ r, t.verdict = .restates r
    · obtain ⟨r, hs⟩ := hs
      rw [Mediation.visible_restates x ts hs, Vt.feed_append]
      exact lockstep hrs ts hts (Live.feed hx _) (Live.feed hy _) hb' (hrs hx hy hb h t ht r hs)
    have hs' : ∀ r, t.verdict ≠ .restates r := fun r e => hs ⟨r, e⟩
    by_cases hw : t.verdict = .widens
    · rw [Mediation.visible_widens x ts hw, Vt.feed_append]
      exact lockstep hrs ts hts (Live.feed hx _) (Live.feed hy _) hb' (widens_bare hx hb h t ht hw)
    · rw [Mediation.visible_other x ts hr hs' hw, Vt.feed_append]
      exact
        lockstep hrs ts hts (Live.feed hx _) (Live.feed hy _) hb'
          (other_bare hx hb h t ht hr hs' hw)

/-! ## XTRESTORE, read and restated -/

/-- XTRESTORE, `CSI ? Pm r`, dispatched: each mode restored in turn. -/
theorem d72q (v : Vt) {s : CsiState} (h : Reads.Taken s 0x72) (hp : s.priv = 0x3F) :
    v.csiDispatch s 0x72 = s.params.toList.foldl (fun w p => w.restoreMode p.1) v := by
  unfold Vt.csiDispatch
  rw [ite_eq_right (Bool.ne_true_of_eq_false h)]
  show (if s.priv == 0x3F then _ else _) = _
  rw [hp]
  rfl

/-- **XTRESTORE, from a boundary**: each mode it names restored in turn from what XTSAVE saved, in
a sequence that ends. -/
theorem restore_feed {v : Vt} (hb : v.atBoundary = true) {body : List UInt8}
    (hbody : ∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) (hm : (Stream.Csi.read body).marker = some 0x3F)
    (hig : (Stream.Csi.read body).ignored = false) :
    v.feed ([0x1B, 0x5B] ++ body ++ [0x72]) =
      Reads.calm ((Stream.Csi.read body).values.foldl (fun w n => w.restoreMode n) v) := by
  have hp : (Reads.col body).priv = 0x3F := by
    rw [Reads.col_priv, hm]
    rfl
  have hi : (Reads.col body).ignore = false := by rw [Reads.col_ignore, hig]
  rw [Reads.feed_csi hb hbody (by decide) (by decide)]
  show Reads.calm (v.csiDispatch (Reads.col body) 0x72) = _
  rw [d72q v (Reads.taken_dec hp hi (by decide)) hp, Reads.col_params, Hidden.values_eq,
    List.foldl_map]

/-- A sequence of the mouse, the keypad or an encoding that the terminal reads, from any
boundary, as the mode it names set or reset. -/
def Small (s : Ref.Seq) : Prop :=
  Hidden.Mke (Hidden.pairOf s).1 = true ∧
    ∀ x : Vt,
      x.atBoundary = true →
        x.feed s.bytes = Reads.calm (x.setMode true (Hidden.pairOf s).1 (Hidden.pairOf s).2)

/-- Sequences of the mouse, the keypad and the encodings, from a boundary: the protocol, the keypad
and the encoding each in turn, as their modes' settings leave them, at a boundary. -/
theorem smalls_calm {ss : List Ref.Seq} (hs : ∀ s ∈ ss, Small s) {H : Vt}
    (hH : H.atBoundary = true) :
    Reads.calm (H.feed (ss.flatMap Ref.Seq.bytes)) =
        Reads.calm
          (Hidden.withMke H
            ((ss.map Hidden.pairOf).foldl (fun m p => Hidden.mouseStep p.2 m p.1) H.modes.mouse)
            ((ss.map Hidden.pairOf).foldl (fun k p => Hidden.keypadStep p.2 k p.1)
              H.modes.appKeypad)
            ((ss.map Hidden.pairOf).foldl (fun e p => Hidden.encStep p.2 e p.1)
              H.modes.mouseEncoding)) ∧
      (H.feed (ss.flatMap Ref.Seq.bytes)).atBoundary = true := by
  cases ss with
  | nil => exact ⟨rfl, hH⟩
  | cons s
    rest =>
    have e := Hidden.seqs_feed (s :: rest) H hH (List.cons_ne_nil _ _) fun s hs' => (hs s hs').2
    have hP : ∀ p ∈ (s :: rest).map Hidden.pairOf, Hidden.Mke p.1 = true := by
      intro p hp
      obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hp
      exact (hs s' hs').1
    have hw :
      ((s :: rest).map Hidden.pairOf).foldl (fun x p => x.setMode true p.1 p.2) H =
        Hidden.withMke H
          (((s :: rest).map Hidden.pairOf).foldl (fun m p => Hidden.mouseStep p.2 m p.1)
            H.modes.mouse)
          (((s :: rest).map Hidden.pairOf).foldl (fun k p => Hidden.keypadStep p.2 k p.1)
            H.modes.appKeypad)
          (((s :: rest).map Hidden.pairOf).foldl (fun e p => Hidden.encStep p.2 e p.1)
            H.modes.mouseEncoding) :=
      Hidden.pairs_mke H H.modes.mouse H.modes.appKeypad H.modes.mouseEncoding _ hP
    rw [e, hw]
    exact ⟨rfl, (atBoundary_iff _).2 ⟨rfl, ((atBoundary_iff H).1 hH).2⟩⟩

/-- A mouse protocol's set or reset is `Small`, -/
theorem small_set_mouse {n : Nat} (hn : n = 9 ∨ n = 1000 ∨ n = 1001 ∨ n = 1002 ∨ n = 1003)
    (b : Bool) : Small (.set (.mouse n) b) := by
  refine ⟨?_, fun x hx => Reads.set_feed hx (n := n) (by omega) b⟩
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- …and so is an encoding's. -/
theorem small_set_encoding {e : Encoding} (he : e ≠ .none) (b : Bool) :
    Small (.set (.encoding e) b) := by
  refine ⟨?_, fun x hx => Reads.set_feed hx (n := e.mode) (by cases e <;> decide) b⟩
  cases e
  · exact absurd rfl he
  all_goals rfl

/-- Every sequence of a protocol's restatement is `Small`, -/
theorem small_mouseTo (p : Nat) : ∀ s ∈ Ref.mouseTo p, Small s := by
  intro s hs
  unfold Ref.mouseTo at hs
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨n, b, rfl, hn⟩ := Hidden.mem_off hs
    exact small_set_mouse hn b
  · split at hs
    · rw [List.mem_singleton] at hs
      subst hs
      exact small_set_mouse (by omega) true
    · simp at hs

/-- …every one of every encoding's reset, -/
theorem small_encodingOff : ∀ s ∈ Ref.encodingOff, Small s := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
  exact
    small_set_encoding
      (fun h => by
        subst h; simp at ha)
      false

/-- …and every one of an encoding's restatement. -/
theorem small_encodingTo (e : Encoding) : ∀ s ∈ Ref.encodingTo e, Small s := by
  intro s hs
  unfold Ref.encodingTo at hs
  rcases List.mem_append.1 hs with hs | hs
  · exact small_encodingOff s hs
  · split at hs
    · simp at hs
    · rename_i hne
      rw [List.mem_singleton] at hs
      subst hs
      exact small_set_encoding hne true

/-- What restores a slot's mouse protocol leaves of the protocol, the keypad and the encoding. -/
theorem mouseTo_folds (p m : Nat) (k : Bool) (e : Encoding) :
    ((Ref.mouseTo p).map Hidden.pairOf).foldl (fun m q => Hidden.mouseStep q.2 m q.1) m =
        protocolOf p ∧
      ((Ref.mouseTo p).map Hidden.pairOf).foldl (fun k q => Hidden.keypadStep q.2 k q.1) k = k ∧
      ((Ref.mouseTo p).map Hidden.pairOf).foldl (fun e q => Hidden.encStep q.2 e q.1) e = e := by
  by_cases hp : p = 9 ∨ p = 1000 ∨ p = 1002 ∨ p = 1003
  · rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · have e1 : Ref.mouseTo p = Ref.mouseOff := by
      unfold Ref.mouseTo
      rw [ite_eq_right hp, List.append_nil]
    have e2 : protocolOf p = 0 := ite_eq_right hp
    rw [e1, e2]
    exact ⟨rfl, rfl, rfl⟩

/-- What restores a slot's encoding leaves of the protocol, the keypad and the encoding. -/
theorem encodingTo_folds (x : Encoding) (m : Nat) (k : Bool) (e : Encoding) :
    ((Ref.encodingTo x).map Hidden.pairOf).foldl (fun m q => Hidden.mouseStep q.2 m q.1) m = m ∧
      ((Ref.encodingTo x).map Hidden.pairOf).foldl (fun k q => Hidden.keypadStep q.2 k q.1) k = k ∧
      ((Ref.encodingTo x).map Hidden.pairOf).foldl (fun e q => Hidden.encStep q.2 e q.1) e = x := by
  cases x <;> cases e <;> exact ⟨rfl, rfl, rfl⟩

/-- A DEC private mode's set or reset, from a boundary, sets the mode and ends at a boundary, -/
theorem set_calm {w : Vt} (hb : w.atBoundary = true) (m : Ref.Mode) (hm : m.number ≤ 65535)
    (b : Bool) :
    Reads.calm (w.feed ([Ref.Seq.set m b].flatMap Ref.Seq.bytes)) =
        Reads.calm (w.setMode true m.number b) ∧
      (w.feed ([Ref.Seq.set m b].flatMap Ref.Seq.bytes)).atBoundary = true := by
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    show
      (Ref.Seq.set m b).bytes = [0x1B, 0x5B, 0x3F] ++ Ref.dec m.number ++ [if b then 0x68 else 0x6C]
      from rfl,
    Reads.set_feed hb hm b]
  exact
    ⟨rfl,
      (atBoundary_iff _).2 ⟨rfl, (un_setMode w true m.number b).trans ((atBoundary_iff w).1 hb).2⟩⟩

/-- …and the keypad's sets mode 66. -/
theorem keypad_calm {w : Vt} (hb : w.atBoundary = true) (b : Bool) :
    Reads.calm (w.feed ([Ref.Seq.keypad b].flatMap Ref.Seq.bytes)) =
        Reads.calm (w.setMode true 66 b) ∧
      (w.feed ([Ref.Seq.keypad b].flatMap Ref.Seq.bytes)).atBoundary = true := by
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, Hidden.keypad_feed hb b]
  exact
    ⟨rfl, (atBoundary_iff _).2 ⟨rfl, (un_setMode w true 66 b).trans ((atBoundary_iff w).1 hb).2⟩⟩

/-- A protocol's restatement, from a boundary, leaves the protocol the one it restates, -/
theorem mouse_calm {w : Vt} (hb : w.atBoundary = true) (p : Nat) :
    Reads.calm (w.feed ((Ref.mouseTo p).flatMap Ref.Seq.bytes)) =
        Reads.calm { w with modes := { w.modes with mouse := protocolOf p } } ∧
      (w.feed ((Ref.mouseTo p).flatMap Ref.Seq.bytes)).atBoundary = true := by
  obtain ⟨e, hb'⟩ := smalls_calm (small_mouseTo p) hb
  obtain ⟨f1, f2, f3⟩ := mouseTo_folds p w.modes.mouse w.modes.appKeypad w.modes.mouseEncoding
  rw [f1, f2, f3] at e
  exact ⟨e, hb'⟩

/-- …and an encoding's the encoding. -/
theorem enc_calm {w : Vt} (hb : w.atBoundary = true) (x : Encoding) :
    Reads.calm (w.feed ((Ref.encodingTo x).flatMap Ref.Seq.bytes)) =
        Reads.calm { w with modes := { w.modes with mouseEncoding := x } } ∧
      (w.feed ((Ref.encodingTo x).flatMap Ref.Seq.bytes)).atBoundary = true := by
  obtain ⟨e, hb'⟩ := smalls_calm (small_encodingTo x) hb
  obtain ⟨f1, f2, f3⟩ := encodingTo_folds x w.modes.mouse w.modes.appKeypad w.modes.mouseEncoding
  rw [f1, f2, f3] at e
  exact ⟨e, hb'⟩

/-- **What restores a mode, from a boundary, leaves what the terminal's XTRESTORE of it leaves**,
from what XTSAVE saved in it, once a sequence ends, at a boundary. -/
theorem restoreSeqs_calm {w : Vt} (hb : w.atBoundary = true) (n : Nat) :
    Reads.calm (w.feed ((Stream.restoreSeqs w.slots n).flatMap Ref.Seq.bytes)) =
        Reads.calm (w.restoreMode n) ∧
      (w.feed ((Stream.restoreSeqs w.slots n).flatMap Ref.Seq.bytes)).atBoundary = true := by
  unfold Stream.restoreSeqs
  split
  · exact set_calm hb .keys (by decide) _
  · exact set_calm hb .reverse (by decide) _
  · exact set_calm hb .origin (by decide) _
  · exact set_calm hb .wrap (by decide) _
  · exact set_calm hb .blink (by decide) _
  · exact set_calm hb .cursor (by decide) _
  · exact keypad_calm hb _
  · exact set_calm hb .focus (by decide) _
  · exact set_calm hb .paste (by decide) _
  · exact mouse_calm hb _
  · exact mouse_calm hb _
  · exact mouse_calm hb _
  · exact mouse_calm hb _
  · exact mouse_calm hb _
  · exact enc_calm hb _
  · exact enc_calm hb _
  · exact enc_calm hb _
  · exact enc_calm hb _
  · refine ⟨?_, hb⟩
    show Reads.calm w = Reads.calm (w.restoreMode n)
    unfold Vt.restoreMode
    split
    all_goals
      first
      | rfl
      | exact absurd rfl (by assumption)

/-- **XTRESTORE restated, from a boundary, leaves what the terminal's XTRESTORE leaves**: the
sequences that restore each mode in turn from what XTSAVE saved, `sl`, the terminal's own, once a
sequence ends, at a boundary. -/
theorem restores_calm (sl : Slots) :
    ∀ (ns : List Nat) (w : Vt),
      w.atBoundary = true →
        w.slots = sl →
        Reads.calm (w.feed (ns.flatMap fun n => (Stream.restoreSeqs sl n).flatMap Ref.Seq.bytes)) =
            Reads.calm (ns.foldl (fun x n => x.restoreMode n) w) ∧
          (w.feed
                (ns.flatMap fun n => (Stream.restoreSeqs sl n).flatMap Ref.Seq.bytes)).atBoundary =
            true
  | [], _, hb, _ => ⟨rfl, hb⟩
  | n :: ns, w, hb, hs => by
    obtain ⟨e1, b1⟩ := restoreSeqs_calm hb n
    rw [hs] at e1 b1
    have hs1 : (w.feed ((Stream.restoreSeqs sl n).flatMap Ref.Seq.bytes)).slots = sl :=
      (congrArg VtRec.slots e1).trans ((slots_restoreMode n w).trans hs)
    obtain ⟨e2, b2⟩ := restores_calm sl ns _ b1 hs1
    rw [List.flatMap_cons, Vt.feed_append, List.foldl_cons]
    refine ⟨e2.trans ?_, b2⟩
    have hP := Reads.Parsed.foldl (fun n => Reads.parsed_restoreMode n) ns
    have hB := Blind.foldl (fun n => blind_restoreMode n) ns
    have c1 :=
      Reads.calm_of (f := fun v => ns.foldl (fun x n => x.restoreMode n) v) hP hB
        (w.feed ((Stream.restoreSeqs sl n).flatMap Ref.Seq.bytes))
    have c2 :=
      Reads.calm_of (f := fun v => ns.foldl (fun x n => x.restoreMode n) v) hP hB (w.restoreMode n)
    exact
      c1.symm.trans
        ((congrArg (fun z => Reads.calm (ns.foldl (fun x n => x.restoreMode n) z)) e1).trans c2)

/-- DECRST of modes, `vs`, leaves the encoding `e` selected unless it is one of theirs. -/
theorem efold_off :
    ∀ (vs : List Nat) (e : Encoding),
      vs.foldl (Hidden.encStep false) e = if e ∈ Hidden.encsOf vs then .none else e
  | [], e => by simp [Hidden.encsOf]
  | n :: vs, e => by
    rw [List.foldl_cons, efold_off vs]
    unfold Hidden.encsOf
    cases ho : Encoding.ofMode n with
    | none =>
      rw [List.filterMap_cons_none ho]
      simp only [Hidden.encStep, ho]
    | some x =>
      rw [List.filterMap_cons_some ho]
      by_cases hx : e = x
      · subst hx
        simp [Hidden.encStep, ho]
      · simp [Hidden.encStep, ho, hx]

/-- Every encoding's reset leaves no encoding. -/
theorem encodingOff_fold (x : Encoding) :
    (Ref.encodingOff.map Hidden.pairOf).foldl (fun x q => Hidden.encStep q.2 x q.1) x = .none := by
  cases x <;> rfl

/-- The keypad's set or reset is `Small`. -/
theorem small_keypad (b : Bool) : Small (.keypad b) := ⟨rfl, fun _ hx => Hidden.keypad_feed hx b⟩

/-- An encodings' reset restated: the modes `Stream.decMode` keeps, the protocols' resets and the
keypad's, then every encoding's reset when the encoding selected is one it resets. -/
theorem resets_bytes (H : List UInt8) (M K : List Ref.Seq) (es : List Encoding) (m : Modes)
    (sl : Slots) :
    (Stream.Restate.resets (H ++ (M ++ K).flatMap Ref.Seq.bytes) es).bytes m sl =
      H ++
        (M ++ K ++ if m.mouseEncoding ∈ es then Ref.encodingOff else []).flatMap Ref.Seq.bytes := by
  simp only [Stream.Restate.bytes]
  split <;> simp

/-- **An encodings' reset restated, from a boundary, leaves what the terminal's DECRST leaves**,
once a sequence ends, at a boundary. -/
theorem resets_calm {v : Vt} (hb : v.atBoundary = true) {vs : List Nat} (hlen : vs.length ≤ 30)
    (hle : ∀ n ∈ vs, n ≤ 65535) :
    Reads.calm
          (v.feed
            (Hidden.headOf false vs 0x6C ++
              (Hidden.mouseOf false vs ++ Hidden.keypadOf false vs ++
                    if v.modes.mouseEncoding ∈ Hidden.encsOf vs then Ref.encodingOff
                    else []).flatMap
                Ref.Seq.bytes)) =
        Reads.calm (vs.foldl (fun w n => w.setMode true n false) v) ∧
      (v.feed
            (Hidden.headOf false vs 0x6C ++
              (Hidden.mouseOf false vs ++ Hidden.keypadOf false vs ++
                    if v.modes.mouseEncoding ∈ Hidden.encsOf vs then Ref.encodingOff
                    else []).flatMap
                Ref.Seq.bytes)).atBoundary =
        true := by
  have hk : ∀ n ∈ Hidden.plainOf false vs, Hidden.Mke n = false := fun n hn =>
    Hidden.plain_mke (List.mem_filter.1 hn).2
  obtain ⟨k1, k2, k3⟩ := Hidden.keeps_fold false hk v
  obtain ⟨H, hH, hbH, hcH, hm1, hm2, hm3⟩ :
    ∃ H : Vt,
      v.feed (Hidden.headOf false vs 0x6C) = H ∧
        H.atBoundary = true ∧
        Reads.calm H =
          Reads.calm ((Hidden.plainOf false vs).foldl (fun w n => w.setMode true n false) v) ∧
        H.modes.mouse = v.modes.mouse ∧
        H.modes.appKeypad = v.modes.appKeypad ∧ H.modes.mouseEncoding = v.modes.mouseEncoding :=
    by
    unfold Hidden.headOf
    by_cases hP : Hidden.plainOf false vs = []
    · rw [ite_eq_left hP, hP]
      exact ⟨v, rfl, hb, rfl, rfl, rfl, rfl⟩
    · have hL : (Hidden.plainOf false vs).length ≤ 30 :=
        Nat.le_trans (List.length_filter_le _ _) hlen
      have hV : ∀ n ∈ Hidden.plainOf false vs, n ≤ 65535 := fun n hn =>
        hle n (List.mem_filter.1 hn).1
      rw [ite_eq_right hP]
      refine
        ⟨_, Hidden.head_feed hb false hL hV,
          (atBoundary_iff _).2
            ⟨rfl,
              (un_foldl (fun w n => w.setMode true n false) (fun w n => un_setMode w true n false)
                    (Hidden.plainOf false vs) v).trans
                ((atBoundary_iff v).1 hb).2⟩,
          rfl, k1, k2, k3⟩
  have hS :
    ∀
      s ∈
        Hidden.mouseOf false vs ++ Hidden.keypadOf false vs ++
          (if v.modes.mouseEncoding ∈ Hidden.encsOf vs then Ref.encodingOff else []),
      Small s := by
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨n, b, rfl, hn⟩ := Hidden.mem_mouse hs
        exact small_set_mouse hn b
      · obtain rfl := Hidden.mem_kp hs
        exact small_keypad false
    · split at hs
      · exact small_encodingOff s hs
      · simp at hs
  rw [Vt.feed_append, hH]
  obtain ⟨e, hb'⟩ := smalls_calm hS hbH
  refine ⟨e.trans ?_, hb'⟩
  have hMe :
    ∀ p ∈ (Hidden.mouseOf false vs).map Hidden.pairOf,
      ∀ y : Encoding, Hidden.encStep p.2 y p.1 = y := by
    intro p hp y
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨n, b, rfl, hn⟩ := Hidden.mem_mouse hs
    show Hidden.encStep b y n = y
    simp only [Hidden.encStep,
      Hidden.ofMode_none (n := n) (by omega) (by omega) (by omega) (by omega)]
  have hMk :
    ∀ p ∈ (Hidden.mouseOf false vs).map Hidden.pairOf,
      ∀ y : Bool, Hidden.keypadStep p.2 y p.1 = y := by
    intro p hp y
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨n, b, rfl, hn⟩ := Hidden.mem_mouse hs
    exact ite_eq_right (show n ≠ 66 by omega)
  have hKm :
    ∀ p ∈ (Hidden.keypadOf false vs).map Hidden.pairOf,
      ∀ y : Nat, Hidden.mouseStep p.2 y p.1 = y := by
    intro p hp y
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain rfl := Hidden.mem_kp hs
    rfl
  have hKe :
    ∀ p ∈ (Hidden.keypadOf false vs).map Hidden.pairOf,
      ∀ y : Encoding, Hidden.encStep p.2 y p.1 = y := by
    intro p hp y
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain rfl := Hidden.mem_kp hs
    rfl
  have hEm :
    ∀
      p ∈
        (if v.modes.mouseEncoding ∈ Hidden.encsOf vs then Ref.encodingOff else []).map
          Hidden.pairOf,
      ∀ y : Nat, Hidden.mouseStep p.2 y p.1 = y := by
    intro p hp y
    split at hp
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
      cases a <;> rfl
    · simp at hp
  have hEk :
    ∀
      p ∈
        (if v.modes.mouseEncoding ∈ Hidden.encsOf vs then Ref.encodingOff else []).map
          Hidden.pairOf,
      ∀ y : Bool, Hidden.keypadStep p.2 y p.1 = y := by
    intro p hp y
    split at hp
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
      cases a <;> rfl
    · simp at hp
  have hE :
    ((if v.modes.mouseEncoding ∈ Hidden.encsOf vs then Ref.encodingOff else []).map
            Hidden.pairOf).foldl
        (fun x q => Hidden.encStep q.2 x q.1) v.modes.mouseEncoding =
      vs.foldl (Hidden.encStep false) v.modes.mouseEncoding := by
    rw [efold_off]
    split
    · exact encodingOff_fold _
    · rfl
  rw [List.map_append, List.map_append, List.foldl_append, List.foldl_append, List.foldl_append,
    List.foldl_append, List.foldl_append, List.foldl_append, Hidden.foldl_fix _ _ hEm,
    Hidden.foldl_fix _ _ hKm, Hidden.mouse_value, Hidden.foldl_fix _ _ hEk, Hidden.kp_value,
    Hidden.foldl_fix _ _ hMk, Hidden.foldl_fix _ _ hKe, Hidden.foldl_fix _ _ hMe, hm1, hm2, hm3, hE,
    Hidden.setModes_split false vs v, Hidden.plain_fold false vs v]
  show Hidden.withMke (Reads.calm H) _ _ _ = Hidden.withMke (Reads.calm _) _ _ _
  rw [hcH]

/-- **A control sequence is restated only as XTRESTORE or as DECRST of encodings**, with the marker
`?`, no intermediate byte, in a sequence the terminal acts on. -/
theorem csiVerdict_restated {body : Bytes} {f : UInt8} {r : Stream.Restate}
    (h : Stream.csiVerdict body f = .restates r) :
    (Stream.Csi.read body).ignored = false ∧
      (Stream.Csi.read body).marker = some 0x3F ∧
      (Stream.Csi.read body).inters = [] ∧
      ((f = 0x72 ∧ r = .restore (Stream.Csi.read body).values) ∨
        (f = 0x6C ∧ Stream.decModes false (Stream.Csi.read body).values 0x6C = .restates r)) := by
  unfold Stream.csiVerdict at h
  dsimp only at h
  generalize Stream.Csi.read body = c at h ⊢
  split at h
  · cases h
  rename_i hig
  split at h
  · exact absurd h (Mediation.sgr_ne_restates _ _ _)
  replace h := Mediation.ite_restates h
  split at h
  · exact absurd h (Mediation.plain_ne_restates _ _ _ _)
  · rename_i hm hin
    refine ⟨by simpa using hig, hm, hin, ?_⟩
    unfold Stream.decVerdict at h
    dsimp only at h
    split at h
    · exfalso
      rw [Hidden.decModes_split] at h
      have e := (Mediation.ite3_restates (Mediation.modes_ne_restates _ _ _ _) h).1.1
      cases e
    · exact .inr ⟨rfl, h⟩
    · (repeat' split at h) <;> cases h
    · split at h <;> cases h
    · exact .inl ⟨rfl, (Stream.Verdict.restates.inj h).symm⟩
    · cases h
    · cases h
    · cases h
  · exact absurd h (Mediation.inter_ne_restates _ _ _ _ _)
  · cases h

/-- **A token restated reads, from a boundary, as XTRESTORE or as DECRST of encodings**: a control
sequence with parameter bytes the terminal reads with the marker `?`, in a sequence it acts on. -/
theorem restated_shape :
    ∀ (t : Stream.Token),
      t.Ok →
        ∀ r,
          t.unowned = .restates r →
            ∃ body f,
              (∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) ∧
                (Stream.Csi.read body).marker = some 0x3F ∧
                (Stream.Csi.read body).ignored = false ∧
                (∀ v : Vt,
                  v.atBoundary = true → v.feed t.bytes = v.feed ([0x1B, 0x5B] ++ body ++ [f])) ∧
                ((f = 0x72 ∧ r = .restore (Stream.Csi.read body).values) ∨
                  (f = 0x6C ∧
                    Stream.decModes false (Stream.Csi.read body).values 0x6C = .restates r))
  | .text _, _, _, h => by cases h
  | .control x, _, r, h => absurd h (Mediation.control_ne_restates x r)
  | .csi mm ps f, ok, r, h => by
    obtain ⟨hm, -, -, -, -⟩ := ok
    obtain ⟨hig, hmk, -, hc⟩ := csiVerdict_restated h
    exact
      ⟨mm.toList ++ Ref.params ps, f, Hidden.refParams_bytes hm ps, hmk, hig, fun v _ => by
        simp [Stream.Token.bytes], hc⟩
  | .osc p st, _, r, h => absurd h (Mediation.osc_unowned_ne_restates p st r)
  | .str i d, _, r, h => absurd h (Mediation.str_ne_restates i d r)
  | .esc f, _, r, h => absurd h (Mediation.esc_ne_restates f r)
  | .raised t i, ok, r, h => by
    have ok' := ok
    obtain ⟨hok, -, -, -⟩ := ok
    change t.unowned.lowered t.bytes = _ at h
    unfold Stream.Verdict.lowered at h
    split at h
    · cases h
    · obtain ⟨body, f, h1, h2, h3, h4, h5⟩ := restated_shape t hok r h
      exact ⟨body, f, h1, h2, h3, fun v hv => (Mediation.raised_feed v t i ok').trans (h4 v hv), h5⟩
  | .seq ps is f, ok, r, h => by
    obtain ⟨hps, hi1, his, h1, h2⟩ := ok
    change
      (if 2 + ps.length + is.length ≤ Mediation.csiCap then Stream.csiVerdict (ps ++ is) f
        else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
        _ at h
    split at h
    · obtain ⟨hig, hmk, hin, hc⟩ := csiVerdict_restated h
      have his0 : is = [] := by
        cases is with
        | nil => rfl
        | cons x is' => exact absurd hin (Reads.read_inters_ne (List.cons_ne_nil x is') hi1)
      subst his0
      refine
        ⟨ps ++ [], f, fun b hb => hps b (by simpa using hb), hmk, hig, fun v _ => by
          rw [Mediation.seq_bytes], hc⟩
    · have hl := Mediation.long_restates h
      obtain ⟨hig', hmk, hin, hc⟩ := csiVerdict_restated hl
      have hig : (Stream.Csi.read (ps ++ is)).ignored = false := by
        unfold Stream.longVerdict at h
        split at h
        · cases h
        · rename_i hg
          simpa using hg
      obtain ⟨sm, si, -⟩ := Mediation.read_spelling (ps ++ is)
      have hin0 : (Stream.Csi.read (ps ++ is)).inters = [] := si.symm.trans hin
      have hk := Mediation.kept_read (ps ++ is)
      have hkm : ∀ x ∈ (Stream.Csi.read (ps ++ is)).marker, 0x3C ≤ x ∧ x ≤ 0x3F := hk.1
      refine ⟨(Stream.Csi.read (ps ++ is)).spelling, f, ?_, hmk, hig', fun v hv => ?_, hc⟩
      · intro b hb'
        unfold Stream.Csi.spelling at hb'
        rw [hin0, List.append_nil] at hb'
        rcases List.mem_append.1 hb' with hb' | hb'
        · have := hkm b (by simpa using hb')
          exact
            ⟨by
              have := this.1; u8, this.2⟩
        · exact Hidden.subParams_range _ b hb'
      · rw [Mediation.seq_bytes]
        exact (Hidden.spell_feed hv hps hi1 his h1 h2 hig).symm
  | .escSeq is f, _, r, h => absurd h (Mediation.escSeq_ne_restates is f r)
  | .char c, _, r, h => absurd h (Mediation.char_ne_restates c r)
  | .stray _, _, _, h => by cases h

/-- **A token restated and the bytes clients are shown of it, from a boundary, leave the terminal
alike once a sequence ends**, those bytes computed from the terminal's own modes and what XTSAVE
saved in it, and leave it at a boundary. -/
theorem restated_calm {v : Vt} (hb : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    {r : Stream.Restate} (h : t.unowned = .restates r) :
    Reads.calm (v.feed (r.bytes v.modes v.slots)) = Reads.calm (v.feed t.bytes) ∧
      (v.feed (r.bytes v.modes v.slots)).atBoundary = true := by
  obtain ⟨body, f, hbody, hm, hig, hfeed, hc⟩ := restated_shape t ok r h
  obtain ⟨hcap1, hcap2⟩ := Mediation.read_capped body
  have hlen : (Stream.Csi.read body).values.length ≤ 30 := by
    rw [Hidden.values_eq, List.length_map]
    exact hcap1
  have hle : ∀ n ∈ (Stream.Csi.read body).values, n ≤ 65535 := by
    intro n hn
    rw [Hidden.values_eq] at hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
    exact hcap2 p hp
  rw [hfeed v hb]
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, hd⟩
  · rw [restore_feed hb hbody hm hig]
    exact restores_calm v.slots (Stream.Csi.read body).values v hb rfl
  · rw [Hidden.decModes_split] at hd
    obtain ⟨-, rfl⟩ := Mediation.ite3_restates (Mediation.modes_ne_restates _ _ _ _) hd
    rw [resets_bytes,
      show
        ([0x1B, 0x5B] ++ body ++ [0x6C] : List UInt8) =
          [0x1B, 0x5B] ++ body ++ [if false then 0x68 else 0x6C]
        from rfl,
      Hidden.orig_feed hb hbody hm hig false]
    exact resets_calm hb hlen hle

/-- **A token restated, then DEL, leaves the terminal as the bytes clients are shown of it, then
DEL, do**, from a boundary. -/
theorem restates_del {v : Vt} (hb : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    {r : Stream.Restate} (h : t.unowned = .restates r) :
    (v.feed (r.bytes v.modes v.slots)).feed [0x7F] = (v.feed t.bytes).feed [0x7F] := by
  obtain ⟨e, hb1⟩ := restated_calm hb t ok h
  obtain ⟨-, hb2⟩ := Mediation.token_vt hb t ok
  obtain ⟨hg1, hu1⟩ := (atBoundary_iff _).1 hb1
  obtain ⟨hg2, hu2⟩ := (atBoundary_iff _).1 hb2
  rw [feed_del_quiet hg1 hu1, feed_del_quiet hg2 hu2]
  exact (Reads.calm_ground hg1).symm.trans (e.trans (Reads.calm_ground hg2))

/-- Sequences of `Sets` are written in bytes none raised and none `b`, `c`, `r` or `s`, REP's,
RIS's, XTRESTORE's and XTSAVE's final bytes. -/
theorem sets_tame {L : List Ref.Seq} (hL : Mediation.Sets L) :
    ∀ x ∈ L.flatMap Ref.Seq.bytes, x < 0x80 ∧ x ≠ 0x62 ∧ x ≠ 0x72 ∧ x ≠ 0x73 ∧ x ≠ 0x63 := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
  rcases hL s hs with ⟨m, o, rfl, -⟩ | ⟨o, rfl⟩
  · change x ∈ [0x1B, 0x5B, 0x3F] ++ Ref.dec m.number ++ [if o then 0x68 else 0x6C] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact
          (by decide :
              ∀ y ∈ ([0x1B, 0x5B, 0x3F] : Bytes),
                y < 0x80 ∧ y ≠ 0x62 ∧ y ≠ 0x72 ∧ y ≠ 0x73 ∧ y ≠ 0x63)
            x hx
      · obtain ⟨h1, h2⟩ := Mediation.dec_digit _ x hx
        exact ⟨by u8, by u8, by u8, by u8, by u8⟩
    · rw [List.mem_singleton] at hx
      subst hx
      split <;> decide
  · change x ∈ [0x1B, if o then 0x3D else 0x3E] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · rw [List.mem_singleton] at hx
      subst hx
      split <;> decide

/-- **What clients are shown of a token restated is written in bytes none raised and none `b`,
`c`, `r` or `s`**, from any modes and whatever XTSAVE saved. -/
theorem restated_tame (t : Stream.Token) (ok : t.Ok) {r : Stream.Restate}
    (h : t.unowned = .restates r) (m : Modes) (sl : Slots) :
    ∀ x ∈ r.bytes m sl, x < 0x80 ∧ x ≠ 0x62 ∧ x ≠ 0x72 ∧ x ≠ 0x73 ∧ x ≠ 0x63 := by
  obtain ⟨body, f, -, -, -, -, hc⟩ := restated_shape t ok r h
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, hd⟩
  · intro x hx
    obtain ⟨n, -, hx⟩ := List.mem_flatMap.mp hx
    exact sets_tame (Mediation.sets_restoreSeqs sl n) x hx
  · rw [Hidden.decModes_split] at hd
    obtain ⟨-, rfl⟩ := Mediation.ite3_restates (Mediation.modes_ne_restates _ _ _ _) hd
    rw [resets_bytes]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · unfold Hidden.headOf at hx
      split at hx
      · simp at hx
      · rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact
              (by decide :
                  ∀ y ∈ ([0x1B, 0x5B, 0x3F] : Bytes),
                    y < 0x80 ∧ y ≠ 0x62 ∧ y ≠ 0x72 ∧ y ≠ 0x73 ∧ y ≠ 0x63)
                x hx
          · obtain ⟨h1, h2⟩ := Hidden.refParams_bytes (m := none) (by simp) _ x (by simpa using hx)
            exact ⟨by u8, by u8, by u8, by u8, by u8⟩
        · rw [List.mem_singleton] at hx
          subst hx
          decide
    · refine sets_tame ?_ x hx
      refine Mediation.sets_append (Mediation.sets_append ?_ ?_) ?_
      · intro s hs
        obtain ⟨n, b, rfl, hn⟩ := Hidden.mem_mouse hs
        exact
          .inl
            ⟨_, _, rfl, by
              simp only [Ref.Mode.number]; omega⟩
      · intro s hs
        obtain rfl := Hidden.mem_kp hs
        exact .inr ⟨_, rfl⟩
      · split
        · exact Mediation.sets_encodingOff
        · exact Mediation.sets_nil

/-- **A token restated keeps two terminals bare alike**: the program's terminal fed it, and a
client's what clients are shown of it, from the program's modes and what XTSAVE saved in its
terminal. -/
theorem restates_bare {x y : Vt} (hb : x.atBoundary = true) (h : bare x = bare y) (t : Stream.Token)
    (ok : t.Ok) (r : Stream.Restate) (hr : t.verdict = .restates r) :
    bare (x.feed t.bytes) = bare (y.feed (r.bytes x.getModes x.getSlots)) := by
  have hu := Mediation.unowned_restates hr
  obtain ⟨e, hb1⟩ := restated_calm hb t ok hu
  obtain ⟨-, hb2⟩ := Mediation.token_vt hb t ok
  have hg1 := ((atBoundary_iff _).1 hb1).1
  have hg2 := ((atBoundary_iff _).1 hb2).1
  have e1 : bare (x.feed t.bytes) = bare (x.feed (r.bytes x.modes x.slots)) := by
    have e' := congrArg bare ((Reads.calm_ground hg1).symm.trans (e.trans (Reads.calm_ground hg2)))
    exact e'.symm
  refine e1.trans (bare_feed _ h (tameFeed_of_fold fun b hb' => ?_))
  obtain ⟨h1, h2, h3, h4, h5⟩ := restated_tame t ok hu x.modes x.slots b hb'
  rw [fold_of_lt (UInt8.lt_of_lt_of_le h1 (by decide))]
  exact ⟨h2, h3, h4, h5⟩

/-! ## What clients are shown keeps what XTSAVE saved in them -/

/-- A printable character's text keeps what XTSAVE saved. -/
theorem spared_utf8 (c : Char) (hc : Printable c) : Spared (utf8 c) := by
  intro w hg hu
  obtain ⟨hg', hu'⟩ := utf8_feed_ground_need c hc hg hu
  exact
    ⟨hg', hu',
      proj_glyph_run slots_print (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ hg fun b hb =>
        (utf8_no_ctl _ hc.1 hc.2.1 b hb).1⟩

/-- The character a client is shown for one REP repeats is printable. -/
theorem printable_scrub (c : Char) : Printable (scrub c) := by
  unfold scrub
  split
  · assumption
  · unfold Printable
    decide

/-- A REP keeps what XTSAVE saved. -/
theorem spared_rep (n : Nat) : Spared (Ref.csi [n] 0x62) := by
  have e : Ref.csi [n] 0x62 = csiNum n 0x62 := by
    simp [Ref.csi, Ref.params, csiNum, csiB, Conform.dec_eq_digits]
  rw [e]
  exact spared_csiNum n (by decide) (by decide) (by decide)

/-- What a client is shown for REP keeps what XTSAVE saved: for each row the terminal's REP takes,
the row's prints as `Stream.repShown` writes them. -/
theorem spared_repSeen (v : Vt) (last : Option Char) (n cells : Nat) :
    Spared (Mediation.repSeen v last n cells) := by
  cases last with
  | none => exact Spared.streamPred.nil
  | some
    c =>
    show
      Spared
        ((Stream.repRuns Vt.feed Vt.colCount Vt.cursorPos Vt.getModes v (some c)
              (min n cells)).flatMap
          (Stream.repShown c))
    have hu : Spared (String.utf8EncodeChar (Render.scrub c)) := by
      rw [← utf8_eq_utf8EncodeChar]
      exact spared_utf8 _ (printable_scrub _)
    have hrep : ∀ (p : Prop) [Decidable p] (k : Nat), Spared (if p then Ref.csi [k] 0x62 else []) :=
      fun _ _ _ => Spared.streamPred.ite (fun _ => spared_rep _) (fun _ => Spared.streamPred.nil)
    generalize
      Stream.repRuns Vt.feed Vt.colCount Vt.cursorPos Vt.getModes v (some c) (min n cells) = rs
    induction rs with
    | nil => exact Spared.streamPred.nil
    | cons m rs ih =>
      rw [List.flatMap_cons]
      refine Spared.streamPred.append ?_ ih
      unfold Stream.repShown
      exact
        Spared.streamPred.append hu
          (Spared.streamPred.ite
            (fun _ =>
              Spared.streamPred.append
                (Spared.streamPred.ite (fun _ => hu) (fun _ => Spared.streamPred.nil)) (hrep _ _))
            (fun _ => hrep _ _))

/-- A DEC private mode's set or reset as a restatement writes it keeps what XTSAVE saved, -/
theorem spared_set (m : Ref.Mode) (o : Bool) : Spared (Ref.Seq.set m o).bytes := by
  have e : (Ref.Seq.set m o).bytes = csiPriv m.number (if o then 0x68 else 0x6C) := by
    simp [Ref.Seq.bytes, csiPriv, csiB, Conform.dec_eq_digits]
  rw [e]
  exact spared_csiPriv _ (by cases o <;> decide) (by cases o <;> decide) (by cases o <;> decide)

/-- …so does the keypad's, -/
theorem spared_keypad (o : Bool) : Spared (Ref.Seq.keypad o).bytes := by
  have e : (Ref.Seq.keypad o).bytes = escSeq (if o then 0x3D else 0x3E) := by cases o <;> rfl
  rw [e]
  exact spared_escSeq _ (by cases o <;> decide)

/-- …and so does any run of them. -/
theorem spared_sets : ∀ {L : List Ref.Seq}, Mediation.Sets L → Spared (L.flatMap Ref.Seq.bytes)
  | [], _ => Spared.streamPred.nil
  | s :: L, h => by
    rw [List.flatMap_cons]
    refine Spared.streamPred.append ?_ (spared_sets fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h s List.mem_cons_self with ⟨m, o, rfl, -⟩ | ⟨o, rfl⟩
    · exact spared_set m o
    · exact spared_keypad o

/-- The modes a restated reset keeps, reset together, keep what XTSAVE saved. -/
theorem spared_headOf (vs : List Nat) : Spared (Hidden.headOf false vs 0x6C) := by
  unfold Hidden.headOf
  split
  · exact Spared.streamPred.nil
  · rw [show
        ([0x1B, 0x5B, 0x3F] ++ Ref.params (Hidden.plainOf false vs) ++ [0x6C] : Bytes) =
          csiB ++ ([0x3F] ++ joinSemi (Hidden.plainOf false vs)) ++ [0x6C]
        by simp [csiB, Conform.params_eq_joinSemi]]
    exact
      fixes_csi_priv_seq psBlind_slots _ 0x6C (paramBytes_joinSemi _) (by decide) (by decide)
        fun w t => slots_ne w t (by decide)

/-- **A restatement keeps what XTSAVE saved in the client shown it**, from whatever modes and
slots it restates: it is made of modes' sets and resets. -/
theorem spared_restated (t : Stream.Token) (ok : t.Ok) {r : Stream.Restate}
    (h : t.unowned = .restates r) (m : Modes) (sl : Slots) : Spared (r.bytes m sl) := by
  obtain ⟨body, f, -, -, -, -, hc⟩ := restated_shape t ok r h
  rcases hc with ⟨-, rfl⟩ | ⟨-, hd⟩
  · show
      Spared
        ((Stream.Csi.read body).values.flatMap fun n =>
          (Stream.restoreSeqs sl n).flatMap Ref.Seq.bytes)
    exact Spared.streamPred.flatMap fun n => spared_sets (Mediation.sets_restoreSeqs sl n)
  · rw [Hidden.decModes_split] at hd
    obtain ⟨-, rfl⟩ := Mediation.ite3_restates (Mediation.modes_ne_restates _ _ _ _) hd
    rw [resets_bytes]
    refine Spared.streamPred.append (spared_headOf _) (spared_sets ?_)
    refine Mediation.sets_append (Mediation.sets_append ?_ ?_) ?_
    · unfold Hidden.mouseOf
      rw [ite_eq_right Bool.false_ne_true]
      split
      · exact Mediation.sets_mouseOff
      · exact Mediation.sets_nil
    · unfold Hidden.keypadOf
      split
      · exact fun s hs => .inr ⟨false, List.mem_singleton.1 hs⟩
      · exact Mediation.sets_nil
    · split
      · exact Mediation.sets_encodingOff
      · exact Mediation.sets_nil

/-- A control sequence the mediator shows as written or rewrites keeps what XTSAVE saved in the
terminal fed it as written, -/
theorem slots_csi (w : Vt) (m : Option UInt8) (ps : List Nat) (f : UInt8)
    (ok : (Stream.Token.csi m ps f).Ok)
    (hw :
      (Stream.csiVerdict (m.toList ++ Ref.params ps) f).written = true ∨
        ∃ b, Stream.csiVerdict (m.toList ++ Ref.params ps) f = .rewrites b) :
    (w.feed (Stream.Token.csi m ps f).bytes).slots = w.slots := by
  obtain ⟨hm, -, -, -, h2⟩ := ok
  have hbody := Hidden.refParams_bytes hm ps
  rw [csi_bytes]
  exact
    slots_feed _ w
      (TameFeed.spares
        (tameFeed_csi w (fun b hb => ⟨UInt8.le_trans (by decide) (hbody b hb).1, (hbody b hb).2⟩)
          (by u8) (tame_of_verdict hw)))

/-- …and so does one the scanner kept as bytes. -/
theorem slots_seq (w : Vt) (ps is : Bytes) (f : UInt8) (ok : (Stream.Token.seq ps is f).Ok)
    (hw :
      (Stream.csiVerdict (ps ++ is) f).written = true ∨
        (∃ b, Stream.csiVerdict (ps ++ is) f = .rewrites b) ∨
        ∃ b, Stream.longVerdict (Stream.Csi.read (ps ++ is)) f = .rewrites b) :
    (w.feed (Stream.Token.seq ps is f).bytes).slots = w.slots := by
  obtain ⟨hps, -, his, -, h2⟩ := ok
  have hbody : ∀ b ∈ ps ++ is, 0x20 ≤ b ∧ b ≤ 0x3F := fun b hb => by
    rcases List.mem_append.mp hb with hb | hb
    · exact ⟨UInt8.le_trans (by decide) (hps b hb).1, (hps b hb).2⟩
    · exact his b hb
  have ht : Tame (Mediation.toVt ((ps ++ is).foldl Stream.Csi.Collect.step {})) f := by
    rcases hw with hw | hw | hw
    · exact tame_of_verdict (.inl hw)
    · exact tame_of_verdict (.inr hw)
    · exact tame_of_long hw
  rw [Mediation.seq_bytes]
  exact slots_feed _ w (TameFeed.spares (tameFeed_csi w hbody (by u8) ht))

/-- **A token but RIS the mediator shows as written keeps what XTSAVE saved in the terminal fed
it**, from a boundary. -/
theorem slots_written {w : Vt} (hb : w.atBoundary = true) :
    ∀ (t : Stream.Token),
      t.Ok → t.resets = false → t.unowned.written = true → (w.feed t.bytes).slots = w.slots
  | .text c, ok, _, _ => by
    obtain ⟨hg, hu⟩ := Conform.boundary hb
    obtain ⟨h1, h2⟩ := ok
    have hb' : (UInt8.ofNat c.toNat).toNat = c.toNat := by
      simp [UInt8.toNat_ofNat']; omega
    have q1 : 0x20 ≤ UInt8.ofNat c.toNat := by
      simp [UInt8.le_iff_toNat_le, hb']; omega
    have q2 : UInt8.ofNat c.toNat < 0x7F := by
      simp [UInt8.lt_iff_toNat_lt, hb']; omega
    rw [Stream.Token.bytes, Conform.print_feed _ q1 q2 hg hu]
    exact (bare_acceptChar _).keeps w
  | .control b, ok, _, hw => by
    obtain ⟨hg, hu⟩ := Conform.boundary hb
    rcases ok with ⟨h1, h2⟩ | rfl
    · rw [Stream.Token.bytes, Conform.ctl_feed b h1 h2 hg hu]
      exact ((bare_ctl b).set_last none).keeps w
    · cases hw
  | .csi m ps f, ok, _, hw => slots_csi w m ps f ok (.inl hw)
  | .osc pl st, ok, _, _ => by
    obtain ⟨hg, hu⟩ := Conform.boundary hb
    rw [Conform.osc_token_feed hg hu pl st ok]
    exact (((bare_setPstate _).comp (bare_oscFinish _)).set_last none).keeps w
  | .str i d, ok, _, _ => by
    obtain ⟨hg, hu⟩ := Conform.boundary hb
    obtain ⟨hi, hd⟩ := ok
    have e1 : ∃ sos, w.feed [0x1B, i] = { w with pstate := .str sos false } := by
      rw [Conform.esc_feed i hg hu]
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
      · exact ⟨false, rfl⟩
    obtain ⟨s1, e1⟩ := e1
    rw [Stream.Token.bytes, Conform.str_feed [0x1B, i] d hg hu hd e1]
  | .esc f, ok, hz, _ => by
    obtain ⟨hg, hu⟩ := Conform.boundary hb
    obtain ⟨-, h7, -⟩ := ok
    have hf : fold f ≠ 0x63 := by
      rw [fold_of_le_7e h7]
      rintro rfl
      exact absurd hz (by decide)
    rw [Stream.Token.bytes, Conform.esc_feed f hg hu, slots_settle]
    exact ((bare_setPstate _).comp (bare_stepEsc f hf)).keeps w
  | .raised t _, _, _, hw => by
    have hw' : (t.unowned.lowered t.bytes).written = true := hw
    rw [lowered_unwritten] at hw'
    cases hw'
  | .seq ps is f, ok, _, hw => by
    apply slots_seq w ps is f ok
    have hw' :
      (if 2 + ps.length + is.length ≤ Mediation.csiCap then Stream.csiVerdict (ps ++ is) f
          else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f).written =
        true :=
      hw
    split at hw'
    · exact .inl hw'
    · rw [Mediation.longVerdict_unwritten] at hw'
      cases hw'
  | .escSeq is f, ok, _, hw => by
    obtain ⟨-, -, hf1, hf2⟩ := ok
    show (w.feed ([0x1B] ++ is ++ [f])).slots = w.slots
    change (Stream.escSeqVerdict is f).written = true at hw
    unfold Stream.escSeqVerdict at hw
    split at hw
    all_goals try (cases hw; done)
    · exact (congrArg (fun x : Vt => x.slots) (Hidden.g0_feed hb hf1 hf2)).trans rfl
    · exact (congrArg (fun x : Vt => x.slots) (Hidden.g0_feed hb hf1 hf2)).trans rfl
    · exact (congrArg (fun x : Vt => x.slots) (Hidden.g1_feed hb hf1 hf2)).trans rfl
    · exact (congrArg (fun x : Vt => x.slots) (Hidden.g1_feed hb hf1 hf2)).trans rfl
  | .char c, ok, _, hw => by
    obtain ⟨hg, hu⟩ := Conform.boundary hb
    rw [Stream.Token.bytes, (Mediation.char_at hg hu c ok).2, ite_eq_right (char_hi hw)]
    exact
      ((show
                Bare
                  (fun v : Vt =>
                    { v with
                      u8need := 0, u8acc := 0 })
                from fun _ => ⟨rfl, rfl⟩).comp
            (bare_print c)).keeps
        w
  | .stray _, _, _, hw => by cases hw

/-- A token but RIS the mediator shows as written keeps what XTSAVE saved in the client shown it,
from a boundary to a boundary. -/
theorem spared_written (t : Stream.Token) (ok : t.Ok) (hz : t.resets = false)
    (hw : t.unowned.written = true) : Spared t.bytes := fun w hg hu => by
  have hb : w.atBoundary = true := (atBoundary_iff w).2 ⟨hg, hu⟩
  obtain ⟨hg', hu'⟩ := (atBoundary_iff _).1 (Mediation.token_vt hb t ok).2
  exact ⟨hg', hu', slots_written hb t ok hz hw⟩

/-- A token the client reads as the bytes it is rewritten to keeps what XTSAVE saved in it. -/
theorem spared_as (t : Stream.Token) (ok : t.Ok) {b : Bytes}
    (h : ∀ w : Vt, w.atBoundary = true → w.feed b = w.feed t.bytes)
    (hs : ∀ w : Vt, w.atBoundary = true → (w.feed t.bytes).slots = w.slots) : Spared b :=
  fun w hg hu => by
  have hb : w.atBoundary = true := (atBoundary_iff w).2 ⟨hg, hu⟩
  rw [h w hb]
  obtain ⟨hg', hu'⟩ := (atBoundary_iff _).1 (Mediation.token_vt hb t ok).2
  exact ⟨hg', hu', hs w hb⟩

/-- **What the mediator rewrites any token but a raised RIS to keeps what XTSAVE saved in the
client shown it**, from a boundary to a boundary. -/
theorem spared_rewritten :
    ∀ (t : Stream.Token), t.Ok → t.resets = false → ∀ b, t.unowned = .rewrites b → Spared b
  | .text _, _, _, _, hr => by cases hr
  | .control c, _, _, b, hr => by
    change Stream.controlVerdict c = _ at hr
    unfold Stream.controlVerdict at hr
    split at hr
    all_goals try (cases hr; done)
    injection hr with hr
    subst hr
    refine Spared.streamPred.append (fun w hg hu => ?_) ?_
    · rw [Conform.ctl_feed 0x18 (by decide) (by decide) hg hu]
      exact ⟨hg, hu, rfl⟩
    · rw [← utf8_eq_utf8EncodeChar]
      exact
        spared_utf8 _
          (by
            unfold Printable; decide)
  | .csi m ps f, ok, _, b, hr => by
    have ok' := ok
    obtain ⟨hm, -, -, h1, h2⟩ := ok'
    refine spared_as _ ok (fun w hy => ?_) (fun w _ => slots_csi w m ps f ok (.inr ⟨b, hr⟩))
    rw [Hidden.csi_rw hy (is := []) (Hidden.refParams_bytes hm ps) (by simp) (by simp) h1 h2
        (by
          rw [List.append_nil]; exact hr),
      List.append_nil, ← csi_bytes]
  | .osc p st, ok, _, b, hr => by
    simp only [Stream.Token.unowned] at hr
    split at hr
    · exact (Mediation.osc_rewrites hr).elim
    · next hs =>
        injection hr with hr
        subst hr
        refine spared_as _ ok (fun w hy => ?_) (fun w hy => ?_)
        · rw [(Hidden.clip_kept hy ok (Mediation.shown_ne hs)).1,
            (Hidden.clip_kept hy ok (Mediation.shown_ne hs)).2]
        · rw [(Hidden.clip_kept hy ok (Mediation.shown_ne hs)).1]
  | .str .., _, _, _, hr => (Mediation.str_rewrites hr).elim
  | .esc f, _, _, _, hr => by
    change Stream.escVerdict f = _ at hr
    unfold Stream.escVerdict at hr
    split at hr <;> cases hr
  | .raised t _, ok, hz, b, hr => by
    have hr' : t.unowned.lowered t.bytes = .rewrites b := hr
    unfold Stream.Verdict.lowered at hr'
    split at hr'
    · rename_i hw
      injection hr' with hr'
      subst hr'
      exact spared_written t ok.1 hz hw
    · exact spared_rewritten t ok.1 hz b hr'
  | .seq ps is f, ok, _, b, hr => by
    have ok' := ok
    obtain ⟨hps, hi1, his, h1, h2⟩ := ok'
    have hr' :
      (if 2 + ps.length + is.length ≤ Mediation.csiCap then Stream.csiVerdict (ps ++ is) f
        else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
        .rewrites b :=
      hr
    split at hr'
    · refine
        spared_as _ ok (fun w hy => ?_) (fun w _ => slots_seq w ps is f ok (.inr (.inl ⟨b, hr'⟩)))
      rw [Hidden.csi_rw hy hps hi1 his h1 h2 hr', ← Mediation.seq_bytes]
    · refine
        spared_as _ ok (fun w hy => ?_) (fun w _ => slots_seq w ps is f ok (.inr (.inr ⟨b, hr'⟩)))
      rw [Hidden.long_rw hy hps hi1 his h1 h2 hr', ← Mediation.seq_bytes]
  | .escSeq is f, _, _, b, hr => by
    change Stream.escSeqVerdict is f = _ at hr
    unfold Stream.escSeqVerdict at hr
    split at hr
    all_goals try (cases hr; done)
    · injection hr with hr
      subst hr
      exact spared_escCharset 0x28 0x42 (.inl rfl) (by decide) (by decide)
    · injection hr with hr
      subst hr
      exact spared_escCharset 0x29 0x42 (.inr rfl) (by decide) (by decide)
  | .char c, _, _, _, hr => by
    change Stream.charVerdict c = _ at hr
    unfold Stream.charVerdict at hr
    repeat' split at hr
    all_goals cases hr
  | .stray c, _, _, b, hr => by
    injection hr with hr
    subst hr
    rw [show ([0xEF, 0xBF, 0xBD] : List UInt8) = String.utf8EncodeChar '�' by decide, ←
      utf8_eq_utf8EncodeChar]
    exact
      spared_utf8 _
        (by
          unfold Printable; decide)

/-- What clients are shown of a token neither REP, restated nor RIS keeps what XTSAVE saved in
them. -/
theorem spared_shown (t : Stream.Token) (ok : t.Ok) (hz : t.resets = false)
    (h1 : t.verdict ≠ .repeated) (h2 : ∀ r, t.verdict ≠ .restates r) : Spared t.shown := by
  unfold Stream.Token.shown
  cases hv : t.verdict with
  | reads ss =>
    exact
      spared_written t ok hz
        (by
          rw [Reads.unowned_of hv (fun e => nomatch e)]; rfl)
  | erasesSaved =>
    exact
      spared_written t ok hz
        (by
          rw [Reads.unowned_of hv (fun e => nomatch e)]; rfl)
  | inert =>
    exact
      spared_written t ok hz
        (by
          rw [Reads.unowned_of hv (fun e => nomatch e)]; rfl)
  | departs w =>
    exact
      spared_written t ok hz
        (by
          rw [Reads.unowned_of hv (fun e => nomatch e)]; rfl)
  | rewrites b => exact spared_rewritten t ok hz b (Reads.unowned_of hv (fun e => nomatch e))
  | repeated => exact absurd hv h1
  | restates r => exact absurd hv (h2 r)
  | widens => exact Spared.streamPred.nil
  | saves ss => exact Spared.streamPred.nil
  | withheld => exact Spared.streamPred.nil
  | owned => exact Spared.streamPred.nil

/-- A RIS, as written or raised, is `ESC c`, written or with its `c` raised, -/
theorem resets_cases {t : Stream.Token} (ok : t.Ok) (hz : t.resets = true) :
    t = .esc 0x63 ∨ t = .raised (.esc 0x63) 1 := by
  cases t with
  | esc f => exact .inl (congrArg _ (beq_iff_eq.mp hz))
  | raised t i =>
    obtain ⟨-, hra, h1, h2⟩ := ok
    cases t with
    | esc f =>
      obtain rfl : f = 0x63 := beq_iff_eq.mp hz
      obtain rfl : i = 1 := by
        change i < 2 at h2
        omega
      exact .inr rfl
    | raised => exact hra.elim
    | _ => cases hz
  | _ => cases hz

/-- …which clients are shown as written, `ESC c`. -/
theorem resets_shown {t : Stream.Token} (ok : t.Ok) (hz : t.resets = true) :
    (t.verdict = .reads [.ris] ∨ t.verdict = .rewrites [0x1B, 0x63]) ∧ t.shown = [0x1B, 0x63] := by
  rcases resets_cases ok hz with rfl | rfl
  · exact ⟨.inl rfl, rfl⟩
  · exact ⟨.inr rfl, rfl⟩

/-- From a boundary to a boundary, output that leaves what XTSAVE saved as `g` makes it of what it
was. -/
def Remaps (g : Slots → Slots) (bs : Bytes) : Prop :=
  ∀ w : Vt,
    w.pstate = .ground →
      w.u8need = 0 →
      (w.feed bs).pstate = .ground ∧ (w.feed bs).u8need = 0 ∧ (w.feed bs).slots = g w.slots

/-- Output that keeps what XTSAVE saved leaves it as it was, -/
theorem Spared.remaps {bs : Bytes} (h : Spared bs) {r : Bool} (hr : r = false) :
    Remaps (fun s => if r then {} else s) bs := fun w hg hu => by
  subst hr
  exact h w hg hu

/-- …and output in two parts leaves it as the two make it in turn. -/
theorem Remaps.append {g g' g'' : Slots → Slots} {a b : Bytes} (ha : Remaps g a) (hb : Remaps g' b)
    (hg : ∀ s, g'' s = g' (g s)) : Remaps g'' (a ++ b) := by
  intro w hg0 hu0
  obtain ⟨hg1, hu1, hs1⟩ := ha w hg0 hu0
  obtain ⟨hg2, hu2, hs2⟩ := hb (w.feed a) hg1 hu1
  rw [Vt.feed_append]
  exact ⟨hg2, hu2, by rw [hs2, hs1, hg]⟩

/-- What clients are shown of a token but RIS, before what they are shown of the rest, keeps what
XTSAVE saved in them. -/
theorem visible_spared {t : Stream.Token} (ts : List Stream.Token) (v : Vt) (ht : t.Ok)
    (hz : t.resets = false) :
    ∃ head,
      Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes Vt.getSlots
            Vt.repeats v (t :: ts) =
          head ++
            Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
              Vt.getSlots Vt.repeats (v.feed t.bytes) ts ∧
        Spared head := by
  by_cases hr : t.verdict = .repeated
  · exact ⟨_, Mediation.visible_rep v ts hr, spared_repSeen _ _ _ _⟩
  by_cases hs : ∃ r, t.verdict = .restates r
  · obtain ⟨r, hs⟩ := hs
    exact
      ⟨_, Mediation.visible_restates v ts hs,
        spared_restated t ht (Mediation.unowned_restates hs) _ _⟩
  have hs' : ∀ r, t.verdict ≠ .restates r := fun r e => hs ⟨r, e⟩
  by_cases hw : t.verdict = .widens
  · refine ⟨_, Mediation.visible_widens v ts hw, ?_⟩
    split
    · exact Spared.streamPred.nil
    · obtain rfl := Mediation.widens_char ht hw
      show Spared (String.utf8EncodeChar '\uFE0F')
      rw [← utf8_eq_utf8EncodeChar]
      exact
        spared_utf8 _
          (by
            unfold Printable; decide)
  · exact ⟨_, Mediation.visible_other v ts hr hs' hw, spared_shown t ht hz hr hs'⟩

/-- **What clients are shown of any output keeps what XTSAVE saved in them until a RIS, which
empties it**, from a boundary to a boundary, whatever the terminal they are shown it of. -/
theorem slots_visible :
    ∀ (ts : List Stream.Token) (v : Vt),
      (∀ t ∈ ts, t.Ok) →
        Remaps (fun s => if ts.any Stream.Token.resets then {} else s)
          (Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
            Vt.getSlots Vt.repeats v ts)
  | [], _, _ => fun _ hg hu => ⟨hg, hu, rfl⟩
  | t :: ts, v, hok => by
    have ht := hok t List.mem_cons_self
    have hts : ∀ t' ∈ ts, t'.Ok := fun t' h => hok t' (List.mem_cons_of_mem _ h)
    have hg :
      ∀ s : Slots,
        (if (t :: ts).any Stream.Token.resets then {} else s) =
          if ts.any Stream.Token.resets then {} else if t.resets then {} else s := by
      intro s
      rw [List.any_cons]
      cases t.resets <;> cases ts.any Stream.Token.resets <;> rfl
    by_cases hz : t.resets = true
    · obtain ⟨hv, hs⟩ := resets_shown ht hz
      have h1 : t.verdict ≠ .repeated := by rcases hv with hv | hv <;> rw [hv] <;> nofun
      have h2 : ∀ r, t.verdict ≠ .restates r := by
        intro r
        rcases hv with hv | hv <;> rw [hv] <;> nofun
      have h3 : t.verdict ≠ .widens := by rcases hv with hv | hv <;> rw [hv] <;> nofun
      rw [Mediation.visible_other v ts h1 h2 h3, hs]
      refine Remaps.append (fun w hg' hu' => ?_) (slots_visible ts _ hts) hg
      rw [Conform.esc_feed_ground 0x63 hg' hu' rfl rfl, hz]
      exact ⟨rfl, rfl, rfl⟩
    have hz : t.resets = false := by simpa using hz
    obtain ⟨head, e, hsp⟩ := visible_spared ts v ht hz
    rw [e]
    exact Remaps.append (hsp.remaps hz) (slots_visible ts _ hts) hg

/-! ## A repaint restores its terminal -/

/-! ## A terminal that re-arms is what its repaint restores -/

/-- `endsJoining` decides `Vt.EndsJoining`. -/
theorem endsJoining_iff (row : Row) (cols : Nat) :
    endsJoining row cols = true ↔ EndsJoining row cols := by
  unfold endsJoining EndsJoining Row.at
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff, and_assoc]

/-- A row of the grid the renderer reads as ending joining, empty past the grid's end, is one
`getRow` reads as ending joining. -/
theorem ends_getRow {v : Vt} {y : Nat} (h : endsJoining (v.grid.getD y #[]) v.cols = true) :
    EndsJoining (v.getRow y) v.cols := by
  by_cases hy : y < v.grid.size
  · have hr : v.getRow y = v.grid.getD y #[] := by
      unfold Vt.getRow
      simp only [Array.getD, hy, dite_true]
    rw [hr]
    exact (endsJoining_iff _ _).1 h
  · have he : v.grid.getD y #[] = #[] := by simp only [Array.getD, hy, dite_false]
    rw [he, endsJoining_empty] at h
    cases h

/-- Leaving the alternate screen with `?1049l` between sequences and characters shows the main
screen stashed with it, as wide as before. -/
theorem leave_shows_main {v : Vt} {g : Array Row} {s : Saved} (hg : v.pstate = .ground)
    (hu : v.u8need = 0) (halt : v.altGrid = some (g, s)) :
    (v.feed (Ref.Seq.bytes (.set .alt false))).grid = g ∧
      (v.feed (Ref.Seq.bytes (.set .alt false))).cols = v.cols := by
  rw [show Ref.Seq.bytes (.set .alt false) = modeSet 1049 false by decide +kernel,
    modeSet_feed_eq 1049 false (by decide) (by decide) hg hu]
  show v.leaveAlt.grid = g ∧ v.leaveAlt.cols = v.cols
  unfold Vt.leaveAlt Vt.restoreCursor Vt.restoreFrom Vt.toMain
  rw [halt]
  exact ⟨rfl, rfl⟩

/-- **A terminal that re-arms, between sequences and characters, is what its repaint restores**:
neither its cursor nor the stashed main screen's waits after a row that ends joining. -/
theorem unjoin_of_rearms {v : Vt} (hb : v.atBoundary = true)
    (h :
      Rearms Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.cursorHolds Vt.atBoundary
        Vt.stashedCursor v) :
    unjoin v = v := by
  obtain ⟨hcur, hstash⟩ := h hb
  have hgu : v.pstate = .ground ∧ v.u8need = 0 := by
    unfold Vt.atBoundary at hb
    simpa using hb
  have hc :
    (v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols) = v.cursor.pending := by
    cases hp : v.cursor.pending
    · rfl
    · cases hj : endsJoining (v.grid.getD v.cursor.y #[]) v.cols
      · rfl
      · exact absurd (ends_getRow hj) (hcur hp)
  have hpj : (v.cursor.pending && endsJoining (v.grid.getD v.cursor.y #[]) v.cols) = false := by
    cases hp : v.cursor.pending
    · rfl
    · cases hj : endsJoining (v.grid.getD v.cursor.y #[]) v.cols
      · rfl
      · exact absurd (ends_getRow hj) (hcur hp)
  have ha : v.altGrid.map (fun p => (p.1, unjoined v.cols p.1 p.2)) = v.altGrid := by
    cases halt : v.altGrid with
    | none => rfl
    | some p =>
      obtain ⟨g, s⟩ := p
      show some (g, unjoined v.cols g s) = some (g, s)
      unfold unjoined
      cases hp : s.cur.pending
      · rfl
      · cases hj : endsJoining (g.getD s.cur.y #[]) v.cols
        · rfl
        · obtain ⟨hlg, hlc⟩ := leave_shows_main hgu.1 hgu.2 halt
          refine
            absurd ?_
              (hstash s.ref
                (by
                  rw [Vt.stashedCursor, halt]; rfl)
                hp)
          show EndsJoining ((v.feed _).getRow s.cur.y) v.cols
          rw [← hlc]
          apply ends_getRow
          rw [hlg, hlc]
          exact hj
  unfold unjoin
  rw [hc, hpj, Bool.not_false, Bool.and_true, ha]

/-- What a terminal's repaint restores of it keeps its `Sticky` fields. -/
theorem stick_unjoin (v : Vt) : stick (unjoin v) = stick v := by
  unfold unjoin stick
  simp only [Option.isSome_map]

/-- **A repaint as one synchronized update restores its terminal** (`Restores`): the closing bracket
only ends the update (`feed_synced`), so the receiver holds the pen, the modes, the mouse protocol a
program sets, the sticky fields and a boundary as the repaint leaves them (`restore_pen_any`,
`restore_modes_unmoused`, `restore_modes_any`, `restore_sticky_any`, `restore_quiesced_any`), what
XTSAVE saved in it (`synced_slots`), and keeps that under what clients are shown of later output
until a RIS empties it (`slots_visible`). A live receiver of a live terminal's size is bare alike
with the terminal once its partial parser state is forgotten and its waits after a row that ends
joining are dropped (`restore_bare_quiesce`, `unjoin`), which shows its screen, and, the terminal
between sequences and characters, which re-arms (`unjoin_of_rearms`), stays bare alike with it under
any output and what clients are shown of it (`lockstep`, `restates_bare`). -/
theorem synced_restores (v w : Vt)
    (rearms :
      Rearms Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.cursorHolds Vt.atBoundary
        Vt.stashedCursor v) :
    Restores LiveReachableVt Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getPen
      Vt.getModes Vt.getSlots stick Vt.atBoundary Vt.repeats v w (w.feed (synced v)) := by
  have hsl := synced_slots v w
  have hlu : LiveReachableVt w → LiveReachableVt (w.feed (synced v)) := fun hw => Live.feed hw _
  rw [feed_synced v w] at hsl hlu ⊢
  obtain ⟨hcols, hrows, hlive⟩ := syncBegin_keeps w
  have hpen := restore_pen_any v (w.feed syncBegin)
  have hmod := restore_modes_unmoused v (w.feed syncBegin)
  have hmouse := congrArg Modes.mouse (restore_modes_any v (w.feed syncBegin))
  obtain ⟨hp, hn⟩ := restore_quiesced_any v (w.feed syncBegin)
  have hst := restore_sticky_any v (w.feed syncBegin)
  have hbq := restore_bare_quiesce v (w.feed syncBegin)
  generalize (w.feed syncBegin).feed (restore v) = U at *
  refine
    ⟨hpen, hmod, fun hm => hmouse.trans ?_, (atBoundary_iff _).2 ⟨hp, hn⟩, hsl, fun ts hts => ?_,
      fun height hlt hbot hfits => hst (hrows.trans height) hlt hbot hfits, fun hv hw hc hr => ?_⟩
  · show keptMouse v.modes.mouse = v.modes.mouse
    rcases hm with h | h | h | h | h <;> rw [show v.modes.mouse = _ from h] <;> decide
  · exact
      (slots_visible ts v hts { U with modes := { U.modes with synchronized := false } } hp
            hn).2.2.trans
        (congrArg (fun s => if ts.any Stream.Token.resets then {} else s) hsl)
  · have hbu :
      bare { U with modes := { U.modes with synchronized := false } } = bare (unjoin v.quiesce) :=
      hbq hv (hlive hw) (hcols.trans hc) (hrows.trans hr)
    obtain ⟨s1, s2, s3, s4, s5⟩ := shows_bare hbu
    refine ⟨⟨s1, s2, s3, s4, s5.trans (stick_unjoin _)⟩, fun hb ts hts => ?_⟩
    rw [quiesce_of_atBoundary (u8Ok_of_liveReachable hv) hb, unjoin_of_rearms hb rearms] at hbu
    have h :=
      lockstep (fun _ _ hb' h' t ok r hr => restates_bare hb' h' t ok r hr) ts hts hv (hlu hw) hb
        hbu.symm
    exact
      ⟨shows_bare h.symm, (congrArg Vt.getPen h).symm, (congrArg Vt.getModes h).symm,
        (congrArg Vt.atBoundary h).symm⟩

/-- **A repaint restores its terminal** that re-arms (`Rearms`), streamed at any positive budget as
one synchronized update (`synced_restores`). -/
theorem restores (budget : Nat) (positive : 0 < budget) (v w : Vt)
    (rearms :
      Rearms Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.cursorHolds Vt.atBoundary
        Vt.stashedCursor v) :
    ∃ bytes,
      Replay.Emits Replay.next budget (Replay.start v) bytes ∧
        Restores LiveReachableVt Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getPen
          Vt.getModes Vt.getSlots stick Vt.atBoundary Vt.repeats v w (w.feed bytes) := by
  refine ⟨synced v, ?_, synced_restores v w rearms⟩
  rw [← Replay.start_faithful v]
  exact Replay.emits_remaining budget positive (Replay.start v)

end Terminal.Render
