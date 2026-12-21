module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # A restore stream leaves the parser in ground

The replay's target is
`(Vt.init v.cols v.rows).feed (restore v) ≃ v`. This file proves the
parser lemmas of that `≃`: each construct `restore` emits, fed from
`.ground`, returns there. `restore_quiesced_any` (`packages/terminal/Terminal/Proofs/Render/Sticky.lean`)
assembles them into the whole-stream claim for any receiver.

The ladder is compositional, which is the point:

* `Ends bs` — "from ground, `bs` returns to ground". `Ends.append` makes
  it closed under `++`, and `restore` is a concatenation, so a whole-stream
  claim is assembled from one lemma per emitted construct
  (`ends_csiNum`, `ends_penSgr`, `ends_osc`, …).
* Each construct's lemma is proved from the byte facts of the emitters
  (`digits_range`, `utf8_no_ctl`) — which only exist because `Render`
  builds `List UInt8` rather than `String`s (see that module's header).

Screen contents, cursor and pen are later rungs (`restore_cursor_any`,
`restore_grid_any`).
-/

namespace Terminal.Render

open Terminal.Vt

/-! ## Byte facts about the emitters -/

/-- Every digit byte is an ASCII digit — so it is a CSI *parameter*
byte, never a final or a control. -/
theorem digits_range (n : Nat) : ∀ b ∈ digits n, 0x30 ≤ b ∧ b ≤ 0x39 := by
  induction n using digits.induct with
  | case1 n h =>
    intro b hb
    rw [digits] at hb
    simp only [ite_eq_left h, List.mem_singleton] at hb
    subst hb
    have h8 : (0x30 + n) < 256 := by omega
    refine ⟨UInt8.le_iff_toNat_le.mpr ?_, UInt8.le_iff_toNat_le.mpr ?_⟩
    · simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h8]
    · simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h8]
      omega
  | case2 n h ih =>
    intro b hb
    rw [digits] at hb
    simp only [ite_eq_right h, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hb
    · exact ih b hb
    · subst hb
      have hlt : n % 10 < 10 := Nat.mod_lt _ (by omega)
      have h8 : (0x30 + n % 10) < 256 := by omega
      refine ⟨UInt8.le_iff_toNat_le.mpr ?_, UInt8.le_iff_toNat_le.mpr ?_⟩
      · simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h8]
      · simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h8]
        omega

/-- `safeChar` yields a printable character: no C0 or C1 control and no DEL. -/
theorem safeChar_printable (c : Char) : Printable (safeChar c) := by
  unfold safeChar
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true] at h
    unfold Printable
    omega

/-- `safeChar` never yields a C0 control or DEL. -/
theorem safeChar_ge (c : Char) : (safeChar c).toNat ≥ 0x20 ∧ (safeChar c).toNat ≠ 0x7F :=
  ⟨(safeChar_printable c).1, (safeChar_printable c).2.1⟩

/-- `textChar` yields no C0 control, DEL or C1 control. -/
theorem textChar_safe (c : Char) :
    0x20 ≤ (textChar c).toNat ∧
      (textChar c).toNat ≠ 0x7F ∧ ¬(0x80 ≤ (textChar c).toNat ∧ (textChar c).toNat < 0xA0) := by
  unfold textChar
  split
  · decide
  · exact safeChar_printable c

/-- A byte built by `UInt8.ofNat` from an in-range non-control number is
a non-control byte. The bridge from the emitters' arithmetic to byte
facts. -/
theorem ofNat_no_ctl (m : Nat) (h20 : 0x20 ≤ m) (hlt : m < 256) (h7 : m ≠ 0x7F) :
    (UInt8.ofNat m) ≥ 0x20 ∧ (UInt8.ofNat m) ≠ 0x7F := by
  have htn : (UInt8.ofNat m).toNat = m := by simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  refine
    ⟨UInt8.le_iff_toNat_le.mpr
        (by
          rw [htn]; simpa using h20),
      ?_⟩
  intro hcon
  have := congrArg UInt8.toNat hcon
  rw [htn] at this
  simp at this
  exact h7 this

/-- Every byte of a UTF-8 encoding of a non-control codepoint is itself
non-control: ASCII ≥ 0x20 stays put, and every lead/continuation byte of
a multi-byte sequence is ≥ 0x80. So printable text can never smuggle an
ESC (or any C0) into the stream. -/
theorem utf8_no_ctl (c : Char) (h : c.toNat ≥ 0x20) (h7 : c.toNat ≠ 0x7F) :
    ∀ b ∈ utf8 c, b ≥ 0x20 ∧ b ≠ 0x7F := by
  intro b hb
  unfold utf8 at hb
  dsimp only at hb
  -- the clamp makes every branch's arithmetic omega-visible; the branch
  -- conditions land as inaccessible hypotheses, which omega still reads
  have hm1 : min c.toNat 0x10FFFF % 64 < 64 := Nat.mod_lt _ (by omega)
  have hm2 : min c.toNat 0x10FFFF / 64 % 64 < 64 := Nat.mod_lt _ (by omega)
  have hm3 : min c.toNat 0x10FFFF / 4096 % 64 < 64 := Nat.mod_lt _ (by omega)
  repeat' split at hb
  all_goals simp only [List.mem_cons] at hb
  -- rcases substitutes `b` itself in the multi-byte cases; the 1-byte
  -- case is a bare equality, so the subst there is the `try`
  all_goals repeat' rcases hb with hb | hb
  all_goals try subst hb
  all_goals exact ofNat_no_ctl _ (by omega) (by omega) (by omega)

/-- …and therefore of a whole scrubbed char list. -/
theorem utf8s_no_ctl (cs : List Char) : ∀ b ∈ utf8s cs, b ≥ 0x20 ∧ b ≠ 0x7F := by
  intro b hb
  unfold utf8s at hb
  obtain ⟨c, -, hmem⟩ := List.mem_flatMap.mp hb
  obtain ⟨hge, hne⟩ := safeChar_ge c
  exact utf8_no_ctl (safeChar c) hge hne b hmem

/-- `safeChar` keeps every codepoint that is neither a C0 control nor DEL. -/
theorem safeChar_eq_self {c : Char} (h : Printable c) : safeChar c = c := by
  obtain ⟨h0, h7, h1⟩ := h
  have h : (c.toNat < 0x20 || c.toNat == 0x7F || (0x80 ≤ c.toNat && c.toNat < 0xA0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
      Bool.and_eq_false_iff]
    omega
  simp [safeChar, h]

/-- `textChar` is the specification's `scrub`. -/
theorem textChar_eq_scrub (c : Char) : textChar c = scrub c := by
  unfold textChar safeChar scrub Printable
  grind

/-- `safeChar` keeps a scrubbed character. -/
theorem safeChar_scrub (c : Char) : safeChar (scrub c) = scrub c := by
  rw [← textChar_eq_scrub]
  exact safeChar_eq_self (textChar_safe c)

/-- `utf8s` is the UTF-8 encoding of the scrubbed characters, one codepoint at a time. -/
theorem utf8s_eq_flatMap (cs : List Char) : utf8s cs = (cs.map safeChar).flatMap utf8 := by
  simp [utf8s, List.flatMap_map]

theorem utf8s_no_esc (cs : List Char) : ∀ b ∈ utf8s cs, b ≠ 0x1B := by
  intro b hb; have := utf8s_no_ctl cs b hb; grind

theorem utf8s_cons (c : Char) (cs : List Char) :
    utf8s (c :: cs) = utf8 (safeChar c) ++ utf8s cs := by simp only [utf8s, List.flatMap_cons]

/-- Each scrubbed Unicode scalar occupies at most four bytes. -/
theorem utf8s_length_le (cs : List Char) : (utf8s cs).length ≤ 4 * cs.length := by
  induction cs with
  | nil => simp [utf8s]
  | cons c cs
    ih =>
    have scalar : (utf8 (safeChar c)).length ≤ 4 := by
      unfold utf8
      dsimp only
      split <;> (try split) <;> (try split) <;> simp
    simp only [utf8s, List.flatMap_cons, List.length_append, List.length_cons] at *
    omega

/-! ## `Ends`: the compositional core

`Ends bs` is exactly the property that composes over `++`, which is what
lets a whole-stream claim be assembled construct by construct instead of by
tracing a whole restore stream.
-/

/-- From a ground parser, feeding `bs` returns to a ground parser: no
restore stream can leave a client wedged mid-sequence, eating the
application's next output.

Scoped to `pstate`, which composes over `++`; the whole-stream claim, for any receiver, is
`restore_quiesced_any`. -/
def Ends (bs : Bytes) : Prop := ∀ v : Vt, v.pstate = .ground → (v.feed bs).pstate = .ground

theorem Ends.nil : Ends [] := fun _ h => h

/-- The composition law. `Vt.feed` is a `foldl`, so this is
`List.foldl_append` plus transitivity. -/
theorem Ends.append {a b : Bytes} (ha : Ends a) (hb : Ends b) : Ends (a ++ b) := by
  intro v h
  rw [feed_append]
  exact hb (v.feed a) (ha v h)

/-- SGR 0, the bytes a history line that leaves a background other than the default ends in. -/
theorem sgr0_eq : csiNum 0 0x6D = [0x1B, 0x5B, 0x30, 0x6D] := by
  rw [csiNum, digits, ite_eq_left (by decide)]
  rfl

/-- **The shape all three stream layers share.**

`Ends`, `Quiet` and `Keeps` are predicates on a byte string, each closed under
concatenation. Everything derived follows from `nil` and `append` alone, so those
two are the bundle and the combinators are generic.

The boundary is deliberate: only the *combinators* generalize, and `Keeps` is what
shows why. `Ends.text` and `Quiet.text` both say an ESC-free run is harmless, but
the same statement for `Keeps` is **false** — printable bytes are exactly what
writes cells. A shared instance ladder would have had to weaken to accommodate
that, and the same trap waits from the other direction
(`modesAnsi`'s DECOM branch is hypothesis-free for `Ends` and hypothesis-bearing
for `Quiet`). -/
structure StreamPred (P : Bytes → Prop) : Prop where
  nil : P []
  append : ∀ {a b : Bytes}, P a → P b → P (a ++ b)

namespace StreamPred

theorem append3 {P : Bytes → Prop} (hP : StreamPred P) {a b c : Bytes} (ha : P a) (hb : P b)
    (hc : P c) : P (a ++ b ++ c) := hP.append (hP.append ha hb) hc

theorem append4 {P : Bytes → Prop} (hP : StreamPred P) {a b c d : Bytes}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) : P (a ++ b ++ c ++ d) :=
  hP.append (hP.append3 ha hb hc) hd

/-- Both branches, with the condition available — a guarded emit is what proves a
mode number is not the one that would break the claim, so the branch hypotheses
have to be able to use it (`Quiet`'s DECOM branch, `Keeps`'s screen-switch
branch). -/
theorem ite {P : Bytes → Prop} (_hP : StreamPred P) {c : Prop} [Decidable c]
    {a b : Bytes} (ha : c → P a) (hb : ¬c → P b) : P (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ha h
  · rw [ite_eq_right h]; exact hb h

theorem flatMap {P : Bytes → Prop} (hP : StreamPred P) {α : Type} {f : α → Bytes}
    {l : List α} (h : ∀ a, P (f a)) : P (l.flatMap f) := by
  induction l with
  | nil => exact hP.nil
  | cons a as ih =>
    rw [List.flatMap_cons]
    exact hP.append (h a) ih

/-- The painter's traversal preserves any stream predicate supported by its
primitive emissions. Text safety stays a premise: preserving the grid, for
example, cannot supply it. The pen accumulator remains unrestricted. -/
theorem rowAnsi {P : Bytes → Prop} (hP : StreamPred P)
    (hpen : ∀ p, P (penSgr p)) (hbase : ∀ ch, P (utf8 (safeChar ch)))
    (hmarks : ∀ cs, P (utf8s cs))
    (row : Row) (p : Pen) : P (Terminal.Render.rowAnsi row p).1 := by
  unfold Terminal.Render.rowAnsi
  rw [← Array.foldl_toList]
  refine invariant_foldl (fun acc => P acc.1) _ ?_ row.toList ([], p) hP.nil
  rintro ⟨s, pen⟩ c hacc
  unfold rowSlot
  dsimp only
  split
  · exact hacc
  · apply hP.append
    · split
      · exact hacc
      · exact hP.append hacc (hpen c.pen)
    · exact hP.append (hbase _) (hmarks c.marks)

/-- The cells a row holds back, each written at its column in its pen. -/
theorem heldAnsi {P : Bytes → Prop} (hP : StreamPred P) (hcha : ∀ n, P (csiNum n 0x47))
    (hpen : ∀ p, P (penSgr p)) (hcell : ∀ c, P (cellText c)) (row : Row) (pen : Pen) :
    P (Terminal.Render.heldAnsi row pen).1 := by
  unfold Terminal.Render.heldAnsi
  refine invariant_foldl (fun acc => P acc.1) _ ?_ _ ([], pen) hP.nil
  rintro ⟨s, q⟩ x hacc
  exact hP.append3 (hP.append hacc (hcha _)) (hP.ite (fun _ => hP.nil) fun _ => hpen _) (hcell _)

/-- A row's paint: the row with the cells it holds back blank, then those cells. -/
theorem rowPaint {P : Bytes → Prop} (hP : StreamPred P)
    (hpen : ∀ p, P (penSgr p)) (hbase : ∀ ch, P (utf8 (safeChar ch)))
    (hmarks : ∀ cs, P (utf8s cs)) (hcha : ∀ n, P (csiNum n 0x47))
    (row : Row) (p : Pen) : P (Terminal.Render.rowPaint row p).1 :=
  hP.append (hP.rowAnsi hpen hbase hmarks _ _)
    (hP.heldAnsi hcha hpen (fun _ => hP.append (hbase _) (hmarks _)) _ _)

theorem joinCRLF {P : Bytes → Prop} (hP : StreamPred P) (hcrlf : P [0x0D, 0x0A]) :
    ∀ (l : List Bytes), (∀ bs ∈ l, P bs) → P (Terminal.Render.joinCRLF l)
  | [], _ => hP.nil
  | [b], h => by
    unfold Terminal.Render.joinCRLF
    exact h b (by simp)
  | b :: c :: bs, h => by
    unfold Terminal.Render.joinCRLF
    exact hP.append (hP.append (h b (by simp)) hcrlf)
      (hP.joinCRLF hcrlf (c :: bs) (fun x hx => h x (by simp [hx])))

/-- Row predicates lift through the grid painter, including its reset, home and
separators. No receiver invariant or bound on the source grid is introduced. -/
theorem gridAnsi {P : Bytes → Prop} (hP : StreamPred P)
    (hreset : P (csiNum 0 0x6D)) (hhome : P (csiB ++ [0x48]))
    (hcrlf : P [0x0D, 0x0A]) (hrow : ∀ row p, P (Terminal.Render.rowPaint row p).1)
    (grid : Array Row) : P (Terminal.Render.gridAnsi grid) := by
  unfold Terminal.Render.gridAnsi
  dsimp only
  apply hP.append hreset
  apply hP.append hhome
  apply hP.joinCRLF hcrlf
  simp only [List.mem_reverse]
  rw [← Array.foldl_toList]
  refine invariant_foldl (fun acc => ∀ bs ∈ acc.1, P bs) _ ?_ grid.toList
    (([], ({} : Pen))) (by intro bs hbs; simp at hbs)
  intro acc row hacc bs hbs
  dsimp only at hbs
  rcases List.mem_cons.mp hbs with h | h
  · subst h
    exact hrow row acc.2
  · exact hacc bs h

/-- Row predicates lift through the history lines: each line's paint, the SGR 0 a line can end
in and its CR LF. -/
theorem historyLines {P : Bytes → Prop} (hP : StreamPred P) (hreset : P (csiNum 0 0x6D))
    (hcrlf : P [0x0D, 0x0A]) (hrow : ∀ row p, P (Terminal.Render.rowPaint row p).1) :
    ∀ (ls : List (Row × End)) (pen : Pen),
      P (Terminal.Render.historyLines Terminal.Render.rowPaint ls pen)
  | [], _ => by
    rw [Terminal.Render.historyLines]
    exact hP.nil
  | (_, _) :: rest, _ => by
    rw [Terminal.Render.historyLines]
    exact
      hP.append4 (hrow _ _) (hP.ite (fun _ => hP.nil) fun _ => sgr0_eq ▸ hreset) hcrlf
        (hP.historyLines hreset hcrlf hrow rest _)

/-- Row predicates lift through the paint of the history push: its reset, home and lines. -/
theorem historyPaint {P : Bytes → Prop} (hP : StreamPred P) (hreset : P (csiNum 0 0x6D))
    (hhome : P (csiB ++ [0x48])) (hcrlf : P [0x0D, 0x0A])
    (hrow : ∀ row p, P (Terminal.Render.rowPaint row p).1) (ls : List (Row × End)) :
    P (csiNum 0 0x6D ++
        (csiB ++ [0x48] ++ Terminal.Render.historyLines Terminal.Render.rowPaint ls {})) :=
  hP.append hreset (hP.append hhome (hP.historyLines hreset hcrlf hrow ls {}))

/-! ### The restore stages, once for every stream predicate

Each stage is a fixed concatenation of constructs, so a predicate closed under `++`
holds of it when it holds of the constructs the stage emits. A layer supplies only
those constructs, with whatever side conditions its own claim needs. -/

theorem modeSet {P : Bytes → Prop} (_hP : StreamPred P) {n : Nat}
    (h : ∀ f : UInt8, (f = 0x68 ∨ f = 0x6C) → P (csiPriv n f)) (on : Bool) :
    P (Terminal.Render.modeSet n on) := by
  cases on
  · exact h _ (Or.inr rfl)
  · exact h _ (Or.inl rfl)

theorem irm {P : Bytes → Prop} (_hP : StreamPred P)
    (h : ∀ f : UInt8, (f = 0x68 ∨ f = 0x6C) → P (csiNum 4 f)) (on : Bool) :
    P (csiNum 4 (if on then 0x68 else 0x6C)) := by
  cases on
  · exact h _ (Or.inr rfl)
  · exact h _ (Or.inl rfl)

theorem charsetAnsi {P : Bytes → Prop} (hP : StreamPred P)
    (h : ∀ i x : UInt8, (i = 0x28 ∨ i = 0x29) → (x = 0x30 ∨ x = 0x42) → P (escCharset i x))
    (hso : P [0x0E]) (v : Vt) : P (Terminal.Render.charsetAnsi v) :=
  hP.append3 (hP.ite (fun _ => h _ _ (.inl rfl) (.inl rfl)) fun _ => h _ _ (.inl rfl) (.inr rfl))
    (hP.ite (fun _ => h _ _ (.inr rfl) (.inl rfl)) fun _ => h _ _ (.inr rfl) (.inr rfl))
    (hP.ite (fun _ => hso) fun _ => hP.nil)

/-- Origin mode off after a park that set it. -/
theorem originOffAnsi {P : Bytes → Prop} (hP : StreamPred P)
    (hoff : P (Terminal.Render.modeSet 6 false)) (s : Saved) :
    P (Terminal.Render.originOffAnsi s) :=
  hP.ite (fun _ => hoff) fun _ => hP.nil

theorem cursorAnsi {P : Bytes → Prop} (hP : StreamPred P) (hcup : ∀ a b, P (csiNum2 a b 0x48))
    (v : Vt) : P (Terminal.Render.cursorAnsi v) :=
  hP.ite (fun _ => hcup _ _) fun _ => hcup _ _

theorem regionAnsi {P : Bytes → Prop} (hP : StreamPred P) (hstbm : ∀ a b, P (csiNum2 a b 0x72))
    (v : Vt) : P (Terminal.Render.regionAnsi v) :=
  hP.ite (fun _ => hP.nil) fun _ => hstbm _ _

theorem tabsAnsi {P : Bytes → Prop} (hP : StreamPred P) (htbc : P (csiNum 3 0x67))
    (hcha : ∀ n, P (csiNum n 0x47)) (hhts : P (escSeq 0x48)) (v : Vt) :
    P (Terminal.Render.tabsAnsi v) :=
  hP.append htbc (hP.flatMap fun _ => hP.append (hcha _) hhts)

/-- The margin cell's repaint, alone or between autowrap off and on. -/
theorem heldText {P : Bytes → Prop} (hP : StreamPred P) (hcell : ∀ c, P (cellText c))
    (h7 : ∀ on, P (Terminal.Render.modeSet 7 on)) (cur : Cursor) (c : Cell) :
    P (Terminal.Render.heldText cur c) :=
  hP.ite (fun _ => hcell _) fun _ => hP.append3 (h7 _) (hcell _) (h7 _)

theorem pendingAnsi {P : Bytes → Prop} (hP : StreamPred P) (hcup : ∀ a b, P (csiNum2 a b 0x48))
    (hpen : ∀ p, P (penSgr p)) (hcell : ∀ c, P (cellText c))
    (h7 : ∀ on, P (Terminal.Render.modeSet 7 on)) (cols : Nat) (grid : Array Row) (cur : Cursor)
    (row : Nat) (pen : Pen) : P (Terminal.Render.pendingAnsi cols grid cur row pen) :=
  hP.ite (fun _ => hP.append4 (hcup _ _) (hpen _) (hP.heldText hcell h7 _ _) (hpen _)) fun _ =>
    hP.nil

theorem pendingColAnsi {P : Bytes → Prop} (hP : StreamPred P) (hcha : ∀ n, P (csiNum n 0x47))
    (hpen : ∀ p, P (penSgr p)) (hcell : ∀ c, P (cellText c))
    (h7 : ∀ on, P (Terminal.Render.modeSet 7 on)) (cols : Nat) (grid : Array Row) (cur : Cursor)
    (pen : Pen) : P (Terminal.Render.pendingColAnsi cols grid cur pen) :=
  hP.ite (fun _ => hP.append4 (hcha _) (hpen _) (hP.heldText hcell h7 _ _) (hpen _)) fun _ =>
    hP.nil

/-- The DECRC of the slot that keeps a cursor outside the scroll region, with the other screen
shown for it alone when the slot is that screen's. -/
theorem anchorAnsi {P : Bytes → Prop} (hP : StreamPred P) (hrc : P (escSeq 0x38))
    (h47 : ∀ f : UInt8, (f = 0x68 ∨ f = 0x6C) → P (csiPriv 47 f)) (v : Vt) :
    P (Terminal.Render.anchorAnsi v) := by
  unfold Terminal.Render.anchorAnsi
  refine hP.ite (fun _ => hrc) fun _ => ?_
  split
  · exact hP.append3 (hP.modeSet h47 true) hrc (hP.modeSet h47 false)
  · exact hP.append3 (hP.modeSet h47 false) hrc (hP.modeSet h47 true)

theorem rowMoveAnsi {P : Bytes → Prop} (hP : StreamPred P) (hcuu : ∀ n, P (csiNum n 0x41))
    (hcud : ∀ n, P (csiNum n 0x42)) (a b : Nat) : P (Terminal.Render.rowMoveAnsi a b) :=
  hP.ite (fun _ => hcuu _) fun _ => hP.ite (fun _ => hcud _) fun _ => hP.nil

/-- A cursor outside the scroll region brought back from its slot: the DECRC, the row's CUU or
CUD, the column's CHA, the deferred-wrap repaint between its preparation and its finish or else
SI, then the character sets and the pen. -/
theorem outsideAnsi {P : Bytes → Prop} (hP : StreamPred P) (hrc : P (escSeq 0x38))
    (h47 : ∀ f : UInt8, (f = 0x68 ∨ f = 0x6C) → P (csiPriv 47 f))
    (hcuu : ∀ n, P (csiNum n 0x41)) (hcud : ∀ n, P (csiNum n 0x42))
    (hcha : ∀ n, P (csiNum n 0x47)) (h7 : ∀ on, P (Terminal.Render.modeSet 7 on))
    (hirm : ∀ f : UInt8, (f = 0x68 ∨ f = 0x6C) → P (csiNum 4 f))
    (hcs : ∀ i x : UInt8, (i = 0x28 ∨ i = 0x29) → (x = 0x30 ∨ x = 0x42) → P (escCharset i x))
    (hso : P [0x0E]) (hsi : P [0x0F]) (hpen : ∀ p, P (penSgr p))
    (hpcol : ∀ cols grid cur pen, P (Terminal.Render.pendingColAnsi cols grid cur pen)) (v : Vt) :
    P (Terminal.Render.outsideAnsi v) := by
  unfold Terminal.Render.outsideAnsi
  refine hP.ite (fun _ => ?_) fun _ => hP.nil
  refine
    hP.append
      (hP.append
        (hP.append4 (hP.anchorAnsi hrc h47 v) (hP.rowMoveAnsi hcuu hcud _ _) (hcha _)
          (hP.ite (fun _ => ?_) fun _ => hsi))
        (hP.charsetAnsi hcs hso v))
      (hpen _)
  exact
    hP.append
      (hP.append
        (hP.append
          (hP.append4 (hP.append (h7 true) (hirm _ (.inr rfl)))
            (hcs _ _ (.inl rfl) (.inr rfl)) (hcs _ _ (.inr rfl) (.inr rfl)) hsi)
          (hpcol _ _ _ _))
        (h7 _))
      (hP.irm hirm _)

/-- A saved cursor's park: the saved origin mode, the pen, the address and the deferred-wrap
repaint. -/
theorem parkAnsi {P : Bytes → Prop} (hP : StreamPred P) (hon : P (Terminal.Render.modeSet 6 true))
    (hpen : ∀ p, P (penSgr p)) (hcup : ∀ a b, P (csiNum2 a b 0x48))
    (hpend : ∀ cols grid cur row pen, P (Terminal.Render.pendingAnsi cols grid cur row pen))
    (cols : Nat) (grid : Array Row) (s : Saved) : P (Terminal.Render.parkAnsi cols grid s) :=
  hP.append4 (hP.ite (fun _ => hon) fun _ => hP.nil) (hpen _) (hcup _ _) (hpend _ _ _ _ _)

/-- A save with the saved character sets around it: those sets designated and shifted, the save,
then ASCII in both slots and G0 shifted in. -/
theorem charsetsAround {P : Bytes → Prop} (hP : StreamPred P)
    (h : ∀ i x : UInt8, (i = 0x28 ∨ i = 0x29) → (x = 0x30 ∨ x = 0x42) → P (escCharset i x))
    (hso : P [0x0E]) (hsi : P [0x0F]) (s : Saved) {save : Bytes} (hsave : P save) :
    P (Terminal.Render.charsetsAround s save) := by
  unfold Terminal.Render.charsetsAround
  split
  · refine hP.append (hP.append (hP.append (hP.append (hP.append3 ?_ ?_ ?_) hsave) ?_) ?_) hsi
    · exact hP.ite (fun _ => h _ _ (.inl rfl) (.inl rfl)) fun _ => hP.nil
    · exact hP.ite (fun _ => h _ _ (.inr rfl) (.inl rfl)) fun _ => hP.nil
    · exact hP.ite (fun _ => hso) fun _ => hP.nil
    · exact h _ _ (.inl rfl) (.inr rfl)
    · exact h _ _ (.inr rfl) (.inr rfl)
  · exact hsave

/-- The cells a row holds back, each erased where it stands. -/
theorem heldEraseAnsi {P : Bytes → Prop} (hP : StreamPred P) (hcup : ∀ a b, P (csiNum2 a b 0x48))
    (hech : P (csiNum 2 0x58)) (row : Row) (y : Nat) :
    P (Terminal.Render.heldEraseAnsi row y) :=
  hP.flatMap fun _ => hP.append (hcup _ _) hech

/-- A slot's park and save, with origin mode off after it and, on a row that ends joining, the
held cells erased before it and written after it. -/
theorem slotAnsi {P : Bytes → Prop} (hP : StreamPred P)
    (hpark : ∀ cols grid s, P (Terminal.Render.parkAnsi cols grid s))
    (hoff : ∀ s, P (Terminal.Render.originOffAnsi s)) (hcup : ∀ a b, P (csiNum2 a b 0x48))
    (hech : P (csiNum 2 0x58)) (hheld : ∀ row pen, P (Terminal.Render.heldAnsi row pen).1)
    (cols : Nat) (grid : Array Row) (s : Saved) {save : Bytes}
    (hsc : P (Terminal.Render.charsetsAround s save)) :
    P (Terminal.Render.slotAnsi cols grid s save) := by
  unfold Terminal.Render.slotAnsi
  exact hP.ite
    (fun _ => hP.append (hP.append (hP.append4 (hP.heldEraseAnsi hcup hech _ _) (hpark _ _ _) hsc
      (hoff _)) (hcup _ _)) (hheld _ _))
    fun _ => hP.append3 (hpark _ _ _) hsc (hoff _)

/-- The DECSC slot, replayed as `slotAnsi` replays a slot with `ESC 7`. -/
theorem savedAnsi {P : Bytes → Prop} (_hP : StreamPred P)
    (hslot : ∀ cols grid s, P (Terminal.Render.slotAnsi cols grid s (escSeq 0x37))) (v : Vt) :
    P (Terminal.Render.savedAnsi v) :=
  hslot _ _ _

/-- The kept alternate screen: `?47h`, `SGR 0`, the clean slate, the paint, the kept DECSC slot
replayed as `savedAnsi` replays the main screen's, and `?47l`. -/
theorem keptAnsi {P : Bytes → Prop} (hP : StreamPred P)
    (h47 : ∀ f : UInt8, (f = 0x68 ∨ f = 0x6C) → P (csiPriv 47 f)) (hreset : P (csiNum 0 0x6D))
    (hclean : P cleanAnsi) (hgrid : ∀ g, P (Terminal.Render.gridAnsi g))
    (hslot : ∀ cols grid s, P (Terminal.Render.slotAnsi cols grid s (escSeq 0x37))) (v : Vt) :
    P (Terminal.Render.keptAnsi v) :=
  hP.append
    (hP.append (hP.append3 (hP.append (h47 _ (.inl rfl)) hreset) hclean (hgrid _))
      (hslot _ _ _))
    (hP.modeSet h47 false)

/-- The mouse protocol's replay: every protocol's reset, then the protocol set, when it is one
a client tracks. -/
theorem mouseAnsi {P : Bytes → Prop} (hP : StreamPred P) (p : Nat)
    (hset :
      ∀ n on, (n = 9 ∨ n = 1000 ∨ n = 1001 ∨ n = 1002 ∨ n = 1003) →
        P (Terminal.Render.modeSet n on))
    (hmouse :
      (p == 9 || p == 1000 || p == 1002 || p == 1003) = true → P (Terminal.Render.modeSet p true)) :
    P (Terminal.Render.mouseAnsi p) := by
  unfold Terminal.Render.mouseAnsi
  refine hP.append ?_ (hP.ite hmouse fun _ => hP.nil)
  refine hP.append ?_ (hset 1003 _ (by decide))
  refine hP.append ?_ (hset 1002 _ (by decide))
  refine hP.append ?_ (hset 1001 _ (by decide))
  exact hP.append (hset 9 _ (by decide)) (hset 1000 _ (by decide))

/-- The mouse encoding's replay: every encoding's reset, then the encoding selected, when one
is. -/
theorem encodingAnsi {P : Bytes → Prop} (hP : StreamPred P) (e : Encoding)
    (hset :
      ∀ n on, (n = 1005 ∨ n = 1006 ∨ n = 1015 ∨ n = 1016) → P (Terminal.Render.modeSet n on)) :
    P (Terminal.Render.encodingAnsi e) := by
  unfold Terminal.Render.encodingAnsi
  refine hP.append ?_ (hP.ite (fun _ => hP.nil) fun hne => hset _ _ ?_)
  · refine hP.append ?_ (hset 1016 _ (by decide))
    refine hP.append ?_ (hset 1015 _ (by decide))
    exact hP.append (hset 1005 _ (by decide)) (hset 1006 _ (by decide))
  · cases e <;> first | exact absurd rfl hne | decide

/-- The mode replay, from the modes it names: the fixed set, the mouse's protocol and encoding,
the session's DECOM, both keypad escapes, IRM either way and the cursor's shape. The chain is
**right**-associated to match `++`; left-associating it makes the elaborator reconcile the two
shapes by unfolding `List.append`, which at a dozen chunks exhausts the heartbeat budget. -/
theorem modesAnsi {P : Bytes → Prop} (hP : StreamPred P) (v : Vt)
    (hset :
      ∀ n on,
        (n = 7 ∨ n = 1 ∨ n = 5 ∨ n = 25 ∨ n = 12 ∨ n = 2004 ∨ n = 9 ∨ n = 1000 ∨ n = 1001 ∨
            n = 1002 ∨ n = 1003 ∨ n = 1005 ∨ n = 1006 ∨ n = 1015 ∨ n = 1016 ∨ n = 1004) →
          P (Terminal.Render.modeSet n on))
    (hmouse :
      (v.modes.mouse == 9 || v.modes.mouse == 1000 || v.modes.mouse == 1002 ||
          v.modes.mouse == 1003) = true →
        P (Terminal.Render.modeSet v.modes.mouse true))
    (hdecom : P (Terminal.Render.modeSet 6 v.modes.origin)) (hkpam : P (escSeq 0x3D))
    (hkpnm : P (escSeq 0x3E))
    (hirm : ∀ on : Bool, P (csiNum 4 (if on then 0x68 else 0x6C)))
    (hshape : P (shapeAnsi v.modes.cursorShape.val)) :
    P (Terminal.Render.modesAnsi v) := by
  unfold Terminal.Render.modesAnsi
  refine hP.append ?_ (hirm _)
  refine hP.append ?_ hdecom
  refine hP.append ?_ (hset 1004 _ (by decide))
  refine hP.append ?_ (hP.encodingAnsi _ fun n on h => hset n on (by omega))
  refine hP.append ?_ (hP.mouseAnsi _ (fun n on h => hset n on (by omega)) hmouse)
  refine hP.append ?_ (hset 2004 _ (by decide))
  refine hP.append ?_ (hset 12 _ (by decide))
  refine hP.append ?_ hshape
  refine hP.append ?_ (hset 25 _ (by decide))
  refine hP.append ?_ (hset 5 _ (by decide))
  refine hP.append ?_ (hP.ite (fun _ => hkpam) fun _ => hkpnm)
  exact hP.append (hset 7 _ (by decide)) (hset 1 _ (by decide))

end StreamPred

/-- A cursor without its wait keeps its character sets. -/
theorem charsetsAround_unjoined (cols : Nat) (grid : Array Row) (s : Saved) (save : Bytes) :
    charsetsAround (unjoined cols grid s) save = charsetsAround s save := by
  unfold unjoined
  split <;> rfl

/-- A cursor without its wait keeps its origin mode. -/
theorem originOffAnsi_unjoined (cols : Nat) (grid : Array Row) (s : Saved) :
    originOffAnsi (unjoined cols grid s) = originOffAnsi s := by
  unfold unjoined
  split <;> rfl

theorem Ends.streamPred : StreamPred Ends := ⟨Ends.nil, fun ha hb => Ends.append ha hb⟩

/-- An `if` over two `Ends` pieces is `Ends` (restore is full of conditional
fragments). Unconditional in both branches, unlike the `Quiet`/`Keeps` forms. -/
theorem Ends.ite {c : Prop} [Decidable c] {a b : Bytes}
    (ha : Ends a) (hb : Ends b) : Ends (if c then a else b) :=
  Ends.streamPred.ite (fun _ => ha) (fun _ => hb)

theorem Ends.flatMap {α : Type} {f : α → Bytes} {l : List α}
    (h : ∀ a, Ends (f a)) : Ends (l.flatMap f) := Ends.streamPred.flatMap h

/-! ### One lemma per emitted construct

These are the only places that reason about `Vt.step`. Everything above
is plumbing; a whole-stream claim is their composition.
-/

/-- A single non-ESC byte from a ground parser leaves it ground. -/
theorem ground_step {v : Vt} (b : UInt8) (hg : v.pstate = .ground) (hb : b ≠ 0x1B) :
    (v.step b).pstate = .ground := by
  -- `abortUtf8` touches only u8need/u8acc, so the parser is still ground after it
  have hw : (v.abortUtf8 b).pstate = PState.ground := by
    rw [Terminal.Vt.ps_abortUtf8]; exact hg
  rw [Terminal.Vt.step_of_ground b hg, Terminal.Vt.ps_stepGround _ b hb]
  exact hw

/-- Printable/control text (anything with no ESC in it) is `Ends`: the
grid repaint, which is most of a restore stream, lands here. -/
theorem ground_feed : ∀ (bs : Bytes) (v : Vt), v.pstate = .ground →
    (∀ b ∈ bs, b ≠ 0x1B) → (v.feed bs).pstate = .ground
  | [], _, hg, _ => hg
  | x :: xs, v, hg, h => by
    rw [feed_cons]
    exact ground_feed xs _ (ground_step x hg (h x (by simp)))
      (fun b hb => h b (by simp [hb]))

theorem Ends.text {bs : Bytes} (h : ∀ b ∈ bs, b ≠ 0x1B) : Ends bs :=
  fun v hg => ground_feed bs v hg h

/-- ESC from ground opens `.esc`. -/
theorem esc_step {v : Vt} (hg : v.pstate = .ground) : (v.step 0x1B).pstate = .esc := by
  rw [Terminal.Vt.step_of_ground 0x1B hg]
  rfl

/-- `ESC [` opens a CSI with an empty parameter set. -/
theorem csi_open_step {v : Vt} (hg : v.pstate = .esc) :
    (v.step 0x5B).pstate = .csi {} := by
  rw [Terminal.Vt.step_of_esc 0x5B hg]
  rfl

/-- `UInt8` comparisons, in `Nat` where `omega` can see them. -/
-- not `private`: the Quiet rung uses it too.
theorem u8_bounds {b : UInt8} {lo hi : UInt8} (h1 : lo ≤ b) (h2 : b ≤ hi) :
    lo.toNat ≤ b.toNat ∧ b.toNat ≤ hi.toNat :=
  ⟨UInt8.le_iff_toNat_le.mp h1, UInt8.le_iff_toNat_le.mp h2⟩

/-- A byte from 20 to 7E reads as itself inside a sequence: no fold, no cancel and no C1 byte,
the three tests `stepEsc`, `stepEscInter` and `stepCsi` begin with. -/
theorem plain_of_range {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x7E) :
    fold b = b ∧ (b == 0x18 || b == 0x1A) = false ∧ ¬0x80 ≤ b :=
  plain_byte
    (by
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at h2 ⊢
      omega)
    (by rintro rfl; exact absurd h1 (by decide)) (by rintro rfl; exact absurd h1 (by decide))

/-- `plain_of_range` for a byte between two bounds from 20 to 7E. -/
theorem plain_of_bounds {b lo hi : UInt8} (h1 : lo ≤ b) (h2 : b ≤ hi) (hlo : 0x20 ≤ lo := by decide)
    (hhi : hi ≤ 0x7E := by decide) : fold b = b ∧ (b == 0x18 || b == 0x1A) = false ∧ ¬0x80 ≤ b :=
  plain_of_range
    (by simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1 hlo ⊢; omega)
    (by simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h2 hhi ⊢; omega)

/-- A parameter byte (digit, `:`, `;`, or a `<=>?` private marker) keeps
us inside `.csi` — with some other accumulator, which is all the ladder
needs to know. -/
theorem csi_param_step {v : Vt} {s : CsiState} (b : UInt8) (hg : v.pstate = .csi s)
    (h1 : 0x30 ≤ b) (h2 : b ≤ 0x3F) : ∃ s', (v.step b).pstate = .csi s' := by
  obtain ⟨hf, hc, hh⟩ :=
    plain_of_range (b := b)
      (by simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1 h2 ⊢; omega)
      (by simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1 h2 ⊢; omega)
  rw [Terminal.Vt.step_of_csi b hg]
  unfold Vt.stepCsi
  dsimp only
  rw [hf, hc, ite_eq_right Bool.false_ne_true, ite_eq_right hh]
  -- digit? separator? private marker? — every case stays in `.csi`
  by_cases hd : (b ≥ 0x30 && b ≤ 0x39) = true
  · rw [ite_eq_left hd]; exact ⟨_, rfl⟩
  by_cases hsemi : (b == 0x3B) = true
  · rw [ite_eq_right (by simp [hd]), ite_eq_left hsemi]; exact ⟨_, rfl⟩
  by_cases hcolon : (b == 0x3A) = true
  · rw [ite_eq_right (by simp [hd]), ite_eq_right (by simp [hsemi]), ite_eq_left hcolon]
    exact ⟨_, rfl⟩
  · -- what remains is 0x3C…0x3F
    rw [ite_eq_right (by simp [hd]), ite_eq_right (by simp [hsemi]), ite_eq_right (by simp [hcolon]),
        ite_eq_left (by grind)]
    exact ⟨_, rfl⟩

/-- A run of parameter bytes keeps us inside `.csi`. -/
theorem csi_param_feed : ∀ (bs : Bytes) {v : Vt} {s : CsiState}, v.pstate = .csi s →
    (∀ b ∈ bs, 0x30 ≤ b ∧ b ≤ 0x3F) → ∃ s', (v.feed bs).pstate = .csi s'
  | [], _, s, hg, _ => ⟨s, hg⟩
  | x :: xs, v, s, hg, h => by
    obtain ⟨s', hs'⟩ := csi_param_step x hg (h x (by simp)).1 (h x (by simp)).2
    rw [feed_cons]
    exact csi_param_feed xs hs' (fun b hb => h b (by simp [hb]))

/-- The six pre-final guards in `stepCsi`, all false below `0x40`, shared by
`csi_final_step` and `csi_final_step_eq` (`Keeps.lean`). -/
theorem csi_final_guards (b : UInt8) (h1 : 0x40 ≤ b) (h2 : b ≤ 0x7E) :
    (b ≥ 0x30 && b ≤ 0x39) = false ∧ (b == 0x3B) = false ∧ (b == 0x3A) = false
      ∧ (b ≥ 0x3C && b ≤ 0x3F) = false ∧ (b ≥ 0x20 && b ≤ 0x2F) = false
      ∧ (b ≥ 0x40 && b ≤ 0x7E) = true := by
  grind

/-- A final byte in 0x40…0x7E dispatches the sequence and returns to
ground: `csiFinish` assigns `.ground` unconditionally, and so does the
intermediate-ignore branch. -/
theorem csi_final_step {v : Vt} {s : CsiState} (b : UInt8) (hg : v.pstate = .csi s)
    (h1 : 0x40 ≤ b) (h2 : b ≤ 0x7E) : (v.step b).pstate = .ground := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := csi_final_guards b h1 h2
  obtain ⟨hf, hc, hh⟩ :=
    plain_of_range (b := b)
      (by simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1 h2 ⊢; omega)
      (by simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at h1 h2 ⊢; omega)
  rw [Terminal.Vt.step_of_csi b hg]
  unfold Vt.stepCsi
  dsimp only
  rw [hf, hc, ite_eq_right Bool.false_ne_true, ite_eq_right hh]
  rw [ite_eq_right (by simp [g1]), ite_eq_right (by simp [g2]), ite_eq_right (by simp [g3]),
      ite_eq_right (by simp [g4]), ite_eq_right (by simp [g5]), ite_eq_left g6]
  -- both remaining branches assign `.ground`
  split
  · show (Vt.csiInterEnd _ s b).pstate = .ground
    unfold Vt.csiInterEnd Vt.softReset
    dsimp only
    split <;> rfl
  · unfold Vt.csiFinish
    rfl

/-- Bytes legal inside a CSI *parameter* string: digits and the `:`/`;`
separators. The `<=>?` private markers are deliberately **excluded** — a
marker is what decides whether a sequence can be DECOM, so it is
structure, not a parameter (`ends_csi_priv_seq` and `Quiet` below both
turn on that distinction). -/
def ParamBytes (bs : Bytes) : Prop := ∀ b ∈ bs, 0x30 ≤ b ∧ b ≤ 0x3B

/-- The parser's own bound is the looser one (it accepts markers mid-run),
so the walk lemmas are fed through this. -/
theorem paramBytes_le_3F {bs : Bytes} (h : ParamBytes bs) :
    ∀ b ∈ bs, 0x30 ≤ b ∧ b ≤ 0x3F := by
  intro b hb; have := h b hb; grind

theorem ParamBytes.nil : ParamBytes [] := by intro b hb; simp at hb

theorem ParamBytes.append {a b : Bytes} (ha : ParamBytes a) (hb : ParamBytes b) :
    ParamBytes (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem ParamBytes.cons {x : UInt8} {bs : Bytes} (h1 : 0x30 ≤ x) (h2 : x ≤ 0x3B)
    (hb : ParamBytes bs) : ParamBytes (x :: bs) := by
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · subst h; exact ⟨h1, h2⟩
  · exact hb y h

theorem paramBytes_digits (n : Nat) : ParamBytes (digits n) := by
  intro b hb; have := digits_range n b hb; grind

/-- `;<number>` — the shape every SGR sub-parameter takes. -/
theorem paramBytes_semiDigits (n : Nat) : ParamBytes (0x3B :: digits n) := by
  refine ParamBytes.cons ?_ ?_ (paramBytes_digits n) <;> decide

/-- `<a>;<b>` — the two-parameter shape of `CUP` and `DECSTBM`. -/
theorem paramBytes_digits2 (a b : Nat) : ParamBytes (digits a ++ [0x3B] ++ digits b) := by
  rw [List.append_assoc, List.singleton_append]
  exact (paramBytes_digits a).append (paramBytes_semiDigits b)

/-- **The CSI lemma.** `CSI <params> <final>` returns the parser to
ground. Every CSI-shaped construct in `restore` — cursor addressing, SGR
pens, mode set/reset, scroll region, tab ruler — is an instance, so this
is where the ladder pays for itself. -/
theorem ends_csi_seq (params : Bytes) (final : UInt8) (hp : ParamBytes params)
    (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) : Ends (csiB ++ params ++ [final]) := by
  intro v hg
  show (v.feed ([0x1B, 0x5B] ++ params ++ [final])).pstate = .ground
  rw [show ([0x1B, 0x5B] ++ params ++ [final] : Bytes)
        = 0x1B :: 0x5B :: (params ++ [final]) from rfl]
  rw [feed_cons, feed_cons]
  have hb := csi_open_step (esc_step hg)
  rw [feed_append]
  obtain ⟨s', hs'⟩ := csi_param_feed params hb (paramBytes_le_3F hp)
  rw [show (((v.step 0x1B).step 0x5B).feed params).feed [final]
        = ((((v.step 0x1B).step 0x5B).feed params).step final) from rfl]
  exact csi_final_step final hs' h1 h2

/-- `CSI ? <params> <final>` — the private-mode shape, the one construct
with a marker. Split out from `ends_csi_seq` because `ParamBytes` excludes
the marker byte: here it is consumed as its own step, which is also what
lets `Quiet` reason about *which* private mode a sequence sets. -/
theorem ends_csi_priv_seq (params : Bytes) (final : UInt8) (hp : ParamBytes params)
    (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) :
    Ends (csiB ++ (0x3F :: params) ++ [final]) := by
  intro v hg
  show (v.feed ([0x1B, 0x5B] ++ (0x3F :: params) ++ [final])).pstate = .ground
  rw [show ([0x1B, 0x5B] ++ (0x3F :: params) ++ [final] : Bytes)
        = 0x1B :: 0x5B :: 0x3F :: (params ++ [final]) from rfl]
  rw [feed_cons, feed_cons, feed_cons]
  obtain ⟨sm, hsm⟩ :=
    csi_param_step 0x3F (csi_open_step (esc_step hg)) (by decide) (by decide)
  rw [feed_append]
  obtain ⟨s', hs'⟩ := csi_param_feed params hsm (paramBytes_le_3F hp)
  exact csi_final_step final hs' h1 h2

theorem ends_csiNum (n : Nat) (final : UInt8) (h1 : 0x40 ≤ final) (h2 : final ≤ 0x7E) :
    Ends (csiNum n final) :=
  ends_csi_seq _ final (paramBytes_digits n) h1 h2

theorem ends_csiNum2 (a b : Nat) (final : UInt8) (h1 : 0x40 ≤ final)
    (h2 : final ≤ 0x7E) : Ends (csiNum2 a b final) := by
  have : csiNum2 a b final = csiB ++ (digits a ++ [0x3B] ++ digits b) ++ [final] := by
    simp [csiNum2, List.append_assoc]
  rw [this]
  exact ends_csi_seq _ final (paramBytes_digits2 a b) h1 h2

/-- The clean slate, `CUP 9999;9999`, `ED 1` and `CUP`, returns the parser to ground. -/
theorem ends_cleanAnsi : Ends cleanAnsi := by
  unfold cleanAnsi
  refine ((ends_csiNum2 9999 9999 0x48 (by decide) (by decide)).append
    (ends_csiNum 1 0x4A (by decide) (by decide))).append ?_
  simpa [csiPlain] using ends_csi_seq [] 0x48 ParamBytes.nil (by decide) (by decide)

theorem ends_csiPriv (n : Nat) (final : UInt8) (h1 : 0x40 ≤ final)
    (h2 : final ≤ 0x7E) : Ends (csiPriv n final) := by
  have : csiPriv n final = csiB ++ (0x3F :: digits n) ++ [final] := by
    simp [csiPriv]
  rw [this]
  exact ends_csi_priv_seq _ final (paramBytes_digits n) h1 h2

/-- `CSI`, a private marker from `<` to `?`, parameters and a final byte, as a marked write writes
one, returns the parser to ground: `ends_csi_priv_seq` with any marker. -/
theorem ends_csi_marker_seq (marker : UInt8) (params : Bytes) (final : UInt8)
    (hm1 : 0x3C ≤ marker) (hm2 : marker ≤ 0x3F) (hp : ParamBytes params) (h1 : 0x40 ≤ final)
    (h2 : final ≤ 0x7E) : Ends (csiB ++ (marker :: params) ++ [final]) := by
  intro v hg
  show (v.feed ([0x1B, 0x5B] ++ (marker :: params) ++ [final])).pstate = .ground
  rw [show ([0x1B, 0x5B] ++ (marker :: params) ++ [final] : Bytes)
        = 0x1B :: 0x5B :: marker :: (params ++ [final]) from rfl]
  rw [feed_cons, feed_cons, feed_cons]
  obtain ⟨sm, hsm⟩ :=
    csi_param_step marker (csi_open_step (esc_step hg)) (UInt8.le_trans (by decide) hm1) hm2
  rw [feed_append]
  obtain ⟨s', hs'⟩ := csi_param_feed params hsm (paramBytes_le_3F hp)
  exact csi_final_step final hs' h1 h2

/-- The pop of kitty's keyboard flags, `CSI < 99 u`, returns the parser to ground. -/
theorem ends_keysPop : Ends Keys.pop.bytes := by
  rw [show Keys.pop.bytes = csiB ++ (0x3C :: digits 99) ++ [0x75] by decide +kernel]
  exact ends_csi_marker_seq _ _ _ (by decide) (by decide) (paramBytes_digits 99) (by decide)
    (by decide)

/-- The reset of xterm's modifyOtherKeys, `CSI > 4 m`, returns the parser to ground. -/
theorem ends_keysReset : Ends Keys.reset.bytes := by
  rw [show Keys.reset.bytes = csiB ++ (0x3E :: digits 4) ++ [0x6D] by decide +kernel]
  exact ends_csi_marker_seq _ _ _ (by decide) (by decide) (paramBytes_digits 4) (by decide)
    (by decide)

/-- The intermediate `SP` keeps a CSI open, its marker and parameters as they were. -/
theorem csi_space_step {v : Vt} {s : CsiState} (hg : v.pstate = .csi s) :
    (v.step 0x20).pstate = .csi (s.withInter 0x20) := by
  rw [Terminal.Vt.step_of_csi 0x20 hg]
  rfl

/-- **DECSCUSR returns the parser to ground**: `CSI <n> SP q`, whatever its number. -/
theorem ends_shapeAnsi (n : Nat) : Ends (shapeAnsi n) := by
  intro v hg
  show (v.feed ([0x1B, 0x5B] ++ digits n ++ [0x20, 0x71])).pstate = .ground
  rw [show ([0x1B, 0x5B] ++ digits n ++ [0x20, 0x71] : Bytes)
        = 0x1B :: 0x5B :: (digits n ++ [0x20] ++ [0x71]) from by simp]
  rw [feed_cons, feed_cons, feed_append, feed_append]
  obtain ⟨s', hs'⟩ :=
    csi_param_feed (digits n) (csi_open_step (esc_step hg))
      (paramBytes_le_3F (paramBytes_digits n))
  exact csi_final_step 0x71 (csi_space_step hs') (by decide) (by decide)

/-! ### SGR pens

A pen is up to three sequences (attributes, foreground, background) — see
`penSgr`'s note on the parameter cap. Each is a plain CSI, so the `Ends`
and `Quiet` facts are one `ends_csi_seq` each; what needs proving is that
`joinSemi` emits only parameter bytes. -/

theorem paramBytes_joinSemi : ∀ (ns : List Nat), ParamBytes (joinSemi ns)
  | [] => ParamBytes.nil
  | [n] => paramBytes_digits n
  | n :: m :: ns => by
    rw [show joinSemi (n :: m :: ns) = digits n ++ [0x3B] ++ joinSemi (m :: ns) from rfl]
    exact ((paramBytes_digits n).append
      (ParamBytes.cons (by decide) (by decide) ParamBytes.nil)).append
      (paramBytes_joinSemi (m :: ns))

/-! ### The parameter cap

The parser honours 30 parameters, as xterm does, and silently drops any
sequence carrying more (`csiPush` sets `ignore`, `csiDispatch` returns
early), and tmux 3.8 one of more than 23. A pen used to be emitted as one
18-parameter sequence and came back blank, when the parser honoured 16; these
bounds are the invariant that replaced the bug, and what a future attribute
or colour form has to keep true. -/

theorem ite_len (c : Prop) [Decidable c] (n : Nat) :
    (if c then [n] else []).length ≤ 1 := by
  by_cases h : c <;> simp [h]

theorem penAttrCodes_length (p : Pen) : (penAttrCodes p).length ≤ 10 := by
  unfold penAttrCodes
  simp only [List.length_cons, List.length_append]
  have h1 := ite_len (p.bold = true) 1
  have h2 := ite_len (p.dim = true) 2
  have h3 := ite_len (p.italic = true) 3
  have h4 := ite_len (p.underline = true) 4
  have h5 := ite_len (p.blink = true) 5
  have h6 := ite_len (p.reverse = true) 7
  have h7 := ite_len (p.strike = true) 9
  have h8 := ite_len (p.conceal = true) 8
  have h9 := ite_len (p.doubleUnderline = true) 21
  omega

theorem colorCodes_length (c : Color) (isFg : Bool) : (colorCodes c isFg).length ≤ 5 := by
  unfold colorCodes
  cases c <;> dsimp only
  · simp
  · repeat' split
    all_goals simp
  · simp

theorem ends_sgrOf (codes : List Nat) : Ends (sgrOf codes) :=
  ends_csi_seq _ 0x6D (paramBytes_joinSemi codes) (by decide) (by decide)

theorem ends_sgrColorSeq (c : Color) (isFg : Bool) : Ends (sgrColorSeq c isFg) := by
  unfold sgrColorSeq
  split
  · exact Ends.nil
  · exact ends_sgrOf _

/-- An SGR pen is `Ends`, for any pen (16-colour, 256-colour, truecolour). -/
theorem ends_penSgr (p : Pen) : Ends (penSgr p) := by
  unfold penSgr
  exact ((ends_sgrOf _).append (ends_sgrColorSeq _ _)).append (ends_sgrColorSeq _ _)

/-! ### `ESC`-single and charset sequences

`stepEsc` assigns `.ground` for every final it honours; `ESC (`/`ESC )`
go to `.escInter`, which waits for a final in `0x30..0x7E`. -/

/-- An `ESC <final>` whose final is one of the single-byte sequences
`restore` emits — `7` (DECSC), `=`/`>` (keypad modes), `H` (HTS), `\` (ST) —
lands back in ground. -/
theorem esc_single_step {v : Vt} (b : UInt8) (hg : v.pstate = .esc)
    (hb : b = 0x37 ∨ b = 0x3D ∨ b = 0x48 ∨ b = 0x3E ∨ b = 0x5C) :
    (v.step b).pstate = .ground := by
  rw [Terminal.Vt.step_of_esc b hg]
  unfold Vt.stepEsc
  rcases hb with h | h | h | h | h <;> subst h <;> rfl

/-- `ESC (` / `ESC )` enter the charset-designation state. -/
theorem esc_inter_step {v : Vt} (b : UInt8) (hg : v.pstate = .esc)
    (hb : b = 0x28 ∨ b = 0x29) : (v.step b).pstate = .escInter b := by
  rw [Terminal.Vt.step_of_esc b hg]
  unfold Vt.stepEsc
  rcases hb with h | h <;> subst h <;> rfl

/-- A final byte returns the intermediate sequence to ground. -/
theorem esc_inter_finish {v : Vt} {i : UInt8} (b : UInt8) (hg : v.pstate = .escInter i)
    (hlo : 0x30 ≤ b) (hhi : b ≤ 0x7E) :
    (v.step b).pstate = .ground := by
  rw [Terminal.Vt.step_of_escInter b hg]
  rw [Terminal.Vt.stepEscInter_final _ i b hlo hhi]
  repeat' split
  all_goals rfl

/-- The single-byte `ESC` sequences `restore` emits are `Ends`. -/
theorem ends_escSeq (b : UInt8) (hb : b = 0x37 ∨ b = 0x3D ∨ b = 0x48 ∨ b = 0x3E ∨ b = 0x5C) :
    Ends (escSeq b) := by
  intro v hg
  show (v.feed ([0x1B] ++ [b])).pstate = .ground
  rw [show ([0x1B] ++ [b] : Bytes) = 0x1B :: [b] from rfl, feed_cons]
  show ((v.step 0x1B).step b).pstate = .ground
  exact esc_single_step b (esc_step hg) hb

/-- DECRC (`ESC 8`) lands back in ground. -/
theorem ends_decrc : Ends (escSeq 0x38) := by
  intro v hg
  show (v.feed ([0x1B] ++ [0x38])).pstate = .ground
  rw [show ([0x1B] ++ [0x38] : Bytes) = 0x1B :: [0x38] from rfl, feed_cons]
  show ((v.step 0x1B).step 0x38).pstate = .ground
  rw [Terminal.Vt.step_of_esc 0x38 (esc_step hg)]
  unfold Vt.stepEsc
  rfl

/-- `ESC ( x` / `ESC ) x` (charset designation) are `Ends`. -/
theorem ends_escCharset (i x : UInt8) (hi : i = 0x28 ∨ i = 0x29)
    (hlo : 0x30 ≤ x) (hhi : x ≤ 0x7E) :
    Ends (escCharset i x) := by
  intro v hg
  show (v.feed ([0x1B] ++ [i, x])).pstate = .ground
  rw [show ([0x1B] ++ [i, x] : Bytes) = 0x1B :: i :: [x] from rfl, feed_cons, feed_cons]
  show (((v.step 0x1B).step i).step x).pstate = .ground
  exact esc_inter_finish x (esc_inter_step i (esc_step hg) hi) hlo hhi

/-! ### OSC (the window title)

`ESC ] 2 ; <payload> BEL`. The payload is `utf8s`-scrubbed, so it holds
neither ESC nor BEL: it cannot terminate its own sequence early, and
cannot start a nested one. -/

/-- `ESC ]` opens an OSC accumulator. -/
theorem osc_open_step {v : Vt} (hg : v.pstate = .esc) :
    (v.step 0x5D).pstate = .osc #[] false := by
  rw [Terminal.Vt.step_of_esc 0x5D hg]
  rfl

/-- A payload byte that is neither ESC nor BEL keeps accumulating. The
`esc`-flag stays `false`, which matters: with the flag set, a `\` byte
would close the sequence as an ST — so the flag has to be carried, not
existentially quantified. -/
theorem osc_accum_step {v : Vt} {acc : Array UInt8} (b : UInt8)
    (hg : v.pstate = .osc acc false) (h1 : b ≠ 0x1B) (h2 : b ≠ 0x07) (h3 : b ≠ 0x18)
    (h4 : b ≠ 0x1A) : ∃ acc', (v.step b).pstate = .osc acc' false := by
  rw [Terminal.Vt.step_of_osc b hg]
  unfold Vt.stepOsc
  -- CAN, SUB, BEL and ESC are excluded and the esc flag is false; both the cap branch and the
  -- accumulate branch stay `.osc … false`
  rw [ite_eq_right (by simp [h3, h4]), ite_eq_right (by simp), ite_eq_right (by simp [h2]),
    ite_eq_right (by simp [h1])]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem osc_accum_feed : ∀ (bs : Bytes) {v : Vt} {acc : Array UInt8},
    v.pstate = .osc acc false → (∀ b ∈ bs, b ≠ 0x1B ∧ b ≠ 0x07 ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
    ∃ acc', (v.feed bs).pstate = .osc acc' false
  | [], _, acc, hg, _ => ⟨acc, hg⟩
  | x :: xs, v, acc, hg, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h x (by simp)
    obtain ⟨acc', hs⟩ := osc_accum_step x hg h1 h2 h3 h4
    rw [feed_cons]
    exact osc_accum_feed xs hs (fun b hb => h b (by simp [hb]))

/-- BEL closes the OSC: `oscFinish` assigns `.ground` before it decides
whether the payload was a title. -/
theorem osc_bel_step {v : Vt} {acc : Array UInt8} {e : Bool}
    (hg : v.pstate = .osc acc e) : (v.step 0x07).pstate = .ground := by
  rw [Terminal.Vt.step_of_osc 0x07 hg]
  have h : (v.abortUtf8 0x07).stepOsc acc e 0x07 = (v.abortUtf8 0x07).oscFinish acc := by
    cases e <;> rfl
  rw [h]
  show ((v.abortUtf8 0x07).oscFinish acc).pstate = .ground
  unfold Vt.oscFinish
  dsimp only
  repeat' split
  all_goals rfl

/-- The scrubbed title payload carries no ESC, BEL, CAN or SUB. -/
theorem utf8s_no_esc_bel (cs : List Char) :
    ∀ b ∈ utf8s cs, b ≠ 0x1B ∧ b ≠ 0x07 ∧ b ≠ 0x18 ∧ b ≠ 0x1A := by
  intro b hb; have := utf8s_no_ctl cs b hb; grind

/-- An OSC 2 title sequence is `Ends`. -/
theorem ends_osc (payload : List Char) :
    Ends (escB ++ [0x5D, 0x32, 0x3B] ++ utf8s payload ++ [0x07]) := by
  have hshape : (escB ++ [0x5D, 0x32, 0x3B] ++ utf8s payload ++ [0x07] : Bytes)
      = 0x1B :: 0x5D :: 0x32 :: 0x3B :: (utf8s payload ++ [0x07]) := by
    simp [escB]
  intro v hg
  rw [hshape, feed_cons, feed_cons, feed_cons, feed_cons]
  have h1 := osc_open_step (esc_step hg)
  obtain ⟨a2, h2⟩ := osc_accum_step 0x32 h1 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨a3, h3⟩ := osc_accum_step 0x3B h2 (by decide) (by decide) (by decide) (by decide)
  rw [feed_append]
  obtain ⟨a4, h4⟩ := osc_accum_feed (utf8s payload) h3 (utf8s_no_esc_bel payload)
  exact osc_bel_step h4

/-! ### The grid repaint

Cells contribute scrubbed text (`Ends.text`) and, when the pen changes,
an SGR sequence (`ends_penSgr`). Both are `Ends`, so the fold that
assembles a row preserves "everything so far is `Ends`" — `invariant_foldl`
(`packages/terminal/Terminal/Proofs/Vt/State.lean`) carries that in `StreamPred.rowAnsi`, and again over
the grid's list of painted rows in `StreamPred.gridAnsi`. -/

theorem ends_utf8s (cs : List Char) : Ends (utf8s cs) :=
  Ends.text (utf8s_no_esc cs)

theorem ends_utf8_safe (ch : Char) : Ends (utf8 (safeChar ch)) :=
  Ends.text (fun b hb => by
    have := utf8_no_ctl (safeChar ch) (safeChar_ge ch).1 (safeChar_ge ch).2 b hb; grind)

theorem ends_cellText (c : Cell) : Ends (cellText c) := by
  unfold cellText
  exact (ends_utf8_safe _).append (ends_utf8s c.marks)

/-- One both-ways mode emit. `modeSet` is a definition rather than a local lambda
precisely so this matches structurally. -/
theorem ends_modeSet (n : Nat) (on : Bool) : Ends (modeSet n on) :=
  Ends.streamPred.modeSet (fun _ hf => ends_csiPriv n _ (by grind) (by grind)) on

theorem ends_pendingAnsi (cols : Nat) (grid : Array Row) (cur : Cursor)
    (row : Nat) (pen : Pen) : Ends (Terminal.Render.pendingAnsi cols grid cur row pen) :=
  Ends.streamPred.pendingAnsi (fun _ _ => ends_csiNum2 _ _ 0x48 (by decide) (by decide)) ends_penSgr
    ends_cellText (ends_modeSet 7) cols grid cur row pen

theorem ends_rowAnsi (row : Row) (p : Pen) : Ends (rowAnsi row p).1 :=
  Ends.streamPred.rowAnsi ends_penSgr ends_utf8_safe ends_utf8s row p

theorem ends_cha (n : Nat) : Ends (csiNum n 0x47) := ends_csiNum n 0x47 (by decide) (by decide)

theorem ends_heldAnsi (row : Row) (p : Pen) : Ends (heldAnsi row p).1 :=
  Ends.streamPred.heldAnsi ends_cha ends_penSgr ends_cellText row p

theorem ends_rowPaint (row : Row) (p : Pen) : Ends (rowPaint row p).1 :=
  Ends.streamPred.rowPaint ends_penSgr ends_utf8_safe ends_utf8s ends_cha row p

theorem ends_crlf : Ends [0x0D, 0x0A] := Ends.text (by decide)

theorem ends_gridAnsi (grid : Array Row) : Ends (gridAnsi grid) := by
  refine Ends.streamPred.gridAnsi (ends_csiNum 0 0x6D (by decide) (by decide))
    ?_ ends_crlf ends_rowPaint grid
  exact ends_csi_seq [] 0x48 ParamBytes.nil (by decide) (by decide)

theorem ends_historyPaint (ls : List (Row × End)) :
    Ends (csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint ls {})) :=
  Ends.streamPred.historyPaint (ends_csiNum 0 0x6D (by decide) (by decide))
    (ends_csi_seq [] 0x48 ParamBytes.nil (by decide) (by decide)) ends_crlf ends_rowPaint ls

/-! ### The scrollback stage

The history push is a paint plus a run of CR+LF, and the run is what the three
stream layers each need one new ingredient for: a `crlfB` carries no ESC, no SI
and no SO, so it is `text` to all of them. That single fact plus the fact that
`ends_gridAnsi`/`quiet_gridAnsi`/`smap_id_gridAnsi` are already generic in the
array is what makes the whole stage cost a handful of lines per layer. -/

/-- The flush carries no ESC, no SO and no SI — the three bytes every stream layer
cares about. Stated for all three at once so `Quiet` and `SMap` reuse it. -/
theorem crlfRun_no_esc (n : Nat) :
    ∀ b ∈ (List.replicate n crlfB).flatten, b ≠ 0x1B ∧ b ≠ 0x0E ∧ b ≠ 0x0F := by
  intro b hb
  obtain ⟨l, hl, hbl⟩ := List.mem_flatten.mp hb
  rw [List.eq_of_mem_replicate hl] at hbl
  simp only [crlfB] at hbl
  grind

theorem crlfRun_no_1B (n : Nat) :
    ∀ b ∈ (List.replicate n crlfB).flatten, b ≠ (0x1B : UInt8) :=
  fun b hb => (crlfRun_no_esc n b hb).1

/-- The flush run returns the parser to ground: it is `text`, whatever its
length. -/
theorem ends_crlfRun (n : Nat) : Ends ((List.replicate n crlfB).flatten) :=
  Ends.text (crlfRun_no_1B n)

theorem ends_scrollbackAnsi (v : Vt) : Ends (scrollbackAnsi v) := by
  unfold scrollbackAnsi
  refine Ends.append (Ends.append (Ends.append ?_
    (ends_csiNum 4 0x6C (by decide) (by decide))) (ends_modeSet 6 false))
    (ends_modeSet 7 true)
  exact Ends.ite Ends.nil
    (((ends_csiNum 3 0x4A (by decide) (by decide)).append (ends_historyPaint (sbLines v))).append
      (ends_crlfRun (v.rows - 1)))

/-! ### The restore stages

Each stage `restore` emits after its prologue is `Ends`. `restoreBody_grounds`,
`restore_placed_grounds` and `restore_grounds` (`packages/terminal/Terminal/Proofs/Render/Modes.lean`) compose them
behind `prologue_grounds`, for any receiver, and `restore_quiesced_any`
(`packages/terminal/Terminal/Proofs/Render/Sticky.lean`) adds the decoder half.
-/

theorem ends_charsetsAround (s : Saved) {save : Bytes} (h : Ends save) :
    Ends (charsetsAround s save) :=
  Ends.streamPred.charsetsAround (fun _ _ hi hx => ends_escCharset _ _ hi (by grind) (by grind))
    (Ends.text (by decide)) (Ends.text (by decide)) s h

theorem ends_parkAnsi (cols : Nat) (grid : Array Row) (s : Saved) : Ends (parkAnsi cols grid s) :=
  Ends.streamPred.parkAnsi (ends_modeSet 6 true) ends_penSgr
    (fun _ _ => ends_csiNum2 _ _ 0x48 (by decide) (by decide)) ends_pendingAnsi cols grid s

theorem ends_originOffAnsi (s : Saved) : Ends (originOffAnsi s) :=
  Ends.streamPred.originOffAnsi (ends_modeSet 6 false) s

theorem ends_slotAnsi (cols : Nat) (grid : Array Row) (s : Saved) {save : Bytes} (h : Ends save) :
    Ends (slotAnsi cols grid s save) :=
  Ends.streamPred.slotAnsi ends_parkAnsi ends_originOffAnsi
    (fun _ _ => ends_csiNum2 _ _ 0x48 (by decide) (by decide))
    (ends_csiNum 2 0x58 (by decide) (by decide)) ends_heldAnsi cols grid s
    (ends_charsetsAround s h)

theorem ends_keptAnsi (v : Vt) : Ends (keptAnsi v) :=
  Ends.streamPred.keptAnsi (fun _ hf => ends_csiPriv 47 _ (by grind) (by grind))
    (ends_csiNum 0 0x6D (by decide) (by decide)) ends_cleanAnsi ends_gridAnsi
    (fun _ _ _ => ends_slotAnsi _ _ _ (ends_escSeq 0x37 (by decide))) v

theorem ends_screensAnsi (v : Vt) : Ends (screensAnsi v) := by
  unfold screensAnsi
  refine (ends_scrollbackAnsi v).append ?_
  split
  · exact (ends_keptAnsi v).append (ends_gridAnsi _)
  · exact ((((ends_gridAnsi _).append (ends_parkAnsi _ _ _)).append
      (ends_charsetsAround _
        ((ends_csiPriv 1049 0x68 (by decide) (by decide)).append ends_keysPop))).append
        (ends_originOffAnsi _)).append
      (ends_gridAnsi _)

theorem ends_regionAnsi (v : Vt) : Ends (regionAnsi v) :=
  Ends.streamPred.regionAnsi (fun _ _ => ends_csiNum2 _ _ 0x72 (by decide) (by decide)) v

theorem ends_tabsAnsi (v : Vt) : Ends (tabsAnsi v) :=
  Ends.streamPred.tabsAnsi (ends_csiNum 3 0x67 (by decide) (by decide))
    (fun n => ends_csiNum n 0x47 (by decide) (by decide)) (ends_escSeq 0x48 (by decide)) v

theorem ends_savedAnsi (v : Vt) : Ends (savedAnsi v) :=
  Ends.streamPred.savedAnsi (fun _ _ _ => ends_slotAnsi _ _ _ (ends_escSeq 0x37 (by decide))) v

theorem ends_charsetAnsi (v : Vt) : Ends (charsetAnsi v) :=
  Ends.streamPred.charsetAnsi (fun _ _ hi hx => ends_escCharset _ _ hi (by grind) (by grind))
    (Ends.text (by decide)) v

theorem ends_titleAnsi (v : Vt) : Ends (titleAnsi v) := by
  unfold titleAnsi
  exact ends_osc _

theorem ends_irm (on : Bool) : Ends (csiNum 4 (if on then 0x68 else 0x6C)) :=
  Ends.streamPred.irm (fun _ hf => ends_csiNum 4 _ (by grind) (by grind)) on

theorem ends_modesAnsi (v : Vt) : Ends (modesAnsi v) :=
  Ends.streamPred.modesAnsi v (fun n on _ => ends_modeSet n on) (fun _ => ends_modeSet _ _)
    (ends_modeSet 6 _) (ends_escSeq 0x3D (by decide)) (ends_escSeq 0x3E (by decide)) ends_irm
    (ends_shapeAnsi _)

theorem ends_cursorAnsi (v : Vt) : Ends (cursorAnsi v) :=
  Ends.streamPred.cursorAnsi (fun _ _ => ends_csiNum2 _ _ 0x48 (by decide) (by decide)) v

theorem ends_outsideAnsi (v : Vt) : Ends (outsideAnsi v) :=
  Ends.streamPred.outsideAnsi ends_decrc (fun f _ => ends_csiPriv 47 f (by grind) (by grind))
    (fun n => ends_csiNum n 0x41 (by decide) (by decide))
    (fun n => ends_csiNum n 0x42 (by decide) (by decide)) ends_cha (ends_modeSet 7)
    (fun f _ => ends_csiNum 4 f (by grind) (by grind))
    (fun _ _ hi _ => ends_escCharset _ _ hi (by grind) (by grind)) (Ends.text (by decide))
    (Ends.text (by decide)) ends_penSgr
    (fun _ _ _ _ => Ends.streamPred.pendingColAnsi ends_cha ends_penSgr ends_cellText (ends_modeSet 7) _ _ _ _) v

/-- What `outsideAnsi` writes after CHA: the re-arm at the margin when the cursor waits to wrap
there, and else SI. -/
def outsideFinish (v : Vt) : Bytes :=
  if v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols then
    modeSet 7 true ++ csiNum 4 0x6C ++ escCharset 0x28 0x42 ++ escCharset 0x29 0x42 ++ [0x0F] ++
        pendingColAnsi v.cols v.grid v.cursor v.pen ++
      modeSet 7 v.modes.wrap ++
      csiNum 4 (if v.modes.insert then 0x68 else 0x6C)
  else [0x0F]

/-- What `outsideAnsi` writes between the DECRC of the anchoring slot and the pen. -/
def outsideMove (v : Vt) : Bytes :=
  rowMoveAnsi (anchorSlot v).cur.y v.cursor.y ++ csiNum (v.cursor.x + 1) 0x47 ++ outsideFinish v ++
    charsetAnsi v

/-- `outsideAnsi` in its parts: the DECRC of the anchoring slot, the move, and the pen. -/
theorem outsideAnsi_eq (v : Vt) :
    outsideAnsi v =
      if outsideRegion v then anchorAnsi v ++ (outsideMove v ++ penSgr v.pen) else [] := by
  unfold outsideAnsi outsideMove outsideFinish
  simp only [List.append_assoc]

/-- A cursor is outside the region under origin mode only under origin mode. -/
theorem outsideRegion_of_origin {v : Vt} (ho : v.modes.origin = false) :
    outsideRegion v = false := by
  unfold outsideRegion
  rw [ho, Bool.false_and]

/-- Nothing is written for a cursor that is not outside the region under origin mode. -/
theorem outsideAnsi_nil {v : Vt} (h : outsideRegion v = false) : outsideAnsi v = [] := by
  rw [outsideAnsi_eq, h]
  rfl

/-- The slot `anchorSlot` names keeps the cursor's row: it saves origin mode and a row on the side
of the region the cursor's row is on. -/
theorem anchors_anchorSlot {v : Vt} (h : outsideRegion v = true) :
    Vt.anchors v.top v.bot v.cursor.y (anchorSlot v) = true := by
  unfold outsideRegion at h
  unfold anchorSlot
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  split
  · assumption
  · rename_i hk
    rcases h.2 with h' | h'
    · exact absurd h' hk
    · exact h'

/-- A cursor outside the region under origin mode comes back from its slot alone. -/
theorem cursorPendingAnsi_of_outside {v : Vt} (h : outsideRegion v = true) :
    cursorPendingAnsi v = outsideAnsi v := by
  have hk := anchors_anchorSlot h
  have ho : v.modes.origin = true := by
    unfold outsideRegion at h
    simp only [Bool.and_eq_true] at h
    exact h.1
  unfold Vt.anchors at hk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
  unfold cursorPendingAnsi
  rw [ite_eq_right]
  intro hc
  rw [ho] at hc
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨-, ⟨-, h1⟩, h2⟩ := hc
  rcases hk.2 with h | h <;> omega

theorem ends_anchorAnsi (v : Vt) : Ends (anchorAnsi v) :=
  Ends.streamPred.anchorAnsi ends_decrc (fun f _ => ends_csiPriv 47 f (by grind) (by grind)) v

theorem ends_outsideMove (v : Vt) : Ends (outsideMove v) := by
  unfold outsideMove outsideFinish
  refine Ends.append (Ends.append (Ends.append ?_ (ends_cha _)) ?_) (ends_charsetAnsi v)
  · exact
      Ends.streamPred.rowMoveAnsi (fun n => ends_csiNum n 0x41 (by decide) (by decide))
        (fun n => ends_csiNum n 0x42 (by decide) (by decide)) _ _
  · apply Ends.ite
    · refine
        Ends.append
          (Ends.append
            (Ends.append ?_
              (Ends.streamPred.pendingColAnsi ends_cha ends_penSgr ends_cellText (ends_modeSet 7) _ _ _ _))
            (ends_modeSet 7 _))
          (ends_irm _)
      refine Ends.append ?_ (Ends.text (bs := [0x0F]) (by decide))
      refine Ends.append ?_ (ends_escCharset 0x29 0x42 (by decide) (by decide) (by decide))
      refine Ends.append ?_ (ends_escCharset 0x28 0x42 (by decide) (by decide) (by decide))
      exact (ends_modeSet 7 true).append (ends_irm false)
    · exact Ends.text (by decide)

theorem ends_cursorPendingAnsi (v : Vt) : Ends (Terminal.Render.cursorPendingAnsi v) := by
  unfold cursorPendingAnsi
  apply Ends.ite
  · refine Ends.append ?_ (ends_penSgr _)
    refine Ends.append ?_ (ends_charsetAnsi _)
    refine Ends.append ?_ (ends_irm _)
    refine Ends.append ?_ (ends_modeSet 7 _)
    refine Ends.append ?_ (ends_pendingAnsi _ _ _ _ _)
    refine Ends.append ?_ (Ends.text (bs := [0x0F]) (by decide))
    refine Ends.append ?_ (ends_escCharset 0x29 0x42 (by decide) (by decide) (by decide))
    refine Ends.append ?_ (ends_escCharset 0x28 0x42 (by decide) (by decide) (by decide))
    exact (ends_modeSet 7 true).append (ends_irm false)
  · exact ends_outsideAnsi v

/-! ### No half-decoded character either

The cursor's `CSI … H` clears any pending UTF-8 sequence. If the optional
deferred-wrap stage runs afterward, its final `penSgr` clears the decoder
again after reprinting the margin cell and marks. Both complete CSI tails
start with ESC and contain no UTF-8 lead bytes, so the result is independent
of the preceding repaint's encodings.
-/

theorem paramBytes_lt_C0 {bs : Bytes} (h : ParamBytes bs) : ∀ b ∈ bs, b < 0xC0 := by
  intro b hb; have := h b hb; grind

/-- Any complete CSI sequence leaves no pending UTF-8, from any state. -/
theorem u8_zero_after_csi (params : Bytes) (final : UInt8) (hp : ParamBytes params)
    (hf : final ≤ 0x7E) (v : Vt) :
    ((v.feed (csiB ++ params ++ [final])).u8need = 0) := by
  have hshape : (csiB ++ params ++ [final] : Bytes)
      = 0x1B :: 0x5B :: (params ++ [final]) := by simp [csiB]
  rw [hshape, feed_cons, feed_cons]
  refine Terminal.Vt.uz_feed _ _ ?_
    (Terminal.Vt.uz_step 0x5B (by decide) (Terminal.Vt.uz_step_esc v))
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact paramBytes_lt_C0 hp b h
  · simp only [List.mem_singleton] at h
    grind

theorem u8_zero_after_penSgr (p : Pen) (w : Vt) : (w.feed (penSgr p)).u8need = 0 := by
  have hs (codes : List Nat) (w : Vt) : (w.feed (sgrOf codes)).u8need = 0 :=
    u8_zero_after_csi _ _ (paramBytes_joinSemi codes) (by decide) w
  have hc (c : Color) (fg : Bool) (w : Vt) (hu : w.u8need = 0) :
      (w.feed (sgrColorSeq c fg)).u8need = 0 := by
    unfold sgrColorSeq
    split
    · exact hu
    · exact hs _ _
  unfold penSgr
  rw [feed_append, feed_append]
  exact hc _ _ _ (hc _ _ _ (hs _ _))

theorem u8_zero_after_outsideAnsi (v w : Vt) (hu : w.u8need = 0) :
    (w.feed (outsideAnsi v)).u8need = 0 := by
  unfold outsideAnsi
  split
  · rw [feed_append]
    exact u8_zero_after_penSgr _ _
  · exact hu

theorem u8_zero_after_cursorPendingAnsi (v w : Vt) (hu : w.u8need = 0) :
    (w.feed (cursorPendingAnsi v)).u8need = 0 := by
  unfold cursorPendingAnsi
  split
  · rw [feed_append]
    exact u8_zero_after_penSgr _ _
  · exact u8_zero_after_outsideAnsi v w hu

end Terminal.Render
