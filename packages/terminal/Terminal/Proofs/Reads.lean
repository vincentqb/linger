module

public import Terminal.CoreSpec.Classes
import all Terminal.CoreSpec
import all Terminal.CoreSpec.Classes
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Cut
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Repeat
import all Terminal.Proofs.Collect
import all Terminal.Proofs.Sent
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Conform
import all Terminal.Proofs.Conform.Parse

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # What the terminal does with a token the mediator shows as written

From a boundary, a token the model reads (`Stream.Token.reads`) leaves the terminal as the sequences
it reads as do, each as a program writes it (`reads_feed`, which `Hidden` closes, since DECSCUSR's
case needs what it proves of a control sequence with an intermediate byte), and REP, however it is
written, as the model's REP of its count does (`repeats_feed`). Most tokens are the bytes of what
they read as. The rest differ only in what a dispatch of the terminal does not tell apart: an
operation leaves what it leaves whatever parser state it runs in (`Parsed`), so NEL reads as CR then
LF, a control sequence as what the terminal collects of it (`feed_csi`), CHT as its count of tabs,
at most the screen's width of them (`tabs_min`), a mode set or reset as each private mode it names
in turn (`modes_run`), and a title's OSC as the title it sets (`title_reads`). -/

namespace Terminal.Vt.Reads

open Terminal.Render

/-- Closes a goal about bytes by reading them, and the bytes the hypotheses bound, as numbers. -/
local macro "u8" : tactic =>
  `(tactic|
    ((try
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj,
              UInt8.reduceToNat, ne_eq, beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true,
              decide_eq_true_eq, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
              decide_eq_false_iff_not, Bool.not_eq_true, not_and, not_or] at *) <;>
        omega))

/-- Closes a goal whose hypothesis `h` equates a verdict, none of whose cases reads, with one
that reads. -/
local macro "refute " h:ident : tactic =>
  `(tactic|
    repeat'
      (first
        | (cases $h:ident; done)
        | split at $h:ident))

/-! ## Operations blind to the parser state -/

/-- A terminal with its parser at the ground state. -/
abbrev unparse (v : Vt) : Vt := { v with pstate := .ground }

/-- `f` is blind to the parser state: what it leaves but that state does not depend on it. -/
abbrev Parsed (f : Vt → Vt) : Prop := ∀ v, unparse (f v) = unparse (f (unparse v))

theorem Parsed.comp {f g : Vt → Vt} (hf : Parsed f) (hg : Parsed g) :
    Parsed (fun v => g (f v)) := by
  intro v
  show unparse (g (f v)) = unparse (g (f (unparse v)))
  rw [hg (f v), hf v, ← hg (f (unparse v))]

theorem Parsed.ite {c : Prop} [Decidable c] {f g : Vt → Vt} (hf : c → Parsed f)
    (hg : ¬c → Parsed g) : Parsed (fun v => if c then f v else g v) := by
  intro v
  show unparse (if c then f v else g v) = unparse (if c then f (unparse v) else g (unparse v))
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact hf hc v
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact hg hc v

theorem Parsed.foldl {α : Type} {f : Vt → α → Vt} (hf : ∀ a, Parsed (f · a)) :
    ∀ l : List α, Parsed (l.foldl f ·)
  | [], _ => rfl
  | a :: l, v => by
    show unparse (l.foldl f (f v a)) = unparse (l.foldl f (f (unparse v) a))
    rw [Parsed.foldl hf l (f v a), hf a v, ← Parsed.foldl hf l (f (unparse v) a)]

/-- Setting REP's character keeps an operation blind to the parser state. -/
theorem Parsed.set_last {f : Vt → Vt} (hf : Parsed f) (l : Option Char) :
    Parsed (fun v => { f v with last := l }) := fun v =>
  congrArg (fun w : Vt => { w with last := l }) (hf v)

theorem parsed_repeatAtMost (cap count : Nat) {f : Vt → Vt} (hf : Parsed f) :
    Parsed (·.repeatAtMost cap count f) := Parsed.foldl (f := fun w _ => f w) (fun _ => hf) _

theorem parsed_clearPending : Parsed Vt.clearPending := fun _ => rfl

theorem parsed_carriageReturn : Parsed Vt.carriageReturn := fun _ => rfl

theorem parsed_moveTo (x y : Nat) : Parsed (·.moveTo x y) := fun _ => rfl

theorem parsed_moveRel (dx dy : Int) : Parsed (·.moveRel dx dy) := fun _ => rfl

theorem parsed_setCol (x : Nat) : Parsed (·.setCol x) := fun _ => rfl

theorem parsed_tab : Parsed Vt.tab := fun _ => rfl

theorem parsed_backTab : Parsed Vt.backTab := fun _ => rfl

theorem parsed_saveCursor : Parsed Vt.saveCursor := fun _ => rfl

theorem parsed_restoreCursor : Parsed Vt.restoreCursor := fun _ => rfl

theorem parsed_scrollDownIn (t b : Nat) : Parsed (·.scrollDownIn t b) := fun _ => rfl

theorem parsed_scrollDown : Parsed Vt.scrollDown := fun _ => rfl

theorem parsed_putCell (x y : Nat) (c : Cell) : Parsed (·.putCell x y c) := fun _ => rfl

theorem parsed_mendRow (x y : Nat) : Parsed (·.mendRow x y) := fun _ => rfl

theorem parsed_eraseRowSpan (y a b : Nat) : Parsed (·.eraseRowSpan y a b) := fun _ => rfl

theorem parsed_deleteChars (n : Nat) : Parsed (·.deleteChars n) := fun _ => rfl

theorem parsed_insertChars (n : Nat) : Parsed (·.insertChars n) := fun _ => rfl

theorem parsed_eraseChars (n : Nat) : Parsed (·.eraseChars n) := fun _ => rfl

theorem parsed_applySgr (ps : List (Nat × Bool)) : Parsed (·.applySgr ps) := fun _ => rfl

theorem parsed_scrollUpPush (t b : Nat) (a : Bool) (e : End) :
    Parsed (·.scrollUpPush t b a e) := fun _ => rfl

theorem parsed_scrollUpIn (t b : Nat) (a : Bool) : Parsed (·.scrollUpIn t b a) := fun _ => rfl

theorem parsed_scrollUp : Parsed Vt.scrollUp := fun v => parsed_scrollUpIn v.top v.bot true v

theorem parsed_lineFeed : Parsed Vt.lineFeed := by
  intro v
  unfold Vt.lineFeed Vt.clearPending
  dsimp only
  split
  · exact parsed_scrollUp _
  · split <;> rfl

theorem parsed_reverseIndex : Parsed Vt.reverseIndex := by
  intro v
  unfold Vt.reverseIndex Vt.clearPending
  dsimp only
  split <;> rfl

theorem parsed_backspace : Parsed Vt.backspace := fun _ => rfl

theorem parsed_setEnd (y : Nat) (e : End) : Parsed (·.setEnd y e) := fun _ => rfl

theorem parsed_wrapEnding (e : End) : Parsed (·.wrapEnding e) := by
  intro v
  unfold Vt.wrapEnding
  dsimp only
  split
  · split
    · exact (parsed_carriageReturn.comp parsed_lineFeed).comp (parsed_setEnd (v.bot - 1) e) v
    · exact parsed_carriageReturn.comp (parsed_scrollUpPush v.top v.bot true e) v
  · split
    · exact (parsed_carriageReturn.comp parsed_lineFeed).comp (parsed_setEnd v.cursor.y e) v
    · exact parsed_carriageReturn.comp parsed_lineFeed v

theorem parsed_printWrap : Parsed Vt.printWrap := by
  intro v
  unfold Vt.printWrap
  split
  · split
    · exact parsed_wrapEnding .soft v
    · rfl
  · rfl

theorem parsed_printWideWrap (w : Nat) : Parsed (·.printWideWrap w) := by
  intro v
  unfold Vt.printWideWrap
  dsimp only
  split
  · exact
      ((((parsed_putCell v.cursor.x v.cursor.y (Cell.erased v.pen)).comp
                  (parsed_mendRow v.cursor.x v.cursor.y)).comp
              (show Parsed (·.unpadAbove v.cursor.y) from fun _ => rfl)).comp
          (parsed_wrapEnding .padded))
        v
  · rfl

theorem parsed_printShift (w : Nat) : Parsed (·.printShift w) := by
  intro v
  unfold Vt.printShift
  dsimp only
  split <;> rfl

theorem parsed_printPut (ch : Char) (w : Nat) : Parsed (·.printPut ch w) := by
  intro v
  unfold Vt.printPut
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem parsed_printAdvance (w : Nat) : Parsed (·.printAdvance w) := by
  intro v
  unfold Vt.printAdvance
  dsimp only
  split <;> rfl

theorem parsed_unpadAboveCursor : Parsed (fun v => v.unpadAbove v.cursor.y) := fun _ => rfl

/-- The cells a mark reads, its column and how their row ends, are read through `markCol`,
`getCell` and `rowEnd`, unfolded so the two sides' tests match. -/
theorem parsed_printMark (ch : Char) : Parsed (·.printMark ch) := by
  intro v
  unfold Vt.printMark Vt.markCol Vt.getCell Vt.getRow Vt.rowEnd
  dsimp only
  repeat' split
  all_goals rfl

/-- The column a mark joins is blind to the parser state. -/
theorem markCol_unparse (v : Vt) : (unparse v).markCol = v.markCol := rfl

/-- A cell is blind to the parser state. -/
theorem getCell_unparse (v : Vt) (x y : Nat) : (unparse v).getCell x y = v.getCell x y := rfl

/-- Whether a regional indicator joins a flag is blind to the parser state. -/
theorem joinsFlag_unparse (v : Vt) (c : Char) : (unparse v).joinsFlag c = v.joinsFlag c := rfl

/-- Whether a mark widens its glyph is blind to the parser state. -/
theorem widens_unparse (v : Vt) (c : Char) : (unparse v).widens c = v.widens c := rfl

theorem parsed_wrapEarly (p : Pen) : Parsed (·.wrapEarly p) := fun v =>
  ((((parsed_putCell v.cursor.x v.cursor.y (Cell.erased p)).comp
              (parsed_mendRow v.cursor.x v.cursor.y)).comp
          (show Parsed (·.unpadAbove v.cursor.y) from fun _ => rfl)).comp
      (parsed_wrapEnding .padded))
    v

theorem parsed_layWide (g : Cell) : Parsed (·.layWide g) := by
  intro v
  unfold Vt.layWide Vt.rowEnd
  dsimp only
  repeat' split
  all_goals rfl

theorem parsed_printWiden (c : Char) : Parsed (·.printWiden c) := by
  intro v
  unfold Vt.printWiden
  dsimp only
  rw [markCol_unparse, getCell_unparse]
  repeat' split
  · exact parsed_layWide _ _
  · exact ((parsed_wrapEarly _).comp (parsed_layWide _)) _
  · rfl

theorem parsed_print (ch : Char) : Parsed (·.print ch) := by
  intro v
  unfold Vt.print Vt.printChar
  dsimp only
  rw [joinsFlag_unparse, widens_unparse]
  repeat' split
  all_goals
    with_reducible
      first
      | exact parsed_printMark _ v
      | exact (parsed_printMark _).set_last _ v
      | exact parsed_printWiden _ v
      | exact (parsed_printWiden _).set_last _ v
      |
        exact
          ((((((parsed_printWrap.comp (parsed_printWideWrap _)).comp (parsed_printShift _)).comp
                          (parsed_printPut _ _)).comp
                      (parsed_printAdvance _)).comp
                  parsed_unpadAboveCursor).set_last
              _)
            v

theorem parsed_setPstate (p : PState) : Parsed ({ · with pstate := p }) := fun _ => rfl

theorem parsed_eraseLine (m : Nat) : Parsed (·.eraseLine m) := by
  intro v
  unfold Vt.eraseLine
  dsimp only
  split <;> rfl

theorem parsed_eraseCols (f : Nat → Nat) :
    Parsed (fun (w : Vt) => w.eraseRowSpan (f 0) 0 w.cols) := fun _ => rfl

theorem parsed_eraseScreen (m : Nat) : Parsed (·.eraseScreen m) := by
  intro v
  unfold Vt.eraseScreen
  dsimp only
  simp only [cursor_eraseLine, rows_eraseLine]
  split
  · exact
      ((parsed_eraseLine 0).comp
          (Parsed.foldl (f := fun v' i => v'.eraseRowSpan (v.cursor.y + 1 + i) 0 v'.cols)
            (fun _ _ => rfl) _))
        v
  · exact
      ((parsed_eraseLine 1).comp
          (Parsed.foldl (f := fun v' y => v'.eraseRowSpan y 0 v'.cols) (fun _ _ => rfl) _))
        v
  · exact Parsed.foldl (f := fun v' y => v'.eraseRowSpan y 0 v'.cols) (fun _ _ => rfl) _ v
  · rfl
  · rfl

theorem parsed_insertLines (n : Nat) : Parsed (·.insertLines n) := by
  intro v
  unfold Vt.insertLines
  dsimp only
  split
  · rfl
  · exact ((parsed_repeatAtMost _ _ (parsed_scrollDownIn _ _)).comp parsed_carriageReturn) v

theorem parsed_deleteLines (n : Nat) : Parsed (·.deleteLines n) := by
  intro v
  unfold Vt.deleteLines
  dsimp only
  split
  · rfl
  · exact ((parsed_repeatAtMost _ _ (parsed_scrollUpIn _ _ _)).comp parsed_carriageReturn) v

theorem parsed_toAlt : Parsed Vt.toAlt := by
  intro v
  unfold Vt.toAlt
  dsimp only
  split <;> exact rfl

theorem parsed_toMain : Parsed Vt.toMain := by
  intro v
  unfold Vt.toMain
  dsimp only
  split <;> exact rfl

theorem parsed_cleared : Parsed Vt.cleared := fun _ => rfl

theorem parsed_enterAlt : Parsed Vt.enterAlt :=
  (parsed_saveCursor.comp parsed_toAlt).comp parsed_cleared

theorem parsed_leaveAltClear : Parsed Vt.leaveAltClear := by
  intro v
  unfold Vt.leaveAltClear
  dsimp only
  split
  · exact (parsed_cleared.comp parsed_toMain) v
  · exact parsed_toMain v

theorem parsed_leaveAlt : Parsed Vt.leaveAlt := parsed_toMain.comp parsed_restoreCursor

theorem parsed_setMode (priv : Bool) (n : Nat) (on : Bool) : Parsed (·.setMode priv n on) := by
  intro v
  unfold Vt.setMode
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact parsed_toAlt v
      | exact parsed_toMain v
      | exact parsed_enterAlt v
      | exact parsed_leaveAltClear v
      | exact parsed_leaveAlt v
      | exact parsed_saveCursor v
      | exact parsed_restoreCursor v
      | exact parsed_moveTo 0 0 _

theorem parsed_setModes (priv : Bool) (ps : List (Nat × Bool)) (on : Bool) :
    Parsed (·.setModes priv ps on) :=
  Parsed.foldl (f := fun w (p : Nat × Bool) => w.setMode priv p.1 on)
    (fun _ => parsed_setMode _ _ _) ps

theorem parsed_saveMode (n : Nat) : Parsed (·.saveMode n) := fun _ => rfl

theorem parsed_restoreMode (n : Nat) : Parsed (·.restoreMode n) := by
  intro v
  unfold Vt.restoreMode
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact parsed_setMode _ _ _ v

/-- A dispatch is blind to the parser state. -/
theorem parsed_csiDispatch (s : CsiState) (final : UInt8) : Parsed (·.csiDispatch s final) := by
  intro v
  unfold Vt.csiDispatch
  dsimp only
  repeat' split
  all_goals
    with_reducible
      first
      | rfl
      | exact parsed_insertChars _ v
      | exact parsed_moveRel _ _ v
      | exact (parsed_moveRel _ _).comp parsed_carriageReturn v
      | exact parsed_setCol _ v
      | exact parsed_moveTo _ _ _
      | exact parsed_repeatAtMost _ _ parsed_tab v
      | exact parsed_repeatAtMost _ _ parsed_backTab v
      | exact parsed_repeatAtMost _ _ parsed_scrollUp v
      | exact parsed_repeatAtMost _ _ parsed_scrollDown v
      | exact parsed_eraseScreen _ v
      | exact parsed_eraseLine _ v
      | exact parsed_insertLines _ v
      | exact parsed_deleteLines _ v
      | exact parsed_deleteChars _ v
      | exact parsed_eraseChars _ v
      | exact (parsed_insertChars _).comp parsed_clearPending v
      | exact (parsed_deleteChars _).comp parsed_clearPending v
      | exact (parsed_eraseChars _).comp parsed_clearPending v
      | exact (parsed_eraseScreen _).comp parsed_clearPending v
      | exact (parsed_eraseLine _).comp parsed_clearPending v
      | exact parsed_setModes _ _ _ v
      | exact parsed_applySgr _ v
      | exact parsed_saveCursor v
      | exact parsed_restoreCursor v
      | exact parsed_repeatAtMost _ _ (parsed_print _) v
      |
        exact
          Parsed.foldl (f := fun w (p : Nat × Bool) => w.restoreMode p.1)
            (fun _ => parsed_restoreMode _) _ v
      |
        exact
          Parsed.foldl (f := fun w (p : Nat × Bool) => w.saveMode p.1) (fun _ => parsed_saveMode _)
            _ v

/-- A parameter byte leaves the collector's intermediate bytes. -/
theorem step_inters (c : Stream.Csi.Collect) {b : UInt8} (h1 : 0x30 ≤ b) (h2 : b ≤ 0x3F) :
    (c.step b).inters = c.inters := by
  unfold Stream.Csi.Collect.step
  dsimp only
  split
  · rfl
  · split
    · exact Mediation.push_inters c false
    · split
      · exact Mediation.push_inters c true
      · split
        · split <;> rfl
        · exfalso; u8

theorem fold_inters_body :
    ∀ (body : List UInt8) (c : Stream.Csi.Collect),
      (∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) → (body.foldl Stream.Csi.Collect.step c).inters = c.inters
  | [], _, _ => rfl
  | b :: body, c, h => by
    rw [List.foldl_cons, fold_inters_body body _ fun x hx => h x (List.mem_cons_of_mem b hx),
      step_inters c (h b List.mem_cons_self).1 (h b List.mem_cons_self).2]

/-- A dispatch from a terminal at the ground state whose parser state is set to `p` leaves, but
that state, what one from the terminal itself leaves. -/
theorem dispatch_ground {v : Vt} (hg : v.pstate = .ground) (p : PState) (s : CsiState) (f : UInt8) :
    { Vt.csiDispatch { v with pstate := p } s f with pstate := .ground } =
      { v.csiDispatch s f with pstate := .ground } :=
  (parsed_csiDispatch s f { v with pstate := p }).trans
    (congrArg (fun w => unparse (Vt.csiDispatch w s f)) (with_ps hg))

/-- `ESC [`, parameter bytes and a final byte, from a boundary: one dispatch, from the terminal
itself, of what the spec's collector reads in them, ending at the ground state with no character
for REP. -/
theorem feed_csi {v : Vt} (hb : v.atBoundary = true) {body : List UInt8}
    (hbody : ∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) {f : UInt8} (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E) :
    v.feed ([0x1B, 0x5B] ++ body ++ [f]) =
      { v.csiDispatch (Mediation.toVt (body.foldl Stream.Csi.Collect.step {}).close) f with
        pstate := .ground, last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  have hb' : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F := fun b h =>
    ⟨by
      have := (hbody b h).1; u8, (hbody b h).2⟩
  have hi : (Mediation.toVt (body.foldl Stream.Csi.Collect.step {})).inter = 0 := by
    show Mediation.interOf (body.foldl Stream.Csi.Collect.step {}).inters = 0
    rw [fold_inters_body body {} hbody]
    rfl
  rw [feed_append, Mediation.feed_body_toVt v body hb',
    show (v.step 0x1B).step 0x5B = v.feed [0x1B, 0x5B] from rfl, keeps_csi_open hg hu]
  refine
    (csi_final_step_eq (v :=
          { v with pstate := .csi (Mediation.toVt (body.foldl Stream.Csi.Collect.step {})) }) f rfl
          hu hi h1 h2).trans
      ?_
  show
    {
        {
          Vt.csiDispatch
            { v with pstate := .csi (Mediation.toVt (body.foldl Stream.Csi.Collect.step {})) }
            (Mediation.toVt (body.foldl Stream.Csi.Collect.step {})).close f with
          pstate := .ground } with
        last := none } =
      _
  rw [Mediation.collect_close, dispatch_ground hg]

/-- A byte of an intermediate keeps the collector's intermediate bytes and adds to them. -/
theorem step_inters_prefix (c : Stream.Csi.Collect) (b : UInt8) :
    ∃ l, (c.step b).inters = c.inters ++ l := by
  unfold Stream.Csi.Collect.step
  dsimp only
  split
  · exact ⟨[], by simp⟩
  · split
    · exact
        ⟨[], by
          rw [List.append_nil]; exact Mediation.push_inters c false⟩
    · split
      · exact
          ⟨[], by
            rw [List.append_nil]; exact Mediation.push_inters c true⟩
      · split
        · split
          · exact ⟨[], by simp⟩
          · exact ⟨[], by simp⟩
        · split
          · exact ⟨[b], rfl⟩
          · exact ⟨[], by simp⟩

theorem fold_inters_prefix :
    ∀ (bs : List UInt8) (c : Stream.Csi.Collect),
      ∃ l, (bs.foldl Stream.Csi.Collect.step c).inters = c.inters ++ l
  | [], _ => ⟨[], by simp⟩
  | b :: bs, c => by
    obtain ⟨l1, h1⟩ := step_inters_prefix c b
    obtain ⟨l2, h2⟩ := fold_inters_prefix bs (c.step b)
    exact ⟨l1 ++ l2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

/-- A control sequence written by its bytes with an intermediate byte reads with one. -/
theorem read_inters_ne {ps is : List UInt8} (hi : is ≠ [])
    (h1 : ∀ b ∈ is.take 1, 0x20 ≤ b ∧ b ≤ 0x2F) : (Stream.Csi.read (ps ++ is)).inters ≠ [] := by
  obtain ⟨b, is', rfl⟩ := List.exists_cons_of_ne_nil hi
  obtain ⟨hb1, hb2⟩ := h1 b (by simp)
  show (List.foldl Stream.Csi.Collect.step {} (ps ++ b :: is')).close.inters ≠ []
  rw [Mediation.close_inters, List.foldl_append, List.foldl_cons, Mediation.step_inter _ hb1 hb2]
  obtain ⟨l, hl⟩ :=
    fold_inters_prefix is'
      { List.foldl Stream.Csi.Collect.step {} ps with
        inters := (List.foldl Stream.Csi.Collect.step {} ps).inters ++ [b] }
  rw [hl]
  simp

/-! ## REP -/

/-- What REP does with the count `n`: the character the terminal holds, at most a screenful of
times, and nothing without one. -/
def repeats (v : Vt) (n : Nat) : Vt :=
  match v.last with
  | some c => v.repeatAtMost (v.cols * v.rows) n (·.print c)
  | none => v

theorem d_rep (v : Vt) (s : CsiState) (h : (s.ignore || !s.takes 0x62) = false) :
    v.csiDispatch s 0x62 = repeats v (s.arg 0 1) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

/-- REP written with parameters, from a boundary: the character the terminal holds, repeated as
many times as its first parameter counts. -/
theorem feed_rep_params {v : Vt} (hb : v.atBoundary = true) (ps : List Nat) (hlen : ps.length ≤ 30)
    (hle : ∀ n ∈ ps, n ≤ 65535) :
    v.feed ([0x1B, 0x5B] ++ Ref.params ps ++ [0x62]) =
      { repeats v (Ref.count (ps.headD 0)) with
        pstate := .ground, last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  obtain ⟨s, hs, hi, hig, ht, ha⟩ := Mediation.rep_open hg hu ps hlen hle
  rw [feed_append, hs, show ∀ w : Vt, w.feed [0x62] = w.step 0x62 from fun _ => rfl]
  refine
    (csi_final_step_eq (v := { v with pstate := .csi s }) 0x62 rfl hu hi (by decide)
          (by decide)).trans
      ?_
  show
    { { Vt.csiDispatch { v with pstate := .csi s } s.close 0x62 with pstate := .ground } with
        last := none } =
      _
  rw [dispatch_ground hg,
    d_rep v s.close
      (by
        rw [hig, ht]; rfl),
    ha]

theorem count_le {n : Nat} (h : n ≤ 65535) : Ref.count n ≤ 65535 := by
  unfold Ref.count; split <;> omega

theorem count_count (n : Nat) : Ref.count (Ref.count n) = Ref.count n := by
  unfold Ref.count; split <;> simp_all

/-- The REP clients are shown, from a boundary: the terminal reads it as it reads the model's REP
of its count. -/
theorem rep_seq {v : Vt} (hb : v.atBoundary = true) {n : Nat} (hn : n ≤ 65535) :
    v.feed (Ref.Seq.rep n).bytes =
      { repeats v (Ref.count n) with pstate := .ground, last := none } :=
  feed_rep_params hb [n] (by simp) (by simpa using hn)

theorem repeats_csi {v : Vt} (hb : v.atBoundary = true) {m : Option UInt8} {ps : List Nat}
    {f : UInt8} (ok : (Stream.Token.csi m ps f).Ok)
    (hr : (Stream.Token.csi m ps f).verdict = .repeated) :
    (Ref.Seq.rep (Stream.Token.csi m ps f).repCount).Ok ∧
      v.feed (Stream.Token.csi m ps f).bytes =
        v.feed (Ref.Seq.rep (Stream.Token.csi m ps f).repCount).bytes := by
  obtain ⟨rfl, rfl⟩ := (Mediation.csi_verdict_rep ok).1 hr
  obtain ⟨-, hl, hle, -, -⟩ := ok
  have h0 : ps.headD 0 ≤ 65535 := by
    cases ps with
    | nil => simp
    | cons a as => exact hle a (by simp)
  refine ⟨count_le h0, ?_⟩
  show v.feed ([0x1B, 0x5B] ++ [] ++ Ref.params ps ++ [0x62]) =
    v.feed (Ref.Seq.rep (Ref.count (ps.headD 0))).bytes
  rw [List.append_nil, feed_rep_params hb ps hl hle, rep_seq hb (count_le h0), count_count]

theorem repeats_seq {v : Vt} (hb : v.atBoundary = true) {ps is : List UInt8} {f : UInt8}
    (ok : (Stream.Token.seq ps is f).Ok) (hr : (Stream.Token.seq ps is f).verdict = .repeated) :
    (Ref.Seq.rep (Stream.Token.seq ps is f).repCount).Ok ∧
      v.feed (Stream.Token.seq ps is f).bytes =
        v.feed (Ref.Seq.rep (Stream.Token.seq ps is f).repCount).bytes := by
  obtain ⟨rfl, hs⟩ := (Mediation.seq_verdict_rep ps is f).1 hr
  obtain ⟨hps, hi1, -, -, -⟩ := ok
  have hnil : is = [] := by
    cases is with
    | nil => rfl
    | cons b is' =>
      have := read_inters_ne (ps := ps) (List.cons_ne_nil b is') hi1
      unfold Mediation.repShaped at hs
      simp_all
  subst hnil
  have hv : (Stream.Csi.read ps).value 0 ≤ 65535 := by
    obtain ⟨-, hc⟩ := Mediation.read_capped ps
    unfold Stream.Csi.value Stream.Csi.values
    rw [List.getD_eq_getElem?_getD]
    cases h : ((Stream.Csi.read ps).params.map (·.1))[0]? with
    | none => simp
    | some x =>
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h)
      exact hc p hp
  have hc : (Stream.Token.seq ps [] 0x62).repCount = Ref.count ((Stream.Csi.read ps).value 0) := by
    show Ref.count ((Stream.Csi.read (ps ++ [])).value 0) = _
    rw [List.append_nil]
  rw [hc]
  refine ⟨count_le hv, ?_⟩
  show v.feed ([0x1B, 0x5B] ++ ps ++ [] ++ [0x62]) = _
  rw [List.append_nil, feed_csi hb hps (by decide) (by decide), rep_seq hb (count_le hv),
    count_count, d_rep _ _ ?_, Mediation.arg_count]
  · rfl
  · rw [List.append_nil] at hs
    have h := (Mediation.rep_shaped ps).trans hs
    rw [Mediation.collect_close] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨-, h2⟩, h3⟩ := h
    rw [h3]
    simpa using h2

theorem unowned_of {t : Stream.Token} {r : Stream.Verdict} (h : t.verdict = r) (hr : r ≠ .owned) :
    t.unowned = r := by
  unfold Stream.Token.verdict at h
  split at h
  · exact absurd h.symm hr
  · exact h

/-- A token that is no raised one, read as REP. -/
theorem repeats_flat {v : Vt} (hb : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (hr : t.verdict = .repeated) (hn : ∀ t' i, t ≠ .raised t' i) :
    (Ref.Seq.rep t.repCount).Ok ∧ v.feed t.bytes = v.feed (Ref.Seq.rep t.repCount).bytes := by
  have hu := unowned_of hr (fun h => nomatch h)
  cases t with
  | csi m ps f => exact repeats_csi hb ok hr
  | seq ps is f => exact repeats_seq hb ok hr
  | text c => cases hu
  | control b => exact absurd hu (Mediation.control_ne_rep b)
  | osc p st => exact absurd hu (Mediation.osc_unowned_ne_rep p st)
  | str i d => exact absurd hu (Mediation.str_ne_rep i d)
  | esc f => exact absurd hu (Mediation.esc_ne_rep f)
  | raised t' i => exact absurd rfl (hn t' i)
  | escSeq is f => exact absurd hu (Mediation.escSeq_ne_rep is f)
  | char c => exact absurd hu (Mediation.char_ne_rep c)
  | stray b => cases hu

/-- A token read as REP, from a boundary: the model's REP of its count, which reads the same. -/
theorem repeats_feed {v : Vt} (hb : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (hr : t.verdict = .repeated) :
    (Ref.Seq.rep t.repCount).Ok ∧ v.feed t.bytes = v.feed (Ref.Seq.rep t.repCount).bytes := by
  cases t with
  | raised t i =>
    have hra := ok.2.1
    have h := repeats_flat hb t ok.1 ((Mediation.raised_verdict t i).1 hr)
      (by cases t <;> simp_all [Stream.Token.Raisable])
    exact ⟨h.1, (Mediation.raised_feed v t i ok).trans h.2⟩
  | _ => exact repeats_flat hb _ ok hr (by simp)

/-! ## Control sequences the model reads -/

/-- A dispatch the terminal takes: a collector it acts on, whose private marker the final byte
takes. -/
abbrev Taken (s : CsiState) (f : UInt8) : Prop := (s.ignore || !s.takes f) = false

/-- A parameter as a dispatch reads it: `d` for an omitted or zero one. -/
def dflt (d n : Nat) : Nat := if n = 0 then d else n

theorem d40 (v : Vt) {s : CsiState} (h : Taken s 0x40) :
    v.csiDispatch s 0x40 = (v.insertChars (s.arg 0 1)).clearPending := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d41 (v : Vt) {s : CsiState} (h : Taken s 0x41) :
    v.csiDispatch s 0x41 = v.moveRel 0 (-(Int.ofNat (s.arg 0 1))) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d42 (v : Vt) {s : CsiState} (h : Taken s 0x42) :
    v.csiDispatch s 0x42 = v.moveRel 0 (Int.ofNat (s.arg 0 1)) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d43 (v : Vt) {s : CsiState} (h : Taken s 0x43) :
    v.csiDispatch s 0x43 = v.moveRel (Int.ofNat (s.arg 0 1)) 0 := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d44 (v : Vt) {s : CsiState} (h : Taken s 0x44) :
    v.csiDispatch s 0x44 = v.moveRel (-(Int.ofNat (s.arg 0 1))) 0 := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d45 (v : Vt) {s : CsiState} (h : Taken s 0x45) :
    v.csiDispatch s 0x45 = (v.moveRel 0 (Int.ofNat (s.arg 0 1))).carriageReturn := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d46 (v : Vt) {s : CsiState} (h : Taken s 0x46) :
    v.csiDispatch s 0x46 = (v.moveRel 0 (-(Int.ofNat (s.arg 0 1)))).carriageReturn := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d47 (v : Vt) {s : CsiState} (h : Taken s 0x47) :
    v.csiDispatch s 0x47 = v.setCol (s.arg 0 1 - 1) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d48 (v : Vt) {s : CsiState} (h : Taken s 0x48) :
    v.csiDispatch s 0x48 = v.moveTo (s.arg 1 1 - 1) (s.arg 0 1 - 1) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d49 (v : Vt) {s : CsiState} (h : Taken s 0x49) :
    v.csiDispatch s 0x49 = v.repeatAtMost v.cols (s.arg 0 1) Vt.tab := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d4A (v : Vt) {s : CsiState} (h : Taken s 0x4A) :
    v.csiDispatch s 0x4A =
      if s.arg 0 0 ≤ 2 then (v.eraseScreen (s.arg 0 0)).clearPending else v.eraseScreen (s.arg 0 0) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d4B (v : Vt) {s : CsiState} (h : Taken s 0x4B) :
    v.csiDispatch s 0x4B =
      if s.arg 0 0 ≤ 2 then (v.eraseLine (s.arg 0 0)).clearPending else v.eraseLine (s.arg 0 0) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d4C (v : Vt) {s : CsiState} (h : Taken s 0x4C) :
    v.csiDispatch s 0x4C = v.insertLines (s.arg 0 1) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d4D (v : Vt) {s : CsiState} (h : Taken s 0x4D) :
    v.csiDispatch s 0x4D = v.deleteLines (s.arg 0 1) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d50 (v : Vt) {s : CsiState} (h : Taken s 0x50) :
    v.csiDispatch s 0x50 = (v.deleteChars (s.arg 0 1)).clearPending := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d58 (v : Vt) {s : CsiState} (h : Taken s 0x58) :
    v.csiDispatch s 0x58 = (v.eraseChars (s.arg 0 1)).clearPending := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d60 (v : Vt) {s : CsiState} (h : Taken s 0x60) :
    v.csiDispatch s 0x60 = v.setCol (s.arg 0 1 - 1) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d61 (v : Vt) {s : CsiState} (h : Taken s 0x61) :
    v.csiDispatch s 0x61 = v.moveRel (Int.ofNat (s.arg 0 1)) 0 := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d64 (v : Vt) {s : CsiState} (h : Taken s 0x64) :
    v.csiDispatch s 0x64 = v.moveTo v.cursor.x (s.arg 0 1 - 1) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d65 (v : Vt) {s : CsiState} (h : Taken s 0x65) :
    v.csiDispatch s 0x65 = v.moveRel 0 (Int.ofNat (s.arg 0 1)) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d66 (v : Vt) {s : CsiState} (h : Taken s 0x66) :
    v.csiDispatch s 0x66 = v.moveTo (s.arg 1 1 - 1) (s.arg 0 1 - 1) := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d68 (v : Vt) {s : CsiState} (h : Taken s 0x68) :
    v.csiDispatch s 0x68 = v.setModes (s.priv == 0x3F) s.params.toList true := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d6C (v : Vt) {s : CsiState} (h : Taken s 0x6C) :
    v.csiDispatch s 0x6C = v.setModes (s.priv == 0x3F) s.params.toList false := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d6D (v : Vt) {s : CsiState} (h : Taken s 0x6D) :
    v.csiDispatch s 0x6D = v.applySgr s.params.toList := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem d72 (v : Vt) {s : CsiState} (h : Taken s 0x72) (hp : s.priv = 0) :
    v.csiDispatch s 0x72 =
      (if (s.arg 0 1 - 1 < min (s.arg 1 v.rows) v.rows - 1 &&
            min (s.arg 1 v.rows) v.rows - 1 < v.rows) = true then
        Vt.moveTo { v with top := s.arg 0 1 - 1, bot := min (s.arg 1 v.rows) v.rows - 1 } 0 0
      else v) := by
  unfold Vt.csiDispatch
  rw [ite_eq_right (Bool.ne_true_of_eq_false h)]
  show (if s.priv == 0x3F then _ else _) = _
  rw [hp]
  rfl

theorem d73 (v : Vt) {s : CsiState} (h : Taken s 0x73) (hp : s.priv = 0) :
    v.csiDispatch s 0x73 = (if s.params.isEmpty then v.saveCursor else v) := by
  unfold Vt.csiDispatch
  rw [ite_eq_right (Bool.ne_true_of_eq_false h)]
  show (if s.priv == 0x3F then _ else _) = _
  rw [hp]
  rfl

theorem d73q (v : Vt) {s : CsiState} (h : Taken s 0x73) (hp : s.priv = 0x3F) :
    v.csiDispatch s 0x73 = s.params.toList.foldl (fun w p => w.saveMode p.1) v := by
  unfold Vt.csiDispatch
  rw [ite_eq_right (Bool.ne_true_of_eq_false h)]
  show (if s.priv == 0x3F then _ else _) = _
  rw [hp]
  rfl

theorem d75 (v : Vt) {s : CsiState} (h : Taken s 0x75) :
    v.csiDispatch s 0x75 = v.restoreCursor := by
  unfold Vt.csiDispatch
  exact ite_eq_right (Bool.ne_true_of_eq_false h)

theorem taken_plain {s : CsiState} (hp : s.priv = 0) (hi : s.ignore = false) (f : UInt8) :
    Taken s f := by
  unfold Taken CsiState.takes
  rw [hi, hp]
  rfl

theorem taken_dec {s : CsiState} (hp : s.priv = 0x3F) (hi : s.ignore = false) {f : UInt8}
    (hf : f = 0x68 ∨ f = 0x6C ∨ f = 0x4A ∨ f = 0x4B ∨ f = 0x72 ∨ f = 0x73) : Taken s f := by
  unfold Taken CsiState.takes
  rw [hi, hp]
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem arg_of {s : CsiState} {l : List (Nat × Bool)} (h : s.params.toList = l) (i d : Nat) :
    s.arg i d = dflt d ((l.map (·.1)).getD i 0) := by
  unfold CsiState.arg dflt
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases l[i]? with
  | none => rfl
  | some p =>
    obtain ⟨n, b⟩ := p
    cases n <;> rfl

/-- What the terminal collects of a control sequence's parameter bytes, closed as its final byte
closes it. -/
abbrev col (body : List UInt8) : CsiState :=
  Mediation.toVt (body.foldl Stream.Csi.Collect.step {}).close

theorem col_params (body : List UInt8) :
    (col body).params.toList = (Stream.Csi.read body).params := by
  simp [Mediation.toVt, Stream.Csi.read]

theorem col_arg (body : List UInt8) (i d : Nat) :
    (col body).arg i d = dflt d ((Stream.Csi.read body).value i) :=
  arg_of (col_params body) i d

theorem value_le (body : List UInt8) (i : Nat) : (Stream.Csi.read body).value i ≤ 65535 := by
  obtain ⟨-, hc⟩ := Mediation.read_capped body
  unfold Stream.Csi.value Stream.Csi.values
  rw [List.getD_eq_getElem?_getD]
  cases h : ((Stream.Csi.read body).params.map (·.1))[i]? with
  | none => simp
  | some x =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h)
    exact hc p hp

/-- The model's control sequence with parameters `codes` and the final byte `f`, from a
boundary: one dispatch, from the terminal itself, of a collector it takes with those
parameters. -/
theorem feed_codes {v : Vt} (hb : v.atBoundary = true) (codes : List Nat) {f : UInt8}
    (hcap : codes.length ≤ 30) (hle : ∀ n ∈ codes, n ≤ 65535) (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E) :
    ∃ t : CsiState, t.priv = 0 ∧ t.ignore = false ∧ t.params.toList = codes.map (·, false) ∧
      v.feed (Ref.csi codes f) = { v.csiDispatch t f with pstate := .ground, last := none } := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  cases codes with
  | nil =>
    refine ⟨{}, rfl, rfl, rfl, ?_⟩
    rw [Conform.csi_bare_feed f h1 h2 hg hu]
    exact congrArg (fun w : Vt => { w with last := none }) (dispatch_ground hg _ _ _)
  | cons n ns =>
    obtain ⟨t, p, hp, hi, hl, he⟩ :=
      Conform.csi_codes_feed (n :: ns) f (by simp) hcap hle h1 h2 hg hu
    refine ⟨t, hp, hi, hl, ?_⟩
    rw [he]
    exact congrArg (fun w : Vt => { w with last := none }) (dispatch_ground hg _ _ _)

/-- A control sequence written by its parameter bytes that the terminal dispatches as it
dispatches the model's sequence with parameters `codes` and the final byte `g`. -/
theorem one_csi {v : Vt} (hb : v.atBoundary = true) {body : List UInt8}
    (hbody : ∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) {f : UInt8} (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E)
    {codes : List Nat} {g : UInt8} (hcap : codes.length ≤ 30) (hle : ∀ n ∈ codes, n ≤ 65535)
    (g1 : 0x40 ≤ g) (g2 : g ≤ 0x7E)
    (hd : ∀ t : CsiState, t.priv = 0 → t.ignore = false → t.params.toList = codes.map (·, false) →
      v.csiDispatch (col body) f = v.csiDispatch t g) :
    v.feed ([0x1B, 0x5B] ++ body ++ [f]) = v.feed (Ref.csi codes g) := by
  obtain ⟨t, hp, hi, hl, he⟩ := feed_codes hb codes hcap hle g1 g2
  rw [feed_csi hb hbody h1 h2, he, hd t hp hi hl]

/-! ## A sequence's end -/

/-- A terminal at the ground state without REP's character, as a complete sequence leaves it. -/
abbrev calm (v : Vt) : Vt := { v with pstate := .ground, last := none }

/-- An operation blind to the parser state and to REP's character leaves, once a sequence ends,
what it leaves from the terminal before the sequence. -/
theorem calm_of {f : Vt → Vt} (hp : Parsed f) (hb : Blind f) (x : Vt) :
    calm (f (calm x)) = calm (f x) :=
  (congrArg unparse (hb (unparse x))).symm.trans (congrArg unrep (hp x)).symm

theorem calm_ground {w : Vt} (h : w.pstate = .ground) : calm w = unrep w :=
  congrArg unrep (with_ps h)

theorem dispatch_congr (v : Vt) {s t : CsiState} (hi : s.ignore = t.ignore) (hp : s.priv = t.priv)
    (hps : s.params = t.params) (f : UInt8) : v.csiDispatch s f = v.csiDispatch t f := by
  unfold Vt.csiDispatch CsiState.takes CsiState.arg
  rw [hi, hp, hps]

theorem params_flat : ∀ {l : List (Nat × Bool)}, (l.any (·.2)) = false →
    l = (l.map (·.1)).map (·, false)
  | [], _ => rfl
  | (n, b) :: l, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := h
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by simp_all, params_flat h2⟩

theorem col_priv (body : List UInt8) :
    (col body).priv = (Stream.Csi.read body).marker.getD 0 := rfl

theorem col_ignore (body : List UInt8) : (col body).ignore = (Stream.Csi.read body).ignored := rfl

theorem read_inters_body {body : List UInt8} (hbody : ∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) :
    (Stream.Csi.read body).inters = [] := by
  show (body.foldl Stream.Csi.Collect.step {}).close.inters = []
  rw [Mediation.close_inters, fold_inters_body body {} hbody]

/-- A control sequence written by its parameter bytes that the terminal dispatches as it
dispatches one of the model's sequences, `s`. -/
theorem seq_csi {v : Vt} (hb : v.atBoundary = true) {body : List UInt8}
    (hbody : ∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) {f : UInt8} (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E)
    {s : Ref.Seq} {codes : List Nat} {g : UInt8} (hs : s.bytes = Ref.csi codes g) (hok : s.Ok)
    (hcap : codes.length ≤ 30) (hle : ∀ n ∈ codes, n ≤ 65535) (g1 : 0x40 ≤ g) (g2 : g ≤ 0x7E)
    (hd : ∀ t : CsiState, t.priv = 0 → t.ignore = false → t.params.toList = codes.map (·, false) →
      v.csiDispatch (col body) f = v.csiDispatch t g) :
    (∀ x ∈ [s], x.Ok) ∧
      v.feed ([0x1B, 0x5B] ++ body ++ [f]) = v.feed ([s].flatMap Ref.Seq.bytes) := by
  refine ⟨fun x hx => by rw [List.mem_singleton.1 hx]; exact hok, ?_⟩
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hs]
  exact one_csi hb hbody h1 h2 hcap hle g1 g2 hd

theorem le_one {a : Nat} (ha : a ≤ 65535) : ∀ n ∈ [a], n ≤ 65535 := fun n hn => by
  rw [List.mem_singleton.1 hn]; exact ha

theorem le_two {a b : Nat} (ha : a ≤ 65535) (hb : b ≤ 65535) : ∀ n ∈ [a, b], n ≤ 65535 :=
  fun n hn => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact ha
    · exact hb

/-! ## HT, to the last column -/

theorem tab_cols (w : Vt) : (Vt.tab w).cols = w.cols := rfl

theorem tab_x (w : Vt) :
    (Vt.tab w).cursor.x = min (nextTabStop w.tabs w.cols (w.cursor.x + 1)) (w.cols - 1) := rfl

theorem tab_fix (w : Vt) (hx : w.cursor.x = w.cols - 1) : Vt.tab w = w := by
  have hn : min (nextTabStop w.tabs w.cols (w.cursor.x + 1)) (w.cols - 1) = w.cursor.x := by
    obtain ⟨h1, h2, -⟩ := nextTabStop_spec w.tabs w.cols (w.cursor.x + 1)
    omega
  unfold Vt.tab
  rw [hn]

theorem rep_tab_cols (v : Vt) : ∀ k, (Nat.repeat Vt.tab k v).cols = v.cols
  | 0 => rfl
  | k + 1 => (tab_cols _).trans (rep_tab_cols v k)

theorem rep_tab_ps (v : Vt) : ∀ k, (Nat.repeat Vt.tab k v).pstate = v.pstate
  | 0 => rfl
  | k + 1 => (ps_tab _).trans (rep_tab_ps v k)

theorem rep_tab_un (v : Vt) : ∀ k, (Nat.repeat Vt.tab k v).u8need = v.u8need
  | 0 => rfl
  | k + 1 => (un_tab _).trans (rep_tab_un v k)

theorem rep_tab_x (v : Vt) :
    ∀ k, min k (v.cols - 1) ≤ (Nat.repeat Vt.tab k v).cursor.x ∧
      (1 ≤ k → (Nat.repeat Vt.tab k v).cursor.x ≤ v.cols - 1)
  | 0 => ⟨by simp, by omega⟩
  | k + 1 => by
    obtain ⟨ih, -⟩ := rep_tab_x v k
    have hc := rep_tab_cols v k
    obtain ⟨h1, h2, -⟩ := nextTabStop_spec (Nat.repeat Vt.tab k v).tabs
      (Nat.repeat Vt.tab k v).cols ((Nat.repeat Vt.tab k v).cursor.x + 1)
    show min (k + 1) (v.cols - 1) ≤ (Vt.tab (Nat.repeat Vt.tab k v)).cursor.x ∧
      (1 ≤ k + 1 → (Vt.tab (Nat.repeat Vt.tab k v)).cursor.x ≤ v.cols - 1)
    rw [tab_x]
    rw [hc] at h1 h2 ⊢
    exact ⟨by omega, fun _ => by omega⟩

theorem rep_tab_fix (v : Vt) (hc : 1 ≤ v.cols) :
    ∀ j, Nat.repeat Vt.tab (v.cols + j) v = Nat.repeat Vt.tab v.cols v
  | 0 => rfl
  | j + 1 => by
    show Vt.tab (Nat.repeat Vt.tab (v.cols + j) v) = _
    rw [rep_tab_fix v hc j]
    apply tab_fix
    · obtain ⟨h1, h2⟩ := rep_tab_x v v.cols
      rw [rep_tab_cols]
      have := h2 hc
      omega

theorem tabs_min (v : Vt) (hc : 1 ≤ v.cols) (n : Nat) :
    Nat.repeat Vt.tab (min n v.cols) v = Nat.repeat Vt.tab n v := by
  by_cases h : n ≤ v.cols
  · rw [Nat.min_eq_left h]
  · obtain ⟨j, rfl⟩ : ∃ j, n = v.cols + j := ⟨n - v.cols, by omega⟩
    rw [Nat.min_eq_right (by omega), rep_tab_fix v hc j]

theorem feed_tabs {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) :
    ∀ k, v.feed (List.replicate (k + 1) 0x09) = unrep (Nat.repeat Vt.tab (k + 1) v)
  | 0 => by
    rw [show List.replicate (0 + 1) (0x09 : UInt8) = [0x09] from rfl,
      Conform.ctl_feed 0x09 (by decide) (by decide) hg hu]
    rfl
  | k + 1 => by
    rw [List.replicate_succ', feed_append, feed_tabs hg hu k,
      Conform.ctl_feed (v := unrep (Nat.repeat Vt.tab (k + 1) v)) 0x09 (by decide) (by decide)
        ((rep_tab_ps v (k + 1)).trans hg) ((rep_tab_un v (k + 1)).trans hu)]
    exact (blind_tab _).symm

/-! ## HT on a ruler with a stop every eight columns -/

/-- A stop of that ruler, as arithmetic. -/
theorem stop_iff {b : Nat} : (b % 8 == 0 && b != 0) = true ↔ (b % 8 = 0 ∧ b ≠ 0) := by
  simp

/-- From the column eight times `k`, or the last, HT moves to the column eight times `k + 1`, or
the last. -/
theorem tab_x_eight (w : Vt)
    (ht : ∀ i, i < w.cols → w.tabs.getD i false = (i % 8 == 0 && i != 0)) (k : Nat)
    (hx : w.cursor.x = min (8 * k) (w.cols - 1)) :
    (Vt.tab w).cursor.x = min (8 * (k + 1)) (w.cols - 1) := by
  rw [tab_x]
  obtain ⟨h1, h2, h3, h4⟩ := nextTabStop_spec w.tabs w.cols (w.cursor.x + 1)
  generalize nextTabStop w.tabs w.cols (w.cursor.x + 1) = n at h1 h2 h3 h4 ⊢
  by_cases hA : 8 * k < w.cols - 1
  · have hx8 : w.cursor.x = 8 * k := by omega
    rw [hx8] at h1 h4
    -- a stop before the last column is a multiple of eight
    have hstop : n < w.cols - 1 → n % 8 = 0 := fun hn =>
      (stop_iff.mp ((ht n (by omega)).symm.trans (h3.resolve_left (by omega)))).1
    by_cases hB : 8 * (k + 1) < w.cols - 1
    · -- the stop eight columns on is the next one
      have hle : n ≤ 8 * (k + 1) := by
        refine Nat.le_of_not_lt fun hlt => ?_
        have hf := h4 (8 * (k + 1)) (by omega) hlt
        rw [ht (8 * (k + 1)) (by omega)] at hf
        have htr : (8 * (k + 1) % 8 == 0 && 8 * (k + 1) != 0) = true :=
          stop_iff.mpr ⟨by omega, by omega⟩
        rw [hf] at htr
        exact Bool.false_ne_true htr
      have := hstop (by omega)
      omega
    · -- no stop before the last column
      by_cases hn : n < w.cols - 1
      · have := hstop hn
        omega
      · omega
  · rw [show w.cursor.x = w.cols - 1 from by omega] at h1
    omega

/-- HT keeps the ruler. -/
theorem rep_tab_tabs (v : Vt) : ∀ k, (Nat.repeat Vt.tab k v).tabs = v.tabs
  | 0 => rfl
  | k + 1 =>
    (show (Vt.tab (Nat.repeat Vt.tab k v)).tabs = (Nat.repeat Vt.tab k v).tabs from rfl).trans
      (rep_tab_tabs v k)

/-- `k` HTs from column 0 reach the column eight times `k`, or the last. -/
theorem rep_tab_x_eight (v : Vt)
    (ht : ∀ i, i < v.cols → v.tabs.getD i false = (i % 8 == 0 && i != 0)) (h0 : v.cursor.x = 0) :
    ∀ k, (Nat.repeat Vt.tab k v).cursor.x = min (8 * k) (v.cols - 1)
  | 0 => by
    show v.cursor.x = _
    omega
  | k + 1 => by
    have hc := rep_tab_cols v k
    have hs := rep_tab_tabs v k
    have h :=
      tab_x_eight (Nat.repeat Vt.tab k v)
        (fun i hi => by
          rw [hs]; exact ht i (hc ▸ hi))
        k
        (by
          rw [hc]; exact rep_tab_x_eight v ht h0 k)
    rw [hc] at h
    exact h

/-- **CR, then `k` HTs, on a ruler with a stop every eight columns**, from ground with nothing
half-decoded: the cursor lands on the column eight times `k`, or the last. -/
theorem cr_tabs_x (v : Vt) (hg : v.pstate = .ground) (hu : v.u8need = 0)
    (ht : ∀ i, i < v.cols → v.tabs.getD i false = (i % 8 == 0 && i != 0)) (k : Nat) :
    (v.feed (0x0D :: List.replicate k 0x09)).cursor.x = min (8 * k) (v.cols - 1) := by
  rw [show (0x0D : UInt8) :: List.replicate k 0x09 = [0x0D] ++ List.replicate k 0x09 from rfl,
    feed_append, Conform.ctl_feed 0x0D (by decide) (by decide) hg hu]
  have hux : ({ v.ctl 0x0D with last := none } : Vt).cursor.x = 0 := rfl
  have hug : ({ v.ctl 0x0D with last := none } : Vt).pstate = .ground := (ps_ctl v 0x0D).trans hg
  have huu : ({ v.ctl 0x0D with last := none } : Vt).u8need = 0 := (un_ctl v 0x0D).trans hu
  have huc : ({ v.ctl 0x0D with last := none } : Vt).cols = v.cols := rfl
  have hut : ({ v.ctl 0x0D with last := none } : Vt).tabs = v.tabs := rfl
  cases k with
  | zero => exact hux.trans (by omega)
  | succ j =>
    rw [feed_tabs hug huu j]
    refine (rep_tab_x_eight _ (fun i hi => ?_) hux (j + 1)).trans (by rw [huc])
    rw [hut]
    exact ht i (huc ▸ hi)

theorem hts_bytes : ∀ n, (List.replicate n Ref.Seq.ht).flatMap Ref.Seq.bytes = List.replicate n 0x09
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.flatMap_cons, hts_bytes n]
    rfl

/-! ## DEC private modes -/

theorem set_feed {w : Vt} (hb : w.atBoundary = true) {n : Nat} (hn : n ≤ 65535) (on : Bool) :
    w.feed ([0x1B, 0x5B, 0x3F] ++ Ref.dec n ++ [if on then 0x68 else 0x6C]) =
      calm (w.setMode true n on) := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff w).1 hb
  obtain ⟨t, p, hp, hi, hl, he⟩ := Conform.csi_priv_feed n (if on then 0x68 else 0x6C) hn
    (by cases on <;> decide) (by cases on <;> decide) hg hu
  rw [he]
  have hd : Vt.csiDispatch w t (if on then 0x68 else 0x6C) = w.setMode true n on := by
    cases on
    · show Vt.csiDispatch w t 0x6C = _
      rw [d6C w (taken_dec hp hi (by decide)), hp, hl]
      rfl
    · show Vt.csiDispatch w t 0x68 = _
      rw [d68 w (taken_dec hp hi (by decide)), hp, hl]
      rfl
  exact congrArg (fun x : Vt => { x with last := none })
    ((dispatch_ground hg _ _ _).trans (congrArg unparse hd))

theorem decsc_feed {w : Vt} (hb : w.atBoundary = true) :
    w.feed [0x1B, 0x37] = calm (w.setMode true 1048 true) := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff w).1 hb
  rw [Conform.esc_feed_ground 0x37 hg hu rfl hu]
  rfl

theorem decrc_feed {w : Vt} (hb : w.atBoundary = true) :
    w.feed [0x1B, 0x38] = calm (w.setMode true 1048 false) := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff w).1 hb
  rw [Conform.esc_feed_ground 0x38 hg hu rfl hu]
  rfl

theorem decMode_cases (on : Bool) (n : Nat) :
    Stream.decMode on n = none ∨ (∃ d, Stream.decMode on n = some (.departs d)) ∨
      ∃ ss, Stream.decMode on n = some (.reads ss) := by
  unfold Stream.decMode
  split
  all_goals first
    | exact Or.inr (Or.inr ⟨_, rfl⟩)
    | exact Or.inr (Or.inl ⟨_, rfl⟩)
    | exact Or.inl rfl
    | (split
       · exact Or.inl rfl
       · exact Or.inr (Or.inl ⟨_, rfl⟩))

theorem mode_of {on : Bool} {n : Nat} (hs : (Stream.decMode on n).isSome = true)
    (hd : (match Stream.decMode on n with
      | some (.departs d) => some d
      | _ => none) = none) : ∃ ss, Stream.decMode on n = some (.reads ss) := by
  rcases decMode_cases on n with h | ⟨d, h⟩ | h
  · rw [h] at hs; cases hs
  · rw [h] at hd; cases hd
  · exact h

theorem decMode_reads {on : Bool} {n : Nat} {ss : List Ref.Seq}
    (h : Stream.decMode on n = some (.reads ss)) :
    (∃ m : Ref.Mode, ss = [.set m on] ∧ m.number = n ∧ n ≤ 65535 ∧ (Ref.Seq.set m on).Ok) ∨
      (n = 1048 ∧ ss = [if on then .decsc else .decrc]) := by
  unfold Stream.decMode at h
  split at h
  all_goals
    first
    | (cases h; done)
    | (cases h; exact Or.inl ⟨_, rfl, rfl, by decide, True.intro⟩)
    | (cases h; exact Or.inr ⟨rfl, rfl⟩)
    | (split at h <;> cases h)

theorem piece_feed {w : Vt} (hb : w.atBoundary = true) {on : Bool} {n : Nat} {ss : List Ref.Seq}
    (h : Stream.decMode on n = some (.reads ss)) :
    (∀ s ∈ ss, s.Ok) ∧ w.feed (ss.flatMap Ref.Seq.bytes) = calm (w.setMode true n on) := by
  rcases decMode_reads h with ⟨m, rfl, rfl, hn, hok⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun s hs => ?_, ?_⟩
    · rw [List.mem_singleton] at hs
      subst hs
      exact hok
    · rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact set_feed hb hn on
  · cases on
    · exact ⟨by simp [Ref.Seq.Ok], decrc_feed hb⟩
    · exact ⟨by simp [Ref.Seq.Ok], decsc_feed hb⟩

theorem modes_run {on : Bool} (p : Nat → List Ref.Seq) :
    ∀ (ns : List Nat) (w : Vt), w.atBoundary = true → ns ≠ [] →
      (∀ n ∈ ns, ∃ ss, Stream.decMode on n = some (.reads ss) ∧ p n = ss) →
      (∀ s ∈ ns.flatMap p, s.Ok) ∧
        w.feed ((ns.flatMap p).flatMap Ref.Seq.bytes) =
          calm (w.setModes true (ns.map (·, false)) on)
  | [], _, _, h, _ => absurd rfl h
  | n :: rest, w, hb, _, hall => by
    obtain ⟨ss, hss, hp⟩ := hall n List.mem_cons_self
    obtain ⟨hok, hfeed⟩ := piece_feed hb hss
    rw [List.flatMap_cons, hp, List.flatMap_append, feed_append, hfeed]
    cases rest with
    | nil => exact ⟨fun s hs => hok s (by simpa using hs), rfl⟩
    | cons m rest' =>
      have hb' : (calm (w.setMode true n on)).atBoundary = true :=
        (atBoundary_iff _).2 ⟨rfl, (un_setMode w true n on).trans ((atBoundary_iff w).1 hb).2⟩
      obtain ⟨hok', hfeed'⟩ := modes_run p (m :: rest') (calm (w.setMode true n on)) hb'
        (List.cons_ne_nil _ _) fun x hx => hall x (List.mem_cons_of_mem n hx)
      refine ⟨fun s hs => ?_, ?_⟩
      · rcases List.mem_append.1 hs with hs | hs
        · exact hok s hs
        · exact hok' s hs
      · rw [hfeed']
        show calm ((calm (w.setMode true n on)).setModes true ((m :: rest').map (·, false)) on) =
          calm ((w.setMode true n on).setModes true ((m :: rest').map (·, false)) on)
        exact calm_of (parsed_setModes _ _ _) (blind_setModes _ _ _) _

theorem d_modes (v : Vt) {s : CsiState} (hp : s.priv = 0x3F) (hi : s.ignore = false) (on : Bool) :
    v.csiDispatch s (if on then 0x68 else 0x6C) = v.setModes true s.params.toList on := by
  cases on
  · show v.csiDispatch s 0x6C = _
    rw [d6C v (taken_dec hp hi (by decide)), hp]
    rfl
  · show v.csiDispatch s 0x68 = _
    rw [d68 v (taken_dec hp hi (by decide)), hp]
    rfl

theorem ite3_reads {c1 c2 : Prop} [Decidable c1] [Decidable c2] {R : Stream.Restate}
    {B : Stream.Verdict} {X : List UInt8} {ss : List Ref.Seq}
    (h : (if c1 then Stream.Verdict.restates R else if c2 then B else .rewrites X) = .reads ss) :
    B = .reads ss := by
  split at h
  · cases h
  · split at h
    · exact h
    · cases h

/-- DECSET and DECRST read are read as `Stream.modesVerdict` reads them: `Stream.decModes` restates
or rewrites each other. -/
theorem decModes_reads {on : Bool} {ns : List Nat} {final : UInt8} {ss : List Ref.Seq}
    (h : Stream.decModes on ns final = .reads ss) :
    Stream.modesVerdict true on ns final = .reads ss := by
  unfold Stream.decModes at h
  dsimp only at h
  exact ite3_reads h

/-- DECSET and DECRST that the model reads: each mode in turn, as the model sets it. -/
theorem dec_modes {v : Vt} (hb : v.atBoundary = true) {body : List UInt8}
    (hbody : ∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) (on : Bool) (hpc : (col body).priv = 0x3F)
    (hic : (col body).ignore = false) (hn : (Stream.Csi.read body).params.any (·.2) = false)
    {ss : List Ref.Seq}
    (hr : Stream.modesVerdict true on (Stream.Csi.read body).values (if on then 0x68 else 0x6C) =
      .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧
      v.feed ([0x1B, 0x5B] ++ body ++ [if on then 0x68 else 0x6C]) =
        v.feed (ss.flatMap Ref.Seq.bytes) := by
  unfold Stream.modesVerdict at hr
  dsimp only at hr
  split at hr
  · split at hr
    · cases hr
    · rename_i hk
      split at hr
      · rename_i hlen
        split at hr
        · cases hr
        · rename_i hw
          cases hr
          have hne : (Stream.Csi.read body).values ≠ [] := fun h => hk (by rw [h]; rfl)
          refine (modes_run (on := on) _ _ v hb hne fun n hn => ?_).imp_right fun hfeed => ?_
          · obtain ⟨ss, h⟩ := mode_of (List.length_filter_eq_length_iff.1 hlen n hn)
              (List.findSome?_eq_none_iff.1 hw n hn)
            exact ⟨ss, h, by simp only [h]⟩
          · rw [hfeed, feed_csi hb hbody (by cases on <;> decide) (by cases on <;> decide),
              d_modes v hpc hic on, col_params, params_flat hn]
            rfl
      · cases hr
  · rename_i h
    exact absurd rfl h

theorem flat_self : ∀ {l : List (Nat × Bool)}, (l.any (·.2)) = false →
    l.map (fun p => (p.1, false)) = l
  | [], _ => rfl
  | (n, b) :: l, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.map_cons, flat_self h.2]
    simp_all

theorem getD_le {vs : List Nat} (h : ∀ n ∈ vs, n ≤ 65535) (i : Nat) : vs.getD i 0 ≤ 65535 := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : vs[i]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hx)

theorem ansiMode_cases (n : Nat) :
    Stream.ansiMode n = none ∨ Stream.ansiMode n = some (.departs .text) := by
  unfold Stream.ansiMode
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- SM and RM, whose ANSI modes the model never reads. -/
theorem ansi_never {on : Bool} {ns : List Nat} {f : UInt8} {ss : List Ref.Seq} :
    Stream.modesVerdict false on ns f ≠ .reads ss := by
  intro hr
  unfold Stream.modesVerdict at hr
  dsimp only at hr
  split at hr
  · rename_i h
    cases h
  · split at hr
    · cases hr
    · rename_i hk
      split at hr
      · split at hr
        · cases hr
        · rename_i hw
          apply hk
          rw [List.filter_eq_nil_iff]
          intro n hn
          have := List.findSome?_eq_none_iff.1 hw n hn
          rcases ansiMode_cases n with h | h
          · rw [h]
            simp
          · rw [h] at this
            simp at this
      · cases hr

theorem entries_params :
    ∀ {es : List Stream.SgrEntry}, es.all (fun e => e.attr.isSome) = true →
      es.flatMap Stream.SgrEntry.params =
        ((es.filterMap Stream.SgrEntry.attr).flatMap Ref.Sgr.params).map (·, false)
  | [], _ => rfl
  | .ref a :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, entries_params h.2]
    simp [Stream.SgrEntry.params, Stream.SgrEntry.attr]
  | .departs _ :: _, h => by simp [Stream.SgrEntry.attr] at h
  | .underlineRgb _ _ _ :: _, h => by simp [Stream.SgrEntry.attr] at h

theorem entries_fields :
    ∀ {es : List Stream.SgrEntry} (space : Bool), es.all (fun e => e.attr.isSome) = true →
      es.flatMap (Stream.SgrEntry.fields space) =
        (es.flatMap Stream.SgrEntry.params).map fun p => (some p.1, p.2)
  | [], _, _ => rfl
  | .ref a :: es, space, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, List.flatMap_cons, entries_fields space h.2, List.map_append]
    simp [Stream.SgrEntry.fields, Stream.SgrEntry.params]
  | .departs _ :: _, _, h => by simp [Stream.SgrEntry.attr] at h
  | .underlineRgb _ _ _ :: _, _, h => by simp [Stream.SgrEntry.attr] at h

/-- SGR that the model reads: with no parameter, or written as linger writes what the terminal
reads of it, and then with each attribute one the model states. -/
theorem sgr_reads {v : Vt} (hb : v.atBoundary = true) {body : List UInt8}
    (hbody : ∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) (hm : (Stream.Csi.read body).marker = none)
    (hig : (Stream.Csi.read body).ignored = false) {ss : List Ref.Seq}
    (hr : Stream.sgrVerdict body (Stream.Csi.read body).params = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧
      v.feed ([0x1B, 0x5B] ++ body ++ [0x6D]) = v.feed (ss.flatMap Ref.Seq.bytes) := by
  have hcap := Mediation.read_capped body
  have hpc : (col body).priv = 0 := by rw [col_priv, hm]; rfl
  unfold Stream.sgrVerdict at hr
  dsimp only at hr
  split at hr
  · rename_i hp0
    cases hr
    exact seq_csi hb hbody (by decide) (by decide) rfl (Nat.zero_le _) (by simp) (by simp)
      (by decide) (by decide) fun t hp hi hl =>
        dispatch_congr v (hig.trans hi.symm) (hpc.trans hp.symm)
          (Array.toList_inj.1 (by rw [col_params, hp0, hl]; rfl)) _
  · split at hr
    · rename_i hw
      split at hr
      · rename_i hall
        cases hr
        have he := entries_params hall
        refine ⟨fun s hs => ?_, ?_⟩
        · rw [List.mem_singleton.1 hs]
          show (_ : List Nat).length ≤ 30
          have h := (Mediation.sgr_len hcap.2).1
          rw [he, List.length_map] at h
          exact Nat.le_trans h hcap.1
        · have hbytes : [0x1B, 0x5B] ++ body ++ [0x6D] =
              [Ref.Seq.sgr ((Stream.sgrEntries (Stream.Csi.read body).params).filterMap
                Stream.SgrEntry.attr)].flatMap Ref.Seq.bytes := by
            have hw1 := hw.1
            rw [entries_fields _ hall, Mediation.subFields_some] at hw1
            rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
            show _ = [0x1B, 0x5B] ++ Ref.params _ ++ [0x6D]
            rw [Mediation.params_subParams, ← he, hw1]
          rw [hbytes]
      · cases hr
    · split at hr <;> cases hr

/-- The control sequences with no private marker and no intermediate byte that the model
reads. -/
theorem plain_reads {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true)
    {body : List UInt8} (hbody : ∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) {f : UInt8} (h1 : 0x40 ≤ f)
    (h2 : f ≤ 0x7E) (hm : (Stream.Csi.read body).marker = none)
    (hig : (Stream.Csi.read body).ignored = false) (hf : f ≠ 0x6D) {ss : List Ref.Seq}
    (hr : Stream.plainVerdict body (Stream.Csi.read body).params f = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧
      v.feed ([0x1B, 0x5B] ++ body ++ [f]) = v.feed (ss.flatMap Ref.Seq.bytes) := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  have hcols : 1 ≤ v.cols := (good_of_liveReachable hv).colsPos
  have hpc : (col body).priv = 0 := by rw [col_priv, hm]; rfl
  have hic : (col body).ignore = false := hig
  have hcap := Mediation.read_capped body
  unfold Stream.plainVerdict at hr
  dsimp only at hr
  generalize hvs : (Stream.Csi.read body).params.map (·.1) = vs at hr
  have harg : ∀ i d, (col body).arg i d = dflt d (vs.getD i 0) := fun i d => by
    rw [col_arg, ← hvs]
    rfl
  have hlen : vs.length ≤ 30 := by rw [← hvs, List.length_map]; exact hcap.1
  have hle : ∀ n ∈ vs, n ≤ 65535 := by
    rw [← hvs]
    intro n hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
    exact hcap.2 p hp
  have h0 : vs.getD 0 0 ≤ 65535 := getD_le hle 0
  have h0' : vs.getD 1 0 ≤ 65535 := getD_le hle 1
  split at hr
  all_goals try (cases hr; done)
  all_goals try (split at hr <;> cases hr; done)
  · -- ICH
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d40 v (taken_plain hpc hic _), d40 v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- CUU
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d41 v (taken_plain hpc hic _), d41 v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- CUD
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d42 v (taken_plain hpc hic _), d42 v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- CUF
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d43 v (taken_plain hpc hic _), d43 v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- CUB
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d44 v (taken_plain hpc hic _), d44 v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- CNL
    cases hr
    refine ⟨fun s hs => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact h0
      · trivial
    · obtain ⟨t, hp, hi, hl, he⟩ :=
        feed_codes hb [vs.getD 0 0] (f := 0x42) (by simp) (le_one h0) (by decide) (by decide)
      rw [feed_csi hb hbody h1 h2, d45 v (taken_plain hpc hic _), harg, List.flatMap_cons,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, feed_append,
        show (Ref.Seq.cud (vs.getD 0 0)).bytes = Ref.csi [vs.getD 0 0] 0x42 from rfl, he,
        show Ref.Seq.cr.bytes = [0x0D] from rfl,
        Conform.ctl_feed (v := calm (v.csiDispatch t 0x42)) 0x0D (by decide) (by decide) rfl
          ((un_csiDispatch v t 0x42).trans hu),
        d42 v (taken_plain hp hi _), arg_of hl]
      rfl
  · -- CPL
    cases hr
    refine ⟨fun s hs => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact h0
      · trivial
    · obtain ⟨t, hp, hi, hl, he⟩ :=
        feed_codes hb [vs.getD 0 0] (f := 0x41) (by simp) (le_one h0) (by decide) (by decide)
      rw [feed_csi hb hbody h1 h2, d46 v (taken_plain hpc hic _), harg, List.flatMap_cons,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, feed_append,
        show (Ref.Seq.cuu (vs.getD 0 0)).bytes = Ref.csi [vs.getD 0 0] 0x41 from rfl, he,
        show Ref.Seq.cr.bytes = [0x0D] from rfl,
        Conform.ctl_feed (v := calm (v.csiDispatch t 0x41)) 0x0D (by decide) (by decide) rfl
          ((un_csiDispatch v t 0x41).trans hu),
        d41 v (taken_plain hp hi _), arg_of hl]
      rfl
  · -- CHA
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d47 v (taken_plain hpc hic _), d47 v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- CUP
    cases hr
    exact seq_csi hb hbody h1 h2 rfl ⟨h0, h0'⟩ (by simp) (le_two h0 h0') (by decide) (by decide)
      fun t hp hi hl => by
        rw [d48 v (taken_plain hpc hic _), d48 v (taken_plain hp hi _), harg, harg, arg_of hl,
          arg_of hl]
        rfl
  · -- CHT
    cases hr
    refine ⟨fun s hs => by rw [List.eq_of_mem_replicate hs]; trivial, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, Ref.count (vs.getD 0 0) = k + 1 :=
      ⟨Ref.count (vs.getD 0 0) - 1, by unfold Ref.count; split <;> omega⟩
    rw [feed_csi hb hbody h1 h2, d49 v (taken_plain hpc hic _), harg, repeatAtMost_eq_repeat,
      hts_bytes, show dflt 1 (vs.getD 0 0) = Ref.count (vs.getD 0 0) from rfl, tabs_min v hcols,
      hk, feed_tabs hg hu k]
    exact calm_ground ((rep_tab_ps v (k + 1)).trans hg)
  · -- ED
    split at hr
    · cases hr
      exact seq_csi hb hbody h1 h2 rfl trivial (by simp) (le_one h0) (by decide) (by decide)
        fun t hp hi hl => by
          rw [d4A v (taken_plain hpc hic _), d4A v (taken_plain hp hi _), harg, arg_of hl]
          rfl
    · split at hr
      · split at hr <;> cases hr
      · cases hr
  · -- EL
    split at hr
    · cases hr
      exact seq_csi hb hbody h1 h2 rfl trivial (by simp) (le_one h0) (by decide) (by decide)
        fun t hp hi hl => by
          rw [d4B v (taken_plain hpc hic _), d4B v (taken_plain hp hi _), harg, arg_of hl]
          rfl
    · cases hr
  · -- IL
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d4C v (taken_plain hpc hic _), d4C v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- DL
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d4D v (taken_plain hpc hic _), d4D v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- DCH
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d50 v (taken_plain hpc hic _), d50 v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- ECH
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d58 v (taken_plain hpc hic _), d58 v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- HPA, as CHA
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d60 v (taken_plain hpc hic _), d47 v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- HPR, as CUF
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d61 v (taken_plain hpc hic _), d43 v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- VPA
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d64 v (taken_plain hpc hic _), d64 v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- VPR, as CUD
    cases hr
    exact seq_csi hb hbody h1 h2 rfl h0 (by simp) (le_one h0) (by decide) (by decide)
      fun t hp hi hl => by
        rw [d65 v (taken_plain hpc hic _), d42 v (taken_plain hp hi _), harg, arg_of hl]
        rfl
  · -- HVP, as CUP
    cases hr
    exact seq_csi hb hbody h1 h2 rfl ⟨h0, h0'⟩ (by simp) (le_two h0 h0') (by decide) (by decide)
      fun t hp hi hl => by
        rw [d66 v (taken_plain hpc hic _), d48 v (taken_plain hp hi _), harg, harg, arg_of hl,
          arg_of hl]
        rfl
  · exact absurd hr ansi_never
  · exact absurd hr ansi_never
  · exact absurd rfl hf
  · -- DECSTBM, written `CSI r` when both parameters are 0; with a bottom of 0 written, rewritten
    split at hr
    · cases hr
    cases hr
    by_cases hz : vs.getD 0 0 = 0 ∧ vs.getD 1 0 = 0
    · exact
        seq_csi hb hbody h1 h2 (codes := []) (by rw [Ref.Seq.bytes, ite_eq_left hz]) ⟨h0, h0'⟩
          (by simp) (by simp) (by decide) (by decide) fun t hp hi hl => by
          rw [d72 v (taken_plain hpc hic _) hpc, d72 v (taken_plain hp hi _) hp, harg, harg,
            arg_of hl, arg_of hl, hz.1, hz.2]
          rfl
    · exact
        seq_csi hb hbody h1 h2 (by rw [Ref.Seq.bytes, ite_eq_right hz]) ⟨h0, h0'⟩ (by simp)
          (le_two h0 h0') (by decide) (by decide) fun t hp hi hl => by
          rw [d72 v (taken_plain hpc hic _) hpc, d72 v (taken_plain hp hi _) hp, harg, harg,
            arg_of hl, arg_of hl]
          rfl
  · -- SCOSC
    split at hr
    · rename_i hvs0
      cases hr
      exact seq_csi hb hbody h1 h2 rfl ⟨by simp, by simp⟩ (by simp) (by simp) (by decide)
        (by decide) fun t hp hi hl =>
          dispatch_congr v (hic.trans hi.symm) (hpc.trans hp.symm)
            (Array.toList_inj.1 (by
              rw [col_params, hl, List.map_nil]
              exact List.map_eq_nil_iff.1 (hvs.trans hvs0))) _
    · cases hr
  · -- SCORC
    split at hr
    · rename_i hvs0
      cases hr
      exact seq_csi hb hbody h1 h2 rfl ⟨by simp, by simp⟩ (by simp) (by simp) (by decide)
        (by decide) fun t hp hi hl =>
          dispatch_congr v (hic.trans hi.symm) (hpc.trans hp.symm)
            (Array.toList_inj.1 (by
              rw [col_params, hl, List.map_nil]
              exact List.map_eq_nil_iff.1 (hvs.trans hvs0))) _
    · cases hr

/-- The control sequences with the private marker `?` and no intermediate byte that the model
reads: DECSET and DECRST, and DECSED and DECSEL, which the terminal reads as ED and EL. -/
theorem dec_reads {v : Vt} (hb : v.atBoundary = true) {body : List UInt8}
    (hbody : ∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) {f : UInt8} (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E)
    (hm : (Stream.Csi.read body).marker = some 0x3F) (hig : (Stream.Csi.read body).ignored = false)
    (hn : (Stream.Csi.read body).params.any (·.2) = false) {ss : List Ref.Seq}
    (hr : Stream.decVerdict (Stream.Csi.read body).values f = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧
      v.feed ([0x1B, 0x5B] ++ body ++ [f]) = v.feed (ss.flatMap Ref.Seq.bytes) := by
  have hpc : (col body).priv = 0x3F := by rw [col_priv, hm]; rfl
  have hic : (col body).ignore = false := hig
  have h0 : (Stream.Csi.read body).value 0 ≤ 65535 := value_le body 0
  unfold Stream.decVerdict at hr
  dsimp only at hr
  split at hr
  · exact dec_modes hb hbody true hpc hic hn (decModes_reads hr)
  · exact dec_modes hb hbody false hpc hic hn (decModes_reads hr)
  · split at hr
    · cases hr
      exact seq_csi hb hbody h1 h2 rfl trivial (by simp) (le_one h0) (by decide) (by decide)
        fun t hp hi hl => by
          rw [d4A v (taken_dec hpc hic (by decide)), d4A v (taken_plain hp hi _), col_arg,
            arg_of hl]
          rfl
    · split at hr <;> cases hr
  · split at hr
    · cases hr
      exact seq_csi hb hbody h1 h2 rfl trivial (by simp) (le_one h0) (by decide) (by decide)
        fun t hp hi hl => by
          rw [d4B v (taken_dec hpc hic (by decide)), d4B v (taken_plain hp hi _), col_arg,
            arg_of hl]
          rfl
    · cases hr
  all_goals cases hr

/-- A control sequence the model reads, written by its parameter bytes, reads as it: the
terminal does to it what it does to the model's sequences. -/
theorem csi_reads {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true)
    {body : List UInt8} (hbody : ∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) {f : UInt8} (h1 : 0x40 ≤ f)
    (h2 : f ≤ 0x7E) {ss : List Ref.Seq} (hr : Stream.csiVerdict body f = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧
      v.feed ([0x1B, 0x5B] ++ body ++ [f]) = v.feed (ss.flatMap Ref.Seq.bytes) := by
  have hin := read_inters_body hbody
  unfold Stream.csiVerdict at hr
  dsimp only at hr
  rw [hin] at hr
  split at hr
  · cases hr
  · rename_i hig'
    have hig : (Stream.Csi.read body).ignored = false := by simpa using hig'
    split at hr
    · rename_i hs
      obtain ⟨hm, -, rfl⟩ := hs
      exact sgr_reads hb hbody hm hig hr
    · rename_i hns
      split at hr
      · rename_i hm _
        split at hr
        · cases hr
        · rename_i hrw
          have hn : (Stream.Csi.read body).params.any (·.2) = false := by
            rw [hr] at hrw
            simpa [Stream.Verdict.written] using hrw
          rw [flat_self hn] at hr
          exact plain_reads hv hb hbody h1 h2 hm hig (fun h => hns ⟨hm, rfl, h⟩) hr
      · rename_i hm _
        split at hr
        · cases hr
        · rename_i hrw
          have hn : (Stream.Csi.read body).params.any (·.2) = false := by
            rw [hr] at hrw
            simpa [Stream.Verdict.written] using hrw
          exact dec_reads hb hbody h1 h2 hm hig hn hr
      · rename_i h
        cases h
      · split at hr <;> cases hr

/-! ## Tokens the model reads -/

theorem verdict_of_reads {t : Stream.Token} {ss : List Ref.Seq} (h : t.reads = some ss) :
    t.verdict = .reads ss ∨ t.verdict = .saves ss := by
  unfold Stream.Token.reads at h
  split at h
  · rename_i ss' heq
    cases h
    exact Or.inl heq
  · rename_i ss' heq
    cases h
    exact Or.inr heq
  · cases h

theorem ascii_bytes {c : Char} (h : c.toNat < 0x80) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  unfold String.utf8EncodeChar
  dsimp only
  exact ite_eq_left (show c.val.toNat ≤ 127 by show c.toNat ≤ 127; omega)

theorem text_reads (v : Vt) {c : Char} (ok : (Stream.Token.text c).Ok) {ss : List Ref.Seq}
    (hr : (Stream.Token.text c).unowned = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed (Stream.Token.text c).bytes = v.feed (ss.flatMap Ref.Seq.bytes) := by
  cases hr
  obtain ⟨h1, h2⟩ := ok
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [List.mem_singleton] at hs
    subst hs
    exact ⟨⟨h1, by omega, by omega⟩, ite_eq_left (by omega)⟩
  · rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    show v.feed [UInt8.ofNat c.toNat] = v.feed (String.utf8EncodeChar c)
    rw [ascii_bytes (by omega)]

theorem lf_alias {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (b : UInt8)
    (hb : b < 0x20) (he : b ≠ 0x1B) (hl : v.ctl b = v.lineFeed) :
    v.feed [b] = v.feed ([Ref.Seq.lf].flatMap Ref.Seq.bytes) := by
  show v.feed [b] = v.feed [0x0A]
  rw [Conform.ctl_feed b hb he hg hu, Conform.ctl_feed 0x0A (by decide) (by decide) hg hu]
  exact congrArg unrep hl

theorem control_reads {v : Vt} (hb : v.atBoundary = true) {b : UInt8} {ss : List Ref.Seq}
    (hr : (Stream.Token.control b).unowned = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed (Stream.Token.control b).bytes = v.feed (ss.flatMap Ref.Seq.bytes) := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  have hr' : Stream.controlVerdict b = .reads ss := hr
  unfold Stream.controlVerdict at hr'
  split at hr'
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], lf_alias hg hu 0x0B (by decide) (by decide) rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], lf_alias hg hu 0x0C (by decide) (by decide) rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  all_goals cases hr'

/-- What a quiet operation leaves from a terminal at the ground state whose parser state is set to
`p`, but the parser state and REP's character: what it leaves from the terminal itself. -/
theorem esc_calm {F : Vt → Vt} (hp : Parsed F) {v : Vt} (hg : v.pstate = .ground) (p : PState) :
    calm (F { v with pstate := p }) = calm (F v) := by
  have h := congrArg unrep (hp { v with pstate := p })
  rw [show unparse { v with pstate := p } = v from with_ps hg] at h
  exact h

/-- NEL, from a boundary, reads as CR then LF. -/
theorem nel_feed {v : Vt} (hb : v.atBoundary = true) :
    v.feed [0x1B, 0x45] = v.feed ([Ref.Seq.cr, Ref.Seq.lf].flatMap Ref.Seq.bytes) := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  have hu' : (Vt.stepEsc { v with pstate := .esc } 0x45).u8need = 0 := by
    show (Vt.lineFeed (Vt.carriageReturn { v with pstate := .esc })).u8need = 0
    rw [un_lineFeed, un_carriageReturn]
    exact hu
  rw [Conform.esc_feed_ground 0x45 hg hu rfl hu',
    show [Ref.Seq.cr, Ref.Seq.lf].flatMap Ref.Seq.bytes = [0x0D] ++ [0x0A] from rfl, feed_append,
    Conform.ctl_feed 0x0D (by decide) (by decide) hg hu,
    Conform.ctl_feed (v := { v.ctl 0x0D with last := none }) 0x0A (by decide) (by decide)
      ((ps_ctl v 0x0D).trans hg) ((un_ctl v 0x0D).trans hu)]
  exact (esc_calm (F := fun w => Vt.lineFeed (Vt.carriageReturn w))
    (Parsed.comp parsed_carriageReturn parsed_lineFeed) hg .esc).trans
    ((calm_ground ((ps_lineFeed _).trans ((ps_carriageReturn v).trans hg))).trans
      (blind_lineFeed (Vt.carriageReturn v)))

theorem esc_reads {v : Vt} (hb : v.atBoundary = true) {f : UInt8} {ss : List Ref.Seq}
    (hr : (Stream.Token.esc f).unowned = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed (Stream.Token.esc f).bytes = v.feed (ss.flatMap Ref.Seq.bytes) := by
  have hr' : Stream.escVerdict f = .reads ss := hr
  unfold Stream.escVerdict at hr'
  split at hr'
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], nel_feed hb⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  · cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩
  all_goals cases hr'

theorem escSeq_reads (v : Vt) {is : List UInt8} {f : UInt8} {ss : List Ref.Seq}
    (hr : (Stream.Token.escSeq is f).unowned = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed (Stream.Token.escSeq is f).bytes = v.feed (ss.flatMap Ref.Seq.bytes) := by
  have hr' : Stream.escSeqVerdict is f = .reads ss := hr
  unfold Stream.escSeqVerdict at hr'
  split at hr'
  all_goals first
    | (cases hr'; done)
    | (cases hr'; exact ⟨by simp [Ref.Seq.Ok], rfl⟩)

theorem char_reads (v : Vt) {c : Char} {ss : List Ref.Seq}
    (hr : (Stream.Token.char c).unowned = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed (Stream.Token.char c).bytes = v.feed (ss.flatMap Ref.Seq.bytes) := by
  have hr' : Stream.charVerdict c = .reads ss := hr
  unfold Stream.charVerdict at hr'
  split at hr'
  · cases hr'
  · rename_i hc
    split at hr'
    · rename_i hf
      cases hr'
      refine ⟨fun s hs => ?_, by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl⟩
      rw [List.mem_singleton] at hs
      subst hs
      exact hf
    · split at hr'
      · cases hr'
      · split at hr'
        · rename_i hw
          cases hr'
          refine ⟨fun s hs => ?_, by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl⟩
          rw [List.mem_singleton] at hs
          subst hs
          exact ⟨⟨by omega, by omega, by omega⟩, hw⟩
        · cases hr'

theorem str_never (i : UInt8) (d : List UInt8) {ss : List Ref.Seq} :
    Stream.strVerdict i d ≠ .reads ss := by
  intro h
  unfold Stream.strVerdict at h
  refute h

theorem lowered_ne {r : Stream.Verdict} {b : List UInt8} {ss : List Ref.Seq} :
    r.lowered b ≠ .reads ss := by
  intro h
  unfold Stream.Verdict.lowered at h
  split at h
  · cases h
  · rename_i hw
    subst h
    exact hw rfl

theorem fold_ge (l : List UInt8) (n : Nat) :
    n ≤ l.foldl (fun n b => n * 10 + (b.toNat - 0x30)) n := by
  induction l generalizing n with
  | nil => exact Nat.le_refl n
  | cons b l ih => exact Nat.le_trans (by omega) (ih (n * 10 + (b.toNat - 0x30)))

theorem osc_shape {p : List UInt8} {k : Nat} (h : Stream.oscNumber p = some k) (hk : k < 10) :
    ∃ d : UInt8, d.toNat = 0x30 + k ∧ (p = [d] ∨ ∃ rest, p = d :: 0x3B :: rest) := by
  unfold Stream.oscNumber at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hn
    injection h with h
    cases p with
    | nil => exact absurd (Or.inl rfl) hn
    | cons d p' =>
      by_cases hd : d = 0x3B
      · subst hd
        exact absurd (Or.inl rfl) hn
      · have htw : (d :: p').takeWhile (· != 0x3B) = d :: p'.takeWhile (· != 0x3B) := by
          rw [List.takeWhile_cons, ite_eq_left (by simpa using hd)]
        rw [htw] at hn h
        have hdig : ¬(d < 0x30 || 0x39 < d) = true := fun hc =>
          hn (Or.inr (Or.inr (by simp only [List.any_cons, hc, Bool.true_or])))
        cases hq : p'.takeWhile (· != 0x3B) with
        | nil =>
          rw [hq] at h
          have h' : 0 * 10 + (d.toNat - 0x30) = k := h
          refine ⟨d, by u8, ?_⟩
          cases p' with
          | nil => exact Or.inl rfl
          | cons e rest =>
            by_cases he : e = 0x3B
            · subst he
              exact Or.inr ⟨rest, rfl⟩
            · rw [List.takeWhile_cons, ite_eq_left (by simpa using he)] at hq
              cases hq
        | cons e es =>
          rw [hq] at hn h
          have hd0 : d ≠ 0x30 := fun hc => hn (Or.inr (Or.inl ⟨by simp, by subst hc; rfl⟩))
          have hge := fold_ge es ((0 * 10 + (d.toNat - 0x30)) * 10 + (e.toNat - 0x30))
          have h' : es.foldl (fun n b => n * 10 + (b.toNat - 0x30))
              ((0 * 10 + (d.toNat - 0x30)) * 10 + (e.toNat - 0x30)) = k := h
          rw [h'] at hge
          clear hn h h' hq htw hd
          exfalso
          u8

theorem fromUTF8_bytes {a : ByteArray} {t : String} (h : String.fromUTF8? a = some t) :
    t.toUTF8 = a := by
  unfold String.fromUTF8? at h
  split at h
  · cases h; rfl
  · cases h

theorem title_reads {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) {p : List UInt8}
    {st : Bool} (ok : (Stream.Token.osc p st).Ok) {both : Bool}
    (hn : Stream.oscNumber p = some (if both then 0 else 2)) {ss : List Ref.Seq}
    (hr : Stream.titleVerdict both p = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed (Stream.Token.osc p st).bytes = v.feed (ss.flatMap Ref.Seq.bytes) := by
  obtain ⟨hp, hcap⟩ := ok
  have hcap' : p.length + 3 ≤ 256 := hcap
  obtain ⟨d, hd, hshape⟩ := osc_shape hn (by cases both <;> decide)
  have hdb : d = if both then 0x30 else 0x32 := by
    cases both
    · exact UInt8.toNat_inj.1 hd
    · exact UInt8.toNat_inj.1 hd
  have hacc : ((#[] : Array UInt8) ++ p.toArray).toList = p := by simp
  rw [Conform.osc_token_feed hg hu p st ⟨hp, hcap⟩, frame_oscFinish,
    (Conform.oscFinish_title { v with pstate := .osc (#[] ++ p.toArray) false }
      (#[] ++ p.toArray) st).1,
    (Conform.oscFinish_title { v with pstate := .osc (#[] ++ p.toArray) false }
      (#[] ++ p.toArray) st).2.1, hacc]
  subst hdb
  rcases hshape with rfl | ⟨rest, rfl⟩
  · unfold Stream.titleVerdict at hr
    rw [ite_eq_left List.length_singleton] at hr
    cases hr
    have hok : (Ref.Seq.title both "").Ok := ⟨by simp, by simp⟩
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [List.mem_singleton] at hs
      subst hs
      exact hok
    · rw [show [Ref.Seq.title both ""].flatMap Ref.Seq.bytes = (Ref.Seq.title both "").bytes from
        List.append_nil _, Conform.title_feed hg hu both "" hok]
      cases both
      · exact congrArg (fun x : Vt => { x with title := "", last := none }) (with_ps hg)
      · exact congrArg (fun x : Vt => { x with title := "", last := none }) (with_ps hg)
  · unfold Stream.titleVerdict at hr
    rw [ite_eq_right (by simp)] at hr
    split at hr
    · rename_i t ht
      cases hr
      have ht' : String.fromUTF8? ⟨rest.toArray⟩ = some t := ht
      have hb : t.toUTF8.data.toList = rest := by rw [fromUTF8_bytes ht']
      have hle : t.utf8ByteSize ≤ Ref.titleCap := by
        have : t.toUTF8.data.size = rest.length := by
          rw [← Array.length_toList, hb]
        have hl : t.toUTF8.data.size = t.utf8ByteSize := rfl
        have hc : Ref.titleCap = 2042 := rfl
        simp only [List.length_cons] at hcap'
        omega
      have hok : (Ref.Seq.title both t).Ok := by
        refine ⟨fun b hb' => ?_, hle⟩
        rw [hb] at hb'
        exact hp b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb'))
      have hct : Cut.title rest = some t := by
        rw [← hb]
        exact Cut.title_toUTF8 hle
      refine ⟨fun s hs => ?_, ?_⟩
      · rw [List.mem_singleton] at hs
        subst hs
        exact hok
      · rw [show [Ref.Seq.title both t].flatMap Ref.Seq.bytes = (Ref.Seq.title both t).bytes from
          List.append_nil _, Conform.title_feed hg hu both t hok]
        have hrt : ∀ title : String, Stream.Token.retitle title
            (.osc ((if both then 0x30 else 0x32) :: 0x3B :: rest) st) = t := by
          intro title
          cases both
          · show ((Ref.titleText rest).map fun cs => String.ofList (Ref.titleCut cs)).getD title = t
            rw [← Cut.title_eq, hct]
            rfl
          · show ((Ref.titleText rest).map fun cs => String.ofList (Ref.titleCut cs)).getD title = t
            rw [← Cut.title_eq, hct]
            rfl
        rw [hrt]
        exact congrArg (fun x : Vt => { x with title := t, last := none }) (with_ps hg)
    · cases hr

theorem osc_reads {v : Vt} (hb : v.atBoundary = true) {p : List UInt8} {st : Bool}
    (ok : (Stream.Token.osc p st).Ok) {ss : List Ref.Seq}
    (hr : (Stream.Token.osc p st).unowned = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed (Stream.Token.osc p st).bytes = v.feed (ss.flatMap Ref.Seq.bytes) := by
  obtain ⟨hg, hu⟩ := (atBoundary_iff v).1 hb
  have hr' : Stream.oscVerdict p = .reads ss := by
    simp only [Stream.Token.unowned] at hr
    split at hr
    · exact hr
    · cases hr
  unfold Stream.oscVerdict at hr'
  split at hr'
  all_goals first
    | (cases hr'; done)
    | (exact title_reads (both := true) hg hu ok (by assumption) hr')
    | (exact title_reads (both := false) hg hu ok (by assumption) hr')
    | (unfold Stream.itermVerdict at hr'; refute hr')
    | refute hr'

/-- A control sequence the model reads has no intermediate byte, but DECSCUSR (`CSI Ps SP q`),
which it reads as the cursor's shape its first parameter names. -/
theorem reads_inters {body : List UInt8} {f : UInt8} {ss : List Ref.Seq}
    (hr : Stream.csiVerdict body f = .reads ss) :
    (Stream.Csi.read body).inters = [] ∨
      (Stream.Csi.read body).marker = none ∧ (Stream.Csi.read body).inters = [0x20] ∧
        f = 0x71 ∧ (Stream.Csi.read body).ignored = false ∧
        ∃ h : (Stream.Csi.read body).values.getD 0 0 < 7,
          ss = [.shape ⟨(Stream.Csi.read body).values.getD 0 0, h⟩] := by
  unfold Stream.csiVerdict at hr
  dsimp only at hr
  split at hr
  · cases hr
  · rename_i hig'
    split at hr
    · rename_i hs
      exact Or.inl hs.2.1
    · split at hr
      · rename_i _ hin
        exact Or.inl hin
      · rename_i _ hin
        exact Or.inl hin
      · split at hr
        · cases hr
        · unfold Stream.interVerdict at hr
          split at hr
          · split at hr
            · rename_i h
              split at hr
              · injection hr with hr
                exact Or.inr ⟨‹_›, ‹_›, rfl, by simpa using hig', h, hr.symm⟩
              · cases hr
            · split at hr <;> cases hr
          · cases hr
          · cases hr
      · split at hr <;> cases hr

theorem csi_tok_reads {v : Vt} (hv : LiveReachableVt v) (hb : v.atBoundary = true)
    {m : Option UInt8} {ps : List Nat} {f : UInt8} (ok : (Stream.Token.csi m ps f).Ok)
    {ss : List Ref.Seq} (hr : (Stream.Token.csi m ps f).unowned = .reads ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed (Stream.Token.csi m ps f).bytes = v.feed (ss.flatMap Ref.Seq.bytes) := by
  obtain ⟨hm, -, -, h1, h2⟩ := ok
  have hbody : ∀ b ∈ m.toList ++ Ref.params ps, 0x30 ≤ b ∧ b ≤ 0x3F := by
    intro b hb'
    rcases List.mem_append.1 hb' with h | h
    · have := hm b (by simpa using h)
      exact ⟨by have := this.1; u8, this.2⟩
    · rcases Mediation.params_mem ps b h with ⟨h3, h4⟩ | h3
      · exact ⟨h3, by u8⟩
      · subst h3
        decide
  have h := csi_reads hv hb hbody h1 h2 hr
  refine ⟨h.1, ?_⟩
  show v.feed ([0x1B, 0x5B] ++ m.toList ++ Ref.params ps ++ [f]) = _
  rw [List.append_assoc [0x1B, 0x5B] m.toList (Ref.params ps)]
  exact h.2

end Terminal.Vt.Reads
