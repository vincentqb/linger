module

import all Terminal.CoreSpec
import all Terminal.CoreSpec.Classes
import all Terminal.CoreSpec.Controls
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Terminal.Proofs.Cut
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Mediation
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Collect
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Marked
import all Terminal.Proofs.Conform
import all Terminal.Proofs.Conform.Screen
import all Terminal.Proofs.Controls
import all Terminal.Proofs.Repeat
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Unread
import all Terminal.Proofs.Vt.Pushes
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Classes

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # What the mediator sends of a stream

A whole token (`Stream.Token`), fed from ground, leaves the scanner in ground and tells what
`tokenTold` says (`token_sent`): the reply the terminal writes for it, read from the terminal once
it has been fed (`Stream.Token.reply`), whether it asks for someone, its notice, its mark and its
progress, and its clients see what `Stream.Token.shown` says when it is `Stream.Token.Standalone`
or is fed between sequences and is neither REP, restated nor VS16, VS16 as written unless the
terminal drops it (`Stream.dropsVs16`), when it is fed between sequences, what the terminal reads
a restated token as from the modes it holds and what XTSAVE saved in it (`Stream.Restate.bytes`),
which `ESC [` and the bytes after it keep (`prefix_keeps`), when it is fed between sequences
and is one, and the character the terminal repeats when it is fed between sequences and is REP,
however it is written. Fed between sequences, it leaves the terminal between sequences, titled
as `Stream.Token.retitle` says (`token_vt`). A stream of whole tokens, fed from any terminal,
tells each token's in order (`stream_heard`), and its clients see what `Stream.visible` says
when it is fed between sequences (`stream_visible_at`) or each of its tokens is standalone
(`stream_visible_free`): each REP the terminal acts on, in each row it takes, as
`Stream.repShown` writes the row's prints of the character it repeats, each token restated as
the terminal reads it, and VS16 as written unless the terminal drops it. `stream_sent`,
`heard_sent`, `progress_sent` and `title_sent` state the stream's headlines. Fed between
sequences, a token's clients are shown it as written exactly when it passes or is VS16 the
terminal does not drop (`passes_of_visible`, `visible_of_passes`): a rewritten token is shown as
other bytes (`rewrites_of`), a restated one too (`restates_of`), and a REP as bytes the character
it repeats begins, or none (`rep_seen_ne`). Output that asks to erase no history, fed between
control sequences and characters, tells that it added rows to the history exactly when the
history grew, as long as the history stays below its cap (`feed_lines`), and, at the cap too,
exactly when it pushed rows onto the history, the rows it pushes onto the history of every
terminal alike (`feed_pushes`). Every token the old `Stream.Token.Ok` admitted, the widened one
admits, with the verdict, the standalone, but a token restated, and the visible the old
definitions, copied here, gave a stream with no token restated or VS16, fed to a terminal that
keeps for REP the character they read from its tokens and holds no regional indicator for it
(`tokens_old`). -/

namespace Terminal.Mediation

open Terminal.Vt Terminal.Render

/-- What a chunk tells beside the terminal: where it leaves the scanner, what clients are shown,
what the program is written, whether it asks, the notice, the marks and the progress it reports. -/
structure Told where
  scan : Scan
  visible : Bytes := []
  replies : Bytes := []
  asks : Bool := false
  notice : Option Bytes := none
  marks : List Mark := []
  progress : Option (Option Progress) := none

/-- What a scanned chunk tells. -/
def Result.told (r : Result Vt) : Told :=
  ⟨r.scan, r.visible, r.replies, r.asks, r.notice, r.marks, r.progress⟩

/-- What a chunk and the chunk after it tell. -/
def Told.append (x y : Told) : Told :=
  ⟨y.scan, x.visible ++ y.visible, x.replies ++ y.replies, x.asks || y.asks, y.notice.or x.notice,
    x.marks ++ y.marks, y.progress.or x.progress⟩

theorem Told.append_assoc (x y z : Told) : (x.append y).append z = x.append (y.append z) := by
  simp [Told.append, Option.or_assoc, Bool.or_assoc]

theorem Told.quiet_append (s : Scan) (y : Told) : ({ scan := s } : Told).append y = y := by
  cases y
  simp [Told.append]

theorem Told.append_quiet (x : Told) (s : Scan) :
    x.append { scan := s } = { x with scan := s } := by
  cases x
  simp [Told.append]

/-- What a chunk tells, read through its halves. -/
theorem told_append (v : Vt) (s : Scan) (a b : Bytes) :
    (feed v s (a ++ b)).told =
      (feed v s a).told.append (feed (v.feed a) (feed v s a).scan b).told := by
  rw [feed_append, ← feed_vt v s a]
  rfl

/-- What one byte tells, from the terminal `u` before it. -/
def byteTold (s : Scan) (u : Vt) (b : UInt8) : Told :=
  ⟨(s.advance u (u.step b) b).scan, (s.advance u (u.step b) b).visible,
    (s.advance u (u.step b) b).replies, (s.hears b).asks, (s.hears b).notice, (s.mark b).toList,
    (s.hears b).progress⟩

theorem told_cons (u : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed u s (b :: bs)).told =
      (byteTold s u b).append (feed (u.step b) (byteTold s u b).scan bs).told := rfl

theorem told_nil (u : Vt) (s : Scan) : (feed u s []).told = { scan := s } := rfl

theorem told_single (u : Vt) (s : Scan) (b : UInt8) : (feed u s [b]).told = byteTold s u b := by
  rw [told_cons, told_nil, Told.append_quiet]

/-- What a token tells, fed from ground, its clients shown `visible`, from `w`, the terminal once
the token has been fed: the scanner back in ground, the token's reply, whether it asks, its
notice, its mark and its progress. -/
def tokenTold (t : Stream.Token) (w : Vt) (visible : Bytes) : Told :=
  { scan := .ground, visible, replies := t.reply versionNumber (seen w), asks := t.asks,
    notice := t.notice, marks := t.mark.toList, progress := t.progress }

theorem byteTold_of_step {s : Scan} (u : Vt) (b : UInt8) (h : ∀ rev, s ≠ .csi rev)
    (hc : ∀ inner, s ≠ .c1 inner) (hl : s ≠ .csiLong) :
    byteTold s u b =
      ⟨(s.step u (u.step b) b).scan, (s.step u (u.step b) b).visible,
        (s.step u (u.step b) b).replies, (s.hears b).asks, (s.hears b).notice, (s.mark b).toList,
        (s.hears b).progress⟩ := by
  unfold byteTold
  rw [advance_of_ne u (u.step b) b h hc hl]

theorem byteTold_ground_low (u : Vt) {b : UInt8} (hlo : b < 0x80) (he : b ≠ ESC)
    (hc : (b == 0x18 || b == 0x1A) = false) :
    byteTold .ground u b =
      { scan := .ground, visible := if 0x20 ≤ b && b < 0x7F then [b] else ctlShown b,
        asks := b == BEL } := by
  rw [byteTold_of_step u b (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h)]
  simp only [Scan.step, hc, Bool.false_eq_true, ↓reduceIte, Scan.folds, Scan.stepLow, groundStep,
    beq_iff_eq, he, hlo, Scan.hears, Scan.mark, Option.toList]

theorem text_told (v : Vt) (c : Char) (ht : (Stream.Token.text c).Ok) :
    (feed v .ground (Stream.Token.text c).bytes).told =
      tokenTold (.text c) (v.feed (Stream.Token.text c).bytes) (Stream.Token.text c).shown := by
  obtain ⟨h1, h2⟩ := ht
  have hb' : (UInt8.ofNat c.toNat).toNat = c.toNat := by
    simp [UInt8.toNat_ofNat']; omega
  have hlo : UInt8.ofNat c.toNat < 0x80 := by
    rw [UInt8.lt_iff_toNat_lt, hb']; simp; omega
  have he : UInt8.ofNat c.toNat ≠ ESC := by
    intro h; have := congrArg UInt8.toNat h; rw [hb'] at this; simp [ESC] at this; omega
  have hc : (UInt8.ofNat c.toNat == 0x18 || UInt8.ofNat c.toNat == 0x1A) = false :=
    not_cancel_of_ge
      (by
        rw [UInt8.le_iff_toNat_le, hb']; simp; omega)
  have hp : (0x20 ≤ UInt8.ofNat c.toNat && UInt8.ofNat c.toNat < 0x7F) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
      hb']
    simp; omega
  have hbel : (UInt8.ofNat c.toNat == BEL) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; have := congrArg UInt8.toNat h; rw [hb'] at this; simp [BEL] at this; omega
  rw [Stream.Token.bytes, told_single, byteTold_ground_low v hlo he hc, hp, hbel]
  simp [tokenTold, Stream.Token.shown, Stream.Token.verdict, Stream.Token.owned,
    Stream.Token.unowned, Stream.Verdict.written, Stream.Token.reply, Stream.Token.asks,
    Stream.Token.notice, Stream.Token.mark, Stream.Token.progress, Stream.Token.bytes]

theorem control_told (v : Vt) (b : UInt8) (ht : (Stream.Token.control b).Ok) :
    (feed v .ground (Stream.Token.control b).bytes).told =
      tokenTold (.control b) (v.feed (Stream.Token.control b).bytes)
        (Stream.Token.control b).shown := by
  have hlo : b < 0x80 := by
    rcases ht with ⟨h, -⟩ | h
    · exact UInt8.lt_of_lt_of_le h (by decide)
    · subst h; decide
  have he : b ≠ ESC := by
    rcases ht with ⟨-, h⟩ | h
    · exact h
    · subst h; decide
  rw [Stream.Token.bytes, told_single]
  by_cases hk : b = 0x18 ∨ b = 0x1A
  · rcases hk with rfl | rfl <;> rfl
  · have hc : (b == 0x18 || b == 0x1A) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact not_or.mp hk
    rw [byteTold_ground_low v hlo he hc]
    have hnp : (0x20 ≤ b && b < 0x7F) = false := by
      rcases ht with ⟨h, -⟩ | h
      · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.not_le]; exact .inl h
      · subst h; decide
    rw [hnp]
    simp only [tokenTold, Stream.Token.shown, Stream.Token.verdict, Stream.Token.owned,
      Stream.Token.unowned, Stream.Token.reply, Stream.Token.asks, Stream.Token.notice,
      Stream.Token.mark, Stream.Token.progress, Stream.Token.bytes, ctlShown, release,
      Bool.false_eq_true, ↓reduceIte, Option.toList]
    constructor

/-! ## Bytes as numbers -/

/-- Closes a goal about bytes by reading them, and the bytes the hypotheses bound, as numbers. -/
local macro "u8" : tactic =>
  `(tactic|
    ((try
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj,
              UInt8.reduceToNat, ESC, BEL, STFinal, ne_eq, beq_iff_eq, bne_iff_ne, Bool.and_eq_true,
              Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
              beq_eq_false_iff_ne, decide_eq_false_iff_not, Bool.not_eq_true, not_and,
              not_or] at *) <;>
        omega))

theorem told_scan (v : Vt) (s : Scan) (bs : Bytes) : (feed v s bs).told.scan = (feed v s bs).scan :=
  rfl

/-- Fed from ground, ESC is held, and the bytes after it are read from the escape. -/
theorem told_esc_lead (v : Vt) (bs : Bytes) :
    (feed v .ground (ESC :: bs)).told = (feed (v.step ESC) .esc bs).told := by
  rw [told_cons]
  exact Told.quiet_append .esc _

theorem step_folds (u v : Vt) {s : Scan} (hc : ∀ inner, s ≠ .c1 inner) (hs : s.folds = true)
    {b : UInt8} (hb : (b == 0x18 || b == 0x1A) = false) (hh : ¬0x80 ≤ fold b) :
    s.step u v b = s.stepLow u v (fold b) := by
  unfold Scan.step
  rw [hb, ite_eq_right Bool.false_ne_true]
  split
  · next inner => exact absurd rfl (hc inner)
  · rw [ite_eq_left hs, ite_eq_right hh]

theorem step_plain (u v : Vt) {s : Scan} (hc : ∀ inner, s ≠ .c1 inner) (hs : s.folds = false)
    {b : UInt8} (hb : (b == 0x18 || b == 0x1A) = false) : s.step u v b = s.stepLow u v b := by
  unfold Scan.step
  rw [hb, ite_eq_right Bool.false_ne_true]
  split
  · next inner => exact absurd rfl (hc inner)
  · rw [hs, ite_eq_right Bool.false_ne_true]

/-! ## Escape sequences -/

theorem byteTold_esc (u : Vt) {b : UInt8} (hb : b < 0x80) (hc : (b == 0x18 || b == 0x1A) = false) :
    byteTold .esc u b =
      { scan := (escStep b).scan, visible := (escStep b).visible, replies := (escStep b).replies,
        asks := b == BEL } := by
  have hf : fold b = b := fold_of_lt (by u8)
  unfold byteTold
  rw [advance_of_ne u (u.step b) b (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h),
    step_folds u (u.step b) (fun _ h => Scan.noConfusion h) rfl hc
      (by
        rw [hf]; u8),
    hf]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, Bool.false_eq_true, ↓reduceIte, Option.toList]

theorem escStep_final {f : UInt8} (h1 : 0x30 ≤ f) (h2 : f ≤ 0x7E) (h3 : f ≠ 0x50) (h4 : f ≠ 0x58)
    (h5 : f ≠ 0x5B) (h6 : f ≠ 0x5D) (h7 : f ≠ 0x5E) (h8 : f ≠ 0x5F) :
    escStep f =
      if f == 0x5A then { scan := .ground, replies := da1Reply }
      else { scan := .ground, visible := release (Stream.escVerdict f) [ESC, f] } := by
  unfold escStep
  have e1 : (f == 0x5B) = false := by u8
  have e2 : (f == 0x5D) = false := by u8
  have e3 : (f == 0x50) = false := by u8
  have e4 : (f == 0x5F) = false := by u8
  have e5 : (f == 0x58 || f == 0x5E) = false := by u8
  have e6 : (f == ESC || f == 0x7F) = false := by u8
  have e7 : ¬f < 0x20 := by u8
  have e8 : ¬f ≤ 0x2F := by u8
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, Bool.false_eq_true, ↓reduceIte]

theorem esc_told (v : Vt) (f : UInt8) (ht : (Stream.Token.esc f).Ok) :
    (feed v .ground (Stream.Token.esc f).bytes).told =
      tokenTold (.esc f) (v.feed (Stream.Token.esc f).bytes) (Stream.Token.esc f).shown := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ht
  have hc : (f == 0x18 || f == 0x1A) = false := not_cancel_of_ge (UInt8.le_trans (by decide) h1)
  have hbel : (f == BEL) = false := by u8
  rw [show (Stream.Token.esc f).bytes = [ESC, f] from rfl, told_esc_lead, told_single,
    byteTold_esc _ (by u8) hc, escStep_final h1 h2 h3 h4 h5 h6 h7 h8, hbel]
  by_cases hz : f = 0x5A
  · subst hz
    simp only [tokenTold, Stream.Token.shown, Stream.Token.verdict, Stream.Token.owned,
      Stream.Token.reply, Stream.Token.asks, Stream.Token.notice, Stream.Token.mark,
      Stream.Token.progress, ↓reduceIte, Stream.Verdict.written, da1Reply_eq, Option.isSome_none,
      Option.toList, beq_self_eq_true]
    rfl
  · have hz' : (f == 0x5A) = false := by u8
    have hown : (Stream.Token.esc f).owned = false := by
      unfold Stream.Token.owned
      split <;> simp_all
    have hrep : (Stream.Token.esc f).reply versionNumber (seen (((v.step ESC)).step f)) = [] := by
      unfold Stream.Token.reply
      split <;> simp_all
    simp only [hz', Bool.false_eq_true, ↓reduceIte, tokenTold, Stream.Token.shown,
      Stream.Token.verdict, hown, Stream.Token.unowned, Stream.Token.asks, Stream.Token.notice,
      Stream.Token.mark, Stream.Token.progress, Option.isSome_none, Option.toList]
    rw [show (Stream.Token.esc f).bytes = [ESC, f] from rfl]
    have hfeed : v.feed [ESC, f] = (v.step ESC).step f := rfl
    rw [hfeed, hrep]
    unfold release
    rfl

/-! ## What a token shows and answers -/

theorem shown_eq (t : Stream.Token) :
    t.shown = if t.owned then [] else release t.unowned t.bytes := by
  unfold Stream.Token.shown Stream.Token.verdict
  by_cases h : t.owned = true
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem csiReply_unlisted (version : String) (s : Stream.Seen) {seq : Bytes}
    (h : Stream.csiRequests.contains seq = false) : Stream.csiReply version s seq = [] := by
  have hm : seq ∉ Stream.csiRequests := by simpa using h
  simp only [Stream.csiRequests, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := hm
  simp only [Stream.csiReply, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, or_self, ↓reduceIte]

/-- No REP is answered. -/
theorem csiAnswer_rep (version : String) (s : Stream.Seen) (body : Bytes) :
    Stream.csiAnswer version s body 0x62 = [] := by
  unfold Stream.csiAnswer
  simp only [modeAsked_rep, Bool.false_eq_true, ↓reduceIte]
  exact csiReply_unlisted _ _ (rep_unlisted_bytes body)

theorem oscReply_unowned {p : Bytes} (h : (Stream.oscQuery p || Stream.oscAsks p) = false) :
    Stream.oscReply p = [] := by
  have hq : Stream.oscQuery p = false := (Bool.or_eq_false_iff.mp h).1
  have e1 : p ≠ [0x31, 0x30, 0x3B, 0x3F] := by
    rintro rfl; exact absurd hq (by decide)
  have e2 : p ≠ [0x31, 0x31, 0x3B, 0x3F] := by
    rintro rfl; exact absurd hq (by decide)
  have e3 : p ≠ [0x31, 0x32, 0x3B, 0x3F] := by
    rintro rfl; exact absurd hq (by decide)
  simp only [Stream.oscReply, e1, e2, e3, ↓reduceIte]

/-! ## Control sequences -/

/-- A byte from `0` to `?`, as CSI parameters and the private marker are. -/
def Body (bs : Bytes) : Prop := ∀ b ∈ bs, 0x30 ≤ b ∧ b ≤ 0x3F

theorem body_marker_params (m : Option UInt8) (hm : ∀ b ∈ m, 0x3C ≤ b ∧ b ≤ 0x3F) (ps : List Nat) :
    Body (m.toList ++ Vt.Ref.params ps) := by
  intro b hb
  simp only [List.mem_append] at hb
  rcases hb with hb | hb
  · cases m with
    | none => simp at hb
    | some mk =>
      simp only [Option.toList_some, List.mem_singleton] at hb
      subst hb
      obtain ⟨l, r⟩ := hm b (by simp)
      exact ⟨by u8, r⟩
  · rw [Vt.Conform.params_eq_joinSemi] at hb
    have := paramBytes_joinSemi ps b hb
    exact
      ⟨this.1, by
        have := this.2; u8⟩

theorem byteTold_csi_push (u : Vt) (rev : Bytes) {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x3F)
    (hlt : rev.length < csiCap) : byteTold (.csi rev) u b = { scan := .csi (b :: rev) } := by
  obtain ⟨hf, hc, hh⟩ := plain_of_bounds h1 h2
  unfold byteTold
  rw [advance_of_ne_rep _ _ _
      (by
        rw [hf]; u8),
    step_folds u (u.step b) (fun _ h => Scan.noConfusion h) rfl hc
      (by
        rw [hf]; exact hh),
    hf]
  have e1 : (0x40 ≤ b && b ≤ 0x7E) = false := by u8
  have e2 : (b == ESC) = false := by u8
  have e3 : ¬b < 0x20 := by u8
  have e4 : (b == 0x7F) = false := by u8
  have e5 : (b == BEL) = false := by u8
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, e1, e2, e3, e4, e5, hlt, Bool.false_eq_true,
    ↓reduceIte, Option.toList]

theorem told_csi_body :
    ∀ (bs : Bytes) (u : Vt) (rev : Bytes),
      (∀ b ∈ bs, 0x20 ≤ b ∧ b ≤ 0x3F) →
        rev.length + bs.length ≤ csiCap →
        (feed u (.csi rev) bs).told = { scan := .csi (bs.reverse ++ rev) }
  | [], _, _, _, _ => rfl
  | b :: bs, u, rev, hb, hcap => by
    obtain ⟨h1, h2⟩ := hb b List.mem_cons_self
    simp only [List.length_cons] at hcap
    rw [told_cons, byteTold_csi_push u rev h1 h2 (by omega), Told.quiet_append,
      told_csi_body bs (u.step b) (b :: rev) (fun c hc => hb c (List.mem_cons_of_mem b hc))
        (by
          simp only [List.length_cons]; omega)]
    simp

theorem byteTold_csi_final (u : Vt) (rev : Bytes) {f : UInt8} (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E)
    (hr : repRelease u f = none) :
    byteTold (.csi rev) u f =
      { scan := .ground, visible := (csiEnd u (u.step f) rev f).visible,
        replies := (csiEnd u (u.step f) rev f).replies } := by
  obtain ⟨hf, hc, hh⟩ := plain_of_bounds h1 h2 (by decide)
  unfold byteTold
  rw [advance_of_release_none _ _ hr,
    step_folds u (u.step f) (fun _ h => Scan.noConfusion h) rfl hc
      (by
        rw [hf]; exact hh),
    hf]
  have e1 : (0x40 ≤ f && f ≤ 0x7E) = true := by u8
  have e5 : (f == BEL) = false := by u8
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, e1, e5, Bool.false_eq_true, ↓reduceIte,
    Option.toList, csiEnd_scan]

theorem told_csi_open (v : Vt) (bs : Bytes) :
    (feed v .ground (ESC :: 0x5B :: bs)).told =
      (feed ((v.step ESC).step 0x5B) (.csi [0x5B, ESC]) bs).told := by
  rw [told_esc_lead, told_cons]
  exact Told.quiet_append _ _

theorem told_csi_prefix (v : Vt) (body : Bytes) (hb : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F)
    (hcap : 2 + body.length ≤ csiCap) :
    (feed v .ground ([ESC, 0x5B] ++ body)).told =
      { scan := .csi (body.reverse ++ [0x5B, ESC]) } := by
  rw [show [ESC, 0x5B] ++ body = ESC :: 0x5B :: body from rfl, told_csi_open]
  exact
    told_csi_body body _ [0x5B, ESC] hb
      (by
        simp only [List.length_cons, List.length_nil]; omega)

theorem told_csi (v : Vt) (body : Bytes) (f : UInt8) (hb : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F)
    (hcap : 2 + body.length ≤ csiCap) (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E)
    (hr : repRelease (v.feed ([ESC, 0x5B] ++ body)) f = none) :
    (feed v .ground ([ESC, 0x5B] ++ body ++ [f])).told =
      { scan := .ground,
        visible :=
          if Stream.csiOwned body f then []
          else
            csiRelease (v.feed ([ESC, 0x5B] ++ body)) (Stream.csiVerdict body f)
              ([ESC, 0x5B] ++ body ++ [f]),
        replies :=
          if Stream.csiOwned body f then
            Stream.csiAnswer versionNumber (seen (v.feed ([ESC, 0x5B] ++ body ++ [f]))) body f
          else [] } := by
  have hA := told_csi_prefix v body hb hcap
  have hAs : (feed v .ground ([ESC, 0x5B] ++ body)).scan = .csi (body.reverse ++ [0x5B, ESC]) :=
    congrArg Told.scan hA
  have hw : (v.feed ([ESC, 0x5B] ++ body)).step f = v.feed ([ESC, 0x5B] ++ body ++ [f]) := by
    rw [Vt.feed_append v ([ESC, 0x5B] ++ body) [f]]
    rfl
  rw [told_append, hA, hAs, Told.quiet_append, told_single, byteTold_csi_final _ _ h1 h2 hr, hw]
  have hrev : (body.reverse ++ [0x5B, ESC]).reverse.drop 2 = body := by simp
  have hseq : (f :: (body.reverse ++ [0x5B, ESC])).reverse = [ESC, 0x5B] ++ body ++ [f] := by simp
  unfold csiEnd
  rw [hrev, hseq]
  split <;> rfl

/-- What clients are shown of a token, from `u`, the terminal before its last byte: nothing when
the terminal owns it, and otherwise what its verdict shows of it (`csiRelease`), a restated
token as `u` reads it. -/
def shownFrom (u : Vt) (t : Stream.Token) : Bytes :=
  if t.owned then [] else csiRelease u t.unowned t.bytes

theorem csiRelease_of (u : Vt) {w : Stream.Verdict} (h : ∀ r, w ≠ .restates r) (bs : Bytes) :
    csiRelease u w bs = release w bs := by
  cases w
  all_goals
    first
    | rfl
    | exact absurd rfl (h _)

/-- A token no verdict restates is shown from any terminal what it shows
(`Stream.Token.shown`)… -/
theorem shownFrom_eq (u : Vt) {t : Stream.Token} (h : ∀ r, t.verdict ≠ .restates r) :
    shownFrom u t = t.shown := by
  rw [shown_eq]
  unfold shownFrom
  by_cases ho : t.owned = true
  · rw [ite_eq_left ho, ite_eq_left ho]
  · rw [ite_eq_right ho, ite_eq_right ho]
    refine csiRelease_of u (fun r hr => h r ?_) _
    unfold Stream.Token.verdict
    rw [ite_eq_right ho, hr]

/-- …and a restated one as the terminal before its last byte reads it. -/
theorem shownFrom_restates (u : Vt) {t : Stream.Token} {r : Stream.Restate}
    (h : t.verdict = .restates r) : shownFrom u t = r.bytes u.getModes u.getSlots := by
  unfold Stream.Token.verdict at h
  unfold shownFrom
  by_cases ho : t.owned = true
  · rw [ite_eq_left ho] at h
    cases h
  · rw [ite_eq_right ho] at h
    rw [ite_eq_right ho]
    exact (congrArg (fun w => csiRelease u w t.bytes) h).trans rfl

theorem tokenTold_csi (t : Stream.Token) (body : Bytes) (f : UInt8) (u w : Vt)
    (hbytes : t.bytes = [ESC, 0x5B] ++ body ++ [f]) (hown : t.owned = Stream.csiOwned body f)
    (hun : t.unowned = Stream.csiVerdict body f)
    (hrep : ∀ s, t.reply versionNumber s = Stream.csiAnswer versionNumber s body f)
    (hasks : t.asks = false) (hnot : t.notice = none) (hmark : t.mark = none)
    (hprog : t.progress = none) :
    ({ scan := .ground,
       visible :=
         if Stream.csiOwned body f then []
         else csiRelease u (Stream.csiVerdict body f) ([ESC, 0x5B] ++ body ++ [f]),
       replies :=
         if Stream.csiOwned body f then Stream.csiAnswer versionNumber (seen w) body f else [] } :
        Told) =
      tokenTold t w (shownFrom u t) := by
  unfold shownFrom
  rw [hown, hun, ← hbytes]
  unfold tokenTold
  rw [hrep, hasks, hnot, hmark, hprog]
  cases hc : Stream.csiOwned body f
  · have hc' := hc
    unfold Stream.csiOwned at hc'
    obtain ⟨hc1, hm⟩ := Bool.or_eq_false_iff.mp hc'
    have ha : Stream.csiAnswer versionNumber (seen w) body f = [] := by
      unfold Stream.csiAnswer
      simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact csiReply_unlisted _ _ (Bool.or_eq_false_iff.mp hc1).1
    simp only [Bool.false_eq_true, ↓reduceIte, ha, Option.toList]
  · simp only [↓reduceIte, Option.toList]

theorem resume_csi {u : Vt} {s : CsiState} (hs : u.pstate = .csi s) (b : UInt8) :
    u.resume b = u := resume_of_ps b
    (by
      rw [hs]; exact fun _ h => nomatch h)

theorem repRelease_csi {u : Vt} {s : CsiState} (hs : u.pstate = .csi s)
    (ht : s.close.takes 0x62 = false) : repRelease u 0x62 = none := by
  unfold repRelease
  rw [resume_csi hs, hs]
  simp [ht]

theorem marked_release (v : Vt) {k : UInt8} (hk1 : 0x3C ≤ k) (hk2 : k ≤ 0x3F) (ps : List Nat) :
    repRelease (v.feed ([ESC, 0x5B] ++ ((some k).toList ++ Ref.params ps))) 0x62 = none := by
  rw [Vt.feed_append]
  obtain ⟨hu, hc⟩ := Conform.esc_open_csi v
  rw [show v.feed [ESC, 0x5B] = (v.step 0x1B).step 0x5B from rfl,
    Marked.feed_body _ hc hu rfl (Marked.body_marked hk1 hk2 ps)]
  refine repRelease_csi rfl (Marked.takes_unimplemented ?_ hk1 ?_)
  · rw [close_priv]
    show ((Ref.params ps).foldl Marked.bodyStep (Marked.bodyStep {} k)).priv = k
    rw [Marked.foldl_priv _ (Marked.params_bytes ps), Marked.bodyStep_marker _ hk1,
      CsiState.mark_fresh]
  · rintro ⟨-, h | h | h | h | h | h⟩ <;> exact absurd h (by decide)

theorem csi_told (v : Vt) (m : Option UInt8) (ps : List Nat) (f : UInt8)
    (ht : (Stream.Token.csi m ps f).Ok) (hnr : ¬(m = none ∧ f = 0x62)) :
    (feed v .ground (Stream.Token.csi m ps f).bytes).told =
      tokenTold (.csi m ps f) (v.feed (Stream.Token.csi m ps f).bytes)
        (shownFrom (v.feed ([ESC, 0x5B] ++ (m.toList ++ Ref.params ps))) (.csi m ps f)) := by
  obtain ⟨hm, hlen, hle, h1, h2⟩ := ht
  have hbody := body_marker_params m hm ps
  have hb : ∀ b ∈ m.toList ++ Ref.params ps, 0x20 ≤ b ∧ b ≤ 0x3F := fun b hb' =>
    ⟨UInt8.le_trans (by decide) (hbody b hb').1, (hbody b hb').2⟩
  have hcap : 2 + (m.toList ++ Ref.params ps).length ≤ csiCap := by
    have := params_length_le ps hle
    have : m.toList.length ≤ 1 := by cases m <;> simp
    simp only [List.length_append, csiCap] at *
    omega
  have hr : repRelease (v.feed ([ESC, 0x5B] ++ (m.toList ++ Ref.params ps))) f = none := by
    by_cases h62 : f = 0x62
    · subst h62
      cases m with
      | none => exact absurd ⟨rfl, rfl⟩ hnr
      | some k =>
        obtain ⟨hk1, hk2⟩ := hm k (by simp)
        exact marked_release v hk1 hk2 ps
    · exact
        repRelease_none
          (by
            rw [fold_of_le_7e h2]; exact h62)
  have hbytes :
    (Stream.Token.csi m ps f).bytes = [ESC, 0x5B] ++ (m.toList ++ Ref.params ps) ++ [f] := by
    simp [Stream.Token.bytes, ESC]
  rw [hbytes, told_csi v _ f hb hcap h1 h2 hr, ← hbytes]
  exact tokenTold_csi _ _ f _ _ hbytes rfl rfl (fun _ => rfl) rfl rfl rfl rfl

/-! ## Control sequences written by their bytes -/

theorem csiPush_inter (s : CsiState) (sub : Bool) : (csiPush s sub).inter = s.inter := by
  unfold csiPush
  split <;> rfl

theorem mark_inter (s : CsiState) (b : UInt8) : (s.mark b).inter = s.inter := by
  unfold CsiState.mark
  split <;> rfl

theorem step_csi_body (w : Vt) {s : CsiState} (hw : w.pstate = .csi s) (hu : w.u8need = 0)
    {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x3F) :
    ∃ s',
      w.step b = { w with pstate := .csi s' } ∧
        (s.inter ≠ 0 → s'.inter ≠ 0) ∧ (b ≤ 0x2F → s'.inter ≠ 0) := by
  obtain ⟨hf, hc, hh⟩ := plain_of_bounds h1 h2
  rw [step_of_csi_quiet b hw hu]
  unfold Vt.stepCsi
  dsimp only
  rw [hf, hc, ite_eq_right Bool.false_ne_true, ite_eq_right hh]
  by_cases hd : (b ≥ 0x30 && b ≤ 0x39) = true
  · rw [ite_eq_left hd]
    exact
      ⟨_, settle_of_ps _ (by simp), fun h => by
        rw [CsiState.late_inter]; exact h, fun h => absurd h (by u8)⟩
  rw [ite_eq_right hd]
  by_cases hs : (b == 0x3B) = true
  · rw [ite_eq_left hs]
    exact
      ⟨_, settle_of_ps _ (by simp), fun h => by
        rw [CsiState.late_inter, csiPush_inter]; exact h, fun h => absurd h (by u8)⟩
  rw [ite_eq_right hs]
  by_cases hcl : (b == 0x3A) = true
  · rw [ite_eq_left hcl]
    exact
      ⟨_, settle_of_ps _ (by simp), fun h => by
        rw [CsiState.late_inter, csiPush_inter]; exact h, fun h => absurd h (by u8)⟩
  rw [ite_eq_right hcl]
  by_cases hm : (b ≥ 0x3C && b ≤ 0x3F) = true
  · rw [ite_eq_left hm]
    exact
      ⟨_, settle_of_ps _ (by simp), fun h => by
        rw [mark_inter]; exact h, fun h => absurd h (by u8)⟩
  rw [ite_eq_right hm]
  have hi : (b ≥ 0x20 && b ≤ 0x2F) = true := by u8
  rw [ite_eq_left hi]
  have hw' : (if s.inter == 0 then b else 0xFF) ≠ 0 := by
    split
    · exact fun h =>
        absurd h1
          (by
            rw [h]; decide)
    · decide
  exact ⟨_, settle_of_ps _ (by simp), fun _ => hw', fun _ => hw'⟩

/-! ### Longer than the scanner holds -/

/-- A byte from space to `?` past what the scanner holds of a control sequence leaves it following
a longer one, of which it holds nothing. -/
theorem byteTold_csi_full (u : Vt) (rev : Bytes) {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x3F)
    (hlt : ¬rev.length < csiCap) : byteTold (.csi rev) u b = { scan := .csiLong } := by
  obtain ⟨hf, hc, hh⟩ := plain_of_bounds h1 h2
  unfold byteTold
  rw [advance_of_ne_rep _ _ _
      (by
        rw [hf]; u8),
    step_folds u (u.step b) (fun _ h => Scan.noConfusion h) rfl hc
      (by
        rw [hf]; exact hh),
    hf]
  have e1 : (0x40 ≤ b && b ≤ 0x7E) = false := by u8
  have e2 : (b == ESC) = false := by u8
  have e3 : ¬b < 0x20 := by u8
  have e4 : (b == 0x7F) = false := by u8
  have e5 : (b == BEL) = false := by u8
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, e1, e2, e3, e4, e5, hlt, Bool.false_eq_true,
    ↓reduceIte, Option.toList]

/-- …and a byte from space to `?` keeps it there, telling nothing. -/
theorem byteTold_csiLong_body (u : Vt) {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x3F) :
    byteTold .csiLong u b = { scan := .csiLong } := by
  obtain ⟨hf, hc, hh⟩ := plain_of_bounds h1 h2
  unfold byteTold
  rw [advance_of_ne_rep _ _ _
      (by
        rw [hf]; u8),
    step_folds u (u.step b) (fun _ h => Scan.noConfusion h) rfl hc
      (by
        rw [hf]; exact hh),
    hf]
  have e1 : (0x40 ≤ b && b ≤ 0x7E) = false := by u8
  have e2 : (b == ESC) = false := by u8
  have e3 : ¬b < 0x20 := by u8
  have e5 : (b == BEL) = false := by u8
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, e1, e2, e3, e5, Bool.false_eq_true,
    ↓reduceIte, Option.toList]

theorem told_csiLong_body :
    ∀ (bs : Bytes) (u : Vt),
      (∀ b ∈ bs, 0x20 ≤ b ∧ b ≤ 0x3F) → (feed u .csiLong bs).told = { scan := .csiLong }
  | [], _, _ => rfl
  | b :: bs, u, hb => by
    obtain ⟨h1, h2⟩ := hb b List.mem_cons_self
    rw [told_cons, byteTold_csiLong_body u h1 h2, Told.quiet_append,
      told_csiLong_body bs (u.step b) fun c hc => hb c (List.mem_cons_of_mem b hc)]

theorem told_csi_long :
    ∀ (bs : Bytes) (u : Vt) (rev : Bytes),
      (∀ b ∈ bs, 0x20 ≤ b ∧ b ≤ 0x3F) →
        rev.length ≤ csiCap →
        csiCap < rev.length + bs.length → (feed u (.csi rev) bs).told = { scan := .csiLong }
  | [], _, _, _, h1, h2 =>
    absurd h2
      (by
        simp only [List.length_nil]; omega)
  | b :: bs, u, rev, hb, h1, h2 => by
    obtain ⟨hb1, hb2⟩ := hb b List.mem_cons_self
    have hr : ∀ c ∈ bs, 0x20 ≤ c ∧ c ≤ 0x3F := fun c hc => hb c (List.mem_cons_of_mem b hc)
    simp only [List.length_cons] at h2
    rw [told_cons]
    by_cases hlt : rev.length < csiCap
    · rw [byteTold_csi_push u rev hb1 hb2 hlt, Told.quiet_append,
        told_csi_long bs (u.step b) (b :: rev) hr
          (by
            simp only [List.length_cons]; omega)
          (by
            simp only [List.length_cons]; omega)]
    · rw [byteTold_csi_full u rev hb1 hb2 hlt, Told.quiet_append,
        told_csiLong_body bs (u.step b) hr]

/-- `ESC [` and more bytes from space to `?` than the scanner holds of a control sequence, fed from
ground, leave it following a longer one, telling nothing. -/
theorem told_long_prefix (v : Vt) (body : Bytes) (hb : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F)
    (hlong : csiCap < 2 + body.length) :
    (feed v .ground ([ESC, 0x5B] ++ body)).told = { scan := .csiLong } := by
  rw [show [ESC, 0x5B] ++ body = ESC :: 0x5B :: body from rfl, told_csi_open]
  exact
    told_csi_long body _ [0x5B, ESC] hb
      (by
        simp only [List.length_cons, List.length_nil, csiCap]; omega)
      (by
        simp only [List.length_cons, List.length_nil]; omega)

theorem advance_release_long {u : Vt} (v : Vt) {b : UInt8} {out : Bytes}
    (h : repRelease u b = some out) :
    Scan.csiLong.advance u v b = { scan := .ground, visible := out } := by
  unfold Scan.advance
  rw [h]
  rfl

theorem byteTold_csiLong_rep (u : Vt) {out : Bytes} (hr : repRelease u 0x62 = some out) :
    byteTold .csiLong u 0x62 = { scan := .ground, visible := out } := by
  unfold byteTold
  rw [advance_release_long _ hr]
  rfl

theorem byteTold_csiLong_final (u : Vt) {f : UInt8} (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E)
    (hr : repRelease u f = none) :
    byteTold .csiLong u f = { scan := .ground, visible := (csiLongEnd u f).visible } := by
  obtain ⟨hf, hc, hh⟩ := plain_of_bounds h1 h2 (by decide)
  unfold byteTold
  rw [advance_of_release_none _ _ hr,
    step_folds u (u.step f) (fun _ h => Scan.noConfusion h) rfl hc
      (by
        rw [hf]; exact hh),
    hf]
  have e1 : (0x40 ≤ f && f ≤ 0x7E) = true := by u8
  have e5 : (f == BEL) = false := by u8
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, e1, e5, Bool.false_eq_true, ↓reduceIte,
    Option.toList, csiLongEnd_scan, csiLongEnd_replies]

/-- A verdict that shows no token as written releases the same of any token's bytes. -/
theorem release_unwritten {w : Stream.Verdict} (h : w.written = false) (a b : Bytes) :
    release w a = release w b := by
  unfold release
  cases w <;> simp_all [Stream.Verdict.written]

/-- …and so does what it shows from any terminal. -/
theorem csiRelease_unwritten (u : Vt) {w : Stream.Verdict} (h : w.written = false) (a b : Bytes) :
    csiRelease u w a = csiRelease u w b := by
  cases w
  all_goals
    first
    | rfl
    | exact release_unwritten h a b

/-- A control sequence longer than the scanner holds ends with `f` as what the terminal reads in it
has it: shown to no client when it is a request the terminal owns, and as its verdict has it
otherwise (`Stream.longVerdict`). -/
theorem csiLongEnd_body (v : Vt) (body : Bytes) (hb : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) (f : UInt8)
    (bytes : Bytes) :
    (csiLongEnd (v.feed ([ESC, 0x5B] ++ body)) f).visible =
      if ((Stream.Csi.read body).asks f || (Stream.Csi.read body).modeAsked f) = true then []
      else
        csiRelease (v.feed ([ESC, 0x5B] ++ body)) (Stream.longVerdict (Stream.Csi.read body) f)
          bytes := by
  rw [feed_body_toVt v body hb]
  unfold csiLongEnd
  rw [resume_csi (s := toVt (body.foldl Stream.Csi.Collect.step {})) rfl]
  dsimp only
  rw [inter_ff]
  by_cases h2 : 2 ≤ (Stream.Csi.read body).inters.length
  · rw [asks_inters h2, modeAsked_inters h2, longVerdict_inters body f h2]
    simp [h2, csiRelease, release, Stream.Verdict.written]
  · rw [reading_read body (by omega)]
    cases (Stream.Csi.read body).asks f
    · cases (Stream.Csi.read body).modeAsked f
      · simp only [h2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact csiRelease_unwritten _ (longVerdict_unwritten _ _) _ _
      · simp [h2]
    · simp [h2]

/-- What a control sequence longer than the scanner holds tells, fed from ground from any
terminal: clients are shown what the terminal repeats when it acts on it as REP, and otherwise
what `csiLongEnd_body` gives. -/
theorem told_long (v : Vt) (body : Bytes) (f : UInt8) (hb : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F)
    (hlong : csiCap < 2 + body.length) (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E) (bytes : Bytes) :
    (feed v .ground ([ESC, 0x5B] ++ body ++ [f])).told =
      { scan := .ground,
        visible :=
          (repRelease (v.feed ([ESC, 0x5B] ++ body)) f).getD
            (if ((Stream.Csi.read body).asks f || (Stream.Csi.read body).modeAsked f) = true then []
            else
              csiRelease (v.feed ([ESC, 0x5B] ++ body))
                (Stream.longVerdict (Stream.Csi.read body) f) bytes) } := by
  have hA := told_long_prefix v body hb hlong
  have hAs : (feed v .ground ([ESC, 0x5B] ++ body)).scan = .csiLong := congrArg Told.scan hA
  rw [told_append, hA, hAs, Told.quiet_append, told_single]
  cases hr : repRelease (v.feed ([ESC, 0x5B] ++ body)) f with
  | none =>
    rw [byteTold_csiLong_final _ h1 h2 hr, csiLongEnd_body v body hb f bytes]
    rfl
  | some
    out =>
    have h62 : f = 0x62 := by
      have := repRelease_final hr
      rwa [fold_of_le_7e h2] at this
    subst h62
    rw [byteTold_csiLong_rep _ hr]
    rfl

theorem byteTold_csi_rep (u : Vt) (rev : Bytes) {out : Bytes} (hr : repRelease u 0x62 = some out) :
    byteTold (.csi rev) u 0x62 = { scan := .ground, visible := out } := by
  unfold byteTold
  rw [advance_release _ _ hr]
  rfl

/-! ### Written by their bytes -/

/-- A control sequence's bytes as written: its parameter and intermediate bytes, each from space
to `?`. -/
theorem seq_body {ps is : Bytes} {f : UInt8} (ht : (Stream.Token.seq ps is f).Ok) :
    ∀ b ∈ ps ++ is, 0x20 ≤ b ∧ b ≤ 0x3F := by
  obtain ⟨hps, -, his, -, -⟩ := ht
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact ⟨UInt8.le_trans (by decide) (hps b h).1, (hps b h).2⟩
  · exact his b h

theorem seq_bytes (ps is : Bytes) (f : UInt8) :
    (Stream.Token.seq ps is f).bytes = [ESC, 0x5B] ++ (ps ++ is) ++ [f] := by
  simp [Stream.Token.bytes, ESC]

/-- REP written by its bytes is no request the terminal owns, -/
theorem seq_rep_owned (ps is : Bytes) : (Stream.Token.seq ps is 0x62).owned = false :=
  csiOwned_rep (ps ++ is)

/-- …and the terminal writes the program nothing for it. -/
theorem seq_rep_reply (ps is : Bytes) (w : Vt) :
    (Stream.Token.seq ps is 0x62).reply versionNumber (seen w) = [] := by
  show
    (if 2 + ps.length + is.length ≤ csiCap then
        Stream.csiAnswer versionNumber (seen w) (ps ++ is) 0x62
      else Stream.csiReply versionNumber (seen w) (Stream.Token.seq ps is 0x62).bytes) =
      []
  split
  · exact csiAnswer_rep _ _ _
  · apply csiReply_unlisted
    rw [show (Stream.Token.seq ps is 0x62).bytes = [0x1B, 0x5B] ++ (ps ++ is) ++ [0x62] by
        simp [Stream.Token.bytes]]
    exact rep_unlisted_bytes (ps ++ is)

/-- A control sequence written by its bytes is REP, as its verdict has it, exactly when the
terminal acts on it as REP. -/
theorem seq_verdict_rep (ps is : Bytes) (f : UInt8) :
    (Stream.Token.seq ps is f).verdict = .repeated ↔
      f = 0x62 ∧ repShaped (Stream.Csi.read (ps ++ is)) = true := by
  unfold Stream.Token.verdict
  by_cases ho : (Stream.Token.seq ps is f).owned = true
  · rw [ite_eq_left ho]
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨rfl, -⟩
    rw [seq_rep_owned] at ho
    cases ho
  · rw [ite_eq_right ho]
    show
      (if 2 + ps.length + is.length ≤ csiCap then Stream.csiVerdict (ps ++ is) f
          else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
          _ ↔
        _
    split
    · exact csiVerdict_repeated _ _
    · exact longVerdict_rep _ _

/-- What a control sequence written by its bytes tells, fed from ground from any terminal, however
long: clients are shown what the terminal repeats when it acts on it as REP, and otherwise what
the token shows from the terminal before its final byte (`shownFrom`). -/
theorem seq_told (v : Vt) (ps is : Bytes) (f : UInt8) (ht : (Stream.Token.seq ps is f).Ok) :
    (feed v .ground (Stream.Token.seq ps is f).bytes).told =
      tokenTold (.seq ps is f) (v.feed (Stream.Token.seq ps is f).bytes)
        ((repRelease (v.feed ([ESC, 0x5B] ++ (ps ++ is))) f).getD
          (shownFrom (v.feed ([ESC, 0x5B] ++ (ps ++ is))) (.seq ps is f))) := by
  have hb := seq_body ht
  obtain ⟨-, -, -, h1, h2⟩ := ht
  have hbytes := seq_bytes ps is f
  by_cases hcap : 2 + (ps ++ is).length ≤ csiCap
  · have hun : (Stream.Token.seq ps is f).unowned = Stream.csiVerdict (ps ++ is) f := by
      show
        (if 2 + ps.length + is.length ≤ csiCap then Stream.csiVerdict (ps ++ is) f
          else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
          _
      rw [ite_eq_left
          (by
            simp only [List.length_append] at hcap; omega)]
    have hrep :
      ∀ s,
        (Stream.Token.seq ps is f).reply versionNumber s =
          Stream.csiAnswer versionNumber s (ps ++ is) f :=
      fun s => by
      show
        (if 2 + ps.length + is.length ≤ csiCap then Stream.csiAnswer versionNumber s (ps ++ is) f
          else Stream.csiReply versionNumber s (Stream.Token.seq ps is f).bytes) =
          _
      rw [ite_eq_left
          (by
            simp only [List.length_append] at hcap; omega)]
    cases hr : repRelease (v.feed ([ESC, 0x5B] ++ (ps ++ is))) f with
    | none =>
      rw [Option.getD_none, hbytes, told_csi v _ f hb hcap h1 h2 hr, ← hbytes]
      exact tokenTold_csi _ _ f _ _ hbytes rfl hun hrep rfl rfl rfl rfl
    | some
      out =>
      have h62 : f = 0x62 := by
        have := repRelease_final hr
        rwa [fold_of_le_7e h2] at this
      subst h62
      have hA := told_csi_prefix v _ hb hcap
      have hAs :
        (feed v .ground ([ESC, 0x5B] ++ (ps ++ is))).scan =
          .csi ((ps ++ is).reverse ++ [0x5B, ESC]) :=
        congrArg Told.scan hA
      rw [Option.getD_some, hbytes, told_append, hA, hAs, Told.quiet_append, told_single,
        byteTold_csi_rep _ _ hr]
      simp only [tokenTold, seq_rep_reply, Stream.Token.asks, Stream.Token.notice,
        Stream.Token.mark, Stream.Token.progress, Option.isSome_none, Option.toList]
  · have hlong : csiCap < 2 + (ps ++ is).length := by omega
    have hun :
      (Stream.Token.seq ps is f).unowned = Stream.longVerdict (Stream.Csi.read (ps ++ is)) f := by
      show
        (if 2 + ps.length + is.length ≤ csiCap then Stream.csiVerdict (ps ++ is) f
          else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
          _
      rw [ite_eq_right
          (by
            simp only [List.length_append] at hcap; omega)]
    have hlen : 5 < (Stream.Token.seq ps is f).bytes.length := by
      rw [hbytes]
      simp only [List.length_append, List.length_cons, List.length_nil, csiCap] at hlong ⊢
      omega
    have hown :
      (Stream.Token.seq ps is f).owned =
        ((Stream.Csi.read (ps ++ is)).asks f || (Stream.Csi.read (ps ++ is)).modeAsked f) := by
      show Stream.csiOwned (ps ++ is) f = _
      unfold Stream.csiOwned
      rw [show [0x1B, 0x5B] ++ (ps ++ is) ++ [f] = (Stream.Token.seq ps is f).bytes by
          simp [Stream.Token.bytes],
        long_unlisted hlen, Bool.false_or]
    have hrep : ∀ s, (Stream.Token.seq ps is f).reply versionNumber s = [] := fun s => by
      show
        (if 2 + ps.length + is.length ≤ csiCap then Stream.csiAnswer versionNumber s (ps ++ is) f
          else Stream.csiReply versionNumber s (Stream.Token.seq ps is f).bytes) =
          _
      rw [ite_eq_right
          (by
            simp only [List.length_append] at hcap; omega)]
      exact csiReply_unlisted versionNumber s (long_unlisted hlen)
    have e := told_long v (ps ++ is) f hb hlong h1 h2 (Stream.Token.seq ps is f).bytes
    rw [← hbytes] at e
    rw [e]
    unfold shownFrom
    rw [hown, hun]
    simp only [tokenTold, hrep, Stream.Token.asks, Stream.Token.notice, Stream.Token.mark,
      Stream.Token.progress, Option.isSome_none, Option.toList]

/-! ## Escape sequences with intermediates -/

theorem escStep_inter {i : UInt8} (h1 : 0x20 ≤ i) (h2 : i ≤ 0x2F) :
    escStep i = { scan := .escInter i } := by
  unfold escStep
  have e1 : (i == 0x5B) = false := by u8
  have e2 : (i == 0x5D) = false := by u8
  have e3 : (i == 0x50) = false := by u8
  have e4 : (i == 0x5F) = false := by u8
  have e5 : (i == 0x58 || i == 0x5E) = false := by u8
  have e6 : (i == ESC || i == 0x7F) = false := by u8
  have e7 : ¬i < 0x20 := by u8
  simp only [e1, e2, e3, e4, e5, e6, e7, h2, Bool.false_eq_true, ↓reduceIte]

theorem byteTold_folding {s : Scan} (u : Vt) {b : UInt8} (h : ∀ rev, s ≠ .csi rev)
    (hc : ∀ inner, s ≠ .c1 inner) (hl : s ≠ .csiLong) (hs : s.folds = true) (hb : b < 0x80) :
    byteTold s u b =
      if (b == 0x18 || b == 0x1A) = true then byteTold s u b
      else
        ⟨(s.stepLow u (u.step b) b).scan, (s.stepLow u (u.step b) b).visible,
          (s.stepLow u (u.step b) b).replies, (s.hears b).asks, (s.hears b).notice,
          (s.mark b).toList, (s.hears b).progress⟩ := by
  split
  · rfl
  · next hk =>
      have hf : fold b = b := fold_of_lt (by u8)
      rw [byteTold_of_step u b h hc hl,
        step_folds u (u.step b) hc hs (by simpa using hk)
          (by
            rw [hf]; u8),
        hf]

theorem byteTold_escInter_final (u : Vt) (i : UInt8) {f : UInt8} (h1 : 0x30 ≤ f) (h2 : f ≤ 0x7E) :
    byteTold (.escInter i) u f =
      { scan := .ground, visible := release (Stream.escSeqVerdict [i] f) [ESC, i, f] } := by
  have hc : (f == 0x18 || f == 0x1A) = false := not_cancel_of_ge (UInt8.le_trans (by decide) h1)
  have hbel : (f == BEL) = false := by u8
  have hr : (0x30 ≤ f && f ≤ 0x7E) = true := by u8
  rw [byteTold_folding u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h) rfl (by u8),
    hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, hr, hbel, Bool.false_eq_true, ↓reduceIte,
    Option.toList]

theorem byteTold_escInter_inter (u : Vt) (i : UInt8) {j : UInt8} (h1 : 0x20 ≤ j) (h2 : j ≤ 0x2F) :
    byteTold (.escInter i) u j = { scan := .escDrop false } := by
  have hc : (j == 0x18 || j == 0x1A) = false := not_cancel_of_ge h1
  have hbel : (j == BEL) = false := by u8
  have hr : (0x30 ≤ j && j ≤ 0x7E) = false := by u8
  have hr2 : (0x20 ≤ j && j ≤ 0x2F) = true := by u8
  rw [byteTold_folding u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h) rfl (by u8),
    hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, hr, hr2, hbel, Bool.false_eq_true, ↓reduceIte,
    Option.toList]

theorem byteTold_escDrop_inter (u : Vt) {j : UInt8} (h1 : 0x20 ≤ j) (h2 : j ≤ 0x2F) :
    byteTold (.escDrop false) u j = { scan := .escDrop false } := by
  have hc : (j == 0x18 || j == 0x1A) = false := not_cancel_of_ge h1
  have hbel : (j == BEL) = false := by u8
  have hr : (0x30 ≤ j && j ≤ 0x7E) = false := by u8
  have he : (j == ESC) = false := by u8
  have hl : ¬j < 0x20 := by u8
  rw [byteTold_folding u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h) rfl (by u8),
    hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, hr, he, hl, hbel, Bool.false_eq_true,
    ↓reduceIte, Option.toList]

theorem byteTold_escDrop_final (u : Vt) {f : UInt8} (h1 : 0x30 ≤ f) (h2 : f ≤ 0x7E) :
    byteTold (.escDrop false) u f = { scan := .ground } := by
  have hc : (f == 0x18 || f == 0x1A) = false := not_cancel_of_ge (UInt8.le_trans (by decide) h1)
  have hbel : (f == BEL) = false := by u8
  have hr : (0x30 ≤ f && f ≤ 0x7E) = true := by u8
  rw [byteTold_folding u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h) rfl (by u8),
    hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, hr, hbel, Bool.false_eq_true, ↓reduceIte,
    Option.toList]

theorem told_escDrop_run (v : Vt) (is : Bytes) (hi : ∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x2F) :
    (feed v (.escDrop false) is).told = { scan := .escDrop false } := by
  induction is generalizing v with
  | nil => rfl
  | cons j rest ih =>
    obtain ⟨h1, h2⟩ := hi j List.mem_cons_self
    rw [told_cons, byteTold_escDrop_inter _ h1 h2, Told.quiet_append]
    exact ih _ fun b hb => hi b (List.mem_cons_of_mem _ hb)

theorem scan_escDrop_run (v : Vt) (is : Bytes) (hi : ∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x2F) :
    (feed v (.escDrop false) is).scan = .escDrop false := by
  rw [← told_scan, told_escDrop_run v is hi]

theorem escSeq_told (v : Vt) (is : Bytes) (f : UInt8) (ht : (Stream.Token.escSeq is f).Ok) :
    (feed v .ground (Stream.Token.escSeq is f).bytes).told =
      tokenTold (.escSeq is f) (v.feed (Stream.Token.escSeq is f).bytes)
        (Stream.Token.escSeq is f).shown := by
  obtain ⟨hne, hi, h1, h2⟩ := ht
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hi1, hi2⟩ := hi i List.mem_cons_self
  have hic : (i == 0x18 || i == 0x1A) = false := not_cancel_of_ge hi1
  have hibel : (i == BEL) = false := by u8
  have hown : (Stream.Token.escSeq (i :: rest) f).owned = false := rfl
  simp only [tokenTold, Stream.Token.shown, Stream.Token.verdict, hown, Bool.false_eq_true,
    ↓reduceIte, Stream.Token.unowned, Stream.Token.reply, Stream.Token.asks, Stream.Token.notice,
    Stream.Token.mark, Stream.Token.progress, Option.isSome_none, Option.toList]
  rw [show (Stream.Token.escSeq (i :: rest) f).bytes = ESC :: i :: (rest ++ [f]) from rfl,
    told_esc_lead, told_cons, byteTold_esc _ (by u8) hic, escStep_inter hi1 hi2, hibel]
  simp only
  rw [Told.quiet_append]
  cases rest with
  | nil =>
    rw [List.nil_append, told_single, byteTold_escInter_final _ i h1 h2]
    rfl
  | cons j rest =>
    obtain ⟨hj1, hj2⟩ := hi j (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [List.cons_append, told_cons, byteTold_escInter_inter _ i hj1 hj2, Told.quiet_append,
      told_append]
    have hr : ∀ b ∈ rest, 0x20 ≤ b ∧ b ≤ 0x2F := fun b hb =>
      hi b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
    simp only
    rw [told_escDrop_run _ rest hr, scan_escDrop_run _ rest hr, Told.quiet_append, told_single,
      byteTold_escDrop_final _ h1 h2]
    simp only [Stream.escSeqVerdict, Stream.Verdict.written, Bool.false_eq_true, ↓reduceIte]

/-! ## REP -/

theorem rep_reply (ps : List Nat) (w : Vt) :
    (Stream.Token.csi none ps 0x62).reply versionNumber (seen w) = [] := csiAnswer_rep _ _ _

theorem rep_bytes (ps : List Nat) :
    (Stream.Token.csi none ps 0x62).bytes = [ESC, 0x5B] ++ Ref.params ps ++ [0x62] := by
  simp [Stream.Token.bytes, ESC]

theorem rep_told (v : Vt) (ps : List Nat) (ht : (Stream.Token.csi none ps 0x62).Ok) :
    (feed v .ground (Stream.Token.csi none ps 0x62).bytes).told =
      tokenTold (.csi none ps 0x62) (v.feed (Stream.Token.csi none ps 0x62).bytes)
        ((repRelease (v.feed ([ESC, 0x5B] ++ Ref.params ps)) 0x62).getD
          (shownFrom (v.feed ([ESC, 0x5B] ++ Ref.params ps)) (.csi none ps 0x62))) := by
  obtain ⟨hm, hlen, hle, h1, h2⟩ := ht
  have hbody := body_marker_params none hm ps
  have hb : ∀ b ∈ Ref.params ps, 0x20 ≤ b ∧ b ≤ 0x3F := fun b hb' =>
    ⟨UInt8.le_trans (by decide) (hbody b (by simpa using hb')).1, (hbody b (by simpa using hb')).2⟩
  have hcap : 2 + (Ref.params ps).length ≤ csiCap := by
    have := params_length_le ps hle
    simp only [csiCap]
    omega
  have hbytes := rep_bytes ps
  cases hr : repRelease (v.feed ([ESC, 0x5B] ++ Ref.params ps)) 0x62 with
  | none =>
    rw [Option.getD_none, hbytes, told_csi v _ _ hb hcap h1 h2 hr, ← hbytes]
    exact
      tokenTold_csi _ (Ref.params ps) _ _ _ (by simpa using hbytes) rfl rfl (fun _ => rfl) rfl rfl
        rfl rfl
  | some out =>
    have hA := told_csi_prefix v _ hb hcap
    have hAs :
      (feed v .ground ([ESC, 0x5B] ++ Ref.params ps)).scan =
        .csi ((Ref.params ps).reverse ++ [0x5B, ESC]) :=
      congrArg Told.scan hA
    rw [Option.getD_some, hbytes, told_append, hA, hAs, Told.quiet_append, told_single,
      byteTold_csi_rep _ _ hr]
    simp only [tokenTold, rep_reply, Stream.Token.asks, Stream.Token.notice, Stream.Token.mark,
      Stream.Token.progress, Option.isSome_none, Option.toList]

/-! ## REP between sequences -/

theorem arg_first {s : CsiState} {n : Nat} {sub : Bool} {rest : List (Nat × Bool)}
    (h : s.params.toList = (n, sub) :: rest) : s.arg 0 1 = Ref.count n := by
  unfold CsiState.arg
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h]
  cases n <;> rfl

theorem rep_open {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (ps : List Nat)
    (hlen : ps.length ≤ 30) (hle : ∀ n ∈ ps, n ≤ 65535) :
    ∃ s : CsiState,
      v.feed ([0x1B, 0x5B] ++ Ref.params ps) = { v with pstate := .csi s } ∧
        s.inter = 0 ∧
        s.close.ignore = false ∧
        s.close.takes 0x62 = true ∧ s.close.arg 0 1 = Ref.count (ps.headD 0) := by
  cases ps with
  | nil => exact ⟨{}, keeps_csi_open hg hu, rfl, rfl, rfl, rfl⟩
  | cons n rest =>
    rw [Vt.feed_append, keeps_csi_open hg hu, Conform.params_eq_joinSemi]
    obtain ⟨s1, hframe⟩ :=
      csi_param_run_frame (joinSemi (n :: rest)) (v := { v with pstate := .csi {} }) rfl hu
        (paramBytes_joinSemi (n :: rest))
    obtain ⟨s', hs', hhave, -, hpriv, hinter, hign, hsize, hpush⟩ :=
      csi_joinSemi_feed (n :: rest) (v := { v with pstate := .csi {} }) rfl rfl rfl rfl (by simp)
        (by simpa using hlen)
    have hid : s1 = s' := by
      rw [hframe] at hs'
      exact PState.csi.inj hs'
    rw [hid] at hframe
    have hc : s'.close = { s' with params := s'.params.push (min s'.cur 65535, s'.curSub) } := by
      unfold CsiState.close
      rw [ite_eq_left hhave, ite_eq_right (by omega)]
    have hl : s'.close.params.toList = (n :: rest).map (fun n => (n, false)) := by
      rw [hc]
      show (s'.params.push (min s'.cur 65535, s'.curSub)).toList = _
      rw [hpush]
      refine (List.nil_append _).trans (List.map_congr_left fun x hx => ?_)
      show (min x 65535, false) = (x, false)
      rw [Nat.min_eq_left (hle x hx)]
    refine ⟨s', hframe, hinter, ?_, ?_, arg_first hl⟩
    · rw [hc]
      exact hign
    · rw [hc]
      unfold CsiState.takes
      simp [hpriv]

/-- What the clients see of a REP of `n` from `v`, a terminal of the operations `feed`,
`colCount`, `cursorPos` and `getModes` that holds `last` for REP and has `cells` cells, as
`Stream.visible` writes it: for each row the terminal's REP takes, at most `cells` prints in all
(`Stream.repRuns`), its prints as `Stream.repShown` writes them; and nothing when the terminal holds
none. -/
def repSeenOf {V : Type} (feed : V → Bytes → V) (colCount : V → Nat) (cursorPos : V → Nat × Nat)
    (getModes : V → Vt.Modes) (v : V) (last : Option Char) (n cells : Nat) : Bytes :=
  match last with
  | some c =>
    (Stream.repRuns feed colCount cursorPos getModes v (some c) (min n cells)).flatMap
      (Stream.repShown c)
  | none => []

/-- What the clients see of a REP of `n` from `v`, this emulator, as `repSeenOf` gives it. -/
def repSeen (v : Vt) (last : Option Char) (n cells : Nat) : Bytes :=
  repSeenOf Vt.feed Vt.colCount Vt.cursorPos Vt.getModes v last n cells

theorem scrub_bytes (c : Char) : utf8s [textChar c] = String.utf8EncodeChar (Render.scrub c) := by
  rw [utf8s_cons, textChar_eq_scrub, safeChar_scrub, utf8_eq_utf8EncodeChar,
    show utf8s [] = [] from rfl, List.append_nil]

theorem csiNum_rep (n : Nat) : csiNum n 0x62 = Ref.csi [n] 0x62 := by
  show csiB ++ digits n ++ [0x62] = [0x1B, 0x5B] ++ Ref.dec n ++ [0x62]
  rw [Conform.dec_eq_digits]
  rfl

/-- What the mediator writes for a REP from `u`, the terminal before its final byte, is what
clients see of it from `u` back in ground. -/
theorem repOut_seen (u : Vt) (n cells : Nat) :
    repOut u (min n cells) = repSeen { u with pstate := .ground } u.last n cells := by
  unfold repOut repSeen repSeenOf
  cases u.last with
  | none => rfl
  | some c =>
    show List.flatMap _ _ = List.flatMap _ _
    congr 1
    funext m
    unfold Stream.repShown
    rw [scrub_bytes, csiNum_rep, csiNum_rep]

/-- The runs `Stream.repRunsFrom` cuts, after the run of `m` prints so far and the runs `acc`,
take those and all `n` prints left, -/
theorem repRunsFrom_sum {V : Type} (feed : V → Bytes → V) (colCount : V → Nat)
    (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes) (b : Bytes) :
    ∀ (n : Nat) (s : V) (m : Nat) (acc : List Nat),
      (Stream.repRunsFrom feed colCount cursorPos getModes b s m acc n).sum = m + acc.sum + n
  | 0, s, m, acc => by
    show ((m :: acc).reverse).sum = m + acc.sum + 0
    rw [List.sum_reverse_nat, List.sum_cons, Nat.add_zero]
  | n + 1, s, m, acc => by
    have e :
      Stream.repRunsFrom feed colCount cursorPos getModes b s m acc (n + 1) =
        if
            (getModes s).wrap = true ∧
              (colCount s ≤ 3 ∨ (cursorPos (feed s b)).1 < (cursorPos s).1) then
          Stream.repRunsFrom feed colCount cursorPos getModes b (feed s b) 1 (m :: acc) n
        else Stream.repRunsFrom feed colCount cursorPos getModes b (feed s b) (m + 1) acc n :=
      rfl
    rw [e]
    split
    · rw [repRunsFrom_sum feed colCount cursorPos getModes b n (feed s b) 1 (m :: acc),
        List.sum_cons]
      omega
    · rw [repRunsFrom_sum feed colCount cursorPos getModes b n (feed s b) (m + 1) acc]
      omega

/-- …and each takes one print or more when those so far do. -/
theorem repRunsFrom_pos {V : Type} (feed : V → Bytes → V) (colCount : V → Nat)
    (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes) (b : Bytes) :
    ∀ (n : Nat) (s : V) (m : Nat) (acc : List Nat),
      1 ≤ m →
        (∀ x ∈ acc, 1 ≤ x) →
        ∀ x ∈ Stream.repRunsFrom feed colCount cursorPos getModes b s m acc n, 1 ≤ x
  | 0, s, m, acc, hm, hacc, x, hx => by
    have hx' : x ∈ m :: acc := List.mem_reverse.1 hx
    rcases List.mem_cons.1 hx' with rfl | h
    · exact hm
    · exact hacc x h
  | n + 1, s, m, acc, hm, hacc, x, hx => by
    have e :
      Stream.repRunsFrom feed colCount cursorPos getModes b s m acc (n + 1) =
        if
            (getModes s).wrap = true ∧
              (colCount s ≤ 3 ∨ (cursorPos (feed s b)).1 < (cursorPos s).1) then
          Stream.repRunsFrom feed colCount cursorPos getModes b (feed s b) 1 (m :: acc) n
        else Stream.repRunsFrom feed colCount cursorPos getModes b (feed s b) (m + 1) acc n :=
      rfl
    rw [e] at hx
    split at hx
    · refine
        repRunsFrom_pos feed colCount cursorPos getModes b n (feed s b) 1 (m :: acc) (Nat.le_refl 1)
          (fun y hy => ?_) x hx
      rcases List.mem_cons.1 hy with rfl | h
      · exact hm
      · exact hacc y h
    · exact
        repRunsFrom_pos feed colCount cursorPos getModes b n (feed s b) (m + 1) acc (by omega) hacc
          x hx

/-- The rows a REP of `k` takes from a terminal that holds `c` for REP take its `k` prints in all,
each one print or more. -/
theorem repRuns_sum {V : Type} (feed : V → Bytes → V) (colCount : V → Nat)
    (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes) (v : V) (c : Char) (k : Nat) :
    (Stream.repRuns feed colCount cursorPos getModes v (some c) k).sum = k ∧
      ∀ x ∈ Stream.repRuns feed colCount cursorPos getModes v (some c) k, 1 ≤ x := by
  cases k with
  | zero => exact ⟨rfl, fun x hx => nomatch hx⟩
  | succ n =>
    refine
      ⟨(repRunsFrom_sum feed colCount cursorPos getModes (String.utf8EncodeChar (Render.scrub c)) n
              (feed v (String.utf8EncodeChar (Render.scrub c))) 1 []).trans
          (by
            rw [List.sum_nil]; omega),
        repRunsFrom_pos feed colCount cursorPos getModes (String.utf8EncodeChar (Render.scrub c)) n
          (feed v (String.utf8EncodeChar (Render.scrub c))) 1 [] (Nat.le_refl 1)
          (fun x hx => nomatch hx)⟩

/-- A number among others is at most their sum. -/
theorem mem_le_sum : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => nomatch h
  | a :: l, x, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := mem_le_sum h
      omega

/-- Each row's piece of what clients see of a REP takes at most 12 bytes when it repeats at most
65536 times, at most 4 of the character's and 8 of the REP's, and 16 for a regional indicator,
whose character it writes twice. -/
theorem pieces_length (c : Char) :
    ∀ (rs : List Nat),
      (∀ m ∈ rs, m ≤ 65536) →
        (rs.flatMap (Stream.repShown c)).length ≤
          (if Ref.regional c = true then 16 else 12) * rs.length
  | [], _ => Nat.zero_le _
  | m :: rs, h => by
    have h1 := pieces_length c rs fun m' hm => h m' (List.mem_cons_of_mem _ hm)
    have h2 : (String.utf8EncodeChar (Render.scrub c)).length ≤ 4 := by
      rw [String.length_utf8EncodeChar]
      exact Char.utf8Size_le_four _
    have hm := h m List.mem_cons_self
    have h3 : ∀ k, k ≤ 65535 → (Ref.csi [k] 0x62).length ≤ 8 := by
      intro k hk
      show ([0x1B, 0x5B] ++ Ref.dec k ++ [0x62] : Bytes).length ≤ 8
      have := dec_five (n := k) hk
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have h4 : (Stream.repShown c m).length ≤ if Ref.regional c = true then 16 else 12 := by
      unfold Stream.repShown
      split
      · have h5 : (if 2 ≤ m then String.utf8EncodeChar (Render.scrub c) else []).length ≤ 4 := by
          split
          · exact h2
          · exact Nat.zero_le _
        have h6 : (if 3 ≤ m then Ref.csi [m - 2] 0x62 else []).length ≤ 8 := by
          split
          · exact h3 _ (by omega)
          · exact Nat.zero_le _
        rw [List.length_append, List.length_append]
        omega
      · have h5 : (if 2 ≤ m then Ref.csi [m - 1] 0x62 else []).length ≤ 8 := by
          split
          · exact h3 _ (by omega)
          · exact Nat.zero_le _
        rw [List.length_append]
        omega
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add_one, Nat.add_comm]
    exact Nat.add_le_add h1 h4

/-- **What clients see of a REP of at most 65535 takes at most 12 bytes for each row the
terminal's REP takes**, and 16 when it repeats a regional indicator. -/
theorem repSeen_length (v : Vt) (last : Option Char) (n cells : Nat) (hn : n ≤ 65535) :
    (repSeen v last n cells).length ≤
      (if last.any Ref.regional then 16 else 12) *
        (Stream.repRuns Vt.feed Vt.colCount Vt.cursorPos Vt.getModes v last
            (min n cells)).length := by
  cases last with
  | none => exact Nat.zero_le _
  | some
    c =>
    obtain ⟨hsum, -⟩ := repRuns_sum Vt.feed Vt.colCount Vt.cursorPos Vt.getModes v c (min n cells)
    exact
      pieces_length c _ fun m hm =>
        Nat.le_trans (mem_le_sum hm)
          (by
            rw [hsum]; omega)

theorem rep_release {v : Vt} (hb : v.atBoundary = true) (ps : List Nat)
    (ht : (Stream.Token.csi none ps 0x62).Ok) :
    repRelease (v.feed ([ESC, 0x5B] ++ Ref.params ps)) 0x62 =
      some (repSeen v v.repeats (Ref.count (ps.headD 0)) (v.colCount * v.rowCount)) := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  obtain ⟨-, hlen, hle, -, -⟩ := ht
  obtain ⟨s, hs, hi, hig, htk, harg⟩ := rep_open hg hu ps hlen hle
  have hps : (v.feed ([ESC, 0x5B] ++ Ref.params ps)).pstate = .csi s := by rw [hs]
  unfold repRelease
  rw [resume_csi hps, hs]
  dsimp only
  rw [fold_of_le_7e (show (0x62 : UInt8) ≤ 0x7E by decide), ite_eq_left (by simp [hi, hig, htk]),
    harg, repOut_seen]
  show some (repSeen ({ v with pstate := .ground } : Vt) v.last _ _) = _
  rw [with_ps hg]
  rfl

/-- Fed between sequences and characters, a control sequence written by its bytes, however long,
is released as the character the terminal repeats when the terminal acts on it as REP, and not
released otherwise. -/
theorem seq_rep_release {v : Vt} (hb : v.atBoundary = true) {body : Bytes}
    (hbody : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) {f : UInt8} (h2 : f ≤ 0x7E) :
    repRelease (v.feed ([ESC, 0x5B] ++ body)) f =
      if f = 0x62 ∧ repShaped (Stream.Csi.read body) = true then
        some
          (repSeen v v.last (Ref.count ((Stream.Csi.read body).value 0)) (v.colCount * v.rowCount))
      else none := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  have hfeed := feed_body_toVt v body hbody
  rw [repRelease_body (u := v.feed ([ESC, 0x5B] ++ body)) (by rw [hfeed]) f, fold_of_le_7e h2,
    hfeed, show (v.step 0x1B).step 0x5B = v.feed [0x1B, 0x5B] from rfl, keeps_csi_open hg hu,
    repOut_seen]
  dsimp only
  have hv : ({ v with pstate := .ground } : Vt) = v := with_ps hg
  by_cases h62 : f = 0x62
  · subst h62
    cases hr : repShaped (Stream.Csi.read body)
    · simp
    · simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, true_and]
      show some (repSeen ({ v with pstate := .ground } : Vt) v.last _ _) = _
      rw [hv]
      rfl
  · have hne : (f == 0x62) = false := by simpa using h62
    simp [hne, h62]

/-- A control sequence written by its numbers is REP, as its verdict has it, exactly when it has
no private marker and the final byte `b`. -/
theorem csi_verdict_rep {m : Option UInt8} {ps : List Nat} {f : UInt8}
    (ht : (Stream.Token.csi m ps f).Ok) :
    (Stream.Token.csi m ps f).verdict = .repeated ↔ m = none ∧ f = 0x62 := by
  obtain ⟨hm, hl, -, -, -⟩ := ht
  obtain ⟨e1, e2, e3⟩ := read_csi hm hl
  have hsh : repShaped (Stream.Csi.read (m.toList ++ Ref.params ps)) = m.isNone := by
    unfold repShaped
    rw [e1, e2, e3]
    simp
  unfold Stream.Token.verdict
  by_cases ho : (Stream.Token.csi m ps f).owned = true
  · rw [ite_eq_left ho]
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨rfl, rfl⟩
    have hn : (Stream.Token.csi none ps 0x62).owned = false := csiOwned_rep _
    rw [hn] at ho
    cases ho
  · rw [ite_eq_right ho]
    show Stream.csiVerdict (m.toList ++ Ref.params ps) f = .repeated ↔ _
    rw [csiVerdict_repeated, hsh]
    cases m <;> simp

/-! ## Operating system commands -/

theorem byteTold_osc_push (u : Vt) (rev : Bytes) {b : UInt8} (hbel : b ≠ BEL) (hesc : b ≠ ESC)
    (hcan : b ≠ 0x18) (hsub : b ≠ 0x1A) (hlt : rev.length < oscCap) :
    byteTold (.osc rev false) u b = { scan := .osc (b :: rev) false } := by
  have hc : (b == 0x18 || b == 0x1A) = false := by simp [hcan, hsub]
  have he : (b == ESC) = false := by simpa using hesc
  have hb : (b == BEL) = false := by simpa using hbel
  rw [byteTold_of_step u b (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h),
    step_plain u (u.step b) (fun _ h => Scan.noConfusion h) rfl hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, hb, he, hlt, Bool.false_eq_true, ↓reduceIte,
    Option.toList]

theorem told_osc_payload :
    ∀ (p : Bytes) (u : Vt) (rev : Bytes),
      Plain p →
        rev.length + p.length ≤ oscCap →
        (feed u (.osc rev false) p).told = { scan := .osc (p.reverse ++ rev) false }
  | [], _, _, _, _ => rfl
  | b :: bs, u, rev, hp, hcap => by
    obtain ⟨hbel, hesc, hcan, hsub⟩ := hp b List.mem_cons_self
    simp only [List.length_cons] at hcap
    rw [told_cons, byteTold_osc_push u rev hbel hesc hcan hsub (by omega), Told.quiet_append,
      told_osc_payload bs (u.step b) (b :: rev) (fun c hc => hp c (List.mem_cons_of_mem b hc))
        (by
          simp only [List.length_cons]; omega)]
    simp

theorem byteTold_osc_bel (u : Vt) (rev : Bytes) :
    byteTold (.osc rev false) u BEL =
      { scan := .ground, visible := (oscEnd (rev.reverse.drop 2) [BEL]).visible,
        replies := (oscEnd (rev.reverse.drop 2) [BEL]).replies,
        asks := (heardOsc (heldPayload rev)).asks, notice := (heardOsc (heldPayload rev)).notice,
        marks := (markOf (heldPayload rev) true).toList,
        progress := (heardOsc (heldPayload rev)).progress } := by
  have hc : (BEL == 0x18 || BEL == 0x1A) = false := rfl
  rw [byteTold_of_step u BEL (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h),
    step_plain u (u.step BEL) (fun _ h => Scan.noConfusion h) rfl rfl]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, oscEnd_scan]

theorem byteTold_osc_esc (u : Vt) (rev : Bytes) (hlt : rev.length < oscCap) :
    byteTold (.osc rev false) u ESC = { scan := .osc (ESC :: rev) true } := by
  rw [byteTold_of_step u ESC (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h),
    step_plain u (u.step ESC) (fun _ h => Scan.noConfusion h) rfl rfl]
  have hb : (ESC == BEL) = false := rfl
  have hc : (ESC == 0x18 || ESC == 0x1A) = false := rfl
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hb, hc, hlt, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, Option.toList]

theorem byteTold_osc_st (u : Vt) (rev : Bytes) :
    byteTold (.osc rev true) u STFinal =
      { scan := .ground, visible := (oscEnd (heldPayload rev) [ESC, STFinal]).visible,
        replies := (oscEnd (heldPayload rev) [ESC, STFinal]).replies,
        asks := (heardOsc (heldPayload rev)).asks, notice := (heardOsc (heldPayload rev)).notice,
        marks := (markOf (heldPayload rev) true).toList,
        progress := (heardOsc (heldPayload rev)).progress } := by
  have hf : fold STFinal = STFinal := fold_of_lt (by decide)
  rw [byteTold_of_step u STFinal (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h),
    step_folds u (u.step STFinal) (fun _ h => Scan.noConfusion h) rfl rfl
      (by
        rw [hf]; decide),
    hf]
  have hc : (STFinal == 0x18 || STFinal == 0x1A) = false := rfl
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hf, hc, beq_self_eq_true, Bool.or_true,
    Bool.true_or, Bool.false_eq_true, ↓reduceIte, oscEnd_scan]

theorem osc_bytes (p : Bytes) (st : Bool) :
    (Stream.Token.osc p st).bytes =
      [ESC, 0x5D] ++ p ++ (if st then [ESC, STFinal] else [BEL]) := rfl

theorem told_osc_open (v : Vt) (bs : Bytes) :
    (feed v .ground (ESC :: 0x5D :: bs)).told =
      (feed ((v.step ESC).step 0x5D) (.osc [0x5D, ESC] false) bs).told := by
  rw [told_esc_lead, told_cons]
  exact Told.quiet_append _ _

theorem oscEnd_told (p t : Bytes) (w : Vt) (st : Bool)
    (hseq : [ESC, 0x5D] ++ p ++ t = (Stream.Token.osc p st).bytes) (hk : Cut.kept p = p) :
    ({ scan := .ground, visible := (oscEnd p t).visible, replies := (oscEnd p t).replies,
       asks := (heardOsc p).asks, notice := (heardOsc p).notice, marks := (markOf p true).toList,
       progress := (heardOsc p).progress } :
        Told) =
      tokenTold (.osc p st) w (Stream.Token.osc p st).shown := by
  rw [shown_eq]
  unfold tokenTold oscEnd
  simp only [heardOsc, Stream.Token.reply, Stream.Token.asks, Stream.Token.notice,
    Stream.Token.mark, Stream.Token.progress, Stream.Token.owned, Stream.Token.unowned, ← hseq, hk,
    ite_self]
  cases h : (Stream.oscQuery p || Stream.oscAsks p)
  · simp only [Bool.false_eq_true, ↓reduceIte, oscReply_unowned h]
  · simp only [↓reduceIte]

theorem osc_told (v : Vt) (p : Bytes) (st : Bool) (ht : (Stream.Token.osc p st).Ok) :
    (feed v .ground (Stream.Token.osc p st).bytes).told =
      tokenTold (.osc p st) (v.feed (Stream.Token.osc p st).bytes)
        (Stream.Token.osc p st).shown := by
  obtain ⟨hp, hcap⟩ := ht
  have hplain : Plain p := fun b hb => by
    obtain ⟨a, b', c, d⟩ := hp b hb
    exact ⟨a, b', c, d⟩
  obtain ⟨hpay, hpay'⟩ := heldPayload_plain p hplain
  have hk : Cut.kept p = p := by
    have ho : oscCap = 256 := rfl
    have hc : Ref.titleCap = 2042 := rfl
    exact
      Cut.kept_short
        (by
          rw [List.length_drop]; omega)
  have hA :=
    told_osc_payload p ((v.step ESC).step 0x5D) [0x5D, ESC] hplain
      (by
        simp only [List.length_cons, List.length_nil]; omega)
  have hAs :
    (feed ((v.step ESC).step 0x5D) (.osc [0x5D, ESC] false) p).scan =
      .osc (p.reverse ++ [0x5D, ESC]) false :=
    congrArg Told.scan hA
  rw [osc_bytes,
    show
      [ESC, 0x5D] ++ p ++ (if st then [ESC, STFinal] else [BEL]) =
        ESC :: 0x5D :: (p ++ (if st then [ESC, STFinal] else [BEL]))
      from rfl,
    told_osc_open, told_append, hA, hAs, Told.quiet_append]
  cases st with
  | false =>
    rw [ite_eq_right Bool.false_ne_true, told_single, byteTold_osc_bel, hpay]
    have hd : (p.reverse ++ [0x5D, ESC]).reverse.drop 2 = p := by simp
    rw [hd]
    exact oscEnd_told p _ _ false (by simp [osc_bytes]) hk
  | true =>
    rw [ite_eq_left rfl, told_cons,
      byteTold_osc_esc _ _
        (by
          simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil];
          omega),
      Told.quiet_append, told_single, byteTold_osc_st, hpay']
    exact oscEnd_told p _ _ true (by simp [osc_bytes]) hk

/-! ## Strings -/

theorem byteTold_plain {s : Scan} (u : Vt) {b : UInt8} (h : ∀ rev, s ≠ .csi rev)
    (hc : ∀ inner, s ≠ .c1 inner) (hs : s.folds = false) (hb : (b == 0x18 || b == 0x1A) = false) :
    byteTold s u b =
      ⟨(s.stepLow u (u.step b) b).scan, (s.stepLow u (u.step b) b).visible,
        (s.stepLow u (u.step b) b).replies, (s.hears b).asks, (s.hears b).notice, (s.mark b).toList,
        (s.hears b).progress⟩ := by
  have hl : s ≠ .csiLong := by
    rintro rfl
    cases hs
  rw [byteTold_of_step u b h hc hl, step_plain u (u.step b) hc hs hb]

theorem byteTold_fold {s : Scan} (u : Vt) {b : UInt8} (h : ∀ rev, s ≠ .csi rev)
    (hc : ∀ inner, s ≠ .c1 inner) (hl : s ≠ .csiLong) (hs : s.folds = true) (hlo : b < 0x80)
    (hb : (b == 0x18 || b == 0x1A) = false) :
    byteTold s u b =
      ⟨(s.stepLow u (u.step b) b).scan, (s.stepLow u (u.step b) b).visible,
        (s.stepLow u (u.step b) b).replies, (s.hears b).asks, (s.hears b).notice, (s.mark b).toList,
        (s.hears b).progress⟩ := by
  have hf : fold b = b := fold_of_lt (by u8)
  rw [byteTold_of_step u b h hc hl,
    step_folds u (u.step b) hc hs hb
      (by
        rw [hf]; u8),
    hf]

theorem told_append_eq {v : Vt} {s : Scan} {a : Bytes} {x : Told} (h : (feed v s a).told = x)
    (b : Bytes) : (feed v s (a ++ b)).told = x.append (feed (v.feed a) x.scan b).told := by
  have hs : (feed v s a).scan = x.scan := congrArg Told.scan h
  rw [told_append, h, hs]

theorem byteTold_strPass_body (u : Vt) {b : UInt8} (hesc : b ≠ ESC) (hbel : b ≠ BEL)
    (hcan : b ≠ 0x18) (hsub : b ≠ 0x1A) :
    byteTold (.strPass false false) u b = { scan := .strPass false false, visible := [b] } := by
  have hc : (b == 0x18 || b == 0x1A) = false := by simp [hcan, hsub]
  have he : (b == ESC) = false := by simpa using hesc
  have hb : (b == BEL) = false := by simpa using hbel
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, he, hb, Bool.false_eq_true, ↓reduceIte,
    Option.toList]

theorem byteTold_strPass_esc (u : Vt) :
    byteTold (.strPass false false) u ESC = { scan := .strPass true false } := by
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl rfl]
  rfl

theorem byteTold_strPass_st (u : Vt) :
    byteTold (.strPass true false) u STFinal = { scan := .ground, visible := [ESC, STFinal] } := by
  rw [byteTold_fold u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h) rfl (by decide) rfl]
  rfl

theorem byteTold_strDrop_body (u : Vt) (sos : Bool) {b : UInt8} (hesc : b ≠ ESC) (hbel : b ≠ BEL)
    (hcan : b ≠ 0x18) (hsub : b ≠ 0x1A) :
    byteTold (.strDrop sos false false false) u b = { scan := .strDrop sos false false false } := by
  have hc : (b == 0x18 || b == 0x1A) = false := by simp [hcan, hsub]
  have he : (b == ESC) = false := by simpa using hesc
  have hb : (b == BEL) = false := by simpa using hbel
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, he, hb, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, Option.toList]

theorem byteTold_strDrop_esc (u : Vt) (sos : Bool) :
    byteTold (.strDrop sos false false false) u ESC =
      { scan := .strDrop sos true false false } := by
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl rfl]
  have hb : (ESC == BEL) = false := rfl
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hb, beq_self_eq_true, Bool.false_and, ↓reduceIte,
    Option.toList]
  rfl

theorem byteTold_strDrop_st (u : Vt) (sos : Bool) :
    byteTold (.strDrop sos true false false) u STFinal = { scan := .ground } := by
  rw [byteTold_fold u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h) rfl (by decide) rfl]
  rfl

theorem told_strPass_run :
    ∀ (body : Bytes) (u : Vt),
      StrBody body →
        (feed u (.strPass false false) body).told =
          { scan := .strPass false false, visible := body }
  | [], _, _ => rfl
  | b :: bs, u, h => by
    obtain ⟨hesc, hbel, hcan, hsub⟩ := h b List.mem_cons_self
    rw [told_cons, byteTold_strPass_body u hesc hbel hcan hsub]
    dsimp only
    rw [told_strPass_run bs (u.step b) fun c hc => h c (List.mem_cons_of_mem b hc)]
    rfl

theorem told_strDrop_run (sos : Bool) :
    ∀ (body : Bytes) (u : Vt),
      StrBody body →
        (feed u (.strDrop sos false false false) body).told =
          { scan := .strDrop sos false false false }
  | [], _, _ => rfl
  | b :: bs, u, h => by
    obtain ⟨hesc, hbel, hcan, hsub⟩ := h b List.mem_cons_self
    rw [told_cons, byteTold_strDrop_body u sos hesc hbel hcan hsub, Told.quiet_append]
    exact told_strDrop_run sos bs (u.step b) fun c hc => h c (List.mem_cons_of_mem b hc)

theorem told_strPass_end (u : Vt) (body : Bytes) (h : StrBody body) :
    (feed u (.strPass false false) (body ++ [ESC, STFinal])).told =
      { scan := .ground, visible := body ++ [ESC, STFinal] } := by
  rw [told_append_eq (told_strPass_run body u h)]
  dsimp only
  rw [told_cons, byteTold_strPass_esc]
  dsimp only
  rw [told_single, byteTold_strPass_st]
  rfl

theorem told_strDrop_end (u : Vt) (sos : Bool) (body : Bytes) (h : StrBody body) :
    (feed u (.strDrop sos false false false) (body ++ [ESC, STFinal])).told =
      { scan := .ground } := by
  rw [told_append_eq (told_strDrop_run sos body u h), Told.quiet_append]
  dsimp only
  rw [told_cons, byteTold_strDrop_esc, Told.quiet_append]
  dsimp only
  rw [told_single, byteTold_strDrop_st]

/-! ### A DCS's head -/

theorem takeWhile_stop {p : UInt8 → Bool} {b : UInt8} (hb : p b = false) (r : Bytes) :
    ∀ xs : Bytes, (xs ++ b :: r).takeWhile p = xs.takeWhile p
  | [] => by simp [hb]
  | x :: xs => by simp only [List.cons_append, List.takeWhile_cons, takeWhile_stop hb r xs]

theorem dcsHead_split (h : Bytes) {b : UInt8} (hb1 : (0x30 ≤ b && b ≤ 0x3F) = false)
    (hb2 : (0x20 ≤ b && b ≤ 0x2F) = false) (rest : Bytes) :
    Stream.dcsHead (h ++ b :: rest) = Stream.dcsHead (h ++ [b]) := by
  simp only [Stream.dcsHead]
  rw [takeWhile_stop (p := fun b => 0x30 ≤ b && b ≤ 0x3F) hb1 rest h,
    takeWhile_stop (p := fun b => 0x30 ≤ b && b ≤ 0x3F) hb1 [] h]
  have hP : (h.takeWhile fun b => 0x30 ≤ b && b ≤ 0x3F).length ≤ h.length :=
    (List.takeWhile_prefix _).length_le
  rw [List.drop_append_of_le_length hP, List.drop_append_of_le_length hP,
    takeWhile_stop (p := fun b => 0x20 ≤ b && b ≤ 0x2F) hb2 rest,
    takeWhile_stop (p := fun b => 0x20 ≤ b && b ≤ 0x2F) hb2 []]
  have hI :
    ((h.drop (h.takeWhile fun b => 0x30 ≤ b && b ≤ 0x3F).length).takeWhile fun b =>
          0x20 ≤ b && b ≤ 0x2F).length ≤
      (h.drop (h.takeWhile fun b => 0x30 ≤ b && b ≤ 0x3F).length).length :=
    (List.takeWhile_prefix _).length_le
  rw [List.length_drop] at hI
  rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  cases h.drop _ <;> rfl

theorem dcsHead_none_run {h : Bytes} (hh : ∀ x ∈ h, 0x20 ≤ x ∧ x ≤ 0x3F) :
    Stream.dcsHead h = none := by
  simp only [Stream.dcsHead]
  split
  · next f r
      e =>
      have hm : f ∈ h :=
        List.mem_of_mem_drop
          (by
            rw [e]; exact List.mem_cons_self)
      obtain ⟨l, -⟩ := hh f hm
      rw [ite_eq_right]
      rintro ⟨hl, -⟩
      have := (hh f hm).2
      u8
  · rfl

theorem dcsHead_none_of {h : Bytes} (hh : ∀ x ∈ h, 0x20 ≤ x ∧ x ≤ 0x3F) {b : UInt8}
    (hb : b < 0x20 ∨ 0x3F < b) (hn : ¬(0x40 ≤ b ∧ b ≤ 0x7E) ∨ csiCap < 2 + h.length) :
    Stream.dcsHead (h ++ [b]) = none := by
  simp only [Stream.dcsHead]
  have hb1 : (0x30 ≤ b && b ≤ 0x3F) = false := by u8
  have hb2 : (0x20 ≤ b && b ≤ 0x2F) = false := by u8
  rw [takeWhile_stop (p := fun b => 0x30 ≤ b && b ≤ 0x3F) hb1 [] h]
  have hP : (h.takeWhile fun b => 0x30 ≤ b && b ≤ 0x3F).length ≤ h.length :=
    (List.takeWhile_prefix _).length_le
  rw [List.drop_append_of_le_length hP, takeWhile_stop (p := fun b => 0x20 ≤ b && b ≤ 0x2F) hb2 []]
  have hI :
    ((h.drop (h.takeWhile fun b => 0x30 ≤ b && b ≤ 0x3F).length).takeWhile fun b =>
          0x20 ≤ b && b ≤ 0x2F).length ≤
      (h.drop (h.takeWhile fun b => 0x30 ≤ b && b ≤ 0x3F).length).length :=
    (List.takeWhile_prefix _).length_le
  rw [List.length_drop] at hI
  rw [List.drop_append_of_le_length (by omega)]
  cases e :
    h.drop
      ((h.takeWhile fun b => 0x30 ≤ b && b ≤ 0x3F).length +
        ((h.drop (h.takeWhile fun b => 0x30 ≤ b && b ≤ 0x3F).length).takeWhile fun b =>
            0x20 ≤ b && b ≤ 0x2F).length) with
  | nil =>
    have hlen := List.drop_eq_nil_iff.mp e
    simp only [List.nil_append]
    rw [ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    rcases hn with hn | hn
    · exact hn ⟨h1, h2⟩
    · omega
  | cons f
    r =>
    have hm : f ∈ h :=
      List.mem_of_mem_drop
        (by
          rw [e]; exact List.mem_cons_self)
    simp only [List.cons_append]
    rw [ite_eq_right]
    rintro ⟨hl, -⟩
    have := (hh f hm).2
    u8

theorem strVerdict_none {d : Bytes} (h : Stream.dcsHead d = none) :
    Stream.strVerdict 0x50 d = .withheld := by simp only [Stream.strVerdict, h, ↓reduceIte]

theorem str_shown (d : Bytes) :
    (Stream.Token.str 0x50 d).shown =
      if (Stream.Token.str 0x50 d).owned then []
      else if (Stream.strVerdict 0x50 d).written then (Stream.Token.str 0x50 d).bytes else [] := by
  rw [shown_eq]
  split
  · rfl
  · show release (Stream.strVerdict 0x50 d) _ = _
    unfold release
    split
    · next bs e =>
        exfalso
        unfold Stream.strVerdict at e
        simp only [↓reduceIte] at e
        split at e
        · split at e <;> exact Stream.Verdict.noConfusion e
        · exact Stream.Verdict.noConfusion e
    · rfl

theorem str_quiet_two {x y : UInt8} {rest : Bytes} (hy : y ≠ 0x71) (hxy : ¬(x = 0x2B ∧ y = 0x51)) :
    (Stream.Token.str 0x50 (x :: y :: rest)).owned = false ∧
      ∀ s, (Stream.Token.str 0x50 (x :: y :: rest)).reply versionNumber s = [] := by
  constructor
  · unfold Stream.Token.owned
    split <;> simp_all
  · intro s
    unfold Stream.Token.reply
    split <;> simp_all

theorem str_quiet_first {x : UInt8} {rest : Bytes} (hx : x ≠ 0x2B ∧ x ≠ 0x24) :
    (Stream.Token.str 0x50 (x :: rest)).owned = false ∧
      ∀ s, (Stream.Token.str 0x50 (x :: rest)).reply versionNumber s = [] := by
  constructor
  · unfold Stream.Token.owned
    split <;> simp_all
  · intro s
    unfold Stream.Token.reply
    split <;> simp_all

theorem str_quiet_run {a rest : Bytes} (ha : ∀ x ∈ a, 0x20 ≤ x ∧ x ≤ 0x3F) (hl : 2 ≤ a.length) :
    (Stream.Token.str 0x50 (a ++ rest)).owned = false ∧
      ∀ s, (Stream.Token.str 0x50 (a ++ rest)).reply versionNumber s = [] := by
  match a, ha, hl with
  | x :: y :: a', ha,
    _ =>
    have hy := ha y (List.mem_cons_of_mem _ List.mem_cons_self)
    exact
      str_quiet_two (rest := a' ++ rest)
        (by
          intro e; subst e; exact absurd hy (by decide))
        (by
          rintro ⟨-, rfl⟩; exact absurd hy (by decide))

theorem str_quiet_nil :
    (Stream.Token.str 0x50 []).owned = false ∧
      ∀ s, (Stream.Token.str 0x50 []).reply versionNumber s = [] := ⟨rfl, fun _ => rfl⟩

theorem str_quiet_one (x : UInt8) :
    (Stream.Token.str 0x50 [x]).owned = false ∧
      ∀ s, (Stream.Token.str 0x50 [x]).reply versionNumber s = [] := by
  constructor
  · unfold Stream.Token.owned
    split <;> simp_all
  · intro s
    unfold Stream.Token.reply
    split <;> simp_all

/-! ### A DCS, byte by byte -/

theorem dcsHeadEnd_replies (rev : Bytes) (f : UInt8) : (dcsHeadEnd rev f).replies = [] := by
  dsimp only [dcsHeadEnd]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem byteTold_dcsHead_final (u : Vt) (rev : Bytes) {b : UInt8} (h1 : 0x40 ≤ b) (h2 : b ≤ 0x7E) :
    byteTold (.dcsHead rev) u b =
      { scan := (dcsHeadEnd rev b).scan, visible := (dcsHeadEnd rev b).visible } := by
  have hc : (b == 0x18 || b == 0x1A) = false := not_cancel_of_ge (UInt8.le_trans (by decide) h1)
  have hb : (b == BEL) = false := by u8
  have hf : (0x40 ≤ b && b ≤ 0x7E) = true := by u8
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, hf, hb, Bool.false_eq_true, ↓reduceIte,
    Option.toList, dcsHeadEnd_replies]

theorem byteTold_dcsHead_body (u : Vt) (rev : Bytes) {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x3F) :
    byteTold (.dcsHead rev) u b =
      if rev.length < csiCap then { scan := .dcsHead (b :: rev) }
      else { scan := .strDrop false false false false } := by
  have hc : (b == 0x18 || b == 0x1A) = false := not_cancel_of_ge h1
  have hb : (b == BEL) = false := by u8
  have hf : (0x40 ≤ b && b ≤ 0x7E) = false := by u8
  have hp : (0x20 ≤ b && b ≤ 0x3F) = true := by u8
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, hf, hp, hb, Bool.false_eq_true, ↓reduceIte,
    Option.toList]
  split <;> rfl

theorem byteTold_dcsHead_other (u : Vt) (rev : Bytes) {b : UInt8} (hesc : b ≠ ESC) (hbel : b ≠ BEL)
    (hcan : b ≠ 0x18) (hsub : b ≠ 0x1A) (hn : b < 0x20 ∨ 0x7E < b) :
    byteTold (.dcsHead rev) u b = { scan := .strDrop false false false false } := by
  have hc : (b == 0x18 || b == 0x1A) = false := by simp [hcan, hsub]
  have he : (b == ESC) = false := by simpa using hesc
  have hb : (b == BEL) = false := by simpa using hbel
  have hf : (0x40 ≤ b && b ≤ 0x7E) = false := by u8
  have hp : (0x20 ≤ b && b ≤ 0x3F) = false := by u8
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, hf, hp, he, hb, Bool.false_eq_true,
    ↓reduceIte, Option.toList]

theorem byteTold_dcsHead_esc (u : Vt) (rev : Bytes) :
    byteTold (.dcsHead rev) u ESC = { scan := .strDrop false true false false } := by
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl rfl]
  rfl

theorem byteTold_dcs_body (u : Vt) (k : UInt8) (rev : Bytes) {b : UInt8} (hesc : b ≠ ESC)
    (hbel : b ≠ BEL) (hcan : b ≠ 0x18) (hsub : b ≠ 0x1A) :
    byteTold (.dcs k rev false) u b =
      if rev.length + 5 ≤ dcsCap then { scan := .dcs k (b :: rev) false }
      else { scan := .strDrop false false false false } := by
  have hc : (b == 0x18 || b == 0x1A) = false := by simp [hcan, hsub]
  have he : (b == ESC) = false := by simpa using hesc
  have hb : (b == BEL) = false := by simpa using hbel
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, he, hb, Bool.false_eq_true, ↓reduceIte,
    Option.toList]
  split <;> rfl

theorem byteTold_dcs_esc (u : Vt) (k : UInt8) (rev : Bytes) :
    byteTold (.dcs k rev false) u ESC =
      if rev.length + 5 ≤ dcsCap then { scan := .dcs k rev true }
      else { scan := .strDrop false true false false } := by
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl rfl]
  have hc : (ESC == 0x18 || ESC == 0x1A) = false := rfl
  have hb : (ESC == BEL) = false := rfl
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, hb, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, Option.toList]
  split <;> rfl

theorem byteTold_dcs_st (u : Vt) (k : UInt8) (rev : Bytes) :
    byteTold (.dcs k rev true) u STFinal =
      { scan := .ground, replies := Stream.dcsReply k rev.reverse } := by
  rw [byteTold_fold u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h) rfl (by decide) rfl]
  rfl

theorem told_dcs (k : UInt8) :
    ∀ (p : Bytes) (u : Vt) (rev : Bytes),
      StrBody p →
        (feed u (.dcs k rev false) (p ++ [ESC, STFinal])).told =
          if rev.length + p.length + 5 ≤ dcsCap then
            { scan := .ground, replies := Stream.dcsReply k (rev.reverse ++ p) }
          else { scan := .ground }
  | [], u, rev, _ => by
    rw [List.nil_append, told_cons, byteTold_dcs_esc]
    by_cases hfit : rev.length + 5 ≤ dcsCap
    · rw [ite_eq_left hfit, Told.quiet_append, told_single, byteTold_dcs_st,
        ite_eq_left (by simpa using hfit), List.append_nil]
    · rw [ite_eq_right hfit, Told.quiet_append, told_single, byteTold_strDrop_st,
        ite_eq_right (by simpa using hfit)]
  | b :: p, u, rev, h => by
    obtain ⟨hesc, hbel, hcan, hsub⟩ := h b List.mem_cons_self
    have hp : StrBody p := fun c hc => h c (List.mem_cons_of_mem b hc)
    rw [List.cons_append, told_cons, byteTold_dcs_body u k rev hesc hbel hcan hsub]
    by_cases hfit : rev.length + 5 ≤ dcsCap
    · rw [ite_eq_left hfit, Told.quiet_append, told_dcs k p (u.step b) (b :: rev) hp]
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have e :
        rev.length + 1 + p.length + 5 ≤ dcsCap ↔ rev.length + (p.length + 1) + 5 ≤ dcsCap := by
        omega
      by_cases h' : rev.length + (p.length + 1) + 5 ≤ dcsCap
      · rw [ite_eq_left (e.mpr h'), ite_eq_left h']
      · rw [ite_eq_right (fun x => h' (e.mp x)), ite_eq_right h']
    · rw [ite_eq_right hfit, Told.quiet_append, told_strDrop_end _ false p hp,
        ite_eq_right
          (by
            simp only [List.length_cons]; omega)]

theorem dcsHeadEnd_req {k : UInt8} (hk : k = 0x2B ∨ k = 0x24) :
    dcsHeadEnd ([k].reverse ++ [0x50, ESC]) 0x71 = { scan := .dcs k [] false } := by
  rcases hk with rfl | rfl <;> rfl

theorem dcsHeadEnd_res :
    dcsHeadEnd ([0x2B].reverse ++ [0x50, ESC]) 0x51 = { scan := .strDrop false false false false } :=
  rfl

theorem dcsHeadEnd_other (h : Bytes) (b : UInt8)
    (hreq : ¬(b = 0x71 ∧ (h = [0x2B] ∨ h = [0x24]))) (hres : ¬(b = 0x51 ∧ h = [0x2B])) :
    dcsHeadEnd (h.reverse ++ [0x50, ESC]) b =
      if (Stream.strVerdict 0x50 (h ++ [b])).written then
        { scan := .strPass false false, visible := [ESC, 0x50] ++ h ++ [b] }
      else { scan := .strDrop false false false false } := by
  unfold dcsHeadEnd
  have hd : (h.reverse ++ [0x50, ESC]).reverse.drop 2 = h := by simp
  simp only [hd]
  have e1 : (b == 0x71 && (h == [0x2B] || h == [0x24])) = false := by
    simpa [beq_iff_eq] using hreq
  have e2 : (b == 0x51 && h == [0x2B]) = false := by
    simpa [beq_iff_eq] using hres
  rw [e1, e2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · simp
  · rfl

/-! ### A string token -/

theorem str_quiet_all {D : Bytes} (hD : ∀ x ∈ D, 0x20 ≤ x ∧ x ≤ 0x3F) :
    (Stream.Token.str 0x50 D).owned = false ∧
      ∀ s, (Stream.Token.str 0x50 D).reply versionNumber s = [] := by
  match D, hD with
  | [], _ => exact str_quiet_nil
  | [x], _ => exact str_quiet_one x
  | x :: y :: D', hD =>
    exact str_quiet_run (a := [x, y]) (rest := D') (fun z hz => hD z (List.mem_append_left D' hz))
      (by simp)

theorem str_quiet_head {h : Bytes} (hh : ∀ x ∈ h, 0x20 ≤ x ∧ x ≤ 0x3F) {b : UInt8}
    (hb : b < 0x20 ∨ 0x3F < b) (hreq : ¬(b = 0x71 ∧ (h = [0x2B] ∨ h = [0x24])))
    (hres : ¬(b = 0x51 ∧ h = [0x2B])) (rest : Bytes) :
    (Stream.Token.str 0x50 (h ++ b :: rest)).owned = false ∧
      ∀ s, (Stream.Token.str 0x50 (h ++ b :: rest)).reply versionNumber s = [] := by
  match h, hh, hreq, hres with
  | [], _, _, _ => exact str_quiet_first ⟨by intro e; subst e; u8, by intro e; subst e; u8⟩
  | [x], _, hreq, hres =>
    by_cases hq : b = 0x71
    · subst hq
      exact str_quiet_first ⟨fun e => hreq ⟨rfl, .inl (by rw [e])⟩,
        fun e => hreq ⟨rfl, .inr (by rw [e])⟩⟩
    · exact str_quiet_two hq fun ⟨hx, hb'⟩ => hres ⟨hb', by rw [hx]⟩
  | x :: y :: h', hh, _, _ =>
    exact str_quiet_run (a := [x, y]) (rest := h' ++ b :: rest)
      (fun z hz => hh z (List.mem_append_left _ hz)) (by simp)

theorem run_split : ∀ d : Bytes,
    ∃ r y, d = r ++ y ∧ (∀ x ∈ r, 0x20 ≤ x ∧ x ≤ 0x3F) ∧
      (y = [] ∨ ∃ c y', y = c :: y' ∧ (c < 0x20 ∨ 0x3F < c))
  | [] => ⟨[], [], rfl, by simp, .inl rfl⟩
  | x :: d => by
    by_cases hx : 0x20 ≤ x ∧ x ≤ 0x3F
    · obtain ⟨r, y, e, hr, hy⟩ := run_split d
      refine ⟨x :: r, y, by rw [e]; rfl, ?_, hy⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact hr z hz
    · exact ⟨[], x :: d, rfl, by simp, .inr ⟨x, d, rfl, by u8⟩⟩

theorem dcsHead_none_long {H : Bytes} (hH : ∀ x ∈ H, 0x20 ≤ x ∧ x ≤ 0x3F)
    (hl : csiCap < 2 + H.length) (d : Bytes) : Stream.dcsHead (H ++ d) = none := by
  obtain ⟨r, y, rfl, hr, hy⟩ := run_split d
  have hHr : ∀ x ∈ H ++ r, 0x20 ≤ x ∧ x ≤ 0x3F := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hH x hx
    · exact hr x hx
  rcases hy with rfl | ⟨c, y', rfl, hc⟩
  · rw [List.append_nil]
    exact dcsHead_none_run hHr
  · have hc1 : (0x30 ≤ c && c ≤ 0x3F) = false := by u8
    have hc2 : (0x20 ≤ c && c ≤ 0x2F) = false := by u8
    rw [← List.append_assoc, dcsHead_split _ hc1 hc2]
    exact dcsHead_none_of hHr hc (.inr (by simp only [List.length_append]; omega))

theorem told_dcsHead : ∀ (d h : Bytes) (u : Vt), StrBody d → (∀ b ∈ h, 0x20 ≤ b ∧ b ≤ 0x3F) →
    2 + h.length ≤ csiCap → ∀ s : Stream.Seen,
      (feed u (.dcsHead (h.reverse ++ [0x50, ESC])) (d ++ [ESC, STFinal])).told =
        { scan := .ground, visible := (Stream.Token.str 0x50 (h ++ d)).shown,
          replies := (Stream.Token.str 0x50 (h ++ d)).reply versionNumber s }
  | [], h, u, _, hh, _, s => by
    rw [List.nil_append, told_cons, byteTold_dcsHead_esc, Told.quiet_append]
    dsimp only
    rw [told_single, byteTold_strDrop_st, List.append_nil]
    obtain ⟨ho, hr⟩ := str_quiet_all hh
    rw [str_shown, ho, hr s, strVerdict_none (dcsHead_none_run hh)]
    rfl
  | b :: d', h, u, hd, hh, hcap, s => by
    obtain ⟨hesc, hbel, hcan, hsub⟩ := hd b List.mem_cons_self
    have hd' : StrBody d' := fun c hc => hd c (List.mem_cons_of_mem b hc)
    rw [List.cons_append, told_cons]
    by_cases hf : 0x40 ≤ b ∧ b ≤ 0x7E
    · obtain ⟨hf1, hf2⟩ := hf
      rw [byteTold_dcsHead_final _ _ hf1 hf2]
      have hnh : (0x30 ≤ b && b ≤ 0x3F) = false := by u8
      have hni : (0x20 ≤ b && b ≤ 0x2F) = false := by u8
      have hverdict :
          Stream.strVerdict 0x50 (h ++ b :: d') = Stream.strVerdict 0x50 (h ++ [b]) := by
        simp only [Stream.strVerdict, dcsHead_split h hnh hni d', ↓reduceIte]
      by_cases hreq : b = 0x71 ∧ (h = [0x2B] ∨ h = [0x24])
      · obtain ⟨rfl, hk⟩ := hreq
        have hkk : ∃ k, h = [k] ∧ (k = 0x2B ∨ k = 0x24) := by
          rcases hk with rfl | rfl
          · exact ⟨_, rfl, .inl rfl⟩
          · exact ⟨_, rfl, .inr rfl⟩
        obtain ⟨k, rfl, hk'⟩ := hkk
        rw [dcsHeadEnd_req hk']
        dsimp only
        rw [Told.quiet_append, told_dcs k d' _ [] hd']
        have hv : Stream.strVerdict 0x50 (k :: 0x71 :: d') = .withheld := by
          rcases hk' with rfl | rfl <;> simp [Stream.strVerdict, Stream.dcsHead]
        rw [str_shown]
        simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append,
          List.singleton_append]
        rw [hv]
        by_cases hfit : d'.length + 5 ≤ dcsCap
        · have ho : (Stream.Token.str 0x50 (k :: 0x71 :: d')).owned = true := by
            rcases hk' with rfl | rfl <;> simp [Stream.Token.owned, hfit]
          have hr : (Stream.Token.str 0x50 (k :: 0x71 :: d')).reply versionNumber s =
              Stream.dcsReply k d' := by
            rcases hk' with rfl | rfl <;> simp [Stream.Token.reply, hfit]
          rw [ite_eq_left hfit, ho, hr]
          rfl
        · have ho : (Stream.Token.str 0x50 (k :: 0x71 :: d')).owned = false := by
            rcases hk' with rfl | rfl <;> simp [Stream.Token.owned, hfit]
          have hr : (Stream.Token.str 0x50 (k :: 0x71 :: d')).reply versionNumber s = [] := by
            rcases hk' with rfl | rfl <;> simp [Stream.Token.reply, hfit]
          rw [ite_eq_right hfit, ho, hr]
          rfl
      · by_cases hres : b = 0x51 ∧ h = [0x2B]
        · obtain ⟨rfl, rfl⟩ := hres
          rw [dcsHeadEnd_res, Told.quiet_append]
          dsimp only
          rw [told_strDrop_end _ false d' hd', str_shown]
          rfl
        · rw [dcsHeadEnd_other h b hreq hres]
          obtain ⟨ho, hr⟩ := str_quiet_head hh (.inr (UInt8.lt_of_lt_of_le (by decide) hf1)) hreq
            hres d'
          rw [str_shown, ho, hr s, hverdict]
          by_cases hw : (Stream.strVerdict 0x50 (h ++ [b])).written = true
          · rw [ite_eq_left hw, ite_eq_right Bool.false_ne_true, ite_eq_left hw]
            dsimp only
            rw [told_strPass_end _ d' hd']
            simp only [Told.append, List.append_nil, Bool.or_false, Option.or_none,
              Stream.Token.bytes, ESC, List.append_assoc, List.cons_append, List.nil_append]
          · rw [ite_eq_right hw, ite_eq_right Bool.false_ne_true, ite_eq_right hw,
              Told.quiet_append]
            dsimp only
            rw [told_strDrop_end _ false d' hd']
    · by_cases hb : 0x20 ≤ b ∧ b ≤ 0x3F
      · obtain ⟨hb1, hb2⟩ := hb
        rw [byteTold_dcsHead_body _ _ hb1 hb2]
        have hlen : (h.reverse ++ [0x50, ESC]).length = h.length + 2 := by simp
        by_cases hlt : 2 + h.length < csiCap
        · rw [ite_eq_left (by rw [hlen]; omega), Told.quiet_append]
          dsimp only
          have hrev : b :: (h.reverse ++ [0x50, ESC]) = (h ++ [b]).reverse ++ [0x50, ESC] := by
            simp
          rw [hrev, told_dcsHead d' (h ++ [b]) _ hd' (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · exact hh x hx
              · rw [List.mem_singleton.mp hx]; exact ⟨hb1, hb2⟩)
            (by simp only [List.length_append, List.length_singleton]; omega) s,
            List.append_assoc, List.singleton_append]
        · rw [ite_eq_right (by rw [hlen]; omega), Told.quiet_append]
          dsimp only
          rw [told_strDrop_end _ false d' hd']
          have hH : ∀ x ∈ h ++ [b], 0x20 ≤ x ∧ x ≤ 0x3F := fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact hh x hx
            · rw [List.mem_singleton.mp hx]; exact ⟨hb1, hb2⟩
          have hlong : csiCap < 2 + (h ++ [b]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          have hD : h ++ b :: d' = (h ++ [b]) ++ d' := by simp
          obtain ⟨ho, hr⟩ := str_quiet_run (rest := d') hH (by
            simp only [List.length_append, List.length_singleton]
            have : 0 < h.length := by simp only [csiCap] at hlt; omega
            omega)
          rw [str_shown, hD, ho, hr s, strVerdict_none (dcsHead_none_long hH hlong d')]
          rfl
      · have hn : b < 0x20 ∨ 0x7E < b := by u8
        rw [byteTold_dcsHead_other _ _ hesc hbel hcan hsub hn, Told.quiet_append]
        dsimp only
        rw [told_strDrop_end _ false d' hd']
        have hnh : (0x30 ≤ b && b ≤ 0x3F) = false := by u8
        have hni : (0x20 ≤ b && b ≤ 0x2F) = false := by u8
        obtain ⟨ho, hr⟩ := str_quiet_head (b := b) hh (by u8) (fun ⟨e, _⟩ => by subst e; u8)
          (fun ⟨e, _⟩ => by subst e; u8) d'
        rw [str_shown, ho, hr s, strVerdict_none (by
          rw [dcsHead_split h hnh hni d']
          exact dcsHead_none_of hh (by u8) (.inl fun ⟨h1, h2⟩ => by u8))]
        rfl

theorem str_quiet_intro {i : UInt8} (hi : i ≠ 0x50) (d : Bytes) :
    (Stream.Token.str i d).owned = false ∧
      ∀ s, (Stream.Token.str i d).reply versionNumber s = [] := by
  constructor
  · unfold Stream.Token.owned
    split <;> simp_all
  · intro s
    unfold Stream.Token.reply
    split <;> simp_all

theorem byteTold_apc_g (u : Vt) :
    byteTold .apcIntro u 0x47 = { scan := .strPass false false, visible := [ESC, 0x5F, 0x47] } := by
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl rfl]
  rfl

theorem byteTold_apc_esc (u : Vt) :
    byteTold .apcIntro u ESC = { scan := .strDrop false true false false } := by
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl rfl]
  rfl

theorem byteTold_apc_other (u : Vt) {b : UInt8} (hesc : b ≠ ESC) (hbel : b ≠ BEL)
    (hcan : b ≠ 0x18) (hsub : b ≠ 0x1A) (hg : b ≠ 0x47) :
    byteTold .apcIntro u b = { scan := .strDrop false false false false } := by
  have hc : (b == 0x18 || b == 0x1A) = false := by simp [hcan, hsub]
  have he : (b == ESC) = false := by simpa using hesc
  have hb : (b == BEL) = false := by simpa using hbel
  have hG : (b == 0x47) = false := by simpa using hg
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, hc, he, hb, hG, Bool.false_eq_true, ↓reduceIte,
    Option.toList]

theorem str_bytes (i : UInt8) (d : Bytes) :
    (Stream.Token.str i d).bytes = ESC :: i :: (d ++ [ESC, STFinal]) := rfl

theorem tokenTold_str (i : UInt8) (d : Bytes) (w : Vt) (sh : Bytes) :
    tokenTold (.str i d) w sh =
      { scan := .ground, visible := sh,
        replies := (Stream.Token.str i d).reply versionNumber (seen w) } := rfl

theorem str_told (v : Vt) (i : UInt8) (d : Bytes) (ht : (Stream.Token.str i d).Ok) :
    (feed v .ground (Stream.Token.str i d).bytes).told =
      tokenTold (.str i d) (v.feed (Stream.Token.str i d).bytes) (Stream.Token.str i d).shown := by
  obtain ⟨hi, hd⟩ := ht
  have hd' : StrBody d := fun b hb =>
    let ⟨h1, h2, h3, h4⟩ := hd b hb
    ⟨h2, h1, h3, h4⟩
  rw [tokenTold_str, str_bytes, told_esc_lead, told_cons]
  rcases hi with rfl | rfl | rfl | rfl
  · rw [show byteTold .esc (v.step ESC) 0x50 = { scan := .dcsHead ([].reverse ++ [0x50, ESC]) } by
      rw [byteTold_esc _ (by decide) rfl]; rfl, Told.quiet_append]
    dsimp only
    rw [told_dcsHead d [] _ hd' (by simp) (by simp [csiCap]), List.nil_append]
  · rw [show byteTold .esc (v.step ESC) 0x58 = { scan := .strDrop true false false false } by
      rw [byteTold_esc _ (by decide) rfl]; rfl, Told.quiet_append]
    dsimp only
    obtain ⟨ho, hr⟩ := str_quiet_intro (i := 0x58) (by decide) d
    rw [told_strDrop_end _ true d hd', shown_eq, ho, hr]
    simp [Stream.Token.unowned, Stream.strVerdict, release, Stream.Verdict.written]
  · rw [show byteTold .esc (v.step ESC) 0x5E = { scan := .strDrop false false false false } by
      rw [byteTold_esc _ (by decide) rfl]; rfl, Told.quiet_append]
    dsimp only
    obtain ⟨ho, hr⟩ := str_quiet_intro (i := 0x5E) (by decide) d
    rw [told_strDrop_end _ false d hd', shown_eq, ho, hr]
    simp [Stream.Token.unowned, Stream.strVerdict, release, Stream.Verdict.written]
  · rw [show byteTold .esc (v.step ESC) 0x5F = { scan := .apcIntro } by
      rw [byteTold_esc _ (by decide) rfl]; rfl, Told.quiet_append]
    dsimp only
    obtain ⟨ho, hr⟩ := str_quiet_intro (i := 0x5F) (by decide) d
    rw [shown_eq, ho, hr]
    cases d with
    | nil =>
      rw [List.nil_append, told_cons, byteTold_apc_esc, Told.quiet_append]
      dsimp only
      rw [told_single, byteTold_strDrop_st]
      simp [Stream.Token.unowned, Stream.strVerdict, release, Stream.Verdict.written]
    | cons x d'' =>
      obtain ⟨hesc, hbel, hcan, hsub⟩ := hd' x List.mem_cons_self
      have hd2 : StrBody d'' := fun c hc => hd' c (List.mem_cons_of_mem x hc)
      rw [List.cons_append, told_cons]
      by_cases hg : x = 0x47
      · subst hg
        rw [byteTold_apc_g]
        dsimp only
        rw [told_strPass_end _ d'' hd2]
        simp [Told.append, Stream.Token.unowned, Stream.strVerdict, release,
          Stream.Verdict.written, Stream.Token.bytes, ESC, STFinal]
      · rw [byteTold_apc_other _ hesc hbel hcan hsub hg, Told.quiet_append]
        dsimp only
        rw [told_strDrop_end _ false d'' hd2]
        simp [Stream.Token.unowned, Stream.strVerdict, release, Stream.Verdict.written, hg]

/-! ## What a token shows its clients -/

/-- A token is REP, as its verdict has it, only as one the terminal does not own. -/
theorem verdict_ne {t : Stream.Token} (h : t.unowned ≠ .repeated) : t.verdict ≠ .repeated := by
  unfold Stream.Token.verdict
  split
  · exact fun h' => Stream.Verdict.noConfusion h'
  · exact h

theorem control_ne_rep (b : UInt8) : Stream.controlVerdict b ≠ .repeated := by
  intro h
  unfold Stream.controlVerdict at h
  split at h <;> cases h

theorem esc_ne_rep (f : UInt8) : Stream.escVerdict f ≠ .repeated := by
  intro h
  unfold Stream.escVerdict at h
  split at h <;> cases h

theorem escSeq_ne_rep (is : Bytes) (f : UInt8) : Stream.escSeqVerdict is f ≠ .repeated := by
  intro h
  unfold Stream.escSeqVerdict at h
  split at h <;> cases h

theorem char_ne_rep (c : Char) : Stream.charVerdict c ≠ .repeated := by
  intro h
  unfold Stream.charVerdict at h
  repeat' split at h
  all_goals cases h

theorem osc_ne_rep (p : Bytes) : Stream.oscVerdict p ≠ .repeated := by
  intro h
  unfold Stream.oscVerdict Stream.titleVerdict Stream.itermVerdict at h
  repeat' split at h
  all_goals cases h

theorem str_ne_rep (i : UInt8) (d : Bytes) : Stream.strVerdict i d ≠ .repeated := by
  intro h
  unfold Stream.strVerdict at h
  repeat' split at h
  all_goals cases h

/-- A token is restated, as its verdict has it, only as one the terminal does not own. -/
theorem verdict_ne_restates {t : Stream.Token} {r : Stream.Restate}
    (h : t.unowned ≠ .restates r) : t.verdict ≠ .restates r := by
  unfold Stream.Token.verdict
  split
  · exact fun h' => Stream.Verdict.noConfusion h'
  · exact h

/-- A token restated, as its verdict has it, is restated as one the terminal does not own. -/
theorem unowned_restates {t : Stream.Token} {r : Stream.Restate} (h : t.verdict = .restates r) :
    t.unowned = .restates r := by
  unfold Stream.Token.verdict at h
  split at h
  · cases h
  · exact h

theorem control_ne_restates (b : UInt8) (r : Stream.Restate) :
    Stream.controlVerdict b ≠ .restates r := by
  intro h
  unfold Stream.controlVerdict at h
  split at h <;> cases h

theorem esc_ne_restates (f : UInt8) (r : Stream.Restate) : Stream.escVerdict f ≠ .restates r := by
  intro h
  unfold Stream.escVerdict at h
  split at h <;> cases h

theorem escSeq_ne_restates (is : Bytes) (f : UInt8) (r : Stream.Restate) :
    Stream.escSeqVerdict is f ≠ .restates r := by
  intro h
  unfold Stream.escSeqVerdict at h
  split at h <;> cases h

theorem char_ne_restates (c : Char) (r : Stream.Restate) : Stream.charVerdict c ≠ .restates r := by
  intro h
  unfold Stream.charVerdict at h
  repeat' split at h
  all_goals cases h

theorem osc_ne_restates (p : Bytes) (r : Stream.Restate) : Stream.oscVerdict p ≠ .restates r := by
  intro h
  unfold Stream.oscVerdict Stream.titleVerdict Stream.itermVerdict at h
  repeat' split at h
  all_goals cases h

theorem str_ne_restates (i : UInt8) (d : Bytes) (r : Stream.Restate) :
    Stream.strVerdict i d ≠ .restates r := by
  intro h
  unfold Stream.strVerdict at h
  repeat' split at h
  all_goals cases h

theorem verdict_ne_widens {t : Stream.Token} (h : t.unowned ≠ .widens) :
    t.verdict ≠ .widens := by
  unfold Stream.Token.verdict
  split
  · exact fun h' => Stream.Verdict.noConfusion h'
  · exact h

theorem control_ne_widens (b : UInt8) : Stream.controlVerdict b ≠ .widens := by
  intro h
  unfold Stream.controlVerdict at h
  split at h <;> cases h

theorem esc_ne_widens (f : UInt8) : Stream.escVerdict f ≠ .widens := by
  intro h
  unfold Stream.escVerdict at h
  split at h <;> cases h

theorem escSeq_ne_widens (is : Bytes) (f : UInt8) : Stream.escSeqVerdict is f ≠ .widens := by
  intro h
  unfold Stream.escSeqVerdict at h
  split at h <;> cases h

theorem osc_ne_widens (p : Bytes) : Stream.oscVerdict p ≠ .widens := by
  intro h
  unfold Stream.oscVerdict Stream.titleVerdict Stream.itermVerdict at h
  repeat' split at h
  all_goals cases h

theorem str_ne_widens (i : UInt8) (d : Bytes) : Stream.strVerdict i d ≠ .widens := by
  intro h
  unfold Stream.strVerdict at h
  repeat' split at h
  all_goals cases h

/-- A character's verdict widens a glyph exactly for VS16. -/
theorem char_widens (c : Char) : Stream.charVerdict c = .widens ↔ c = '\uFE0F' := by
  constructor
  · intro h
    unfold Stream.charVerdict at h
    repeat' split at h
    all_goals first | assumption | cases h
  · rintro rfl
    unfold Stream.charVerdict
    rw [ite_eq_right (by decide), ite_eq_right (by decide +kernel), ite_eq_left rfl]

/-- A token as a program writes one whose verdict widens a glyph is the character VS16. -/
theorem widens_char {t : Stream.Token} (ht : t.Ok) (h : t.verdict = .widens) :
    t = .char '\uFE0F' := by
  have hu : t.unowned = .widens := by
    unfold Stream.Token.verdict at h
    split at h
    · cases h
    · exact h
  have seq_ne (ps is : Bytes) (f : UInt8) : (Stream.Token.seq ps is f).unowned ≠ .widens := by
    intro hs
    replace hs : (if 2 + ps.length + is.length ≤ Mediation.csiCap then
        Stream.csiVerdict (ps ++ is) f else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) =
        .widens := hs
    split at hs
    · exact csi_ne_widens _ _ hs
    · exact long_ne_widens _ _ hs
  cases t
  case text c => cases hu
  case control b => exact absurd hu (control_ne_widens b)
  case csi m ps f => exact absurd hu (csi_ne_widens _ _)
  case osc p st => exact absurd hu (osc_ne_widens p)
  case str i d => exact absurd hu (str_ne_widens i d)
  case esc f => exact absurd hu (esc_ne_widens f)
  case seq ps is f => exact absurd hu (seq_ne ps is f)
  case escSeq is f => exact absurd hu (escSeq_ne_widens is f)
  case char c => rw [(char_widens c).mp hu]
  case stray b => cases hu
  case raised t i =>
    obtain ⟨-, hr, -⟩ := ht
    have hw : t.unowned = .widens := by
      have hl : t.unowned.lowered t.bytes = .widens := hu
      unfold Stream.Verdict.lowered at hl
      split at hl
      · cases hl
      · exact hl
    cases t
    case csi m ps f => exact absurd hw (csi_ne_widens _ _)
    case seq ps is f => exact absurd hw (seq_ne ps is f)
    case esc f => exact absurd hw (esc_ne_widens f)
    case escSeq is f => exact absurd hw (escSeq_ne_widens is f)
    all_goals exact (hr : False).elim

/-- What `vs16Dropped` judges of a terminal holding all of a character but its last byte, from one
between sequences and characters: whether that one drops a VS16 (`Stream.dropsVs16`). -/
theorem vs16Dropped_of {X : Vt} (hg : X.pstate = .ground) (hu : X.u8need = 0) (k : Nat) :
    vs16Dropped { X with u8need := 1, u8acc := k } =
      Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes X := by
  have hb : Ref.utf8 [0x300] =
      [UInt8.ofNat (0xC0 + 0x300 / 64), UInt8.ofNat (0x80 + 0x300 % 64)] := by decide
  have e : Vt.feed { X with u8need := 0, u8acc := k } (Ref.utf8 [0x300]) =
      Vt.feed X (Ref.utf8 [0x300]) := by
    rw [hb, feed2, feed2, step_lead2 (v := { X with u8need := 0, u8acc := k }) hg rfl (by omega),
      step_lead2 hg hu (by omega)]
  show Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes
      { X with u8need := 0, u8acc := k } = _
  unfold Stream.dropsVs16
  rw [e]
  rfl

/-- A byte string of other than three bytes is not VS16's. -/
theorem beq_vs16_of_length {l : Bytes} (h : l.length ≠ 3) : (l == Ref.utf8 [0xFE0F]) = false := by
  apply Bool.eq_false_iff.mpr
  intro hl
  have e := congrArg List.length (eq_of_beq hl)
  rw [show Ref.utf8 [0xFE0F] = [0xEF, 0xB8, 0x8F] by decide] at e
  exact h e

/-- The three bytes of a character from U+0800 to U+FFFF, last first, reversed, are VS16's exactly
when it is VS16. -/
theorem rev3_vs16 {n : Nat} (h1 : 0x800 ≤ n) (h2 : n < 0x10000) :
    ([UInt8.ofNat (0x80 + n % 64), UInt8.ofNat (0x80 + n / 64 % 64),
          UInt8.ofNat (0xE0 + n / 4096)].reverse == Ref.utf8 [0xFE0F]) = decide (n = 0xFE0F) := by
  show ([UInt8.ofNat (0xE0 + n / 4096), UInt8.ofNat (0x80 + n / 64 % 64),
      UInt8.ofNat (0x80 + n % 64)] == Ref.utf8 [0xFE0F]) = _
  rw [show Ref.utf8 [0xFE0F] = [0xEF, 0xB8, 0x8F] by decide]
  by_cases hn : n = 0xFE0F
  · subst hn
    decide
  · rw [decide_eq_false hn]
    apply Bool.eq_false_iff.mpr
    intro h
    have h' := eq_of_beq h
    simp only [List.cons.injEq, and_true] at h'
    obtain ⟨a, b, c⟩ := h'
    have ea := congrArg UInt8.toNat a
    have eb := congrArg UInt8.toNat b
    have ec := congrArg UInt8.toNat c
    rw [u8_ofNat_toNat _ (by omega)] at ea eb ec
    simp only [UInt8.reduceToNat] at ea eb ec
    omega

/-- A token as a program writes one, other than a character, widens no glyph. -/
theorem ne_widens_of_ne_char {t : Stream.Token} (ht : t.Ok) (h : ∀ c, t ≠ .char c) :
    t.verdict ≠ .widens := fun hw => h _ (widens_char ht hw)

/-- VS16 widens a glyph. -/
theorem vs16_verdict : (Stream.Token.char '\uFE0F').verdict = .widens := (char_widens _).mpr rfl

/-- A character is VS16 exactly when its code point is U+FE0F. -/
theorem eq_vs16 {c : Char} : c = '\uFE0F' ↔ c.toNat = 0xFE0F := Char.toNat_inj.symm

/-- What a character's last byte releases, as `byteTold` decides it: nothing for VS16 when the
terminal drops it, else the bytes held. -/
theorem ite_vs16 (p : Prop) [Decidable p] (d : Bool) (a b : Bytes) (h : a = b) :
    (if (true && !(decide p && d)) = true then a else []) = if p ∧ d = true then [] else b := by
  subst h
  by_cases hp : p <;> cases d <;> simp [hp]

/-- What a token tells, fed from ground from `v`, its clients shown `vis`: what the token shows
(`Stream.Token.shown`) when it is neither REP (`Stream.Verdict.repeated`) nor restated
(`Stream.Verdict.restates`), and, from a terminal between sequences and characters, what the
terminal reads it as from the modes it holds and what XTSAVE saved in it (`Stream.Restate.bytes`)
when it is restated, and what the terminal repeats when it is REP. -/
def Tells (v : Vt) (t : Stream.Token) (vis : Bytes) : Prop :=
  (feed v .ground t.bytes).told = tokenTold t (v.feed t.bytes) vis ∧
    (t.verdict ≠ .repeated → (∀ r, t.verdict ≠ .restates r) → vis = t.shown) ∧
    (v.atBoundary = true → ∀ r, t.verdict = .restates r →
      vis = r.bytes v.getModes v.getSlots) ∧
    (v.atBoundary = true → t.verdict = .repeated →
      vis = repSeen v v.last t.repCount (v.colCount * v.rowCount))

/-- A control sequence's bytes between `ESC [` and its final byte, written by its numbers: each
from space to `?`. -/
theorem csi_body {m : Option UInt8} {ps : List Nat} {f : UInt8}
    (ht : (Stream.Token.csi m ps f).Ok) :
    ∀ b ∈ m.toList ++ Ref.params ps, 0x20 ≤ b ∧ b ≤ 0x3F := by
  obtain ⟨hm, -, -, -, -⟩ := ht
  have hbody := body_marker_params m hm ps
  exact fun b hb => ⟨UInt8.le_trans (by decide) (hbody b hb).1, (hbody b hb).2⟩

/-- `ESC [` and bytes from space to `?`, fed between sequences and characters, keep the
terminal's modes and what XTSAVE saved in it. -/
theorem prefix_keeps {v : Vt} (hb : v.atBoundary = true) {body : Bytes}
    (hbody : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) :
    (v.feed ([ESC, 0x5B] ++ body)).getModes = v.getModes ∧
      (v.feed ([ESC, 0x5B] ++ body)).getSlots = v.getSlots := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  rw [feed_body_toVt v body hbody, show (v.step 0x1B).step 0x5B = v.feed [0x1B, 0x5B] from rfl,
    keeps_csi_open hg hu]
  exact ⟨rfl, rfl⟩

theorem csi_tells (v : Vt) (m : Option UInt8) (ps : List Nat) (f : UInt8)
    (ht : (Stream.Token.csi m ps f).Ok) : ∃ vis, Tells v (.csi m ps f) vis := by
  by_cases hr : m = none ∧ f = 0x62
  · obtain ⟨rfl, rfl⟩ := hr
    have hv := (csi_verdict_rep ht).mpr ⟨rfl, rfl⟩
    refine ⟨_, rep_told v ps ht, fun h _ => absurd hv h, fun _ r h => ?_, fun hb _ => ?_⟩
    · rw [hv] at h
      cases h
    · rw [rep_release hb ps ht]
      exact Option.getD_some
  · refine ⟨_, csi_told v m ps f ht hr, fun _ hq => shownFrom_eq _ hq, fun hb r h => ?_,
      fun _ h => absurd ((csi_verdict_rep ht).mp h) hr⟩
    obtain ⟨e1, e2⟩ := prefix_keeps hb (csi_body ht)
    rw [shownFrom_restates _ h, e1, e2]

theorem seq_tells (v : Vt) (ps is : Bytes) (f : UInt8) (ht : (Stream.Token.seq ps is f).Ok) :
    ∃ vis, Tells v (.seq ps is f) vis := by
  have hb := seq_body ht
  have h2 : f ≤ 0x7E := ht.2.2.2.2
  have hnone : (Stream.Token.seq ps is f).verdict ≠ .repeated →
      repRelease (v.feed ([ESC, 0x5B] ++ (ps ++ is))) f = none := by
    intro hn
    have hrel :=
      repRelease_body (u := v.feed ([ESC, 0x5B] ++ (ps ++ is))) (body := ps ++ is)
        ((congrArg (·.pstate) (feed_body_toVt v _ hb)).trans rfl) f
    have hns : (fold f == 0x62 && repShaped (Stream.Csi.read (ps ++ is))) = false := by
      rw [fold_of_le_7e h2]
      cases h62 : (f == 0x62) <;> cases hs : repShaped (Stream.Csi.read (ps ++ is))
      all_goals
        first
        | rfl
        | exact absurd ((seq_verdict_rep ps is f).mpr ⟨by simpa using h62, hs⟩) hn
    simp only [hrel, hns, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, seq_told v ps is f ht, fun hn hq => ?_, fun hv r hr => ?_, fun hv hr => ?_⟩
  · rw [hnone hn, Option.getD_none, shownFrom_eq _ hq]
  · obtain ⟨e1, e2⟩ := prefix_keeps hv hb
    rw [hnone (by rw [hr]; intro h; cases h), Option.getD_none, shownFrom_restates _ hr, e1, e2]
  · rw [seq_rep_release hv hb h2, ite_eq_left ((seq_verdict_rep ps is f).mp hr)]
    exact Option.getD_some

theorem esc_tells (v : Vt) (f : UInt8) (ht : (Stream.Token.esc f).Ok) :
    ∃ vis, Tells v (.esc f) vis :=
  ⟨_, esc_told v f ht, fun _ _ => rfl,
    fun _ r h => absurd h (verdict_ne_restates (esc_ne_restates f r)),
    fun _ h => absurd h (verdict_ne (esc_ne_rep f))⟩

theorem escSeq_tells (v : Vt) (is : Bytes) (f : UInt8) (ht : (Stream.Token.escSeq is f).Ok) :
    ∃ vis, Tells v (.escSeq is f) vis :=
  ⟨_, escSeq_told v is f ht, fun _ _ => rfl,
    fun _ r h => absurd h (verdict_ne_restates (escSeq_ne_restates is f r)),
    fun _ h => absurd h (verdict_ne (escSeq_ne_rep is f))⟩

/-! ## Tokens written with a byte raised -/

/-- A scanner state within an escape or a control sequence: after ESC, after an intermediate byte,
past a second one, or within a control sequence, one it holds or one longer than it holds. -/
def InSeq (s : Scan) : Prop :=
  s = .esc ∨ (∃ x, s = .escInter x) ∨ (∃ c, s = .escDrop c) ∨ (∃ rev, s = .csi rev) ∨ s = .csiLong

/-- Where a byte from space to `~`, raised by 0x80, is read as the byte itself: the scanner within
a sequence, and a terminal that holds no C1 byte and steps the raised byte as the byte. -/
def Raises (s : Scan) (u : Vt) : Prop :=
  InSeq s ∧ (∀ p, u.pstate ≠ .c1 p) ∧ ∀ b, 0x20 ≤ b → b ≤ 0x7E → u.step (b + 0x80) = u.step b

theorem advance_raise {s : Scan} (hc : ∀ inner, s ≠ .c1 inner) (hs : s.folds = true) {u : Vt}
    (hu : ∀ p, u.pstate ≠ .c1 p) (v : Vt) {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x7E) :
    s.advance u v (b + 0x80) = s.advance u v b := by
  have hr : repRelease u (b + 0x80) = repRelease u b := by
    unfold repRelease
    rw [resume_of_ps _ hu, resume_of_ps _ hu, Conform.fold_raised h1 h2, fold_of_le_7e h2]
  have hst : s.step u v (b + 0x80) = s.step u v b := by
    rw [step_folds u v hc hs (Bool.eq_false_iff.mpr (Conform.raised_not_cancel h1 h2))
        (by rw [Conform.fold_raised h1 h2]; u8),
      step_folds u v hc hs (not_cancel_of_ge h1) (by rw [fold_of_le_7e h2]; u8),
      Conform.fold_raised h1 h2, fold_of_le_7e h2]
  have hres : s.resumed (b + 0x80) = s.resumed b := by
    cases s
    case c1 inner => exact absurd rfl (hc inner)
    all_goals rfl
  unfold Scan.advance
  rw [hres, hr, hst]

theorem byteTold_raise {s : Scan} (hs : InSeq s) {u : Vt} (hu : ∀ p, u.pstate ≠ .c1 p)
    {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x7E) (hv : u.step (b + 0x80) = u.step b) :
    byteTold s u (b + 0x80) = byteTold s u b := by
  have hc : ∀ inner, s ≠ .c1 inner := by
    rcases hs with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> exact fun _ h => Scan.noConfusion h
  have hf : s.folds = true := by
    rcases hs with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> rfl
  have hn := Conform.raised_toNat h1 h2
  have hb1 : (b + 0x80 == BEL) = false := by u8
  have hb2 : (b == BEL) = false := by u8
  have hk1 : (b + 0x80 == 0x18 || b + 0x80 == 0x1A) = false :=
    Bool.eq_false_iff.mpr (Conform.raised_not_cancel h1 h2)
  have hk2 := not_cancel_of_ge h1
  have hh : s.hears (b + 0x80) = s.hears b := by
    rcases hs with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;>
      simp only [Scan.hears, hk1, hk2, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
  have hm : s.mark (b + 0x80) = s.mark b := by
    rcases hs with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;>
      simp only [Scan.mark, hk1, hk2, Bool.false_eq_true, ↓reduceIte]
  unfold byteTold
  rw [hv, advance_raise hc hf hu _ h1 h2, hh, hm]

theorem raises_folding {s : Scan} {u : Vt} (hu : Conform.Folding u) (hs : InSeq s) : Raises s u :=
  ⟨hs, hu.ne_c1, fun _ h1 h2 => Conform.step_raised hu h1 h2⟩

theorem step_raised_escInter {u : Vt} {x : UInt8} (hu : u.pstate = .escInter x) (hz : u.u8need = 0)
    {b : UInt8} (h1 : 0x20 ≤ b) (h2 : b ≤ 0x7E) : u.step (b + 0x80) = u.step b := by
  rw [step_of_escInter_quiet (b + 0x80) hu hz, step_of_escInter_quiet b hu hz]
  unfold Vt.stepEscInter
  rw [Conform.fold_raised h1 h2, fold_of_le_7e h2]

theorem raises_escInter {s : Scan} {u : Vt} {x : UInt8} (hu : u.pstate = .escInter x)
    (hz : u.u8need = 0) (hs : InSeq s) : Raises s u :=
  ⟨hs, fun _ => by rw [hu]; exact (fun h => nomatch h),
    fun _ h1 h2 => step_raised_escInter hu hz h1 h2⟩

theorem raises_esc (v : Vt) : Raises (feed v .ground [ESC]).scan (v.feed [ESC]) := by
  have hs : (feed v .ground [ESC]).scan = .esc := congrArg Told.scan (told_esc_lead v [])
  rw [hs]
  exact raises_folding (Conform.folding_esc v) (.inl rfl)

/-- A token's bytes with the byte at `i` raised tell what its bytes tell, and leave the terminal
where they leave it, when the bytes before it leave the scanner and the terminal reading the
raised byte as the byte itself. -/
theorem told_raise (v : Vt) (l : Bytes) (i : Nat) (hi : i < l.length) (h1 : 0x20 ≤ l[i])
    (h2 : l[i] ≤ 0x7E) (hR : Raises (feed v .ground (l.take i)).scan (v.feed (l.take i))) :
    (feed v .ground (l.modify i (· + 0x80))).told = (feed v .ground l).told ∧
      v.feed (l.modify i (· + 0x80)) = v.feed l := by
  obtain ⟨hs, hu, hst⟩ := hR
  have hv := hst _ h1 h2
  have hT := byteTold_raise hs hu h1 h2 hv
  have e1 : l.modify i (· + 0x80) = l.take i ++ (l[i] + 0x80) :: l.drop (i + 1) :=
    List.modify_eq_take_cons_drop hi
  have e2 : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [e1]
  constructor
  · conv => rhs; rw [e2]
    rw [told_append, told_append, told_cons, told_cons, hT, hv]
  · conv => rhs; rw [e2]
    rw [Vt.feed_append, Vt.feed_append]
    show ((v.feed (l.take i)).step (l[i] + 0x80)).feed _ = ((v.feed (l.take i)).step l[i]).feed _
    rw [hv]

theorem release_lowered (w : Stream.Verdict) (a b : Bytes) : release (w.lowered b) a = release w b := by
  unfold Stream.Verdict.lowered release
  cases w <;> simp [Stream.Verdict.written]

theorem raised_shown (t : Stream.Token) (i : Nat) : (Stream.Token.raised t i).shown = t.shown := by
  rw [shown_eq, shown_eq]
  show (if t.owned then [] else release (t.unowned.lowered t.bytes) _) = _
  rw [release_lowered]

theorem tokenTold_raised (t : Stream.Token) (i : Nat) (hr : t.Raisable) (w : Vt) (vis : Bytes) :
    tokenTold (.raised t i) w vis = tokenTold t w vis := by
  have hq : (Stream.Token.raised t i).asks = t.asks ∧ (Stream.Token.raised t i).notice = t.notice ∧
      (Stream.Token.raised t i).mark = t.mark ∧
      (Stream.Token.raised t i).progress = t.progress := by
    cases t
    case csi => exact ⟨rfl, rfl, rfl, rfl⟩
    case esc => exact ⟨rfl, rfl, rfl, rfl⟩
    case seq => exact ⟨rfl, rfl, rfl, rfl⟩
    case escSeq => exact ⟨rfl, rfl, rfl, rfl⟩
    all_goals exact (hr : False).elim
  obtain ⟨h1, h2, h3, h4⟩ := hq
  unfold tokenTold
  rw [h1, h2, h3, h4]
  rfl

theorem getElem_mem_tail {l : Bytes} {i : Nat} (h1 : 1 ≤ i) (h2 : i < l.length) : l[i] ∈ l.tail := by
  cases l with
  | nil => simp at h2
  | cons a rest =>
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [List.getElem_cons_succ]
    exact List.getElem_mem _

/-- A raised token tells what the token tells, its clients shown the same, given what the token
tells and where its bytes before each raised byte leave the scanner and the terminal. -/
theorem raised_of (v : Vt) (t : Stream.Token) (i : Nat) (hr : t.Raisable) (h1 : 1 ≤ i)
    (h2 : i < t.bytes.length)
    (hR : ∀ j, 1 ≤ j → j < t.bytes.length →
      Raises (feed v .ground (t.bytes.take j)).scan (v.feed (t.bytes.take j)))
    (hrange : ∀ b ∈ t.bytes.tail, 0x20 ≤ b ∧ b ≤ 0x7E) {vis : Bytes}
    (htold : (feed v .ground t.bytes).told = tokenTold t (v.feed t.bytes) vis) :
    (feed v .ground (Stream.Token.raised t i).bytes).told =
        tokenTold (.raised t i) (v.feed (Stream.Token.raised t i).bytes) vis ∧
      v.feed (Stream.Token.raised t i).bytes = v.feed t.bytes := by
  have hm := getElem_mem_tail h1 h2
  obtain ⟨hT, hV⟩ := told_raise v t.bytes i h2 (hrange _ hm).1 (hrange _ hm).2 (hR i h1 h2)
  rw [show (Stream.Token.raised t i).bytes = t.bytes.modify i (· + 0x80) from rfl, hT, hV,
    tokenTold_raised t i hr]
  exact ⟨htold, rfl⟩

/-- A raised token is REP, as its verdict has it, exactly when the token is. -/
theorem raised_verdict (t : Stream.Token) (i : Nat) :
    (Stream.Token.raised t i).verdict = .repeated ↔ t.verdict = .repeated := by
  have ho : (Stream.Token.raised t i).owned = t.owned := rfl
  have hu : (Stream.Token.raised t i).unowned = t.unowned.lowered t.bytes := rfl
  unfold Stream.Token.verdict
  rw [ho, hu]
  cases t.owned
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Stream.Verdict.lowered
    cases t.unowned <;> simp [Stream.Verdict.written]
  · simp

/-- A raised token is restated, as its verdict has it, exactly when the token is. -/
theorem raised_restates (t : Stream.Token) (i : Nat) (r : Stream.Restate) :
    (Stream.Token.raised t i).verdict = .restates r ↔ t.verdict = .restates r := by
  have ho : (Stream.Token.raised t i).owned = t.owned := rfl
  have hu : (Stream.Token.raised t i).unowned = t.unowned.lowered t.bytes := rfl
  unfold Stream.Token.verdict
  rw [ho, hu]
  cases t.owned
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Stream.Verdict.lowered
    cases t.unowned <;> simp [Stream.Verdict.written]
  · simp

/-! ### Where a sequence's bytes leave the scanner and the terminal -/

theorem feed_csi_frame : ∀ (bs : Bytes) (w : Vt) (s : CsiState), w.pstate = .csi s →
    w.u8need = 0 → (∀ b ∈ bs, 0x20 ≤ b ∧ b ≤ 0x3F) →
      ∃ s', (w.feed bs).pstate = .csi s' ∧ (w.feed bs).u8need = 0
  | [], _, s, hw, hu, _ => ⟨s, hw, hu⟩
  | b :: bs, w, s, hw, hu, hb => by
    obtain ⟨h1, h2⟩ := hb b List.mem_cons_self
    obtain ⟨s1, e1, -, -⟩ := step_csi_body w hw hu h1 h2
    show ∃ s', ((w.step b).feed bs).pstate = .csi s' ∧ ((w.step b).feed bs).u8need = 0
    rw [e1]
    exact feed_csi_frame bs _ s1 rfl hu fun c hc => hb c (List.mem_cons_of_mem b hc)

theorem raises_csi (v : Vt) (body : Bytes) (f : UInt8) (hb : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F)
    {j : Nat} (hj1 : 1 ≤ j) (hj2 : j < ([ESC, 0x5B] ++ body ++ [f]).length) :
    Raises (feed v .ground (([ESC, 0x5B] ++ body ++ [f]).take j)).scan
      (v.feed (([ESC, 0x5B] ++ body ++ [f]).take j)) := by
  rcases Nat.lt_or_ge j 2 with hlt | hge
  · obtain rfl : j = 1 := by omega
    exact raises_esc v
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have hk : k ≤ body.length := by simp at hj2; omega
    have ht : ([ESC, 0x5B] ++ body ++ [f]).take (k + 2) = [ESC, 0x5B] ++ body.take k := by
      rw [List.take_append_of_le_length (by simp; omega)]
      rfl
    rw [ht]
    have hb' : ∀ b ∈ body.take k, 0x20 ≤ b ∧ b ≤ 0x3F := fun b hm => hb b (List.mem_of_mem_take hm)
    obtain ⟨hu, hc⟩ := Conform.esc_open_csi v
    obtain ⟨s', hs', hz⟩ := feed_csi_frame (body.take k) _ {} hc hu hb'
    have hfeed : v.feed ([ESC, 0x5B] ++ body.take k) =
        ((v.step 0x1B).step 0x5B).feed (body.take k) := by
      rw [Vt.feed_append]
      rfl
    rw [hfeed]
    refine raises_folding ⟨hz, .inr (.inr (.inr ⟨s', hs'⟩))⟩ ?_
    by_cases hcap' : 2 + (body.take k).length ≤ csiCap
    · have hA := congrArg Told.scan (told_csi_prefix v _ hb' hcap')
      rw [told_scan] at hA
      rw [hA]
      exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
    · have hA := congrArg Told.scan (told_long_prefix v _ hb' (by omega))
      rw [told_scan] at hA
      rw [hA]
      exact .inr (.inr (.inr (.inr rfl)))

theorem csi_tail_range (body : Bytes) (f : UInt8) (hb : ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F)
    (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7E) :
    ∀ b ∈ ([ESC, 0x5B] ++ body ++ [f]).tail, 0x20 ≤ b ∧ b ≤ 0x7E := by
  intro b hb'
  have : b = 0x5B ∨ b ∈ body ∨ b = f := by simpa [or_assoc] using hb'
  rcases this with rfl | h | rfl
  · decide
  · exact ⟨(hb b h).1, UInt8.le_trans (hb b h).2 (by decide)⟩
  · exact ⟨UInt8.le_trans (by decide) h1, h2⟩

theorem escInter_inter {w : Vt} {x : UInt8} (hw : w.pstate = .escInter x) (hz : w.u8need = 0)
    {j : UInt8} (h1 : 0x20 ≤ j) (h2 : j ≤ 0x2F) :
    (w.step j).pstate = .escInter 0 ∧ (w.step j).u8need = 0 := by
  rw [step_of_escInter_quiet j hw hz]
  unfold Vt.stepEscInter
  have hf : fold j = j := fold_of_lt (by u8)
  have e0 : (j == 0x18 || j == 0x1A) = false := not_cancel_of_ge h1
  have e1 : ¬(0x80 ≤ j) := by u8
  have e2 : (j ≥ 0x30 && j ≤ 0x7E) = false := by u8
  have e3 : (j == 0x1B) = false := by u8
  have e4 : (j ≥ 0x20 && j ≤ 0x2F) = true := by u8
  simp only [hf, e0, e1, e2, e3, e4, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, hz⟩

theorem esc_inter_frame (v : Vt) {j : UInt8} (h1 : 0x20 ≤ j) (h2 : j ≤ 0x2F) :
    ((v.step 0x1B).step j).pstate = .escInter j ∧ ((v.step 0x1B).step j).u8need = 0 := by
  have hc : ¬((j == 0x18 || j == 0x1A) = true) := by
    rw [not_cancel_of_ge h1]; exact Bool.false_ne_true
  have hf : fold j = j := fold_of_lt (by u8)
  have e1 : ¬(0x80 ≤ j) := by u8
  have e3 : (j == 0x1B || j == 0x7F) = false := by u8
  have e4 : ¬(j < 0x20) := by u8
  obtain ⟨hz, he | ⟨acc, he⟩ | ⟨sos, he⟩⟩ := Conform.step_esc_any v
  · rw [step_esc_intermediate j he h1 h2, abortUtf8_of_uz j hz]
    exact ⟨rfl, hz⟩
  · have e2 : (j == 0x5C || j == 0x07) = false := by u8
    rw [step_of_osc_quiet j he hz, Conform.stepOsc_esc _ _ hc, hf]
    unfold Vt.oscEscape
    simp only [e1, e2, e3, e4, Bool.false_eq_true, ↓reduceIte]
    rw [stepEsc_intermediate _ j h1 h2]
    exact ⟨rfl, hz⟩
  · have e2 : (j == 0x5C) = false := by u8
    rw [step_of_str j he, abortUtf8_of_uz j hz, prints_of_ps j (by simp [he]), Conform.stepStr_esc _ _ hc,
      hf]
    unfold Vt.strEscape
    simp only [e1, e2, e3, e4, Bool.false_eq_true, ↓reduceIte]
    rw [stepEsc_intermediate _ j h1 h2]
    exact ⟨rfl, hz⟩

theorem feed_escInter_run : ∀ (js : Bytes) (w : Vt) (x : UInt8), w.pstate = .escInter x →
    w.u8need = 0 → (∀ b ∈ js, 0x20 ≤ b ∧ b ≤ 0x2F) →
      ∃ y, (w.feed js).pstate = .escInter y ∧ (w.feed js).u8need = 0
  | [], _, x, hw, hz, _ => ⟨x, hw, hz⟩
  | j :: js, w, _, hw, hz, hj => by
    obtain ⟨hj1, hj2⟩ := hj j List.mem_cons_self
    obtain ⟨e1, e2⟩ := escInter_inter hw hz hj1 hj2
    exact feed_escInter_run js (w.step j) 0 e1 e2 fun b hb => hj b (List.mem_cons_of_mem _ hb)

theorem escSeq_prefix_scan (v : Vt) {i₁ : UInt8} (h1 : 0x20 ≤ i₁) (h2 : i₁ ≤ 0x2F) (js : Bytes)
    (hj : ∀ b ∈ js, 0x20 ≤ b ∧ b ≤ 0x2F) : InSeq (feed v .ground (ESC :: i₁ :: js)).scan := by
  have hic : (i₁ == 0x18 || i₁ == 0x1A) = false := not_cancel_of_ge h1
  rw [← told_scan, told_esc_lead, told_cons, byteTold_esc _ (by u8) hic, escStep_inter h1 h2]
  cases js with
  | nil => exact .inr (.inl ⟨i₁, rfl⟩)
  | cons j rest =>
    obtain ⟨hj1, hj2⟩ := hj j List.mem_cons_self
    dsimp only
    rw [told_cons, byteTold_escInter_inter _ i₁ hj1 hj2, Told.quiet_append,
      told_escDrop_run _ rest fun b hb => hj b (List.mem_cons_of_mem _ hb)]
    exact .inr (.inr (.inl ⟨false, rfl⟩))

theorem raises_escSeq (v : Vt) {i₁ : UInt8} (rest : Bytes) (f : UInt8) (h1 : 0x20 ≤ i₁)
    (h2 : i₁ ≤ 0x2F) (hr : ∀ b ∈ rest, 0x20 ≤ b ∧ b ≤ 0x2F) {j : Nat} (hj1 : 1 ≤ j)
    (hj2 : j < (ESC :: i₁ :: (rest ++ [f])).length) :
    Raises (feed v .ground ((ESC :: i₁ :: (rest ++ [f])).take j)).scan
      (v.feed ((ESC :: i₁ :: (rest ++ [f])).take j)) := by
  rcases Nat.lt_or_ge j 2 with hlt | hge
  · obtain rfl : j = 1 := by omega
    exact raises_esc v
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have hk : k ≤ rest.length := by simp at hj2; omega
    have ht : (ESC :: i₁ :: (rest ++ [f])).take (k + 2) = ESC :: i₁ :: rest.take k := by
      show ESC :: i₁ :: (rest ++ [f]).take k = _
      rw [List.take_append_of_le_length hk]
    rw [ht]
    have hr' : ∀ b ∈ rest.take k, 0x20 ≤ b ∧ b ≤ 0x2F := fun b hb => hr b (List.mem_of_mem_take hb)
    obtain ⟨e1, e2⟩ := esc_inter_frame v h1 h2
    obtain ⟨x, hx, hz⟩ := feed_escInter_run (rest.take k) _ i₁ e1 e2 hr'
    exact raises_escInter hx hz (escSeq_prefix_scan v h1 h2 _ hr')

/-- A raised token tells what the token tells, its clients shown the same, and reaches the terminal
as the token itself. -/
theorem raised_both (v : Vt) (t : Stream.Token) (i : Nat) (ht : (Stream.Token.raised t i).Ok) :
    (∃ vis, Tells v (.raised t i) vis) ∧
      v.feed (Stream.Token.raised t i).bytes = v.feed t.bytes := by
  obtain ⟨hok, hr, h1, h2⟩ := ht
  have hT : ∃ vis, Tells v t vis := by
    cases t
    case csi m ps f => exact csi_tells v m ps f hok
    case seq ps is f => exact seq_tells v ps is f hok
    case esc f => exact esc_tells v f hok
    case escSeq is f => exact escSeq_tells v is f hok
    all_goals exact (hr : False).elim
  have hRR :
    (∀ j, 1 ≤ j → j < t.bytes.length →
        Raises (feed v .ground (t.bytes.take j)).scan (v.feed (t.bytes.take j))) ∧
      ∀ b ∈ t.bytes.tail, 0x20 ≤ b ∧ b ≤ 0x7E := by
    cases t
    case csi m ps f =>
      obtain ⟨hm, -, -, hf1, hf2⟩ := hok
      have hbody := body_marker_params m hm ps
      have hb : ∀ b ∈ m.toList ++ Ref.params ps, 0x20 ≤ b ∧ b ≤ 0x3F := fun b hb' =>
        ⟨UInt8.le_trans (by decide) (hbody b hb').1, (hbody b hb').2⟩
      have hbytes :
        (Stream.Token.csi m ps f).bytes = [ESC, 0x5B] ++ (m.toList ++ Ref.params ps) ++ [f] := by
        simp [Stream.Token.bytes, ESC]
      rw [hbytes]
      exact ⟨fun j hj1 hj2 => raises_csi v _ f hb hj1 hj2, csi_tail_range _ f hb hf1 hf2⟩
    case seq ps is f =>
      have hb := seq_body hok
      obtain ⟨-, -, -, hf1, hf2⟩ := hok
      rw [seq_bytes]
      exact ⟨fun j hj1 hj2 => raises_csi v _ f hb hj1 hj2, csi_tail_range _ f hb hf1 hf2⟩
    case esc f =>
      refine ⟨fun j hj1 hj2 => ?_, ?_⟩
      · obtain rfl : j = 1 := by simp [Stream.Token.bytes] at hj2; omega
        exact raises_esc v
      · obtain ⟨hf1, hf2, -⟩ := hok
        intro b hb
        obtain rfl : b = f := by simpa [Stream.Token.bytes] using hb
        exact ⟨UInt8.le_trans (by decide) hf1, hf2⟩
    case escSeq is f =>
      obtain ⟨hne, hi, hf1, hf2⟩ := hok
      obtain ⟨i₁, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨hi1, hi2⟩ := hi i₁ List.mem_cons_self
      have hr' : ∀ b ∈ rest, 0x20 ≤ b ∧ b ≤ 0x2F := fun b hb => hi b (List.mem_cons_of_mem _ hb)
      have hbytes : (Stream.Token.escSeq (i₁ :: rest) f).bytes = ESC :: i₁ :: (rest ++ [f]) := rfl
      rw [hbytes]
      refine ⟨fun j hj1 hj2 => raises_escSeq v rest f hi1 hi2 hr' hj1 hj2, ?_⟩
      intro b hb
      have : b = i₁ ∨ b ∈ rest ∨ b = f := by simpa [or_assoc] using hb
      rcases this with rfl | h | rfl
      · exact ⟨hi1, UInt8.le_trans hi2 (by decide)⟩
      · exact ⟨(hr' b h).1, UInt8.le_trans (hr' b h).2 (by decide)⟩
      · exact ⟨UInt8.le_trans (by decide) hf1, hf2⟩
    all_goals exact (hr : False).elim
  obtain ⟨vis, hT1, hT2, hT3, hT4⟩ := hT
  obtain ⟨hR, hrange⟩ := hRR
  obtain ⟨e1, e2⟩ := raised_of v t i hr h1 h2 hR hrange hT1
  refine ⟨⟨vis, e1, fun hn hn' => ?_,
    fun hb r hres => hT3 hb r ((raised_restates t i r).mp hres),
    fun hb hrep => hT4 hb ((raised_verdict t i).mp hrep)⟩, e2⟩
  rw [raised_shown]
  exact hT2 (fun h => hn ((raised_verdict t i).mpr h)) fun r h =>
    hn' r ((raised_restates t i r).mpr h)

/-- **A raised token reaches the terminal as the token itself**, fed from any terminal. -/
theorem raised_feed (v : Vt) (t : Stream.Token) (i : Nat) (ht : (Stream.Token.raised t i).Ok) :
    v.feed (Stream.Token.raised t i).bytes = v.feed t.bytes :=
  (raised_both v t i ht).2

/-! ## A character from U+0080, and a byte that begins none -/

/-- What one byte from C2 to F4, which begins a character, tells in ground: nothing yet, the
scanner holding it. -/
theorem byteTold_ground_lead (u : Vt) {b : UInt8} (h1 : 0xC2 ≤ b) (h2 : b < 0xF5) :
    byteTold .ground u b = { scan := .lead [b] } := by
  have hc := not_cancel_of_ge (UInt8.le_trans (by decide) h1)
  have hbel : (b == BEL) = false := by u8
  have he : (b == ESC) = false := by u8
  have hlo : ¬b < 0x80 := by u8
  have hr : (0xC2 ≤ b && b < 0xF5) = true := by u8
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl hc]
  simp only [Scan.stepLow, groundStep, Scan.hears, Scan.mark, hc, hbel, he, hlo, hr,
    Bool.false_eq_true, ↓reduceIte, Option.toList]

/-- What one byte from 0x80 that begins no character tells in ground: the U+FFFD the terminal
draws for it, or the byte itself where it continues a character the terminal holds. -/
theorem byteTold_ground_stray (u : Vt) {b : UInt8} (hb : 0x80 ≤ b ∧ b ≤ 0xC1 ∨ 0xF5 ≤ b) :
    byteTold .ground u b =
      { scan := .ground,
        visible := if (u.u8need == 0 || !u.fits b) = true then [0xEF, 0xBF, 0xBD] else [b] } := by
  have h80 : 0x80 ≤ b := by
    rcases hb with ⟨h, -⟩ | h
    · exact h
    · exact UInt8.le_trans (by decide) h
  have hc := not_cancel_of_ge (UInt8.le_trans (by decide) h80)
  have hbel : (b == BEL) = false := by u8
  have he : (b == ESC) = false := by u8
  have hlo : ¬b < 0x80 := by u8
  have hr : (0xC2 ≤ b && b < 0xF5) = false := by u8
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl hc]
  by_cases hi : (u.u8need == 0 || !u.fits b) = true
  · simp only [Scan.stepLow, groundStep, Scan.hears, Scan.mark, hc, hbel, he, hlo, hr, hi,
      Bool.false_eq_true, ↓reduceIte, Option.toList]
  · simp only [Scan.stepLow, groundStep, Scan.hears, Scan.mark, hc, hbel, he, hlo, hr, hi,
      Bool.false_eq_true, ↓reduceIte, Option.toList]

/-- A byte that continues the character the scanner holds, with more to come. -/
theorem byteTold_lead_hold (u : Vt) (rev : Bytes) {b : UInt8} (h80 : 0x80 ≤ b)
    (hcut : (u.u8need == 0 || !u.fits b) = false) (h1 : (u.u8need == 1) = false)
    (hr : rev.length < 3) : byteTold (.lead rev) u b = { scan := .lead (b :: rev) } := by
  have hc := not_cancel_of_ge (UInt8.le_trans (by decide) h80)
  have hbel : (b == BEL) = false := by u8
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl hc]
  simp only [Scan.stepLow, hcut, h1, hr, Scan.hears, Scan.mark, hc, hbel, Bool.false_eq_true,
    ↓reduceIte, Option.toList]

/-- The byte that ends the character the scanner holds: its bytes, unless the terminal ignores it
as a C1 control or drops it as VS16. -/
theorem byteTold_lead_last (u : Vt) (rev : Bytes) {b : UInt8} (h80 : 0x80 ≤ b)
    (hcut : (u.u8need == 0 || !u.fits b) = false) (h1 : u.u8need = 1) :
    byteTold (.lead rev) u b =
      { scan := .ground,
        visible :=
          if (u.prints b && !((b :: rev).reverse == Ref.utf8 [0xFE0F] && vs16Dropped u)) = true
          then (b :: rev).reverse
          else [] } := by
  have hc := not_cancel_of_ge (UInt8.le_trans (by decide) h80)
  have hbel : (b == BEL) = false := by u8
  have h1' : (u.u8need == 1) = true := by simp [h1]
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl hc]
  simp only [Scan.stepLow, hcut, h1', Scan.hears, Scan.mark, hc, hbel, Bool.false_eq_true,
    ↓reduceIte, Option.toList]

/-- The byte that ends a character the scanner holds of other than three bytes: its bytes, unless
the terminal ignores it as a C1 control. -/
theorem byteTold_lead_last_other (u : Vt) (rev : Bytes) {b : UInt8} (h80 : 0x80 ≤ b)
    (hcut : (u.u8need == 0 || !u.fits b) = false) (h1 : u.u8need = 1)
    (hl : (b :: rev).length ≠ 3) :
    byteTold (.lead rev) u b =
      { scan := .ground, visible := if u.prints b = true then (b :: rev).reverse else [] } := by
  rw [byteTold_lead_last u rev h80 hcut h1, beq_vs16_of_length (by rwa [List.length_reverse]),
    Bool.false_and, Bool.not_false, Bool.and_true]

/-- A continuation byte that cuts the character the scanner holds: the U+FFFD the terminal draws
for the bytes cut, then the one it draws for the byte. -/
theorem byteTold_lead_cut (u : Vt) (rev : Bytes) {b : UInt8} (h80 : 0x80 ≤ b) (hlt : b < 0xC0)
    (hcut : (u.u8need == 0 || !u.fits b) = true) :
    byteTold (.lead rev) u b =
      { scan := .ground, visible := [0xEF, 0xBF, 0xBD] ++ [0xEF, 0xBF, 0xBD] } := by
  have hc := not_cancel_of_ge (UInt8.le_trans (by decide) h80)
  have hbel : (b == BEL) = false := by u8
  have he : (b == ESC) = false := by u8
  have hlo : ¬b < 0x80 := by u8
  have hr : (0xC2 ≤ b && b < 0xF5) = false := by u8
  rw [byteTold_plain u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h) rfl hc]
  simp only [Scan.stepLow, hcut, groundStep, he, hlo, hr, Scan.hears, Scan.mark, hc, hbel,
    Bool.false_eq_true, ↓reduceIte, Option.toList]

/-- A run of continuation bytes in ground tells nothing but what clients are shown. -/
theorem told_ground_conts : ∀ (bs : Bytes) (u : Vt), (∀ b ∈ bs, 0x80 ≤ b ∧ b < 0xC0) →
    ∃ vis, (feed u .ground bs).told = { scan := .ground, visible := vis }
  | [], _, _ => ⟨[], rfl⟩
  | b :: bs, u, hb => by
    obtain ⟨h1, h2⟩ := hb b List.mem_cons_self
    obtain ⟨vis, hv⟩ :=
      told_ground_conts bs (u.step b) fun c hc => hb c (List.mem_cons_of_mem b hc)
    rw [told_cons, byteTold_ground_stray u (.inl ⟨h1, by u8⟩)]
    dsimp only
    rw [hv]
    exact ⟨_, rfl⟩

/-! ### The terminal's decoder -/

/-- A byte from C0 never continues a character. -/
theorem fits_high (w : Vt) {b : UInt8} (h : 0xC0 ≤ b) : w.fits b = false := by
  unfold Vt.fits
  split
  · u8
  · split
    · u8
    · split
      · u8
      · split
        · u8
        · u8

/-- A byte from C0 ends any character the terminal holds. -/
theorem uz_abort_high (w : Vt) {b : UInt8} (h : 0xC0 ≤ b) : (w.abortUtf8 b).u8need = 0 := by
  unfold Vt.abortUtf8
  rw [fits_high w h]
  split
  · exact (un_print _ _).trans rfl
  · rename_i hn
    simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq] at hn
    omega

/-- A byte from 0x80 leaves no C1 byte held. -/
theorem resume_high (v : Vt) {b : UInt8} (h : 0x80 ≤ b) (p : PState) :
    (v.resume b).pstate ≠ .c1 p := by
  unfold Vt.resume
  split
  · have e : (0x21 ≤ b && b ≤ 0x7F) = false := by u8
    simp [e]
  · next hne => exact fun e => hne p e

/-- Where a step meets neither a held C1 byte nor a pending character, it is the step from the
terminal `resume` and `abortUtf8` leave. -/
theorem step_abort_eq (v : Vt) (b : UInt8) (hc : ∀ p, ((v.resume b).abortUtf8 b).pstate ≠ .c1 p)
    (hz : ((v.resume b).abortUtf8 b).u8need = 0) : v.step b = ((v.resume b).abortUtf8 b).step b := by
  conv => rhs; unfold Vt.step
  rw [resume_of_ps b hc, abortUtf8_of_uz b hz]
  rfl

/-- A byte from C0, from any terminal: it then holds no character, or it steps as it does from a
terminal in ground that holds none. -/
theorem lead_any (v : Vt) {b : UInt8} (h : 0xC0 ≤ b) :
    (v.step b).u8need = 0 ∨ ∃ X : Vt, X.pstate = .ground ∧ X.u8need = 0 ∧ v.step b = X.step b := by
  have hz := uz_abort_high (v.resume b) h
  have hc : ∀ p, ((v.resume b).abortUtf8 b).pstate ≠ .c1 p := fun p => by
    rw [ps_abortUtf8]
    exact resume_high v (UInt8.le_trans (by decide) h) p
  have he := step_abort_eq v b hc hz
  by_cases hg : ((v.resume b).abortUtf8 b).pstate = .ground
  · exact .inr ⟨_, hg, hz, he⟩
  · left
    rw [he]
    exact uz_step_off hg hc hz

/-! ### A character's bytes -/

/-- The bytes of a character from U+0080, by their count. -/
theorem char_bytes (c : Char) (hc : 0x80 ≤ c.toNat) :
    String.utf8EncodeChar c =
      if c.toNat < 0x800 then
        [UInt8.ofNat (0xC0 + c.toNat / 64), UInt8.ofNat (0x80 + c.toNat % 64)]
      else
        if c.toNat < 0x10000 then
          [UInt8.ofNat (0xE0 + c.toNat / 4096), UInt8.ofNat (0x80 + c.toNat / 64 % 64),
            UInt8.ofNat (0x80 + c.toNat % 64)]
        else
          [UInt8.ofNat (0xF0 + c.toNat / 262144), UInt8.ofNat (0x80 + c.toNat / 4096 % 64),
            UInt8.ofNat (0x80 + c.toNat / 64 % 64), UInt8.ofNat (0x80 + c.toNat % 64)] := by
  rw [← utf8_eq_utf8EncodeChar]
  have hle := char_le c
  unfold utf8
  dsimp only
  rw [show min c.toNat 0x10FFFF = c.toNat from by omega,
    ite_eq_right (show ¬c.toNat < 0x80 by omega)]

theorem cont_range {m : Nat} (h : m < 64) :
    0x80 ≤ UInt8.ofNat (0x80 + m) ∧ UInt8.ofNat (0x80 + m) < 0xC0 := by
  rw [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, u8_ofNat_toNat _ (by omega)]
  simp only [UInt8.reduceToNat]
  omega

theorem lead_range {k : Nat} (h1 : 0xC2 ≤ k) (h2 : k < 0xF5) :
    0xC2 ≤ UInt8.ofNat k ∧ UInt8.ofNat k < 0xF5 := by
  rw [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, u8_ofNat_toNat _ (by omega)]
  simp only [UInt8.reduceToNat]
  omega

/-- A character from U+0080 is a byte that begins it and the continuation bytes after it. -/
theorem char_split (c : Char) (hc : 0x80 ≤ c.toNat) :
    ∃ b0 b1 rest, String.utf8EncodeChar c = b0 :: b1 :: rest ∧ 0xC2 ≤ b0 ∧ b0 < 0xF5 ∧
      ∀ b ∈ b1 :: rest, 0x80 ≤ b ∧ b < 0xC0 := by
  have hle := char_le c
  rw [char_bytes c hc]
  by_cases h2 : c.toNat < 0x800
  · rw [ite_eq_left h2]
    obtain ⟨l1, l2⟩ := lead_range (k := 0xC0 + c.toNat / 64) (by omega) (by omega)
    refine ⟨_, _, [], rfl, l1, l2, ?_⟩
    intro b hb
    obtain rfl : b = UInt8.ofNat (0x80 + c.toNat % 64) := by simpa using hb
    exact cont_range (by omega)
  · rw [ite_eq_right h2]
    by_cases h3 : c.toNat < 0x10000
    · rw [ite_eq_left h3]
      obtain ⟨l1, l2⟩ := lead_range (k := 0xE0 + c.toNat / 4096) (by omega) (by omega)
      refine ⟨_, _, _, rfl, l1, l2, ?_⟩
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact cont_range (by omega)
      · exact cont_range (by omega)
    · rw [ite_eq_right h3]
      obtain ⟨l1, l2⟩ := lead_range (k := 0xF0 + c.toNat / 262144) (by omega) (by omega)
      refine ⟨_, _, _, rfl, l1, l2, ?_⟩
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact cont_range (by omega)
      · exact cont_range (by omega)
      · exact cont_range (by omega)

/-! ### A character, between characters and sequences -/

/-- A byte the terminal fits to the character it holds does not cut it. -/
theorem cut_false {u : Vt} {b : UInt8} (hn : u.u8need ≠ 0) (hf : u.fits b = true) :
    (u.u8need == 0 || !u.fits b) = false := by
  simp [hn, hf]

theorem char2_at {X : Vt} (hg : X.pstate = .ground) (hu : X.u8need = 0) {n : Nat}
    (h1 : 0x80 ≤ n) (h2 : n < 0x800) :
    (feed X .ground [UInt8.ofNat (0xC0 + n / 64), UInt8.ofNat (0x80 + n % 64)]).told =
        { scan := .ground,
          visible :=
            if n < 0xA0 then [] else [UInt8.ofNat (0xC0 + n / 64), UInt8.ofNat (0x80 + n % 64)] } ∧
      X.feed [UInt8.ofNat (0xC0 + n / 64), UInt8.ofNat (0x80 + n % 64)] =
        if n < 0xA0 then { X with u8need := 0, u8acc := 0, last := none }
        else Vt.acceptChar { X with u8need := 0, u8acc := 0 } n := by
  obtain ⟨l1, l2⟩ := lead_range (k := 0xC0 + n / 64) (by omega) (by omega)
  obtain ⟨c1, c2⟩ := cont_range (m := n % 64) (by omega)
  have hb := u8_ofNat_toNat _ (show 0x80 + n % 64 < 256 by omega)
  have e0 := step_lead2 (m := n / 64) hg hu (by omega)
  have hfit : Vt.fits { X with u8need := 1, u8acc := n / 64 } (UInt8.ofNat (0x80 + n % 64)) =
      true := by
    rw [fits_of_one (v := { X with u8need := 1, u8acc := n / 64 }) rfl]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨c1, c2⟩
  constructor
  · rw [told_cons, byteTold_ground_lead X l1 l2, Told.quiet_append]
    dsimp only
    rw [told_single, e0, byteTold_lead_last_other _ _ c1 (cut_false (by simp) hfit) rfl (by simp)]
    by_cases hn : n < 0xA0
    · have hp : Vt.prints { X with u8need := 1, u8acc := n / 64 } (UInt8.ofNat (0x80 + n % 64)) =
          false := by
        unfold Vt.prints
        rw [hfit]
        simp [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, hg]
        omega
      rw [hp, ite_eq_left hn]
      rfl
    · have hp := prints_of_toNat (v := { X with u8need := 1, u8acc := n / 64 })
        (b := UInt8.ofNat (0x80 + n % 64)) hg
        (Or.inr ⟨by omega, by omega, rfl, by show ¬(n / 64 = 2 ∧ _); omega⟩)
      rw [hp, ite_eq_right hn]
      rfl
  · rw [feed2, e0]
    by_cases hn : n < 0xA0
    · rw [ite_eq_left hn]
      exact Controls.step_c1_char (W := { X with u8need := 1, u8acc := n / 64 }) (m := n % 64) hg
        rfl (by show n / 64 = 2; omega) (by omega)
    · rw [ite_eq_right hn]
      have h := step_cont_last (v := { X with u8need := 1, u8acc := n / 64 }) (acc := n / 64)
        (m := n % 64) hg rfl rfl (by omega) (by omega) (by omega)
      rw [show n / 64 * 64 + n % 64 = n by omega] at h
      exact h

theorem char3_at {X : Vt} (hg : X.pstate = .ground) (hu : X.u8need = 0) {n : Nat}
    (h1 : 0x800 ≤ n) (h2 : n < 0x10000) (hs : n < 0xD800 ∨ 0xDFFF < n) :
    (feed X .ground [UInt8.ofNat (0xE0 + n / 4096), UInt8.ofNat (0x80 + n / 64 % 64),
          UInt8.ofNat (0x80 + n % 64)]).told =
        { scan := .ground,
          visible :=
            if n = 0xFE0F ∧
                Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes X = true
            then []
            else [UInt8.ofNat (0xE0 + n / 4096), UInt8.ofNat (0x80 + n / 64 % 64),
              UInt8.ofNat (0x80 + n % 64)] } ∧
      X.feed [UInt8.ofNat (0xE0 + n / 4096), UInt8.ofNat (0x80 + n / 64 % 64),
          UInt8.ofNat (0x80 + n % 64)] =
        Vt.acceptChar { X with u8need := 0, u8acc := 0 } n := by
  obtain ⟨l1, l2⟩ := lead_range (k := 0xE0 + n / 4096) (by omega) (by omega)
  obtain ⟨c1, -⟩ := cont_range (m := n / 64 % 64) (by omega)
  obtain ⟨d1, d2⟩ := cont_range (m := n % 64) (by omega)
  have hb := u8_ofNat_toNat _ (show 0x80 + n % 64 < 256 by omega)
  have e0 := step_lead3 (m := n / 4096) hg hu (by omega)
  have hfit1 := fits_cont (v := { X with u8need := 2, u8acc := n / 4096 }) (k := 0)
    (acc := n / 4096) (m := n / 64 % 64) rfl rfl (by omega) (by omega)
  have e1 : Vt.step { X with u8need := 2, u8acc := n / 4096 } (UInt8.ofNat (0x80 + n / 64 % 64)) =
      { X with u8need := 1, u8acc := n / 64 } := by
    have h := step_cont_more (v := { X with u8need := 2, u8acc := n / 4096 }) (k := 0)
      (acc := n / 4096) (m := n / 64 % 64) hg rfl rfl (by omega) (by omega)
    rw [show n / 4096 * 64 + n / 64 % 64 = n / 64 by omega] at h
    exact h
  have hfit2 : Vt.fits { X with u8need := 1, u8acc := n / 64 } (UInt8.ofNat (0x80 + n % 64)) =
      true := by
    rw [fits_of_one (v := { X with u8need := 1, u8acc := n / 64 }) rfl]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨d1, d2⟩
  have hp := prints_of_toNat (v := { X with u8need := 1, u8acc := n / 64 })
    (b := UInt8.ofNat (0x80 + n % 64)) hg
    (Or.inr ⟨by omega, by omega, rfl, by show ¬(n / 64 = 2 ∧ _); omega⟩)
  constructor
  · rw [told_cons, byteTold_ground_lead X l1 l2, Told.quiet_append]
    dsimp only
    rw [told_cons, e0, byteTold_lead_hold _ [UInt8.ofNat (0xE0 + n / 4096)] c1
      (cut_false (by simp) hfit1) rfl (by simp), Told.quiet_append]
    dsimp only
    rw [told_single, e1, byteTold_lead_last _ _ d1 (cut_false (by simp) hfit2) rfl, hp,
      rev3_vs16 h1 h2, vs16Dropped_of hg hu]
    congr 1
    exact ite_vs16 _ _ _ _ rfl
  · rw [feed3, e0, e1]
    have h := step_cont_last (v := { X with u8need := 1, u8acc := n / 64 }) (acc := n / 64)
      (m := n % 64) hg rfl rfl (by omega) (by omega) (by omega)
    rw [show n / 64 * 64 + n % 64 = n by omega] at h
    exact h

theorem char4_at {X : Vt} (hg : X.pstate = .ground) (hu : X.u8need = 0) {n : Nat}
    (h1 : 0x10000 ≤ n) (h2 : n ≤ 0x10FFFF) :
    (feed X .ground [UInt8.ofNat (0xF0 + n / 262144), UInt8.ofNat (0x80 + n / 4096 % 64),
          UInt8.ofNat (0x80 + n / 64 % 64), UInt8.ofNat (0x80 + n % 64)]).told =
        { scan := .ground,
          visible := [UInt8.ofNat (0xF0 + n / 262144), UInt8.ofNat (0x80 + n / 4096 % 64),
            UInt8.ofNat (0x80 + n / 64 % 64), UInt8.ofNat (0x80 + n % 64)] } ∧
      X.feed [UInt8.ofNat (0xF0 + n / 262144), UInt8.ofNat (0x80 + n / 4096 % 64),
          UInt8.ofNat (0x80 + n / 64 % 64), UInt8.ofNat (0x80 + n % 64)] =
        Vt.acceptChar { X with u8need := 0, u8acc := 0 } n := by
  obtain ⟨l1, l2⟩ := lead_range (k := 0xF0 + n / 262144) (by omega) (by omega)
  obtain ⟨c1, -⟩ := cont_range (m := n / 4096 % 64) (by omega)
  obtain ⟨d1, -⟩ := cont_range (m := n / 64 % 64) (by omega)
  obtain ⟨f1, f2⟩ := cont_range (m := n % 64) (by omega)
  have hb := u8_ofNat_toNat _ (show 0x80 + n % 64 < 256 by omega)
  have e0 := step_lead4 (m := n / 262144) hg hu (by omega)
  have hfit1 := fits_cont (v := { X with u8need := 3, u8acc := n / 262144 }) (k := 1)
    (acc := n / 262144) (m := n / 4096 % 64) rfl rfl (by omega) (by omega)
  have s1 : Vt.step { X with u8need := 3, u8acc := n / 262144 }
      (UInt8.ofNat (0x80 + n / 4096 % 64)) = { X with u8need := 2, u8acc := n / 4096 } := by
    have h := step_cont_more (v := { X with u8need := 3, u8acc := n / 262144 }) (k := 1)
      (acc := n / 262144) (m := n / 4096 % 64) hg rfl rfl (by omega) (by omega)
    rw [show n / 262144 * 64 + n / 4096 % 64 = n / 4096 by omega] at h
    exact h
  have hfit2 := fits_cont (v := { X with u8need := 2, u8acc := n / 4096 }) (k := 0)
    (acc := n / 4096) (m := n / 64 % 64) rfl rfl (by omega) (by omega)
  have s2 : Vt.step { X with u8need := 2, u8acc := n / 4096 } (UInt8.ofNat (0x80 + n / 64 % 64)) =
      { X with u8need := 1, u8acc := n / 64 } := by
    have h := step_cont_more (v := { X with u8need := 2, u8acc := n / 4096 }) (k := 0)
      (acc := n / 4096) (m := n / 64 % 64) hg rfl rfl (by omega) (by omega)
    rw [show n / 4096 * 64 + n / 64 % 64 = n / 64 by omega] at h
    exact h
  have hfit3 : Vt.fits { X with u8need := 1, u8acc := n / 64 } (UInt8.ofNat (0x80 + n % 64)) =
      true := by
    rw [fits_of_one (v := { X with u8need := 1, u8acc := n / 64 }) rfl]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨f1, f2⟩
  have hp := prints_of_toNat (v := { X with u8need := 1, u8acc := n / 64 })
    (b := UInt8.ofNat (0x80 + n % 64)) hg
    (Or.inr ⟨by omega, by omega, rfl, by show ¬(n / 64 = 2 ∧ _); omega⟩)
  constructor
  · rw [told_cons, byteTold_ground_lead X l1 l2, Told.quiet_append]
    dsimp only
    rw [told_cons, e0, byteTold_lead_hold _ [UInt8.ofNat (0xF0 + n / 262144)] c1
      (cut_false (by simp) hfit1) rfl (by simp), Told.quiet_append]
    dsimp only
    rw [told_cons, s1,
      byteTold_lead_hold _ [UInt8.ofNat (0x80 + n / 4096 % 64), UInt8.ofNat (0xF0 + n / 262144)]
        d1 (cut_false (by simp) hfit2) rfl (by simp), Told.quiet_append]
    dsimp only
    rw [told_single, s2, byteTold_lead_last_other _ _ f1 (cut_false (by simp) hfit3) rfl (by simp),
      hp]
    rfl
  · rw [feed4, e0, s1, s2]
    have h := step_cont_last (v := { X with u8need := 1, u8acc := n / 64 }) (acc := n / 64)
      (m := n % 64) hg rfl rfl (by omega) (by omega) (by omega)
    rw [show n / 64 * 64 + n % 64 = n by omega] at h
    exact h

/-- **A character from U+0080, fed between sequences and characters**: clients are shown its
bytes, but for a C1 control's and for VS16's when the terminal drops it, and the terminal prints
it, a C1 control ignored. -/
theorem char_at {X : Vt} (hg : X.pstate = .ground) (hu : X.u8need = 0) (c : Char)
    (hc : 0x80 ≤ c.toNat) :
    (feed X .ground (String.utf8EncodeChar c)).told =
        { scan := .ground,
          visible :=
            if c.toNat < 0xA0 ∨
                c = '\uFE0F' ∧
                  Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes X = true
            then []
            else String.utf8EncodeChar c } ∧
      X.feed (String.utf8EncodeChar c) =
        if c.toNat < 0xA0 then { X with u8need := 0, u8acc := 0, last := none }
        else Vt.print { X with u8need := 0, u8acc := 0 } c := by
  have hle := char_le c
  have hsur := char_not_surrogate c
  rw [char_bytes c hc]
  by_cases h2 : c.toNat < 0x800
  · have hne : c ≠ '\uFE0F' := fun h => absurd (eq_vs16.mp h) (by omega)
    rw [ite_eq_left h2]
    obtain ⟨t1, t2⟩ := char2_at hg hu hc h2
    refine ⟨?_, ?_⟩
    · rw [t1]
      simp only [hne, false_and, or_false]
    · rw [t2]
      by_cases hn : c.toNat < 0xA0
      · rw [ite_eq_left hn, ite_eq_left hn]
      · rw [ite_eq_right hn, ite_eq_right hn, acceptChar_toNat _ (by omega)]
  · rw [ite_eq_right h2]
    have hn : ¬c.toNat < 0xA0 := by omega
    by_cases h3 : c.toNat < 0x10000
    · rw [ite_eq_left h3]
      obtain ⟨t1, t2⟩ := char3_at hg hu (by omega) h3 hsur
      rw [t1, t2, ite_eq_right hn, acceptChar_toNat _ (by omega)]
      refine ⟨?_, rfl⟩
      simp only [hn, false_or, eq_vs16]
    · rw [ite_eq_right h3]
      have hne : c ≠ '\uFE0F' := fun h => absurd (eq_vs16.mp h) (by omega)
      obtain ⟨t1, t2⟩ := char4_at hg hu (by omega) hle
      rw [t1, t2, ite_eq_right hn, acceptChar_toNat _ (by omega)]
      refine ⟨?_, rfl⟩
      rw [ite_eq_right fun h => h.elim hn fun h' => hne h'.1]

/-- What clients are shown of a character as written: nothing for a C1 control and VS16, which
`Stream.visible` shows as the terminal draws it, else its bytes. -/
theorem char_shown (c : Char) :
    (Stream.Token.char c).shown =
      if c.toNat < 0xA0 ∨ c = '\uFE0F' then [] else String.utf8EncodeChar c := by
  rw [shown_eq]
  show release (Stream.charVerdict c) (String.utf8EncodeChar c) = _
  by_cases hv : c = '\uFE0F'
  · subst hv
    rw [ite_eq_left (Or.inr rfl), (char_widens _).mpr rfl]
    rfl
  · unfold Stream.charVerdict
    by_cases h : c.toNat < 0xA0
    · rw [ite_eq_left h, ite_eq_left (Or.inl h)]
      rfl
    · rw [ite_eq_right h,
        ite_eq_right (show ¬(c.toNat < 0xA0 ∨ c = '\uFE0F') from fun h' => h'.elim h hv)]
      split
      · rfl
      · split <;> rfl

theorem stray_shown (b : UInt8) : (Stream.Token.stray b).shown = [0xEF, 0xBF, 0xBD] := by
  rw [shown_eq]
  rfl

theorem tokenTold_char (c : Char) (w : Vt) (vis : Bytes) :
    tokenTold (.char c) w vis = { scan := .ground, visible := vis } := rfl

theorem tokenTold_stray (b : UInt8) (w : Vt) (vis : Bytes) :
    tokenTold (.stray b) w vis = { scan := .ground, visible := vis } := rfl

/-- A character from U+0080, fed between sequences and characters, as clients are shown it. -/
theorem char_told {v : Vt} (hb : v.atBoundary = true) (c : Char) (ht : (Stream.Token.char c).Ok) :
    (feed v .ground (Stream.Token.char c).bytes).told =
      tokenTold (.char c) (v.feed (Stream.Token.char c).bytes)
        (if c.toNat < 0xA0 ∨
            c = '\uFE0F' ∧
              Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes v = true
        then []
        else (Stream.Token.char c).bytes) := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  rw [tokenTold_char]
  exact (char_at hg hu c ht).1

/-- A character from U+0080, fed from any terminal: the scanner ends in ground, having told
nothing but what clients are shown. -/
theorem char_quiet (v : Vt) (c : Char) (ht : (Stream.Token.char c).Ok) :
    ∃ vis, (feed v .ground (Stream.Token.char c).bytes).told =
      tokenTold (.char c) (v.feed (Stream.Token.char c).bytes) vis := by
  obtain ⟨b0, b1, rest, hbytes, l1, l2, hconts⟩ := char_split c ht
  simp only [tokenTold_char]
  have hb : (Stream.Token.char c).bytes = b0 :: b1 :: rest := hbytes
  rw [hb, told_cons, byteTold_ground_lead v l1 l2, Told.quiet_append]
  dsimp only
  rcases lead_any v (UInt8.le_trans (by decide) l1) with hz | ⟨X, hg, hu, he⟩
  · obtain ⟨c1, c2⟩ := hconts b1 List.mem_cons_self
    have hcut : ((v.step b0).u8need == 0 || !(v.step b0).fits b1) = true := by simp [hz]
    rw [told_cons, byteTold_lead_cut _ _ c1 c2 hcut]
    dsimp only
    obtain ⟨vis, hv⟩ :=
      told_ground_conts rest ((v.step b0).step b1) fun b hb => hconts b (List.mem_cons_of_mem _ hb)
    rw [hv]
    exact ⟨_, rfl⟩
  · rw [he]
    have hX := (char_at hg hu c ht).1
    rw [hbytes, told_cons, byteTold_ground_lead X l1 l2, Told.quiet_append] at hX
    dsimp only at hX
    exact ⟨_, hX⟩

/-- A byte that begins no character, fed from any terminal, as clients are shown it. -/
theorem stray_told (v : Vt) (b : UInt8) (ht : (Stream.Token.stray b).Ok) :
    (feed v .ground (Stream.Token.stray b).bytes).told =
      tokenTold (.stray b) (v.feed (Stream.Token.stray b).bytes)
        (if (v.u8need == 0 || !v.fits b) = true then [0xEF, 0xBF, 0xBD] else [b]) := by
  rw [tokenTold_stray, show (Stream.Token.stray b).bytes = [b] from rfl, told_single,
    byteTold_ground_stray v ht]

/-- A byte that begins no character, fed between sequences and characters, as clients are shown
it: U+FFFD. -/
theorem stray_told_at {v : Vt} (hb : v.atBoundary = true) (b : UInt8)
    (ht : (Stream.Token.stray b).Ok) :
    (feed v .ground (Stream.Token.stray b).bytes).told =
      tokenTold (.stray b) (v.feed (Stream.Token.stray b).bytes) (Stream.Token.stray b).shown := by
  obtain ⟨-, hu⟩ := Conform.boundary hb
  have hi : (v.u8need == 0 || !v.fits b) = true := by simp [hu]
  rw [stray_told v b ht, stray_shown, ite_eq_left hi]

/-! ### What the terminal makes of them -/

/-- **A character from U+0080, fed between sequences and characters, keeps the title and leaves the
terminal between them.** -/
theorem char_vt {v : Vt} (hb : v.atBoundary = true) (c : Char) (ht : (Stream.Token.char c).Ok) :
    (v.feed (Stream.Token.char c).bytes).title = v.title ∧
      (v.feed (Stream.Token.char c).bytes).atBoundary = true := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  have hbytes : (Stream.Token.char c).bytes = String.utf8EncodeChar c := rfl
  rw [hbytes, (char_at hg hu c ht).2]
  by_cases hn : c.toNat < 0xA0
  · rw [ite_eq_left hn]
    exact ⟨rfl, Conform.atBoundary_of hg rfl⟩
  · rw [ite_eq_right hn]
    exact ⟨Conform.tt_print _ c,
      Conform.atBoundary_of ((ps_print _ c).trans hg) ((un_print _ c).trans rfl)⟩

/-- The terminal prints U+FFFD for a byte that begins no character, fed between sequences and
characters. -/
theorem stray_feed {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (b : UInt8)
    (ht : (Stream.Token.stray b).Ok) : v.feed [b] = v.print '�' := by
  simp only [Stream.Token.Ok] at ht
  have hp : v.prints b = true := by
    unfold Vt.prints
    simp [hg, hu, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at ht ⊢
    omega
  rw [feed1, step_of_ground_quiet b hg hu, hp, settle_true]
  unfold Vt.stepGround
  have e1 : (b == 0x1B) = false := by u8
  have e2 : ¬b < 0x20 := by u8
  have e3 : (b == 0x7F) = false := by u8
  have e4 : ¬b < 0x80 := by u8
  have e5 : (v.u8need != 0) = false := by simp [hu]
  simp only [e1, e2, e3, e4, e5, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : b < 0xC2
  · simp only [h1, ↓reduceIte]
  · have h2 : ¬b < 0xE0 := by u8
    have h3 : ¬b < 0xF0 := by u8
    have h4 : ¬b < 0xF5 := by u8
    simp only [h1, h2, h3, h4, ↓reduceIte]

/-- **A byte that begins no character, fed between sequences and characters, keeps the title and
leaves the terminal between them.** -/
theorem stray_vt {v : Vt} (hb : v.atBoundary = true) (b : UInt8) (ht : (Stream.Token.stray b).Ok) :
    (v.feed (Stream.Token.stray b).bytes).title = v.title ∧
      (v.feed (Stream.Token.stray b).bytes).atBoundary = true := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  rw [show (Stream.Token.stray b).bytes = [b] from rfl, stray_feed hg hu b ht]
  exact ⟨Conform.tt_print _ _,
    Conform.atBoundary_of ((ps_print _ _).trans hg) ((un_print _ _).trans hu)⟩

/-! ## What a token tells, and where it leaves the terminal -/

/-- A token that may be written raised keeps the title. -/
theorem raisable_retitle {t : Stream.Token} (h : t.Raisable) (title : String) :
    Stream.Token.retitle title t = title := by
  cases t <;>
    first
    | rfl
    | exact False.elim h

/-- **What any token tells, fed from ground from any terminal**: the scanner back in ground, the
token's reply, whether it asks, its notice, its mark and its progress, and what clients are shown:
what the token shows (`Token.shown`) when it stands alone (`Token.Standalone`), and, fed between
sequences and characters, when it is neither REP (`Verdict.repeated`), restated
(`Verdict.restates`) nor VS16 (`Verdict.widens`), VS16 as written unless the terminal drops it
(`Stream.dropsVs16`), what the terminal reads it as from the modes it holds and what XTSAVE saved
in it (`Restate.bytes`) when it is restated, and the character the terminal repeats when it is
REP. -/
theorem token_sent (v : Vt) (t : Stream.Token) (ht : t.Ok) :
    ∃ vis, (feed v .ground t.bytes).told = tokenTold t (v.feed t.bytes) vis ∧
      (t.Standalone → vis = t.shown) ∧
      (v.atBoundary = true → t.verdict ≠ .repeated → (∀ r, t.verdict ≠ .restates r) →
        t.verdict ≠ .widens → vis = t.shown) ∧
      (v.atBoundary = true → t.verdict = .widens →
        vis =
          if Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes v then []
          else t.bytes) ∧
      (v.atBoundary = true → ∀ r, t.verdict = .restates r →
        vis = r.bytes v.getModes v.getSlots) ∧
      (v.atBoundary = true → t.verdict = .repeated →
        vis = repSeen v v.last t.repCount (v.colCount * v.rowCount)) := by
  have of_tells : (∀ c, t ≠ .char c) → (∃ vis, Tells v t vis) → ∃ vis,
      (feed v .ground t.bytes).told = tokenTold t (v.feed t.bytes) vis ∧
        (t.Standalone → vis = t.shown) ∧
        (v.atBoundary = true → t.verdict ≠ .repeated → (∀ r, t.verdict ≠ .restates r) →
          t.verdict ≠ .widens → vis = t.shown) ∧
        (v.atBoundary = true → t.verdict = .widens →
          vis =
            if Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes v then []
            else t.bytes) ∧
        (v.atBoundary = true → ∀ r, t.verdict = .restates r →
          vis = r.bytes v.getModes v.getSlots) ∧
        (v.atBoundary = true → t.verdict = .repeated →
          vis = repSeen v v.last t.repCount (v.colCount * v.rowCount)) :=
    fun hc ⟨vis, h⟩ =>
      ⟨vis, h.1, fun hs => h.2.1 hs.1 hs.2.1, fun _ hr hq _ => h.2.1 hr hq,
        fun _ hw => absurd hw (ne_widens_of_ne_char ht hc), h.2.2.1, h.2.2.2⟩
  cases t with
  | text c =>
    exact of_tells (fun _ h => Stream.Token.noConfusion h) ⟨_, text_told v c ht,
      fun _ _ => rfl,
      fun _ r h => absurd h (verdict_ne_restates (by simp [Stream.Token.unowned])),
      fun _ h => absurd h (verdict_ne (by simp [Stream.Token.unowned]))⟩
  | control b =>
    exact of_tells (fun _ h => Stream.Token.noConfusion h) ⟨_, control_told v b ht,
      fun _ _ => rfl,
      fun _ r h => absurd h (verdict_ne_restates (control_ne_restates b r)),
      fun _ h => absurd h (verdict_ne (control_ne_rep b))⟩
  | csi m ps f =>
    exact of_tells (fun _ h => Stream.Token.noConfusion h) (csi_tells v m ps f ht)
  | osc p st =>
    exact of_tells (fun _ h => Stream.Token.noConfusion h) ⟨_, osc_told v p st ht,
      fun _ _ => rfl,
      fun _ r h => absurd h (verdict_ne_restates (osc_ne_restates p r)),
      fun _ h => absurd h (verdict_ne (osc_ne_rep p))⟩
  | str i d =>
    exact of_tells (fun _ h => Stream.Token.noConfusion h) ⟨_, str_told v i d ht,
      fun _ _ => rfl,
      fun _ r h => absurd h (verdict_ne_restates (str_ne_restates i d r)),
      fun _ h => absurd h (verdict_ne (str_ne_rep i d))⟩
  | esc f => exact of_tells (fun _ h => Stream.Token.noConfusion h) (esc_tells v f ht)
  | raised t i =>
    exact of_tells (fun _ h => Stream.Token.noConfusion h) (raised_both v t i ht).1
  | seq ps is f =>
    exact of_tells (fun _ h => Stream.Token.noConfusion h) (seq_tells v ps is f ht)
  | escSeq is f =>
    exact of_tells (fun _ h => Stream.Token.noConfusion h) (escSeq_tells v is f ht)
  | char c =>
    obtain ⟨vis, h⟩ := char_quiet v c ht
    have hv : v.atBoundary = true →
        vis =
          if c.toNat < 0xA0 ∨
              c = '\uFE0F' ∧
                Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes v = true
          then []
          else (Stream.Token.char c).bytes := fun hb =>
      (congrArg Told.visible h).symm.trans (congrArg Told.visible (char_told hb c ht))
    refine ⟨vis, h, fun hs => absurd rfl (hs.2.2.1 c), fun hb _ _ hw => ?_, fun hb hw => ?_,
      fun _ r h' => absurd h' (verdict_ne_restates (char_ne_restates c r)),
      fun _ h' => absurd h' (verdict_ne (char_ne_rep c))⟩
    · have hne : c ≠ '\uFE0F' := fun e => hw (by rw [e]; exact vs16_verdict)
      rw [hv hb, char_shown]
      exact ite_cond_congr (propext ⟨fun h => h.elim .inl fun h' => .inr h'.1,
        fun h => h.elim .inl fun h' => absurd h' hne⟩)
    · obtain rfl : c = '\uFE0F' := (char_widens c).mp hw
      rw [hv hb]
      exact ite_cond_congr (propext ⟨fun h => h.elim (fun h' => absurd h' (by decide)) And.right,
        fun h => .inr ⟨rfl, h⟩⟩)
  | stray b =>
    refine ⟨_, stray_told v b ht, fun hs => absurd rfl (hs.2.2.2 b), fun hb _ _ _ => ?_,
      fun _ hw => absurd hw (ne_widens_of_ne_char ht fun _ h => Stream.Token.noConfusion h),
      fun _ r h' => absurd h' (verdict_ne_restates (by simp [Stream.Token.unowned])),
      fun _ h' => absurd h' (verdict_ne (by simp [Stream.Token.unowned]))⟩
    exact (congrArg Told.visible (stray_told v b ht)).symm.trans
      (congrArg Told.visible (stray_told_at hb b ht))

/-- Bytes from space to `?` within a control sequence keep it one, with no character pending, and
keep the title. -/
theorem feed_csi_keeps : ∀ (bs : Bytes) (w : Vt) (s : CsiState), w.pstate = .csi s →
    w.u8need = 0 → (∀ b ∈ bs, 0x20 ≤ b ∧ b ≤ 0x3F) →
      ∃ s', (w.feed bs).pstate = .csi s' ∧ (w.feed bs).u8need = 0 ∧ (w.feed bs).title = w.title
  | [], _, s, hw, hu, _ => ⟨s, hw, hu, rfl⟩
  | b :: bs, w, s, hw, hu, hb => by
    obtain ⟨h1, h2⟩ := hb b List.mem_cons_self
    obtain ⟨s1, e1, -, -⟩ := step_csi_body w hw hu h1 h2
    show ∃ s', ((w.step b).feed bs).pstate = .csi s' ∧ ((w.step b).feed bs).u8need = 0 ∧
      ((w.step b).feed bs).title = w.title
    rw [e1]
    exact feed_csi_keeps bs _ s1 rfl hu fun c hc => hb c (List.mem_cons_of_mem b hc)

/-- A final byte ends a control sequence with an intermediate byte as `Vt.csiInterEnd` does,
leaving REP nothing to repeat. -/
theorem csi_inter_step_eq {v : Vt} {s : CsiState} (b : UInt8) (hg : v.pstate = .csi s)
    (hu : v.u8need = 0) (hi : s.inter ≠ 0) (h1 : 0x40 ≤ b) (h2 : b ≤ 0x7E) :
    v.step b = { v.csiInterEnd s b with last := none } := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := csi_final_guards b h1 h2
  obtain ⟨hf, hc, hh⟩ := plain_of_bounds h1 h2
  rw [step_of_csi_quiet b hg hu]
  unfold Vt.stepCsi
  dsimp only
  rw [hf, hc, ite_eq_right Bool.false_ne_true, ite_eq_right hh]
  rw [ite_eq_right (by simp [g1]), ite_eq_right (by simp [g2]), ite_eq_right (by simp [g3]),
    ite_eq_right (by simp [g4]), ite_eq_right (by simp [g5]), ite_eq_left g6]
  rw [ite_eq_left (by simp [hi])]
  exact settle_false (ps_csiInterEnd _ _ _) ((un_csiInterEnd _ _ _).trans hu)

/-- A control sequence's end keeps the title. -/
theorem csiFinish_title (w : Vt) (s : CsiState) (f : UInt8) : (w.csiFinish s f).title = w.title := by
  unfold Vt.csiFinish
  exact Conform.tt_csiDispatch _ _ _

/-- …and so does the end of one with an intermediate byte. -/
theorem csiInterEnd_title (w : Vt) (s : CsiState) (f : UInt8) :
    (w.csiInterEnd s f).title = w.title := by
  unfold Vt.csiInterEnd Vt.softReset
  dsimp only
  split <;> rfl

/-- A control sequence written by its bytes, fed between sequences and characters, keeps the
title and leaves the terminal between sequences, with nothing for REP to repeat. -/
theorem seq_vt {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (ps is : Bytes) (f : UInt8)
    (ht : (Stream.Token.seq ps is f).Ok) :
    (v.feed (Stream.Token.seq ps is f).bytes).title = v.title ∧
      (v.feed (Stream.Token.seq ps is f).bytes).pstate = .ground ∧
      (v.feed (Stream.Token.seq ps is f).bytes).u8need = 0 ∧
      (v.feed (Stream.Token.seq ps is f).bytes).last = none := by
  obtain ⟨hps, -, his, hf1, hf2⟩ := ht
  have hbytes : (Stream.Token.seq ps is f).bytes = [0x1B, 0x5B] ++ (ps ++ is) ++ [f] := by
    simp [Stream.Token.bytes]
  have hb : ∀ b ∈ ps ++ is, 0x20 ≤ b ∧ b ≤ 0x3F := by
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact ⟨UInt8.le_trans (by decide) (hps b h).1, (hps b h).2⟩
    · exact his b h
  rw [hbytes, Vt.feed_append, Vt.feed_append, keeps_csi_open hg hu, feed1]
  obtain ⟨s', e1, e2, e3⟩ := feed_csi_keeps (ps ++ is) { v with pstate := .csi {} } {} rfl hu hb
  by_cases hi : s'.inter = 0
  · rw [csi_final_step_eq f e1 e2 hi hf1 hf2]
    exact ⟨(csiFinish_title _ s' f).trans e3, by unfold Vt.csiFinish; rfl,
      (un_csiFinish _ s' f).trans e2, rfl⟩
  · rw [csi_inter_step_eq f e1 e2 hi hf1 hf2]
    exact ⟨(csiInterEnd_title _ s' f).trans e3, ps_csiInterEnd _ s' f,
      (un_csiInterEnd _ s' f).trans e2, rfl⟩

/-- Intermediate bytes after an ESC keep the terminal collecting them, with no character pending,
and keep the title. -/
theorem escInter_run_title : ∀ (js : Bytes) (w : Vt) (x : UInt8), w.pstate = .escInter x →
    w.u8need = 0 → (∀ b ∈ js, 0x20 ≤ b ∧ b ≤ 0x2F) →
      ∃ y, (w.feed js).pstate = .escInter y ∧ (w.feed js).u8need = 0 ∧
        (w.feed js).title = w.title
  | [], _, x, hw, hz, _ => ⟨x, hw, hz, rfl⟩
  | j :: js, w, _, hw, hz, hj => by
    obtain ⟨hj1, hj2⟩ := hj j List.mem_cons_self
    obtain ⟨e1, e2⟩ := escInter_inter hw hz hj1 hj2
    have e3 : (w.step j).title = w.title :=
      (step_escInter_pending j hw (by u8) (fun ⟨h, _⟩ => absurd h (by u8)) (by u8) (by u8)
        (by u8)).2
    obtain ⟨y, f1, f2, f3⟩ :=
      escInter_run_title js (w.step j) 0 e1 e2 fun b hb => hj b (List.mem_cons_of_mem _ hb)
    exact ⟨y, f1, f2, f3.trans e3⟩

/-- A final byte after an ESC's intermediate bytes ends the sequence: the terminal back in ground,
with no character pending, nothing for REP to repeat, and the title kept. -/
theorem escInter_final {w : Vt} {y : UInt8} (hw : w.pstate = .escInter y) (hz : w.u8need = 0)
    {f : UInt8} (h1 : 0x30 ≤ f) (h2 : f ≤ 0x7E) :
    (w.step f).title = w.title ∧ (w.step f).pstate = .ground ∧ (w.step f).u8need = 0 ∧
      (w.step f).last = none := by
  rw [step_of_escInter_quiet f hw hz, stepEscInter_final _ y f h1 h2]
  split
  · exact ⟨rfl, rfl, hz, by simp [hz]⟩
  · split
    · exact ⟨rfl, rfl, hz, by simp [hz]⟩
    · exact ⟨rfl, rfl, hz, by simp [hz]⟩

/-- An escape sequence with intermediate bytes, fed between sequences and characters, keeps the
title and leaves the terminal between sequences, with nothing for REP to repeat. -/
theorem escSeq_vt {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (is : Bytes) (f : UInt8)
    (ht : (Stream.Token.escSeq is f).Ok) :
    (v.feed (Stream.Token.escSeq is f).bytes).title = v.title ∧
      (v.feed (Stream.Token.escSeq is f).bytes).pstate = .ground ∧
      (v.feed (Stream.Token.escSeq is f).bytes).u8need = 0 ∧
      (v.feed (Stream.Token.escSeq is f).bytes).last = none := by
  obtain ⟨hne, hi, hf1, hf2⟩ := ht
  obtain ⟨i₁, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨h1, h2⟩ := hi i₁ List.mem_cons_self
  have hbytes : (Stream.Token.escSeq (i₁ :: rest) f).bytes = [0x1B, i₁] ++ rest ++ [f] := by
    simp [Stream.Token.bytes]
  rw [hbytes, Vt.feed_append, Vt.feed_append, feed2, esc_step_eq hg hu,
    step_esc_intermediate (v := { v with pstate := .esc }) i₁ rfl h1 h2,
    abortUtf8_of_uz (v := { v with pstate := .esc }) i₁ hu, feed1]
  obtain ⟨y, e1, e2, e3⟩ :=
    escInter_run_title rest { { v with pstate := .esc } with pstate := .escInter i₁ } i₁ rfl hu
      fun b hb => hi b (List.mem_cons_of_mem _ hb)
  obtain ⟨k1, k2, k3, k4⟩ := escInter_final e1 e2 hf1 hf2
  exact ⟨k1.trans e3, k2, k3, k4⟩

/-- **Where a token leaves the terminal, fed between sequences and characters**: the title as the
token sets it (`Token.retitle`), and the terminal again between sequences and characters. -/
theorem token_vt {v : Vt} (hb : v.atBoundary = true) (t : Stream.Token) (ht : t.Ok) :
    (v.feed t.bytes).title = Stream.Token.retitle v.title t ∧
      (v.feed t.bytes).atBoundary = true := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  induction t with
  | text c =>
    obtain ⟨h1, h2⟩ := ht
    have hb' : (UInt8.ofNat c.toNat).toNat = c.toNat := by
      simp [UInt8.toNat_ofNat']; omega
    rw [Stream.Token.bytes,
      Conform.print_feed _ (by simp [UInt8.le_iff_toNat_le, hb']; omega)
        (by simp [UInt8.lt_iff_toNat_lt, hb']; omega) hg hu,
      hb', acceptChar_toNat v (c := c) (by omega)]
    exact ⟨Conform.tt_print v c,
      Conform.atBoundary_of ((ps_print v c).trans hg) ((un_print v c).trans hu)⟩
  | control b =>
    rw [Stream.Token.bytes]
    rcases ht with ⟨h1, h2⟩ | rfl
    · rw [Conform.ctl_feed b h1 h2 hg hu]
      exact ⟨Conform.tt_ctl v b,
        Conform.atBoundary_of ((ps_ctl v b).trans hg) ((un_ctl v b).trans hu)⟩
    · rw [Conform.del_feed hg hu]
      exact ⟨rfl, hb⟩
  | csi m ps f =>
    obtain ⟨t, p, he⟩ := Conform.csi_token_feed hg hu m ps f ht
    rw [he]
    exact ⟨Conform.tt_csiDispatch { v with pstate := p } t f,
      Conform.atBoundary_of rfl ((un_csiDispatch { v with pstate := p } t f).trans hu)⟩
  | osc pl st =>
    rw [Conform.osc_token_feed hg hu pl st ht]
    obtain ⟨e1, e2, e3⟩ :=
      Conform.oscFinish_title { v with pstate := .osc (#[] ++ pl.toArray) false }
        (#[] ++ pl.toArray) st
    refine ⟨?_, Conform.atBoundary_of e2 (e3.trans hu)⟩
    rw [e1]
    simp
  | str i d =>
    obtain ⟨hi, hd⟩ := ht
    have hs : ∃ sos, v.feed [0x1B, i] = { v with pstate := .str sos false } := by
      rw [Conform.esc_feed i hg hu]
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
      · exact ⟨false, rfl⟩
    obtain ⟨sos, hs⟩ := hs
    rw [Stream.Token.bytes, Conform.str_feed [0x1B, i] d hg hu hd hs]
    exact ⟨rfl, hb⟩
  | esc f =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ht
    rw [Stream.Token.bytes, Conform.esc_feed f hg hu]
    by_cases hc : f = 0x63
    · subst hc
      exact ⟨rfl, rfl⟩
    · have hw := Conform.esc_rest { v with pstate := .esc } f hu h1 h2 h3 h4 h5 h6 h7 h8 hc
      rw [settle_false hw.2.1 hw.2.2]
      exact ⟨hw.1, Conform.atBoundary_of hw.2.1 hw.2.2⟩
  | raised t i ih =>
    rw [raised_feed v t i ht]
    obtain ⟨h1, h2⟩ := ih ht.1
    exact ⟨h1.trans (raisable_retitle ht.2.1 _), h2⟩
  | seq ps is f =>
    obtain ⟨k1, k2, k3, -⟩ := seq_vt hg hu ps is f ht
    exact ⟨k1, Conform.atBoundary_of k2 k3⟩
  | escSeq is f =>
    obtain ⟨k1, k2, k3, -⟩ := escSeq_vt hg hu is f ht
    exact ⟨k1, Conform.atBoundary_of k2 k3⟩
  | char c => exact char_vt hb c ht
  | stray b => exact stray_vt hb b ht

/-- What clients are shown of a stream whose first token is neither REP, restated nor VS16, fed
from any state of any terminal: what that token shows, then the rest, after it. -/
theorem visible_cons_other {V : Type} (feed : V → Bytes → V) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes)
    (getSlots : V → Vt.Slots) (repeats : V → Option Char) (v : V) {t : Stream.Token}
    (ts : List Stream.Token) (h : t.verdict ≠ .repeated) (h' : ∀ r, t.verdict ≠ .restates r)
    (h'' : t.verdict ≠ .widens) :
    Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats v (t :: ts) =
      t.shown ++
        Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats
          (feed v t.bytes) ts := by
  simp only [Stream.visible]
  congr 1
  cases hv : t.verdict <;> cases repeats v <;>
    first
    | exact absurd hv h
    | exact absurd hv (h' _)
    | exact absurd hv h''
    | rfl

/-- What clients are shown of a stream whose first token is REP, fed from any state of any
terminal: the character the terminal repeats, then the rest, after it. -/
theorem visible_cons_rep {V : Type} (feed : V → Bytes → V) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes)
    (getSlots : V → Vt.Slots) (repeats : V → Option Char) (v : V) {t : Stream.Token}
    (ts : List Stream.Token) (h : t.verdict = .repeated) :
    Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats v (t :: ts) =
      repSeenOf feed colCount cursorPos getModes v (repeats v) t.repCount
          (colCount v * rowCount v) ++
        Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats
          (feed v t.bytes) ts := by
  simp only [Stream.visible]
  congr 1
  rw [h]
  cases repeats v <;> rfl

/-- What clients are shown of a stream whose first token is restated, fed from any state of any
terminal: what the terminal reads that token as from the modes it holds and what XTSAVE saved in
it as the token comes, then the rest, after it. -/
theorem visible_cons_restates {V : Type} (feed : V → Bytes → V) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes)
    (getSlots : V → Vt.Slots) (repeats : V → Option Char) (v : V) {t : Stream.Token}
    (ts : List Stream.Token) {r : Stream.Restate} (h : t.verdict = .restates r) :
    Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats v (t :: ts) =
      r.bytes (getModes v) (getSlots v) ++
        Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats
          (feed v t.bytes) ts := by
  simp only [Stream.visible]
  congr 1
  simp only [h]

/-- What clients are shown of a stream whose first token is VS16, fed from any state of any
terminal: nothing when the terminal drops it, else its bytes, then the rest, after it. -/
theorem visible_cons_widens {V : Type} (feed : V → Bytes → V) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes)
    (getSlots : V → Vt.Slots) (repeats : V → Option Char) (v : V) {t : Stream.Token}
    (ts : List Stream.Token) (h : t.verdict = .widens) :
    Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats v (t :: ts) =
      (if Stream.dropsVs16 feed colCount getRow cursorPos getModes v then [] else t.bytes) ++
        Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats
          (feed v t.bytes) ts := by
  simp only [Stream.visible]
  congr 1
  simp only [h]

/-- What clients are shown of a stream whose first token is neither REP, restated nor VS16: what
that token shows, then the rest, after it. -/
theorem visible_other (v : Vt) {t : Stream.Token} (ts : List Stream.Token)
    (h : t.verdict ≠ .repeated) (h' : ∀ r, t.verdict ≠ .restates r) (h'' : t.verdict ≠ .widens) :
    Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes Vt.getSlots
        Vt.repeats v (t :: ts) =
      t.shown ++
        Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
          Vt.getSlots Vt.repeats (v.feed t.bytes) ts :=
  visible_cons_other _ _ _ _ _ _ _ _ v ts h h' h''

/-- What clients are shown of a stream whose first token is REP: the character the terminal
repeats, then the rest, after it. -/
theorem visible_rep (v : Vt) {t : Stream.Token} (ts : List Stream.Token)
    (h : t.verdict = .repeated) :
    Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes Vt.getSlots
        Vt.repeats v (t :: ts) =
      repSeen v v.last t.repCount (v.colCount * v.rowCount) ++
        Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
          Vt.getSlots Vt.repeats (v.feed t.bytes) ts :=
  visible_cons_rep _ _ _ _ _ _ _ _ v ts h

/-- What clients are shown of a stream whose first token is restated: what the terminal reads it
as from the modes it holds and what XTSAVE saved in it, then the rest, after it. -/
theorem visible_restates (v : Vt) {t : Stream.Token} (ts : List Stream.Token)
    {r : Stream.Restate} (h : t.verdict = .restates r) :
    Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes Vt.getSlots
        Vt.repeats v (t :: ts) =
      r.bytes v.getModes v.getSlots ++
        Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
          Vt.getSlots Vt.repeats (v.feed t.bytes) ts :=
  visible_cons_restates _ _ _ _ _ _ _ _ v ts h

/-- What clients are shown of a stream whose first token is VS16: nothing when the terminal drops
it, else its bytes, then the rest, after it. -/
theorem visible_widens (v : Vt) {t : Stream.Token} (ts : List Stream.Token)
    (h : t.verdict = .widens) :
    Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes Vt.getSlots
        Vt.repeats v (t :: ts) =
      (if Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes v then []
        else t.bytes) ++
        Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
          Vt.getSlots Vt.repeats (v.feed t.bytes) ts :=
  visible_cons_widens _ _ _ _ _ _ _ _ v ts h

/-! ## A stream of whole tokens -/

theorem notice_foldl (ts : List Stream.Token) (acc : Option Bytes) :
    ts.foldl (fun n t => t.notice.or n) acc =
      (ts.foldl (fun n t => t.notice.or n) none).or acc := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (t.notice.or none), Option.or_assoc]
    simp

theorem progress_foldl (ts : List Stream.Token) (acc : Option (Option Progress)) :
    ts.foldl (fun p t => t.progress.or p) acc =
      (ts.foldl (fun p t => t.progress.or p) none).or acc := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (t.progress.or none), Option.or_assoc]
    simp

/-- The progress a program has declared after a stream, from `p`: the last report's state, as
`Token.reprogress` folds it. -/
theorem reprogress_foldl (ts : List Stream.Token) (p : Option Progress) :
    ((ts.foldl (fun q t => t.progress.or q) none).getD p) = ts.foldl Stream.Token.reprogress p := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons, List.foldl_cons, progress_foldl, ← ih]
    cases h : (ts.foldl (fun q t => t.progress.or q) none) <;> cases ht : t.progress <;>
      simp [Stream.Token.reprogress, ht]

/-- **What a stream of whole tokens tells but what clients are shown, fed from ground from any
terminal**: the scanner back in ground, each token's reply from the terminal it leaves, their
marks, whether any asks, the last notice and the last progress report. -/
theorem stream_heard (v : Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    (feed v .ground (ts.flatMap Stream.Token.bytes)).told.scan = .ground ∧
      (feed v .ground (ts.flatMap Stream.Token.bytes)).told.replies =
        Stream.replies Vt.feed Vt.colCount Vt.rowCount Vt.cursorPos Vt.getModes stick
          versionNumber v ts ∧
      (feed v .ground (ts.flatMap Stream.Token.bytes)).told.marks =
        ts.filterMap Stream.Token.mark ∧
      (feed v .ground (ts.flatMap Stream.Token.bytes)).told.asks = ts.any Stream.Token.asks ∧
      (feed v .ground (ts.flatMap Stream.Token.bytes)).told.notice = Stream.notice ts ∧
      (feed v .ground (ts.flatMap Stream.Token.bytes)).told.progress =
        ts.foldl (fun p t => t.progress.or p) none := by
  induction ts generalizing v with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨vis, ht, -⟩ := token_sent v t (ok t List.mem_cons_self)
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ :=
      ih (v.feed t.bytes) fun t' h => ok t' (List.mem_cons_of_mem _ h)
    have hs : (feed v .ground t.bytes).scan = .ground := by rw [← told_scan, ht]; rfl
    rw [List.flatMap_cons, told_append, ht, hs]
    simp only [Told.append, tokenTold]
    refine ⟨i1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [i2]
      rfl
    · rw [i3]
      cases h : t.mark <;> simp [h]
    · rw [i4]
      rfl
    · rw [i5]
      unfold Stream.notice
      rw [List.foldl_cons, notice_foldl ts (t.notice.or none)]
      simp
    · rw [i6, List.foldl_cons, progress_foldl ts (t.progress.or none)]
      simp

/-- **What clients are shown of a stream of whole tokens, fed from ground between sequences and
characters**: what each token shows, REP the character the terminal repeats, a token restated
what the terminal reads it as from the modes it holds and what XTSAVE saved in it, and VS16 as
written unless the terminal drops it. -/
theorem stream_visible_at {v : Vt} (hb : v.atBoundary = true) (ts : List Stream.Token)
    (ok : ∀ t ∈ ts, t.Ok) :
    (feed v .ground (ts.flatMap Stream.Token.bytes)).told.visible =
      Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
        Vt.getSlots Vt.repeats v ts := by
  induction ts generalizing v with
  | nil => rfl
  | cons t ts ih =>
    have okt := ok t List.mem_cons_self
    have okr : ∀ t' ∈ ts, t'.Ok := fun t' h => ok t' (List.mem_cons_of_mem _ h)
    obtain ⟨-, hb'⟩ := token_vt hb t okt
    obtain ⟨vis, e1, -, e2, e5, e4, e3⟩ := token_sent v t okt
    have hs : (feed v .ground t.bytes).scan = .ground := by rw [← told_scan, e1]; rfl
    by_cases hr : t.verdict = .repeated
    · rw [List.flatMap_cons, told_append, e1, hs, visible_rep v ts hr, e3 hb hr]
      simp only [Told.append, tokenTold]
      rw [ih hb' okr]
    · by_cases hq : ∃ r, t.verdict = .restates r
      · obtain ⟨r, hq⟩ := hq
        rw [List.flatMap_cons, told_append, e1, hs, visible_restates v ts hq, e4 hb r hq]
        simp only [Told.append, tokenTold]
        rw [ih hb' okr]
      · have hq' : ∀ r, t.verdict ≠ .restates r := fun r h => hq ⟨r, h⟩
        by_cases hw : t.verdict = .widens
        · rw [List.flatMap_cons, told_append, e1, hs, visible_widens v ts hw, e5 hb hw]
          simp only [Told.append, tokenTold]
          rw [ih hb' okr]
        · rw [List.flatMap_cons, told_append, e1, hs, visible_other v ts hr hq' hw,
            e2 hb hr hq' hw]
          simp only [Told.append, tokenTold]
          rw [ih hb' okr]

/-- **What clients are shown of a stream of whole tokens that stand alone, fed from ground from
any terminal**: what each token shows. -/
theorem stream_visible_free (v : Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok)
    (alone : ∀ t ∈ ts, t.Standalone) :
    (feed v .ground (ts.flatMap Stream.Token.bytes)).told.visible =
      Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
        Vt.getSlots Vt.repeats v ts := by
  induction ts generalizing v with
  | nil => rfl
  | cons t ts ih =>
    have hst := alone t List.mem_cons_self
    have okt := ok t List.mem_cons_self
    obtain ⟨vis, e1, ev, -⟩ := token_sent v t okt
    rw [ev hst] at e1
    have hs : (feed v .ground t.bytes).scan = .ground := by rw [← told_scan, e1]; rfl
    rw [List.flatMap_cons, told_append, e1, hs,
      visible_other v ts hst.1 hst.2.1 (ne_widens_of_ne_char okt hst.2.2.1)]
    simp only [Told.append, tokenTold]
    rw [ih (v.feed t.bytes) (fun t' h => ok t' (List.mem_cons_of_mem _ h))
      fun t' h => alone t' (List.mem_cons_of_mem _ h)]

/-- **What a stream of whole tokens is shown and answered, fed from ground**: from any terminal,
the replies and marks of its tokens; and what clients are shown, `Stream.visible`, between
sequences and characters, or from any terminal when every token stands alone. -/
theorem stream_sent (v : Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
        (feed v .ground (ts.flatMap Stream.Token.bytes)).visible =
          Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
            Vt.getSlots Vt.repeats v ts) ∧
      (feed v .ground (ts.flatMap Stream.Token.bytes)).replies =
        Stream.replies Vt.feed Vt.colCount Vt.rowCount Vt.cursorPos Vt.getModes stick
          versionNumber v ts ∧
      (feed v .ground (ts.flatMap Stream.Token.bytes)).marks = ts.filterMap Stream.Token.mark := by
  obtain ⟨-, h2, h3, -, -, -⟩ := stream_heard v ts ok
  refine ⟨fun h => ?_, h2, h3⟩
  rcases h with hb | alone
  · exact stream_visible_at hb ts ok
  · exact stream_visible_free v ts ok alone

/-- **Whether a stream of whole tokens asks, and the last notice it posts, fed from ground from
any terminal**, beside the terminal it leaves. -/
theorem heard_sent (v : Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    (feed v .ground (ts.flatMap Stream.Token.bytes)).vt = v.feed (ts.flatMap Stream.Token.bytes) ∧
      (feed v .ground (ts.flatMap Stream.Token.bytes)).asks = ts.any Stream.Token.asks ∧
      (feed v .ground (ts.flatMap Stream.Token.bytes)).notice = Stream.notice ts :=
  ⟨feed_vt _ _ _, (stream_heard v ts ok).2.2.2.1, (stream_heard v ts ok).2.2.2.2.1⟩

/-- **The progress a program has declared after a stream of whole tokens, fed from ground from any
terminal**: the last report's state, from `p`. -/
theorem progress_sent (v : Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok)
    (p : Option Progress) :
    ((feed v .ground (ts.flatMap Stream.Token.bytes)).progress).getD p =
      ts.foldl Stream.Token.reprogress p := by
  have h := (stream_heard v ts ok).2.2.2.2.2
  show ((feed v .ground (ts.flatMap Stream.Token.bytes)).told.progress).getD p = _
  rw [h, reprogress_foldl]

/-- **The title a stream of whole tokens leaves, fed between sequences and characters**: as its
tokens set it in turn, and the terminal again between sequences and characters. -/
theorem title_sent {v : Vt} (hb : v.atBoundary = true) (ts : List Stream.Token)
    (ok : ∀ t ∈ ts, t.Ok) :
    (v.feed (ts.flatMap Stream.Token.bytes)).windowTitle =
        ts.foldl Stream.Token.retitle v.windowTitle ∧
      (v.feed (ts.flatMap Stream.Token.bytes)).atBoundary = true := by
  induction ts generalizing v with
  | nil => exact ⟨rfl, hb⟩
  | cons t ts ih =>
    rw [List.flatMap_cons, Vt.feed_append]
    obtain ⟨h1, h2⟩ := token_vt hb t (ok t List.mem_cons_self)
    obtain ⟨h3, h4⟩ := ih h2 fun t' h => ok t' (List.mem_cons_of_mem _ h)
    refine ⟨?_, h4⟩
    rw [h3, List.foldl_cons]
    exact congrArg (fun x => ts.foldl Stream.Token.retitle x) h1

/-! ## Raised bytes -/

/-- Bytes none of which is raised: each below 0x80. -/
abbrev Low (bs : Bytes) : Prop := ∀ x ∈ bs, x < 0x80

theorem low_append {a b : Bytes} : Low (a ++ b) ↔ Low a ∧ Low b := by
  simp only [Low, List.mem_append, or_imp, forall_and]

theorem low_cons {x : UInt8} {bs : Bytes} : Low (x :: bs) ↔ x < 0x80 ∧ Low bs := by
  simp only [Low, List.mem_cons, or_imp, forall_and, forall_eq]

theorem low_nil : Low [] := by simp [Low]

theorem dec_low (n : Nat) : Low (Ref.dec n) := fun x hx =>
  UInt8.lt_of_le_of_lt (dec_digit n x hx).2 (by decide)

theorem params_mem : ∀ (ks : List Nat), ∀ x ∈ Ref.params ks, (0x30 ≤ x ∧ x ≤ 0x39) ∨ x = 0x3B
  | [] => by simp [Ref.params]
  | [n] => fun x hx => .inl (dec_digit n x (by simpa [Ref.params] using hx))
  | n :: m :: ms => by
    intro x hx
    simp only [Ref.params, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · exact .inl (dec_digit n x hx)
    · exact .inr hx
    · exact params_mem (m :: ms) x hx

theorem params_low (ks : List Nat) : Low (Ref.params ks) := fun x hx => by
  rcases params_mem ks x hx with ⟨-, h⟩ | rfl
  · exact UInt8.lt_of_le_of_lt h (by decide)
  · decide

/-- What a control sequence holds, whatever bytes it is read from (`Kept`). -/
def ReadKept (c : Stream.Csi) : Prop :=
  (∀ m ∈ c.marker, 0x3C ≤ m ∧ m ≤ 0x3F) ∧ ∀ i ∈ c.inters, 0x20 ≤ i ∧ i ≤ 0x2F

/-- A collector that holds no sub-parameter, closed or being read. -/
def Unsub (c : Stream.Csi.Collect) : Prop := (∀ p ∈ c.params, p.2 = false) ∧ c.curSub = false

theorem unsub_push {c : Stream.Csi.Collect} (h : Unsub c) : Unsub (c.push false) := by
  unfold Stream.Csi.Collect.push
  split
  · exact h
  · refine ⟨fun p hp => ?_, rfl⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact h.1 p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact h.2

theorem unsub_step {c : Stream.Csi.Collect} (h : Unsub c) {b : UInt8} (hb : b ≠ 0x3A) :
    Unsub (c.step b) := by
  unfold Stream.Csi.Collect.step
  dsimp only
  repeat' split
  · exact h
  · exact unsub_push h
  · exact h
  · exact h
  · exact h
  · exact h

theorem unsub_close {c : Stream.Csi.Collect} (h : Unsub c) : Unsub c.close := by
  unfold Stream.Csi.Collect.close
  repeat' split
  · exact h
  · refine ⟨fun p hp => ?_, h.2⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact h.1 p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact h.2
  · exact h
  · exact unsub_push h

theorem unsub_fold : ∀ (bs : Bytes) {c : Stream.Csi.Collect}, Unsub c → (∀ x ∈ bs, x ≠ 0x3A) →
    Unsub (bs.foldl Stream.Csi.Collect.step c)
  | [], _, h, _ => h
  | b :: bs, _, h, hb =>
    unsub_fold bs (unsub_step h (hb b (List.mem_cons_self ..)))
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))

theorem unsub_read {body : Bytes} (h : ∀ x ∈ body, x ≠ 0x3A) :
    ∀ p ∈ (Stream.Csi.read body).params, p.2 = false :=
  (unsub_close (unsub_fold body ⟨fun _ h => by simp at h, rfl⟩ h)).1

/-! ## A control sequence's rewrites -/

theorem field_low : ∀ o : Option Nat, Low (o.elim [] Ref.dec)
  | none => low_nil
  | some n => dec_low n

theorem subFields_low : ∀ fs : List (Option Nat × Bool), Low (Stream.subFields fs)
  | [] => low_nil
  | (o, _) :: rest => by
    simp only [Stream.subFields]
    refine low_append.mpr ⟨field_low o, fun x hx => ?_⟩
    obtain ⟨p, -, hx⟩ := List.mem_flatMap.mp hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_singleton] at hx
      subst hx
      split <;> decide
    · exact field_low p.1 x hx

theorem subParams_low (ps : List (Nat × Bool)) : Low (Stream.subParams ps) := by
  rw [← subFields_some]
  exact subFields_low _

theorem sgr_rewrites {body : Bytes} {ps : List (Nat × Bool)} {b : Bytes}
    (h : Stream.sgrVerdict body ps = .rewrites b) : b ≠ [0x1B, 0x5B] ++ body ++ [0x6D] ∧ Low b := by
  unfold Stream.sgrVerdict at h
  dsimp only at h
  repeat' split at h
  all_goals try (cases h; done)
  rename_i hw he
  injection h with h
  subst h
  refine ⟨fun heq => hw ⟨List.append_cancel_left (List.append_cancel_right heq), he⟩, ?_⟩
  exact low_append.mpr ⟨low_append.mpr ⟨by decide, subFields_low _⟩, by decide⟩

theorem ite_rewrites {p : Bool} {R : Stream.Verdict} {X b : Bytes}
    (h : (if (p && R.written) = true then Stream.Verdict.rewrites X else R) = .rewrites b) :
    (p = true ∧ X = b) ∨ R = .rewrites b := by
  split at h
  · rename_i hp
    exact .inl ⟨((Bool.and_eq_true _ _).mp hp).1, Stream.Verdict.rewrites.inj h⟩
  · exact .inr h

theorem modes_plain {body : Bytes} {ps : List (Nat × Bool)} {on : Bool} {final : UInt8} {b : Bytes}
    (hl : ps.length ≤ seps body + 1) (hf : final < 0x80)
    (h : Stream.modesVerdict false on (ps.map fun p => p.1) final = .rewrites b) :
    b ≠ [0x1B, 0x5B] ++ body ++ [final] ∧ Low b := by
  obtain ⟨kept, hne, hlt, -, rfl⟩ := modes_rewrites h
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.length_map] at hlt ⊢
  obtain ⟨k, ks, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨fun heq => ?_, low_append.mpr ⟨low_append.mpr ⟨by decide, params_low _⟩, ?_⟩⟩
  · have hb := (List.append_cancel_left (List.append_cancel_right heq)).symm
    have := seps_params k ks
    rw [← hb] at this
    simp only [List.length_cons] at hlt
    omega
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact hf

theorem modes_dec {body : Bytes} {ns : List Nat} {on : Bool} {final : UInt8} {b : Bytes}
    (hl : ns.length ≤ seps body + 1) (hf : final < 0x80)
    (h : Stream.modesVerdict true on ns final = .rewrites b) :
    b ≠ [0x1B, 0x5B] ++ body ++ [final] ∧ Low b := by
  obtain ⟨kept, hne, hlt, -, rfl⟩ := modes_rewrites h
  simp only [↓reduceIte]
  obtain ⟨k, ks, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨fun heq => ?_, low_append.mpr
    ⟨low_append.mpr ⟨low_append.mpr ⟨by decide, by decide⟩, params_low _⟩, ?_⟩⟩
  · have hb : body = [0x3F] ++ Ref.params (k :: ks) := by
      have := List.append_cancel_right heq
      simp only [List.append_assoc] at this
      exact (List.append_cancel_left this).symm
    have h1 := seps_params k ks
    have h2 : seps body = seps [0x3F] + seps (Ref.params (k :: ks)) := by
      rw [hb]
      exact seps_append ..
    have h3 : seps [(0x3F : UInt8)] = 0 := by decide
    simp only [List.length_cons] at hlt
    omega
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact hf

theorem ne_low_of {P Q R : Prop} (h : P ∧ Q) : (R → P) ∧ Q := ⟨fun _ => h.1, h.2⟩

/-- Bytes none raised, then sequences that `Stream.decModes` adds, some: bytes none raised, and
no control sequence's with no ESC between its `ESC [` and its final byte, which is no ESC. -/
theorem adds_rewrites {head : Bytes} {M K E : List Ref.Seq} {body : Bytes} {final : UInt8}
    (hh : Low head) (hfe : final ≠ 0x1B) (hM : Several M) (hK : Lone K) (hE : Several E)
    (hne : ¬M ++ K ++ E = []) :
    ((∀ x ∈ body, x ≠ 0x1B) →
        head ++ (M ++ K ++ E).flatMap Ref.Seq.bytes ≠ [0x1B, 0x5B] ++ body ++ [final]) ∧
      Low (head ++ (M ++ K ++ E).flatMap Ref.Seq.bytes) := by
  obtain ⟨hs, hk⟩ := adds_kinds hM hK hE
  exact ⟨fun hesc => adds_ne hs (hk.resolve_left hne) hesc hfe,
    low_append.mpr ⟨hh, fun x hx => (sets_byte hs x hx).1⟩⟩

/-- A DEC private mode set or reset rewritten (`Stream.decModes`) is shown to clients as bytes none
raised, other than its own when no ESC is among them. -/
theorem decModes_rewrites {body : Bytes} {ns : List Nat} {on : Bool} {final : UInt8} {b : Bytes}
    (hl : ns.length ≤ seps body + 1) (hf : final < 0x80) (hfe : final ≠ 0x1B)
    (h : Stream.decModes on ns final = .rewrites b) :
    ((∀ x ∈ body, x ≠ 0x1B) → b ≠ [0x1B, 0x5B] ++ body ++ [final]) ∧ Low b := by
  unfold Stream.decModes at h
  dsimp only at h
  rcases ite3_rewrites h with h | ⟨hne, rfl⟩
  · exact ne_low_of (modes_dec hl hf h)
  refine adds_rewrites ?_ hfe ?_ ?_ ?_ hne
  · split
    · exact low_nil
    · refine low_append.mpr ⟨low_append.mpr ⟨by decide, params_low _⟩, fun x hx => ?_⟩
      rw [List.mem_singleton] at hx
      subst hx
      exact hf
  · split
    · split
      · exact several_of (sets_mouseTo _) (Nat.le_trans (by decide) (mouseTo_len _))
      · exact several_nil
    · split
      · exact several_of sets_mouseOff (by decide)
      · exact several_nil
  · split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · split
    · split
      · exact several_of (sets_encodingTo _) (Nat.le_trans (by decide) (encodingTo_len _))
      · exact several_nil
    · exact several_nil

theorem plain_rewrites {body : Bytes} {ps : List (Nat × Bool)} {f : UInt8} {b : Bytes}
    (hl : ps.length ≤ seps body + 1) (hnil : body = [] → ps = []) (h6 : f ≠ 0x6D)
    (h : Stream.plainVerdict body ps f = .rewrites b) : b ≠ [0x1B, 0x5B] ++ body ++ [f] ∧ Low b := by
  unfold Stream.plainVerdict at h
  dsimp only at h
  split at h
  all_goals try (cases h; done)
  all_goals try (split at h <;> cases h; done)
  · repeat' split at h
    all_goals try (cases h; done)
    rename_i hne
    injection h with h
    subst h
    rw [eraseSaved_eq] at hne ⊢
    exact ⟨fun heq => hne heq.symm, by decide⟩
  · exact modes_plain hl (by decide) h
  · exact modes_plain hl (by decide) h
  · exact absurd rfl h6
  · split at h
    · rename_i hc
      injection h with h
      subst h
      unfold Ref.csi
      refine ⟨fun heq => ?_, ?_⟩
      · have hb := List.append_cancel_left (List.append_cancel_right heq)
        have h0 : seps body = 0 := by
          rw [← hb]
          split
          · rfl
          · exact seps_params _ []
        obtain ⟨hc, -⟩ := hc
        rw [List.length_map] at hc
        omega
      · exact low_append.mpr ⟨low_append.mpr ⟨by decide, params_low _⟩, by decide⟩
    · cases h
  · split at h
    · cases h
    · rename_i hvs
      injection h with h
      subst h
      refine ⟨fun heq => hvs ?_, by decide⟩
      have hb : ([] : Bytes) = body :=
        List.append_cancel_left
          (List.append_cancel_right
            ((show (Ref.Seq.scorc []).bytes = [0x1B, 0x5B] ++ [] ++ [0x75] from rfl).symm.trans
              heq))
      rw [hnil hb.symm]
      rfl

theorem dec_rewrites {body : Bytes} {c : Stream.Csi} (hc : Stream.Csi.read body = c)
    (hm : c.marker = some 0x3F) (hl : c.params.length ≤ seps body + 1) {f : UInt8} {b : Bytes}
    (h : Stream.decVerdict c.values f = .rewrites b) :
    ((∀ x ∈ body, x ≠ 0x1B) → b ≠ [0x1B, 0x5B] ++ body ++ [f]) ∧ Low b := by
  have hl' : c.values.length ≤ seps body + 1 := by
    rw [Stream.Csi.values, List.length_map]
    exact hl
  unfold Stream.decVerdict at h
  dsimp only at h
  split at h
  all_goals try (cases h; done)
  · exact decModes_rewrites hl' (by decide) (by decide) h
  · exact decModes_rewrites hl' (by decide) (by decide) h
  · repeat' split at h
    all_goals try (cases h; done)
    injection h with h
    subst h
    rw [eraseSaved_eq]
    refine ⟨fun _ heq => ?_, by decide⟩
    have hb : body = [0x33] := by
      have := List.append_cancel_right (heq.symm.trans
        (show ([0x1B, 0x5B, 0x33, 0x4A] : Bytes) = [0x1B, 0x5B] ++ [0x33] ++ [0x4A] from rfl))
      exact List.append_cancel_left this
    subst hb
    have := congrArg Stream.Csi.marker hc
    rw [hm] at this
    exact absurd this (by decide)
  · split at h <;> cases h

theorem colon_rewrites {body : Bytes} {f : UInt8} (hf : f < 0x80) {c : Stream.Csi} (hk : ReadKept c)
    (hu : (∀ x ∈ body, x ≠ 0x3A) → ∀ p ∈ c.params, p.2 = false)
    (hany : (c.params.any fun p => p.2) = true) :
    [0x1B, 0x5B] ++ c.marker.toList ++ Ref.params c.values ++ c.inters ++ [f] ≠
        [0x1B, 0x5B] ++ body ++ [f] ∧
      Low ([0x1B, 0x5B] ++ c.marker.toList ++ Ref.params c.values ++ c.inters ++ [f]) := by
  have hm : ∀ x ∈ c.marker.toList, 0x3C ≤ x ∧ x ≤ 0x3F := fun x hx =>
    hk.1 x (Option.mem_toList.mp hx)
  refine ⟨fun heq => ?_, ?_⟩
  · have heq' : [0x1B, 0x5B] ++ (c.marker.toList ++ Ref.params c.values ++ c.inters) ++ [f] =
        [0x1B, 0x5B] ++ body ++ [f] := by simpa only [List.append_assoc] using heq
    have hb := List.append_cancel_left (List.append_cancel_right heq')
    have hno : ∀ x ∈ body, x ≠ 0x3A := by
      rw [← hb]
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · obtain ⟨h1, -⟩ := hm x hx
        rintro rfl
        exact absurd h1 (by decide)
      · rcases params_mem _ x hx with ⟨-, h2⟩ | rfl
        · rintro rfl
          exact absurd h2 (by decide)
        · decide
      · obtain ⟨-, h2⟩ := hk.2 x hx
        rintro rfl
        exact absurd h2 (by decide)
    have hs := hu hno
    simp only [List.any_eq_true] at hany
    obtain ⟨p, hp, hp2⟩ := hany
    rw [hs p hp] at hp2
    exact absurd hp2 (by decide)
  · refine low_append.mpr ⟨low_append.mpr ⟨low_append.mpr ⟨low_append.mpr ⟨by decide, ?_⟩,
      params_low _⟩, ?_⟩, ?_⟩
    · intro x hx
      exact UInt8.lt_of_le_of_lt (hm x hx).2 (by decide)
    · intro x hx
      exact UInt8.lt_of_le_of_lt (hk.2 x hx).2 (by decide)
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact hf

/-- A control sequence rewritten is shown to clients as bytes none raised, other than its own
when no ESC is among them. -/
theorem csi_rewrites (body : Bytes) (f : UInt8) (hf : f < 0x80) (b : Bytes)
    (h : Stream.csiVerdict body f = .rewrites b) :
    ((∀ x ∈ body, x ≠ 0x1B) → b ≠ [0x1B, 0x5B] ++ body ++ [f]) ∧ Low b := by
  have hk := kept_read body
  have hl := read_len body
  have hu := @unsub_read body
  unfold Stream.csiVerdict at h
  dsimp only at h
  change ReadKept (Stream.Csi.read body) at hk
  generalize hc : Stream.Csi.read body = c at h hk hl hu
  split at h
  · cases h
  split at h
  · rename_i hs
    obtain ⟨-, -, rfl⟩ := hs
    exact ne_low_of (sgr_rewrites h)
  rename_i hs
  rcases ite_rewrites h with ⟨hany, rfl⟩ | h
  · exact ne_low_of (colon_rewrites hf hk hu hany)
  split at h
  · rename_i hm hi
    exact ne_low_of
      (plain_rewrites (by rw [List.length_map]; exact hl) (fun h0 => by rw [← hc, h0]; rfl)
        (fun h6 => hs ⟨hm, hi, h6⟩) h)
  · rename_i hm _
    exact dec_rewrites hc hm hl h
  · obtain ⟨-, -, rfl, ⟨k, -, hlen, rfl⟩ | ⟨-, rfl⟩⟩ := interVerdict_rewrites h
    · obtain ⟨-, hlow, hsp⟩ := shape_bytes k
      refine ⟨fun _ heq => hlen ?_, hlow⟩
      have hb : Ref.dec k.val ++ [0x20] = body :=
        List.append_cancel_left (List.append_cancel_right (hsp.symm.trans heq))
      rw [← hc, ← hb, shape_read k]
      rfl
    · rw [seven_bytes]
      refine ⟨fun _ heq => ?_, by decide⟩
      have := List.append_inj_right'
        ((show ([0x1B, 0x5B, 0x30, 0x20, 0x71, 0x1B, 0x5B, 0x3F, 0x31, 0x32, 0x6C] : Bytes) =
          [0x1B, 0x5B, 0x30, 0x20, 0x71, 0x1B, 0x5B, 0x3F, 0x31, 0x32] ++ [0x6C] from
            rfl).symm.trans
            heq) rfl
      exact absurd this (by decide)
  · cases h

/-- What the terminal reads in a control sequence is spelled in bytes none raised. -/
theorem spelling_low (body : Bytes) : Low (Stream.Csi.read body).spelling := by
  have hk : ReadKept (Stream.Csi.read body) := kept_read body
  unfold Stream.Csi.spelling
  refine low_append.mpr ⟨low_append.mpr ⟨fun x hx => ?_, subParams_low _⟩, fun x hx => ?_⟩
  · exact UInt8.lt_of_le_of_lt (hk.1 x (by simpa using hx)).2 (by decide)
  · exact UInt8.lt_of_le_of_lt (hk.2 x hx).2 (by decide)

/-- A control sequence longer than the scanner holds, rewritten, is shown to clients as bytes
none raised. -/
theorem long_low {c : Stream.Csi} (hk : Low c.spelling) {f : UInt8} (hf : f < 0x80) {b : Bytes}
    (h : Stream.longVerdict c f = .rewrites b) : Low b := by
  unfold Stream.longVerdict at h
  split at h
  · cases h
  split at h
  · injection h with h
    subst h
    refine low_append.mpr ⟨low_append.mpr ⟨by decide, hk⟩, fun x hx => ?_⟩
    rw [List.mem_singleton] at hx
    subst hx
    exact hf
  · exact (csi_rewrites _ f hf b h).2

theorem ite_unwritten {p : Bool} {R : Stream.Verdict} {X : Bytes} (h : R.written = false) :
    (if (p && R.written) = true then Stream.Verdict.rewrites X else R).written = false := by
  split
  · rfl
  · exact h

theorem inter_unwritten (vs : List Nat) (m : Option UInt8) (i : UInt8) :
    (Stream.interVerdict vs m i 0x62).written = false := by
  unfold Stream.interVerdict
  split
  · rename_i h
    exact absurd h (by decide)
  · rename_i h
    exact absurd h (by decide)
  · rfl

/-- REP is never shown as written. -/
theorem rep_unwritten (body : Bytes) : (Stream.csiVerdict body 0x62).written = false := by
  unfold Stream.csiVerdict
  dsimp only
  split
  · rfl
  split
  · rename_i hs
    exact absurd hs.2.2 (by decide)
  apply ite_unwritten
  split
  · rfl
  · rfl
  · exact inter_unwritten _ _ _
  · rfl

/-! ## What clients are shown of a token as written -/

theorem raisable_tail : ∀ (t : Stream.Token), t.Ok → t.Raisable → ∀ b ∈ t.bytes.tail, b < 0x80
  | .csi m ps f, ⟨hm, _, _, hf1, hf2⟩, _ => by
    have hbody := body_marker_params m hm ps
    have hb : ∀ b ∈ m.toList ++ Ref.params ps, 0x20 ≤ b ∧ b ≤ 0x3F := fun b hb' =>
      ⟨UInt8.le_trans (by decide) (hbody b hb').1, (hbody b hb').2⟩
    have hbytes : (Stream.Token.csi m ps f).bytes =
        [ESC, 0x5B] ++ (m.toList ++ Ref.params ps) ++ [f] := by
      simp [Stream.Token.bytes, ESC]
    rw [hbytes]
    exact fun b h => UInt8.lt_of_le_of_lt (csi_tail_range _ f hb hf1 hf2 b h).2 (by decide)
  | .seq ps is f, ok, _ => by
    have hb := seq_body ok
    obtain ⟨-, -, -, hf1, hf2⟩ := ok
    rw [seq_bytes]
    exact fun b h => UInt8.lt_of_le_of_lt (csi_tail_range _ f hb hf1 hf2 b h).2 (by decide)
  | .esc f, ⟨_, hf2, _⟩, _ => by
    intro b hb
    obtain rfl : b = f := by simpa [Stream.Token.bytes] using hb
    exact UInt8.lt_of_le_of_lt hf2 (by decide)
  | .escSeq is f, ⟨_, hi, _, hf2⟩, _ => by
    intro b hb
    have : b ∈ is ∨ b = f := by simpa [Stream.Token.bytes] using hb
    rcases this with h | rfl
    · exact UInt8.lt_of_le_of_lt (hi b h).2 (by decide)
    · exact UInt8.lt_of_le_of_lt hf2 (by decide)
  | .text _, _, hr | .control _, _, hr | .osc .., _, hr | .str .., _, hr | .raised .., _, hr
  | .char _, _, hr | .stray _, _, hr => (hr : False).elim

theorem osc_rewrites {p b : Bytes} (h : Stream.oscVerdict p = .rewrites b) : False := by
  unfold Stream.oscVerdict Stream.titleVerdict Stream.itermVerdict at h
  repeat' split at h
  all_goals cases h

theorem str_rewrites {i : UInt8} {d b : Bytes} (h : Stream.strVerdict i d = .rewrites b) : False := by
  unfold Stream.strVerdict at h
  repeat' split at h
  all_goals cases h

/-- A token rewritten is shown to clients as bytes other than its own, none raised when the
token may be written with a byte raised. -/
theorem rewrites_of : ∀ (t : Stream.Token), t.Ok → ∀ b, t.unowned = .rewrites b →
    b ≠ t.bytes ∧ (t.Raisable → Low b)
  | .text _, _, _, h => by cases h
  | .control x, _, b, h => by
    change Stream.controlVerdict x = _ at h
    unfold Stream.controlVerdict at h
    split at h
    all_goals try (cases h; done)
    injection h with h
    subst h
    exact ⟨by simp [Stream.Token.bytes], fun hr => (hr : False).elim⟩
  | .csi m ps f, ⟨hm, _, _, _, hf2⟩, b, h => by
    obtain ⟨hne, hlow⟩ := csi_rewrites _ f (UInt8.lt_of_le_of_lt hf2 (by decide)) b h
    have hbody := body_marker_params m hm ps
    have hesc : ∀ x ∈ m.toList ++ Ref.params ps, x ≠ 0x1B := fun x hx he => by
      have := (hbody x hx).1
      rw [he] at this
      exact absurd this (by decide)
    refine ⟨fun heq => hne hesc (heq.trans ?_), fun _ => hlow⟩
    simp [Stream.Token.bytes]
  | .osc .., _, _, h => (osc_rewrites h).elim
  | .str .., _, _, h => (str_rewrites h).elim
  | .esc f, _, _, h => by
    change Stream.escVerdict f = _ at h
    unfold Stream.escVerdict at h
    split at h <;> cases h
  | .raised t i, ⟨hok, hr, h1, h2⟩, b, h => by
    change t.unowned.lowered t.bytes = _ at h
    unfold Stream.Verdict.lowered at h
    have hlt := raisable_tail t hok hr _ (getElem_mem_tail h1 h2)
    have hget : (Stream.Token.raised t i).bytes[i]? = some (t.bytes[i] + 0x80) := by
      show (t.bytes.modify i (· + 0x80))[i]? = _
      rw [List.getElem?_modify, List.getElem?_eq_getElem h2]
      simp
    refine ⟨fun heq => ?_, fun hr' => (hr' : False).elim⟩
    split at h
    · injection h with h
      subst h
      rw [← heq, List.getElem?_eq_getElem h2] at hget
      have := congrArg UInt8.toNat (Option.some.inj hget)
      rw [UInt8.toNat_add] at this
      rw [UInt8.lt_iff_toNat_lt] at hlt
      simp only [UInt8.reduceToNat] at this hlt
      omega
    · have hl := (rewrites_of t hok b h).2 hr
      rw [← heq] at hget
      have := hl _ (List.mem_of_getElem? hget)
      rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_add] at this
      rw [UInt8.lt_iff_toNat_lt] at hlt
      simp only [UInt8.reduceToNat] at this hlt
      omega
  | .seq ps is f, ok, b, h => by
    have hesc : ∀ x ∈ ps ++ is, x ≠ 0x1B := fun x hx he => by
      have := (seq_body ok x hx).1
      rw [he] at this
      exact absurd this (by decide)
    obtain ⟨-, -, -, hf1, hf2⟩ := ok
    change (if 2 + ps.length + is.length ≤ csiCap then Stream.csiVerdict (ps ++ is) f
      else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) = _ at h
    have hf : f < 0x80 := UInt8.lt_of_le_of_lt hf2 (by decide)
    have hfe : f ≠ 0x1B := fun he => by
      rw [he] at hf1
      exact absurd hf1 (by decide)
    split at h
    · obtain ⟨hne, hlow⟩ := csi_rewrites _ f hf b h
      exact ⟨fun heq => hne hesc (heq.trans (seq_bytes ps is f)), fun _ => hlow⟩
    · rename_i hlong
      refine ⟨fun heq => ?_, fun _ => long_low (spelling_low _) hf h⟩
      rcases longVerdict_len (ps ++ is) f h with hl | hl
      · have hn := congrArg List.length heq
        rw [seq_bytes] at hn
        simp only [List.length_append, List.length_cons, List.length_nil, csiCap] at hn hlong
        omega
      · exact tail_esc_ne hl hesc hfe (heq.trans (seq_bytes ps is f))
  | .escSeq is f, _, b, h => by
    change Stream.escSeqVerdict is f = _ at h
    unfold Stream.escSeqVerdict at h
    split at h
    all_goals try (cases h; done)
    all_goals
      rename_i h42
      injection h with h
      subst h
      refine ⟨fun heq => ?_, fun _ => by decide⟩
      simp only [Stream.Token.bytes, List.cons_append, List.nil_append, List.cons.injEq,
        true_and, and_true] at heq
      exact h42 heq.symm
  | .char c, _, _, h => by
    change Stream.charVerdict c = _ at h
    unfold Stream.charVerdict at h
    repeat' split at h
    all_goals cases h
  | .stray _, _, b, h => by
    injection h with h
    subst h
    exact ⟨by simp [Stream.Token.bytes], fun hr => (hr : False).elim⟩

/-- A head of what `Stream.decModes` restates: none, or a DECSET or DECRST, ending with `final`,
of some modes of `ns`, fewer than `ns`, as written. -/
def Head (ns : List Nat) (final : UInt8) (H : Bytes) : Prop :=
  H = [] ∨ ∃ plain : List Nat, plain ≠ [] ∧ plain.length < ns.length ∧ (∀ n ∈ plain, n ∈ ns) ∧
    H = [0x1B, 0x5B, 0x3F] ++ Ref.params plain ++ [final]

/-- What clients are shown of an encodings' reset restated, a head of `Stream.decModes` then the
sequences it adds before the encodings', from any modes and whatever XTSAVE saved: bytes none
raised, and no control sequence's that ends with `final`, with no ESC between its `ESC [` and its
final byte, and that is no DECSET or DECRST of fewer modes of `ns`. -/
theorem resets_of {ns : List Nat} {final : UInt8} {H : Bytes} {M K : List Ref.Seq}
    (hf : final < 0x80) (hfe : final ≠ 0x1B) (hH : Head ns final H) (hM : Several M)
    (hK : Lone K) (es : List Encoding) (m : Vt.Modes) (sl : Vt.Slots) :
    Low ((Stream.Restate.resets (H ++ (M ++ K).flatMap Ref.Seq.bytes) es).bytes m sl) ∧
      ∀ body : Bytes, (∀ x ∈ body, x ≠ 0x1B) →
        (∀ plain : List Nat, plain ≠ [] → plain.length < ns.length → (∀ n ∈ plain, n ∈ ns) →
          body ≠ [0x3F] ++ Ref.params plain) →
        (Stream.Restate.resets (H ++ (M ++ K).flatMap Ref.Seq.bytes) es).bytes m sl ≠
          [0x1B, 0x5B] ++ body ++ [final] := by
  obtain ⟨E, hE, e⟩ : ∃ E, Several E ∧
      (Stream.Restate.resets (H ++ (M ++ K).flatMap Ref.Seq.bytes) es).bytes m sl =
        H ++ (M ++ K ++ E).flatMap Ref.Seq.bytes := by
    simp only [Stream.Restate.bytes]
    by_cases hm : m.mouseEncoding ∈ es
    · refine ⟨Ref.encodingOff, several_of sets_encodingOff (by decide), ?_⟩
      rw [ite_eq_left hm, List.append_assoc, ← List.flatMap_append]
    · refine ⟨[], several_nil, ?_⟩
      rw [ite_eq_right hm, List.append_nil, List.append_nil]
  rw [e]
  have hL : Sets (M ++ K ++ E) := (adds_kinds hM hK hE).1
  have hH' : Low H := by
    rcases hH with rfl | ⟨plain, -, -, -, rfl⟩
    · exact low_nil
    · refine low_append.mpr ⟨low_append.mpr ⟨by decide, params_low _⟩, fun x hx => ?_⟩
      rw [List.mem_singleton] at hx
      subst hx
      exact hf
  refine ⟨low_append.mpr ⟨hH', fun x hx => (sets_byte hL x hx).1⟩, fun body hesc hplain => ?_⟩
  rcases (adds_kinds hM hK hE).2 with he | hk
  · rw [he, List.flatMap_nil, List.append_nil]
    rcases hH with rfl | ⟨plain, hne, hlt, hmem, rfl⟩
    · exact (List.cons_ne_nil _ _).symm
    · intro heq
      have h1 := List.append_cancel_right heq
      have h2 : [0x1B, 0x5B] ++ ([0x3F] ++ Ref.params plain) = [0x1B, 0x5B] ++ body := h1
      exact hplain plain hne hlt hmem (List.append_cancel_left h2).symm
  · exact adds_ne hL hk hesc hfe

/-- A DEC private mode set or reset restated (`Stream.decModes`) is shown to clients, from any
modes and whatever XTSAVE saved, as bytes none raised, and as no control sequence's that ends
with `final`, with no ESC between its `ESC [` and its final byte, and that is no DECSET or DECRST
of fewer modes of `ns`. -/
theorem decModes_restates {on : Bool} {ns : List Nat} {final : UInt8} {r : Stream.Restate}
    (hf : final < 0x80) (hfe : final ≠ 0x1B) (h : Stream.decModes on ns final = .restates r)
    (m : Vt.Modes) (sl : Vt.Slots) :
    Low (r.bytes m sl) ∧
      ∀ body : Bytes, (∀ x ∈ body, x ≠ 0x1B) →
        (∀ plain : List Nat, plain ≠ [] → plain.length < ns.length → (∀ n ∈ plain, n ∈ ns) →
          body ≠ [0x3F] ++ Ref.params plain) →
        r.bytes m sl ≠ [0x1B, 0x5B] ++ body ++ [final] := by
  unfold Stream.decModes at h
  dsimp only at h
  obtain ⟨hc, rfl⟩ := ite3_restates (modes_ne_restates _ _ _ _) h
  refine resets_of hf hfe ?_ ?_ ?_ _ m sl
  · split
    · exact Or.inl rfl
    · rename_i hp
      refine Or.inr ⟨_, hp, ?_, fun n hn => (List.mem_filter.mp hn).1, rfl⟩
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hc.2
      obtain ⟨n, hn, hne⟩ := List.mem_filterMap.mp he
      refine List.length_filter_lt_length_iff_exists.mpr ⟨n, hn, ?_⟩
      simp only [ofMode_decMode hne, Option.isSome_none, Bool.false_eq_true, not_false_eq_true]
  · split
    · split
      · exact several_of (sets_mouseTo _) (Nat.le_trans (by decide) (mouseTo_len _))
      · exact several_nil
    · split
      · exact several_of sets_mouseOff (by decide)
      · exact several_nil
  · split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl

/-- XTRESTORE restated is shown to clients, from any modes and whatever XTSAVE saved, as bytes
none raised and none `r`, so as no bytes that `r` ends. -/
theorem restore_ne (ns : List Nat) (m : Vt.Modes) (sl : Vt.Slots) {bs : Bytes} :
    (Stream.Restate.restore ns).bytes m sl ≠ bs ++ [0x72] ∧
      Low ((Stream.Restate.restore ns).bytes m sl) := by
  have hb := restore_byte sl ns
  refine ⟨fun heq => ?_, fun x hx => (hb x hx).1⟩
  have h : (0x72 : UInt8) ∈ (Stream.Restate.restore ns).bytes m sl := by
    rw [heq]
    exact List.mem_append_right _ List.mem_cons_self
  exact (hb _ h).2 rfl

/-- A control sequence restated, with no ESC between its `ESC [` and its final byte, which is no
ESC, is shown to clients, from any modes and whatever XTSAVE saved, as bytes other than its own,
none raised. -/
theorem csi_restates_ne {body : Bytes} {f : UInt8} (hesc : ∀ x ∈ body, x ≠ 0x1B)
    (hf : f < 0x80) (hfe : f ≠ 0x1B) {r : Stream.Restate}
    (h : Stream.csiVerdict body f = .restates r) (m : Vt.Modes) (sl : Vt.Slots) :
    r.bytes m sl ≠ [0x1B, 0x5B] ++ body ++ [f] ∧ Low (r.bytes m sl) := by
  rcases csiVerdict_restates h with ⟨rfl, rfl⟩ | ⟨on, h⟩
  · exact restore_ne _ m sl
  · obtain ⟨hlow, hne⟩ := decModes_restates hf hfe h m sl
    exact ⟨hne body hesc fun plain hp hlt _ => plain_short body plain hp hlt, hlow⟩

/-- …and so is one longer than the scanner holds. -/
theorem long_restates_ne {body : Bytes} {f : UInt8} (hesc : ∀ x ∈ body, x ≠ 0x1B)
    (hf : f < 0x80) (hfe : f ≠ 0x1B) (hlong : 182 < body.length) {r : Stream.Restate}
    (h : Stream.longVerdict (Stream.Csi.read body) f = .restates r) (m : Vt.Modes)
    (sl : Vt.Slots) : r.bytes m sl ≠ [0x1B, 0x5B] ++ body ++ [f] ∧ Low (r.bytes m sl) := by
  rcases csiVerdict_restates (long_restates h) with ⟨rfl, rfl⟩ | ⟨on, h⟩
  · exact restore_ne _ m sl
  · obtain ⟨hlow, hne⟩ := decModes_restates hf hfe h m sl
    refine ⟨hne body hesc fun plain _ hlt hmem heq => ?_, hlow⟩
    obtain ⟨hl, hv⟩ := read_capped (Stream.Csi.read body).spelling
    have hlen : (Ref.params plain).length ≤ 6 * plain.length :=
      params_length_le plain fun n hn => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hmem n hn)
        exact hv p hp
    have := congrArg List.length heq
    rw [Stream.Csi.values, List.length_map] at hlt
    simp only [List.length_append, List.length_singleton] at this
    omega

/-- A token restated is shown to clients, from any modes and whatever XTSAVE saved, as bytes
other than its own, none raised. -/
theorem restates_of : ∀ (t : Stream.Token), t.Ok → ∀ r, t.unowned = .restates r →
    ∀ (m : Vt.Modes) (sl : Vt.Slots), r.bytes m sl ≠ t.bytes ∧ Low (r.bytes m sl)
  | .text _, _, _, h, _, _ => by cases h
  | .control x, _, r, h, _, _ => absurd h (control_ne_restates x r)
  | .csi mm ps f, ⟨hm, _, _, hf1, hf2⟩, r, h, md, sl => by
    have hbody := body_marker_params mm hm ps
    have hesc : ∀ x ∈ mm.toList ++ Ref.params ps, x ≠ 0x1B := fun x hx he => by
      have := (hbody x hx).1
      rw [he] at this
      exact absurd this (by decide)
    have hfe : f ≠ 0x1B := fun he => by
      rw [he] at hf1
      exact absurd hf1 (by decide)
    obtain ⟨hne, hlow⟩ :=
      csi_restates_ne hesc (UInt8.lt_of_le_of_lt hf2 (by decide)) hfe h md sl
    refine ⟨fun heq => hne (heq.trans ?_), hlow⟩
    simp [Stream.Token.bytes]
  | .osc p _, _, r, h, _, _ => absurd h (osc_ne_restates p r)
  | .str i d, _, r, h, _, _ => absurd h (str_ne_restates i d r)
  | .esc f, _, r, h, _, _ => absurd h (esc_ne_restates f r)
  | .raised t i, ⟨hok, hr, h1, h2⟩, r, h, md, sl => by
    change t.unowned.lowered t.bytes = _ at h
    unfold Stream.Verdict.lowered at h
    split at h
    · cases h
    · obtain ⟨-, hlow⟩ := restates_of t hok r h md sl
      refine ⟨fun heq => ?_, hlow⟩
      have hlt := raisable_tail t hok hr _ (getElem_mem_tail h1 h2)
      have hget : (Stream.Token.raised t i).bytes[i]? = some (t.bytes[i] + 0x80) := by
        show (t.bytes.modify i (· + 0x80))[i]? = _
        rw [List.getElem?_modify, List.getElem?_eq_getElem h2]
        simp
      rw [← heq] at hget
      have := hlow _ (List.mem_of_getElem? hget)
      rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_add] at this
      rw [UInt8.lt_iff_toNat_lt] at hlt
      simp only [UInt8.reduceToNat] at this hlt
      omega
  | .seq ps is f, ok, r, h, md, sl => by
    have hesc : ∀ x ∈ ps ++ is, x ≠ 0x1B := fun x hx he => by
      have := (seq_body ok x hx).1
      rw [he] at this
      exact absurd this (by decide)
    obtain ⟨-, -, -, hf1, hf2⟩ := ok
    change (if 2 + ps.length + is.length ≤ csiCap then Stream.csiVerdict (ps ++ is) f
      else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) = _ at h
    have hf : f < 0x80 := UInt8.lt_of_le_of_lt hf2 (by decide)
    have hfe : f ≠ 0x1B := fun he => by
      rw [he] at hf1
      exact absurd hf1 (by decide)
    split at h
    · obtain ⟨hne, hlow⟩ := csi_restates_ne hesc hf hfe h md sl
      exact ⟨fun heq => hne (heq.trans (seq_bytes ps is f)), hlow⟩
    · rename_i hlong
      have hc : csiCap = 192 := rfl
      obtain ⟨hne, hlow⟩ :=
        long_restates_ne hesc hf hfe (by rw [List.length_append]; omega) h md sl
      exact ⟨fun heq => hne (heq.trans (seq_bytes ps is f)), hlow⟩
  | .escSeq is f, _, r, h, _, _ => absurd h (escSeq_ne_restates is f r)
  | .char c, _, r, h, _, _ => absurd h (char_ne_restates c r)
  | .stray _, _, _, h, _, _ => by cases h

theorem bytes_ne_nil : ∀ (t : Stream.Token), t.Ok → t.bytes ≠ []
  | .raised t i, ht => by
    intro h
    have := congrArg List.length h
    rw [show (Stream.Token.raised t i).bytes = t.bytes.modify i (· + 0x80) from rfl,
      List.length_modify] at this
    have := ht.2.2.2
    simp_all
  | .char _, _ => String.utf8EncodeChar_ne_nil
  | .text _, _ | .control _, _ | .stray _, _ | .csi .., _ | .osc .., _ | .str .., _ | .esc _, _
  | .seq .., _ | .escSeq .., _ => by simp [Stream.Token.bytes]

/-- A token clients are shown as written passes. -/
theorem passes_of_shown {t : Stream.Token} (ht : t.Ok) (h : t.shown = t.bytes) :
    t.passes = true := by
  unfold Stream.Token.passes
  unfold Stream.Token.shown at h
  revert h
  cases hv : t.verdict
  case rewrites b =>
    intro h
    unfold Stream.Token.verdict at hv
    split at hv
    · cases hv
    · exact absurd h (rewrites_of t ht b hv).1
  all_goals
    first
    | (intro _; rfl)
    | (intro h; exact absurd h.symm (bytes_ne_nil t ht))

/-- A token that passes is shown to clients as written. -/
theorem shown_of_passes {t : Stream.Token} (h : t.passes = true) : t.shown = t.bytes := by
  unfold Stream.Token.passes at h
  unfold Stream.Token.shown
  revert h
  cases t.verdict
  all_goals
    first
    | (intro _; rfl)
    | (intro h; cases h)

/-- What clients see of a REP is never bytes that ESC begins, a token's as written among them:
the character first, which no ESC begins, or nothing. -/
theorem rep_seen_ne (v : Vt) (last : Option Char) (n cells : Nat) {bs : Bytes}
    (h : bs.head? = some 0x1B) : repSeen v last n cells ≠ bs := by
  unfold repSeen repSeenOf
  cases last with
  | none =>
    intro he
    rw [← he] at h
    cases h
  | some c =>
    intro he
    dsimp only at he
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      generalize Stream.repRuns Vt.feed Vt.colCount Vt.cursorPos Vt.getModes v (some c)
        (min n cells) = runs at he
      cases runs with
      | nil => cases he
      | cons m rest =>
        rw [List.flatMap_cons] at he
        unfold Stream.repShown at he
        obtain ⟨x, xs, hx⟩ :=
          List.exists_cons_of_ne_nil (String.utf8EncodeChar_ne_nil (c := Render.scrub c))
        rw [hx, List.cons_append, List.cons_append, List.cons.injEq] at he
        have hm : x ∈ utf8s [textChar c] := by
          rw [scrub_bytes, hx]
          exact List.mem_cons_self
        exact utf8s_no_esc _ _ hm he.1

/-- A token its verdict reads as REP begins with ESC. -/
theorem rep_head : ∀ (t : Stream.Token), t.Ok → t.verdict = .repeated → t.bytes.head? = some 0x1B
  | .text _, _, h => absurd h (verdict_ne (by simp [Stream.Token.unowned]))
  | .control b, _, h => absurd h (verdict_ne (control_ne_rep b))
  | .char c, _, h => absurd h (verdict_ne (char_ne_rep c))
  | .stray _, _, h => absurd h (verdict_ne (by simp [Stream.Token.unowned]))
  | .raised t i, ht, _ => by
    obtain ⟨-, hr, h1, -⟩ := ht
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hh : t.bytes.head? = some 0x1B := by
      cases t <;>
        first
        | rfl
        | exact (hr : False).elim
    show (t.bytes.modify (k + 1) (· + 0x80)).head? = _
    cases hbt : t.bytes with
    | nil =>
      rw [hbt] at hh
      cases hh
    | cons a rest =>
      rw [hbt] at hh
      simpa using hh
  | .csi .., _, _ | .osc .., _, _ | .str .., _, _ | .esc _, _, _ | .seq .., _, _
  | .escSeq .., _, _ => rfl

/-- **A token passes, or is VS16 the terminal does not drop, when clients are shown it as
written**, fed between sequences. -/
theorem passes_of_visible (v : Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (shown : (feed v .ground t.bytes).visible = t.bytes) :
    t.passes = true ∨
      t.verdict = .widens ∧
        Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes v = false := by
  obtain ⟨vis, e1, -, e2, e5, e4, e3⟩ := token_sent v t ok
  have h2 := congrArg Told.visible e1
  by_cases hr : t.verdict = .repeated
  · rw [e3 between hr] at h2
    exact absurd (h2.symm.trans shown) (rep_seen_ne _ _ _ _ (rep_head t ok hr))
  · by_cases hq : ∃ r, t.verdict = .restates r
    · obtain ⟨r, hq⟩ := hq
      rw [e4 between r hq] at h2
      exact absurd (h2.symm.trans shown)
        (restates_of t ok r (unowned_restates hq) v.getModes v.getSlots).1
    · by_cases hw : t.verdict = .widens
      · refine .inr ⟨hw, ?_⟩
        rw [e5 between hw] at h2
        cases hd : Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes v
        · rfl
        · rw [hd] at h2
          exact absurd (h2.symm.trans shown).symm (bytes_ne_nil t ok)
      · rw [e2 between hr (fun r h => hq ⟨r, h⟩) hw] at h2
        exact .inl (passes_of_shown ok (h2.symm.trans shown))

/-- **A token that passes is shown to clients as written**, fed between sequences. -/
theorem visible_of_passes (v : Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (listed : t.passes = true) : (feed v .ground t.bytes).visible = t.bytes := by
  have hr : t.verdict ≠ .repeated := by
    intro h
    unfold Stream.Token.passes at listed
    rw [h] at listed
    simp [Stream.Verdict.written] at listed
  have hq : ∀ r, t.verdict ≠ .restates r := by
    intro r h
    unfold Stream.Token.passes at listed
    rw [h] at listed
    simp [Stream.Verdict.written] at listed
  have hw : t.verdict ≠ .widens := by
    intro h
    unfold Stream.Token.passes at listed
    rw [h] at listed
    simp [Stream.Verdict.written] at listed
  obtain ⟨vis, e1, -, e2, -, -, -⟩ := token_sent v t ok
  have h2 := congrArg Told.visible e1
  rw [e2 between hr hq hw] at h2
  exact h2.trans (shown_of_passes listed)

/-! ## Lines that enter the history -/

/-- One step's `addedLines`, while the ring stays below its cap: whether the step pushed a
row. -/
theorem addedLines_of_grows {v w : Vt} (hv : v.sb.data.size ≤ sbCap) (hg : Grows v w)
    (hw : w.sb.data.size < sbCap) :
    addedLines v w = decide (v.sb.data.size < w.sb.data.size) ∧
      v.sb.data.size ≤ w.sb.data.size := by
  obtain ⟨added, he⟩ := hg
  have hsize := ring_size_pushAll v.sb added hv
  rw [← he.size] at hsize
  have heq : w.sb.data.size = v.sb.data.size + added.length := by omega
  cases added with
  | nil =>
    have hd : w.sb.data = v.sb.data := he.1
    have hs : w.sb.start = v.sb.start := he.2
    simp [addedLines, hd, hs]
  | cons row rows =>
    simp only [List.length_cons] at heq
    have hlt : v.sb.data.size < w.sb.data.size := by omega
    simp [addedLines, hlt, Nat.le_of_lt hlt]

/-- **Output tells that it added rows to the history exactly when the history grew**: output in
which the erase scan finds no erase request, fed to a terminal the emulator can reach, which
leaves the history below its cap, whatever the scanner's state. -/
theorem feed_lines {v : Vt} (h : Good v) {scan : EraseScan} (ht : Tracks scan v) (s : Scan)
    (bytes : Bytes) (hb : scan.finds bytes = false) (hfit : (v.feed bytes).sb.data.size < sbCap) :
    (feed v s bytes).lines = decide (v.sb.data.size < (v.feed bytes).sb.data.size) := by
  induction bytes generalizing v scan s with
  | nil => simp [feed, Vt.feed]
  | cons b bs
    ih =>
    simp only [EraseScan.finds, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
    obtain ⟨⟨hnot, hnot'⟩, hrest⟩ := hb
    rw [feed_cons] at hfit ⊢
    have hstep : Grows v (v.step b) := by
      refine Grows.step h b (fun s hs hJ hd => hnot ?_) fun he hc => hnot' ⟨ht.2 he, hc⟩
      obtain ⟨three, hscan, hthree⟩ := ht.1 s hs
      exact ⟨by rw [hscan, hthree hd], hJ⟩
    have good := Good.step b h
    have hrest' := feed_grows good (tracks_step ht b) bs hrest
    have hmid : (v.step b).sb.data.size ≤ ((v.step b).feed bs).sb.data.size := by
      obtain ⟨added, he⟩ := hrest'
      have := ring_size_pushAll (v.step b).sb added good.sbLe
      rw [← he.size] at this
      omega
    obtain ⟨e1, e2⟩ := addedLines_of_grows h.sbLe hstep (by omega)
    have hih := ih good (tracks_step ht b) (s.advance v (v.step b) b).scan hrest hfit
    show (addedLines v (v.step b) || (feed (v.step b) (s.advance v (v.step b) b).scan bs).lines) = _
    rw [e1, hih]
    by_cases h1 : v.sb.data.size < (v.step b).sb.data.size <;>
      by_cases h2 : (v.step b).sb.data.size < ((v.step b).feed bs).sb.data.size <;>
      simp [h1, h2] <;>
      omega

/-- **One step's `addedLines` is whether it pushed rows**, at the cap too: the ring then holds
more rows or, full, has moved its oldest one, as long as the step pushes fewer rows than the ring
holds. -/
theorem addedLines_pushAll {v w : Vt} (hv : v.sb.data.size ≤ sbCap) (rows : List (Row × End))
    (hw : w.sb.Like (v.sb.pushAll rows)) (hl : rows.length < sbCap) :
    addedLines v w = decide (rows ≠ []) := by
  have hc : sbCap = 10000 := rfl
  cases rows with
  | nil =>
    have hd : w.sb.data = v.sb.data := hw.1
    have hs : w.sb.start = v.sb.start := hw.2
    simp [addedLines, hd, hs]
  | cons row rest =>
    have hsize := ring_size_pushAll v.sb (row :: rest) hv
    have hfull := fun hf => ring_pushAll_full v.sb hf (row :: rest) (List.cons_ne_nil _ _)
    unfold addedLines
    rw [hw.size, show w.sb.start = (v.sb.pushAll (row :: rest)).start from hw.2]
    generalize v.sb.pushAll (row :: rest) = res at hsize hfull
    simp only [List.length_cons] at hsize hfull hl
    by_cases hs : v.sb.data.size < sbCap
    · have hlt : v.sb.data.size < res.data.size := by omega
      simp [hlt]
    · obtain ⟨e1, e2⟩ := hfull (by omega)
      have hne : v.sb.start ≠ res.start := by
        rw [e2]
        rw [hc] at hl hs e1 ⊢
        split <;> omega
      simp [e1, hne]
      omega

/-- **Output tells that it added rows to the history exactly when it pushed rows onto it**, at
the cap too: output in which the erase scan finds no erase request, fed to a terminal the
emulator can reach, pushes rows, and the same rows onto the history of every terminal alike, and
tells whether there were any, whatever the scanner's state. -/
theorem feed_pushes {v : Vt} (h : Good v) {scan : EraseScan} (ht : Tracks scan v) (s : Scan)
    (bytes : Bytes) (hb : scan.finds bytes = false) (r : Ring) (t : String) (bl : Bool)
    (m : Nat × Nat × Nat) :
    ∃ rows : List (Row × End),
      (feed v s bytes).lines = decide (rows ≠ []) ∧
        ((alike v r t bl m).feed bytes).sb.Like (r.pushAll rows) := by
  induction bytes generalizing v scan s r t bl m with
  | nil => exact ⟨[], by simp [feed], .refl _⟩
  | cons b bs
    ih =>
    simp only [EraseScan.finds, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
    obtain ⟨⟨hnot, hnot'⟩, hrest⟩ := hb
    have hsafe : ∀ s, csiOf v.pstate = some s → fold b = 0x4A → ¬Grows.Dangerous s := by
      intro s hs hJ hd
      apply hnot
      obtain ⟨three, hscan, hthree⟩ := ht.1 s hs
      exact ⟨by rw [hscan, hthree hd], hJ⟩
    obtain ⟨rb, lb, eb, ab⟩ := Pushes.step h b hsafe (fun he hc => hnot' ⟨ht.2 he, hc⟩) r t bl m
    have he :=
      eq_alike (x := (alike v r t bl m).step b) (y := v.step b)
        (by rw [respects_step b (alike v r t bl m), readable_alike, ← respects_step b v])
    obtain ⟨rs, ls, es⟩ :=
      ih (Good.step b h) (tracks_step ht b) (s.advance v (v.step b) b).scan hrest
        ((alike v r t bl m).step b).sb ((alike v r t bl m).step b).title
        ((alike v r t bl m).step b).bell (mice ((alike v r t bl m).step b))
    refine ⟨rb ++ rs, ?_, ?_⟩
    · show
        (addedLines v (v.step b) || (feed (v.step b) (s.advance v (v.step b) b).scan bs).lines) = _
      have hc : sbCap = 10000 := rfl
      rw [addedLines_pushAll h.sbLe rb eb (by omega), ls]
      cases rb <;> cases rs <;> simp
    · rw [feed_cons, congrArg (fun w => (w.feed bs).sb) he, Ring.pushAll_append]
      exact es.trans (ab.pushAll rs)

/-! ## The tokens the old `Stream.Token.Ok` admitted

`Stream.Token.Ok` admits a control sequence written by its bytes of any length, REP and parameter
bytes after an intermediate byte among them, and a REP written with a raised byte. The definitions
it widened are copied here as they were (`Old`): every token the old one admitted, the new one
admits (`ok_old`), with the verdict (`verdict_old`), the standalone (`standalone_old`), but a
token restated (`Stream.Verdict.restates`), which they did not know, and, a stream of them fed
from any state of any terminal that keeps for REP the character they read from the tokens before
it (`Old.leaves`), none restated or VS16 (`Stream.Verdict.widens`), which they did not know
either, the visible (`visible_old`) the old definitions gave it (`tokens_old`). -/

namespace Old

/-- `Stream.Token.Raisable` before it admitted REP. -/
def Raisable : Stream.Token → Prop
  | .csi m _ f => ¬(m = none ∧ f = 0x62)
  | .esc _ | .seq _ _ _ | .escSeq _ _ => True
  | _ => False

/-- `Stream.Token.Ok` before it admitted a control sequence written by its bytes that is REP, is
longer than the scanner holds of one or has a parameter byte after an intermediate byte, REP
written with a raised byte, and one written by its numbers with more than 16 parameters. -/
def Ok : Stream.Token → Prop
  | .text c => 0x20 ≤ c.toNat ∧ c.toNat < 0x7F
  | .control b => b < 0x20 ∧ b ≠ 0x1B ∨ b = 0x7F
  | .csi m ps f => (Stream.Token.csi m ps f).Ok ∧ ps.length ≤ 16
  | .osc p _ =>
    (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧ p.length + 3 ≤ Mediation.oscCap
  | .str i d =>
    (i = 0x50 ∨ i = 0x58 ∨ i = 0x5E ∨ i = 0x5F) ∧ ∀ b ∈ d, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A
  | .esc f => 0x30 ≤ f ∧ f ≤ 0x7E ∧ f ≠ 0x50 ∧ f ≠ 0x58 ∧ f ≠ 0x5B ∧ f ≠ 0x5D ∧ f ≠ 0x5E ∧ f ≠ 0x5F
  | .raised t i => Ok t ∧ Raisable t ∧ 1 ≤ i ∧ i < t.bytes.length
  | .seq ps is f =>
    (∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) ∧
      (∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x2F) ∧
      0x40 ≤ f ∧ f ≤ 0x7E ∧ (is = [] → f ≠ 0x62) ∧ 2 + ps.length + is.length ≤ Mediation.csiCap
  | .escSeq is f => is ≠ [] ∧ (∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x2F) ∧ 0x30 ≤ f ∧ f ≤ 0x7E
  | .char c => 0x80 ≤ c.toNat
  | .stray b => 0x80 ≤ b ∧ b ≤ 0xC1 ∨ 0xF5 ≤ b

/-- `Stream.Token.unowned` before it read a control sequence written by its bytes longer than the
scanner holds of one by `Stream.longVerdict`. -/
def unowned : Stream.Token → Stream.Verdict
  | .text c => .reads [.print c]
  | .control b => Stream.controlVerdict b
  | .csi m ps f => Stream.csiVerdict (m.toList ++ Ref.params ps) f
  | .osc p _ => Stream.oscVerdict p
  | .str i d => Stream.strVerdict i d
  | .esc f => Stream.escVerdict f
  | .raised t _ => (unowned t).lowered t.bytes
  | .seq ps is f => Stream.csiVerdict (ps ++ is) f
  | .escSeq is f => Stream.escSeqVerdict is f
  | .char c => Stream.charVerdict c
  | .stray _ => .rewrites [0xEF, 0xBF, 0xBD]

/-- `Stream.Token.verdict` with the old `unowned`. -/
def verdict (t : Stream.Token) : Stream.Verdict := if t.owned then .owned else unowned t

/-- `Stream.Token.shown` with the old `verdict`. -/
def shown (t : Stream.Token) : List UInt8 :=
  match verdict t with
  | .rewrites b => b
  | v => if v.written then t.bytes else []

/-- `Stream.Token.Standalone` when REP was only a control sequence written by its numbers,
unmarked, with the final byte `b`. -/
def Standalone (t : Stream.Token) : Prop :=
  (∀ ps, t ≠ .csi none ps 0x62) ∧ (∀ c, t ≠ .char c) ∧ ∀ b, t ≠ .stray b

/-- The character REP repeats after a token, from `last`, the one before it, as `Stream.visible`
read it from the tokens before it read the terminal's. -/
def leaves (last : Option Char) : Stream.Token → Option Char
  | .text c => some c
  | .char c =>
    if c.toNat < 0xA0 then none
    else if Ref.width c = 0 then if Ref.inRanges Ref.formatting c.toNat then none else last
    else some c
  | .stray _ => some '�'
  | _ => none

/-- `Stream.visible` when REP was only a control sequence written by its numbers, unmarked, with
the final byte `b`, with the old `shown`, and with REP's character read from the tokens before it
(`leaves`), each REP shown as `Stream.visible` shows it. -/
def visible {V : Type} (feed : V → List UInt8 → V) (colCount rowCount : V → Nat)
    (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes) :
    V → Option Char → List Stream.Token → List UInt8
  | _, _, [] => []
  | v, last, .csi none ps 0x62 :: ts =>
    (match last with
      | some c =>
        (Stream.repRuns feed colCount cursorPos getModes v (some c)
              (min (Ref.count (ps.headD 0)) (colCount v * rowCount v))).flatMap
          fun m =>
          String.utf8EncodeChar (Render.scrub c) ++ if 2 ≤ m then Ref.csi [m - 1] 0x62 else []
      | none => []) ++
      visible feed colCount rowCount cursorPos getModes
        (feed v (Stream.Token.csi none ps 0x62).bytes) none ts
  | v, last, t :: ts =>
    shown t ++ visible feed colCount rowCount cursorPos getModes (feed v t.bytes) (leaves last t) ts

end Old

/-- Every token the old `Stream.Token.Raisable` admitted, the new one admits. -/
theorem raisable_old {t : Stream.Token} (h : Old.Raisable t) : t.Raisable := by
  cases t <;> trivial

/-- Every token the old `Stream.Token.Ok` admitted, the new one admits. -/
theorem ok_old : ∀ (t : Stream.Token), Old.Ok t → t.Ok
  | .text _, h | .control _, h | .osc _ _, h | .str _ _, h | .esc _, h | .escSeq _ _, h
  | .char _, h | .stray _, h => h
  | .csi _ _ _, h => h.1
  | .raised t _, h => by
    obtain ⟨h, hr, h1, h2⟩ := h
    exact ⟨ok_old t h, raisable_old hr, h1, h2⟩
  | .seq _ _ _, h => by
    obtain ⟨hp, hi, h1, h2, -, -⟩ := h
    refine ⟨hp, fun b hb => hi b (List.mem_of_mem_take hb), fun b hb => ⟨(hi b hb).1, ?_⟩, h1, h2⟩
    have := (hi b hb).2
    u8

/-- A token the old `Stream.Token.Ok` admitted is read as the old definitions read it: a control
sequence written by its bytes fits what the scanner holds of one. -/
theorem unowned_old : ∀ (t : Stream.Token), Old.Ok t → t.unowned = Old.unowned t
  | .text _, _ | .control _, _ | .csi _ _ _, _ | .osc _ _, _ | .str _ _, _ | .esc _, _
  | .escSeq _ _, _ | .char _, _ | .stray _, _ => rfl
  | .raised t _, h => by
    obtain ⟨h, -, -, -⟩ := h
    show t.unowned.lowered t.bytes = (Old.unowned t).lowered t.bytes
    rw [unowned_old t h]
  | .seq ps is f, h => by
    obtain ⟨-, -, -, -, -, hc⟩ := h
    show
      (if 2 + ps.length + is.length ≤ csiCap then Stream.csiVerdict (ps ++ is) f
        else Stream.longVerdict (Stream.Csi.read (ps ++ is)) f) = Stream.csiVerdict (ps ++ is) f
    rw [ite_eq_left hc]

/-- …so it gets the verdict the old definitions gave it… -/
theorem verdict_old {t : Stream.Token} (h : Old.Ok t) : t.verdict = Old.verdict t := by
  unfold Stream.Token.verdict Old.verdict
  rw [unowned_old t h]

/-- …and clients are shown what the old definitions showed them of it. -/
theorem shown_old {t : Stream.Token} (h : Old.Ok t) : t.shown = Old.shown t := by
  unfold Stream.Token.shown Old.shown
  rw [verdict_old h]
  cases Old.verdict t <;> rfl

/-- A control sequence written by its bytes with an intermediate byte is no REP the terminal acts
on. -/
theorem shaped_inters (ps : Bytes) {is : Bytes} (hne : is ≠ [])
    (hi : ∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x2F) : repShaped (Stream.Csi.read (ps ++ is)) = false := by
  have e :
      (Stream.Csi.read (ps ++ is)).inters = (ps.foldl Stream.Csi.Collect.step {}).inters ++ is := by
    show ((ps ++ is).foldl Stream.Csi.Collect.step {}).close.inters = _
    simp only [List.foldl_append, fold_inters is _ hi, close_inters]
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold repShaped
  rw [e]
  simp

/-- A token that is no REP, as its verdict has it, and no REP written by its numbers. -/
theorem rep_iff_of {t : Stream.Token} (h : t.verdict ≠ .repeated)
    (hn : ∀ ps, t ≠ .csi none ps 0x62) : t.verdict = .repeated ↔ ∃ ps, t = .csi none ps 0x62 :=
  ⟨fun e => absurd e h, fun ⟨ps, e⟩ => absurd e (hn ps)⟩

/-- A token the old `Stream.Token.Ok` admitted is REP, as its verdict has it, exactly when it is a
control sequence written by its numbers, unmarked, with the final byte `b`, the one REP the old
definitions knew: one written by its bytes that the old one admitted has an intermediate byte,
and the old one raised no REP. -/
theorem rep_old :
    ∀ (t : Stream.Token), Old.Ok t → (t.verdict = .repeated ↔ ∃ ps, t = .csi none ps 0x62)
  | .text _, _ => rep_iff_of (verdict_ne (by simp [Stream.Token.unowned])) (fun _ e => nomatch e)
  | .control b, _ => rep_iff_of (verdict_ne (control_ne_rep b)) (fun _ e => nomatch e)
  | .osc p _, _ => rep_iff_of (verdict_ne (osc_ne_rep p)) (fun _ e => nomatch e)
  | .str i d, _ => rep_iff_of (verdict_ne (str_ne_rep i d)) (fun _ e => nomatch e)
  | .esc f, _ => rep_iff_of (verdict_ne (esc_ne_rep f)) (fun _ e => nomatch e)
  | .escSeq is f, _ => rep_iff_of (verdict_ne (escSeq_ne_rep is f)) (fun _ e => nomatch e)
  | .char c, _ => rep_iff_of (verdict_ne (char_ne_rep c)) (fun _ e => nomatch e)
  | .stray _, _ => rep_iff_of (verdict_ne (by simp [Stream.Token.unowned])) (fun _ e => nomatch e)
  | .csi m ps f, h => by
    rw [csi_verdict_rep (ok_old _ h)]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨ps, rfl⟩
    · rintro ⟨_, e⟩
      cases e
      exact ⟨rfl, rfl⟩
  | .raised t _, h => by
    obtain ⟨h, hr, -, -⟩ := h
    rw [raised_verdict, rep_old t h]
    constructor
    · rintro ⟨ps, rfl⟩
      simp [Old.Raisable] at hr
    · rintro ⟨_, e⟩
      cases e
  | .seq ps is f, h => by
    obtain ⟨-, hi, -, -, hb, -⟩ := h
    rw [seq_verdict_rep]
    constructor
    · rintro ⟨rfl, hs⟩
      rw [shaped_inters ps (fun e => hb e rfl) hi] at hs
      cases hs
    · rintro ⟨_, e⟩
      cases e

/-- A token the old `Stream.Token.Ok` admitted and no verdict restates is standalone exactly when
the old definitions had it so. -/
theorem standalone_old {t : Stream.Token} (h : Old.Ok t) (hq : ∀ r, t.verdict ≠ .restates r) :
    t.Standalone ↔ Old.Standalone t := by
  have e := rep_old t h
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    exact ⟨fun ps hp => h1 (e.2 ⟨ps, hp⟩), h3, h4⟩
  · rintro ⟨h1, h3, h4⟩
    exact ⟨fun hr => by obtain ⟨ps, hp⟩ := e.1 hr; exact h1 ps hp, hq, h3, h4⟩

/-- What clients see of a stream of tokens the old `Stream.Token.Ok` admitted, none restated or
VS16, fed from any state of a terminal that keeps for REP the character the old definitions read
from the tokens (`Old.leaves`) and holds no regional indicator for it, whose REP clients are shown
otherwise (`Stream.repShown`): what the old definitions had them see. -/
theorem visible_old {V : Type} (feed : V → Bytes → V) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes)
    (getSlots : V → Vt.Slots) (repeats : V → Option Char)
    (hreg : ∀ w c, repeats w = some c → Ref.regional c = false) :
    ∀ (v : V) (ts : List Stream.Token),
      (∀ t ∈ ts, Old.Ok t ∧ (∀ r, t.verdict ≠ .restates r) ∧ t.verdict ≠ .widens) →
      (∀ w, ∀ t ∈ ts, repeats (feed w t.bytes) = Old.leaves (repeats w) t) →
      Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats v ts =
        Old.visible feed colCount rowCount cursorPos getModes v (repeats v) ts
  | _, [], _, _ => by simp only [Stream.visible, Old.visible]
  | v, t :: ts, h, hk => by
    have ht := (h t List.mem_cons_self).1
    have hq := (h t List.mem_cons_self).2.1
    have hw := (h t List.mem_cons_self).2.2
    have hts : ∀ t' ∈ ts, Old.Ok t' ∧ (∀ r, t'.verdict ≠ .restates r) ∧ t'.verdict ≠ .widens :=
      fun t' m => h t' (List.mem_cons_of_mem t m)
    have hks : ∀ w, ∀ t' ∈ ts, repeats (feed w t'.bytes) = Old.leaves (repeats w) t' :=
      fun w t' m => hk w t' (List.mem_cons_of_mem t m)
    by_cases hr : ∃ ps, t = .csi none ps 0x62
    · obtain ⟨ps, rfl⟩ := hr
      rw [visible_cons_rep feed colCount rowCount getRow cursorPos getModes getSlots repeats v ts
          ((rep_old _ ht).2 ⟨ps, rfl⟩),
        visible_old feed colCount rowCount getRow cursorPos getModes getSlots repeats hreg _ ts hts
          hks,
        hk v _ List.mem_cons_self]
      cases hr : repeats v with
      | none =>
        rw [Old.visible.eq_3]
        rfl
      | some c =>
        rw [Old.visible.eq_2]
        have he : Stream.repShown c = fun m =>
            String.utf8EncodeChar (Render.scrub c) ++
              if 2 ≤ m then Ref.csi [m - 1] 0x62 else [] := by
          funext m
          unfold Stream.repShown
          rw [ite_eq_right (by simp [hreg v c hr])]
        show List.flatMap _ _ ++ _ = _
        rw [he]
        rfl
    · rw [visible_cons_other feed colCount rowCount getRow cursorPos getModes getSlots repeats v ts
          (fun e => hr ((rep_old t ht).1 e)) hq hw,
        visible_old feed colCount rowCount getRow cursorPos getModes getSlots repeats hreg _ ts hts
          hks,
        shown_old ht, Old.visible.eq_4, hk v t List.mem_cons_self]
      exact fun ps e => hr ⟨ps, e⟩

/-- **The widened `Stream.Token.Ok` is no weaker for the tokens the old one admitted**: it admits
each of them, with the verdict, the standalone, but a token restated (`Stream.Verdict.restates`),
which the old definitions did not know, and, a stream of them fed from any state of any terminal
that keeps for REP the character the old definitions read from the tokens (`Old.leaves`) and holds
no regional indicator for it, whose REP clients are shown otherwise (`Stream.repShown`), none
restated or VS16 (`Stream.Verdict.widens`), which they did not know either, the visible the old
definitions gave it. So each headline stated over the new definitions, `stream_exact`,
`passes_listed` and `listed_passes` among them, states of every token and stream the old one
admitted, neither restated nor VS16, what it stated over the old ones on such a terminal. -/
theorem tokens_old :
    (∀ t : Stream.Token, Old.Ok t →
        t.Ok ∧ t.verdict = Old.verdict t ∧ t.shown = Old.shown t ∧
          ((∀ r, t.verdict ≠ .restates r) → (t.Standalone ↔ Old.Standalone t))) ∧
      ∀ {V : Type} (feed : V → Bytes → V) (colCount rowCount : V → Nat)
        (getRow : V → Nat → Vt.Row) (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes)
        (getSlots : V → Vt.Slots) (repeats : V → Option Char) (v : V) (ts : List Stream.Token),
        (∀ w c, repeats w = some c → Ref.regional c = false) →
        (∀ t ∈ ts, Old.Ok t ∧ (∀ r, t.verdict ≠ .restates r) ∧ t.verdict ≠ .widens) →
        (∀ w, ∀ t ∈ ts, repeats (feed w t.bytes) = Old.leaves (repeats w) t) →
          Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats v ts =
            Old.visible feed colCount rowCount cursorPos getModes v (repeats v) ts :=
  ⟨fun t h => ⟨ok_old t h, verdict_old h, shown_old h, standalone_old h⟩,
    fun feed colCount rowCount getRow cursorPos getModes getSlots repeats v ts hreg h hk =>
      visible_old feed colCount rowCount getRow cursorPos getModes getSlots repeats hreg v ts h
        hk⟩

end Terminal.Mediation
