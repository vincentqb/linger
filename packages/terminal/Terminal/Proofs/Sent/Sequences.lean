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

/-! # What the mediator sends of escape and control sequences

What a chunk tells beside the terminal (`Told`): where it leaves the scanner, what clients are
shown, what the program is written, whether it asks, the notice, the marks, the progress and the
clipboard writes, read byte by byte and through a chunk's halves. Fed from ground, ESC is held and
the bytes after it are read from the escape. What a control sequence tells, however long and
however it is written, and an escape sequence with intermediates; no REP is answered, and what
clients see of a REP of at most 65535 takes at most 12 bytes for each row it takes.
`Terminal.Proofs.Sent`, which imports this module, states what the mediator sends of a stream. -/

namespace Terminal.Mediation

open Terminal.Vt Terminal.Render

/-- What a chunk tells beside the terminal: where it leaves the scanner, what clients are shown,
what the program is written, whether it asks, the notice, the marks and the progress it reports,
and the clipboard writes it asks for. -/
structure Told where
  scan : Scan
  visible : Bytes := []
  replies : Bytes := []
  asks : Bool := false
  notice : Option Bytes := none
  marks : List Mark := []
  progress : Option (Option Progress) := none
  clips : List (Option Clip) := []

/-- What a scanned chunk tells. -/
def Result.told (r : Result Vt) : Told :=
  ⟨r.scan, r.visible, r.replies, r.asks, r.notice, r.marks, r.progress, r.clips⟩

/-- What a chunk and the chunk after it tell. -/
def Told.append (x y : Told) : Told :=
  ⟨y.scan, x.visible ++ y.visible, x.replies ++ y.replies, x.asks || y.asks, y.notice.or x.notice,
    x.marks ++ y.marks, y.progress.or x.progress, x.clips ++ y.clips⟩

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
    (s.hears b).progress, (s.clip u b).toList⟩

theorem told_cons (u : Vt) (s : Scan) (b : UInt8) (bs : Bytes) :
    (feed u s (b :: bs)).told =
      (byteTold s u b).append (feed (u.step b) (byteTold s u b).scan bs).told := rfl

theorem told_nil (u : Vt) (s : Scan) : (feed u s []).told = { scan := s } := rfl

theorem told_single (u : Vt) (s : Scan) (b : UInt8) : (feed u s [b]).told = byteTold s u b := by
  rw [told_cons, told_nil, Told.append_quiet]

/-- What a token tells, fed from ground, its clients shown `visible`, from `w`, the terminal once
the token has been fed: the scanner back in ground, the token's reply, whether it asks, its
notice, its mark, its progress and its clipboard write. -/
def tokenTold (t : Stream.Token) (w : Vt) (visible : Bytes) : Told :=
  { scan := .ground, visible, replies := t.reply versionNumber (seen w), asks := t.asks,
    notice := t.notice, marks := t.mark.toList, progress := t.progress, clips := t.clip.toList }

theorem byteTold_of_step {s : Scan} (u : Vt) (b : UInt8) (h : ∀ rev, s ≠ .csi rev)
    (hc : ∀ inner, s ≠ .c1 inner) (hl : s ≠ .csiLong) :
    byteTold s u b =
      ⟨(s.step u (u.step b) b).scan, (s.step u (u.step b) b).visible,
        (s.step u (u.step b) b).replies, (s.hears b).asks, (s.hears b).notice, (s.mark b).toList,
        (s.hears b).progress, (s.clip u b).toList⟩ := by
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
    beq_iff_eq, he, hlo, Scan.hears, Scan.mark, Scan.clip, Option.toList]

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
    Stream.Token.notice, Stream.Token.mark, Stream.Token.clip, Stream.Token.progress,
    Stream.Token.bytes]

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
      Stream.Token.mark, Stream.Token.clip, Stream.Token.progress, Stream.Token.bytes, ctlShown,
      release, Bool.false_eq_true, ↓reduceIte, Option.toList]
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
  simp only [Scan.stepLow, Scan.hears, Scan.mark, Scan.clip, hc, Bool.false_eq_true, ↓reduceIte,
    Option.toList]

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
      Stream.Token.clip, Stream.Token.progress, ↓reduceIte, Stream.Verdict.written, da1Reply_eq,
      Option.isSome_none, Option.toList, beq_self_eq_true]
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
      Stream.Token.mark, Stream.Token.clip, Stream.Token.progress, Option.isSome_none,
      Option.toList]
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
  simp only [Scan.stepLow, Scan.hears, Scan.mark, Scan.clip, hc, e1, e2, e3, e4, e5, hlt,
    Bool.false_eq_true, ↓reduceIte, Option.toList]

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
  simp only [Scan.stepLow, Scan.hears, Scan.mark, Scan.clip, hc, e1, e5, Bool.false_eq_true,
    ↓reduceIte, Option.toList, csiEnd_scan]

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
    (hprog : t.progress = none) (hclip : t.clip = none) :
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
  rw [hrep, hasks, hnot, hmark, hprog, hclip]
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
  exact tokenTold_csi _ _ f _ _ hbytes rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl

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
  simp only [Scan.stepLow, Scan.hears, Scan.mark, Scan.clip, hc, e1, e2, e3, e4, e5, hlt,
    Bool.false_eq_true, ↓reduceIte, Option.toList]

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
  simp only [Scan.stepLow, Scan.hears, Scan.mark, Scan.clip, hc, e1, e2, e3, e5, Bool.false_eq_true,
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
  simp only [Scan.stepLow, Scan.hears, Scan.mark, Scan.clip, hc, e1, e5, Bool.false_eq_true,
    ↓reduceIte, Option.toList, csiLongEnd_scan, csiLongEnd_replies]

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
      exact tokenTold_csi _ _ f _ _ hbytes rfl hun hrep rfl rfl rfl rfl rfl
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
        Stream.Token.mark, Stream.Token.clip, Stream.Token.progress, Option.isSome_none,
        Option.toList]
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
      Stream.Token.clip, Stream.Token.progress, Option.isSome_none, Option.toList]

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
          (s.mark b).toList, (s.hears b).progress, (s.clip u b).toList⟩ := by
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
  simp only [Scan.stepLow, Scan.hears, Scan.mark, Scan.clip, hc, hr, hbel, Bool.false_eq_true,
    ↓reduceIte, Option.toList]

theorem byteTold_escInter_inter (u : Vt) (i : UInt8) {j : UInt8} (h1 : 0x20 ≤ j) (h2 : j ≤ 0x2F) :
    byteTold (.escInter i) u j = { scan := .escDrop false } := by
  have hc : (j == 0x18 || j == 0x1A) = false := not_cancel_of_ge h1
  have hbel : (j == BEL) = false := by u8
  have hr : (0x30 ≤ j && j ≤ 0x7E) = false := by u8
  have hr2 : (0x20 ≤ j && j ≤ 0x2F) = true := by u8
  rw [byteTold_folding u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h) rfl (by u8),
    hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, Scan.clip, hc, hr, hr2, hbel, Bool.false_eq_true,
    ↓reduceIte, Option.toList]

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
  simp only [Scan.stepLow, Scan.hears, Scan.mark, Scan.clip, hc, hr, he, hl, hbel,
    Bool.false_eq_true, ↓reduceIte, Option.toList]

theorem byteTold_escDrop_final (u : Vt) {f : UInt8} (h1 : 0x30 ≤ f) (h2 : f ≤ 0x7E) :
    byteTold (.escDrop false) u f = { scan := .ground } := by
  have hc : (f == 0x18 || f == 0x1A) = false := not_cancel_of_ge (UInt8.le_trans (by decide) h1)
  have hbel : (f == BEL) = false := by u8
  have hr : (0x30 ≤ f && f ≤ 0x7E) = true := by u8
  rw [byteTold_folding u (fun _ h => Scan.noConfusion h) (fun _ h => Scan.noConfusion h)
      (fun h => Scan.noConfusion h) rfl (by u8),
    hc]
  simp only [Scan.stepLow, Scan.hears, Scan.mark, Scan.clip, hc, hr, hbel, Bool.false_eq_true,
    ↓reduceIte, Option.toList]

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
    Stream.Token.mark, Stream.Token.clip, Stream.Token.progress, Option.isSome_none, Option.toList]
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
        rfl rfl rfl
  | some out =>
    have hA := told_csi_prefix v _ hb hcap
    have hAs :
      (feed v .ground ([ESC, 0x5B] ++ Ref.params ps)).scan =
        .csi ((Ref.params ps).reverse ++ [0x5B, ESC]) :=
      congrArg Told.scan hA
    rw [Option.getD_some, hbytes, told_append, hA, hAs, Told.quiet_append, told_single,
      byteTold_csi_rep _ _ hr]
    simp only [tokenTold, rep_reply, Stream.Token.asks, Stream.Token.notice, Stream.Token.mark,
      Stream.Token.clip, Stream.Token.progress, Option.isSome_none, Option.toList]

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

end Terminal.Mediation
