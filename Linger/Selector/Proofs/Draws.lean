module

public import Linger.Selector.CoreSpec.Ops
public import Linger.Selector.CoreSpec.Wrong
public import Linger.Selector.CoreCode.Picker
import all Linger.Selector.CoreCode.Picker
import all Linger.Selector.Proofs.Frame
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Collect
import all Terminal.Proofs.Sent
import all Terminal.Proofs.Reads
import all Terminal.Proofs.Hidden

public section

/-! # The chooser's frames only draw

A frame and an update are made of tokens of the terminal's stream (`Terminal.Stream.Token`): SGR,
CUP, the cursor home, CR, LF and characters, each read as sequences of the model that draw or as
a character the model does not state, and each mark right after a character that takes a column
or another mark, at most eight after one (`Drawing`). A cell's pen is one the picker builds
(`Plain`), whose SGR the model reads, and its marks, at most eight, follow its character. So
linger's frames and updates only draw. Bytes that begin with OSC 9, a mode's set or reset, BEL,
DECSC, the underline's colour (SGR 58) or a mark do not, whatever follows, since the token that
covers their first byte is the sequence itself; no bytes that hold OSC 9 anywhere do, since an ESC
inside a token that only draws is the start of an ST; and no bytes that hold nine marks in a row
do, since a byte that begins a character from U+0080 begins a token. -/

namespace Linger.Selector.Picker

open Terminal.Stream
open Terminal.Vt (Cell Pen)
open Terminal.Render (csiNum csiNum2 csiPlain csiB crlfB)

/-- A token of bytes that only draw: as `Drawing` asks of each. -/
private def DrawTok (t : Token) : Prop :=
  t.Ok ∧
    ((∃ ss, t.reads = some ss ∧ ∀ s ∈ ss, Draws s) ∨
      ∃ c, t = .char c ∧ (t.verdict = .departs .text ∨ t.verdict = .widens))

/-! ## Marks with room -/

private theorem marked_char (r : Nat) (c : Char) (ts : List Token) :
    Marked r (.char c :: ts) =
      if Terminal.Vt.Ref.width c = 0 then 0 < r ∧ Marked (r - 1) ts else Marked 8 ts := rfl

private theorem marked_mono {ts : List Token} :
    ∀ {r s : Nat}, r ≤ s → Marked r ts → Marked s ts := by
  induction ts with
  | nil =>
    intros; trivial
  | cons t ts ih =>
    intro r s hrs h
    cases t
    case char c =>
      rw [marked_char] at h ⊢
      split
      · rename_i hw
        rw [ite_eq_left hw] at h
        exact ⟨by omega, ih (by omega) h.2⟩
      · rename_i hw
        rw [ite_eq_right hw] at h
        exact h
    all_goals exact h

/-- Marks with room, then tokens with room for none: the marks those have room for. -/
private theorem marked_append {ts us : List Token} (hu : Marked 0 us) :
    ∀ {r : Nat}, Marked r ts → Marked r (ts ++ us) := by
  induction ts with
  | nil =>
    intro r _; exact marked_mono (Nat.zero_le r) hu
  | cons t ts ih =>
    intro r h
    cases t
    case char c =>
      rw [List.cons_append, marked_char]
      rw [marked_char] at h
      split
      · rename_i hw
        rw [ite_eq_left hw] at h
        exact ⟨h.1, ih h.2⟩
      · rename_i hw
        rw [ite_eq_right hw] at h
        exact ih h
    case text c => exact ih (r := 8) h
    all_goals exact ih (r := 0) h

/-- Characters, no more than there is room for marks: each takes a column, or is a mark with
room. -/
private theorem marked_marks :
    ∀ (ms : List Char) {r : Nat}, ms.length ≤ r → r ≤ 8 → Marked r (ms.map Token.char) := by
  intro ms
  induction ms with
  | nil =>
    intros; trivial
  | cons m ms ih =>
    intro r hl hr
    simp only [List.length_cons] at hl
    rw [List.map_cons, marked_char]
    split
    · exact ⟨by omega, ih (by omega) (by omega)⟩
    · exact ih (by omega) (Nat.le_refl 8)

/-- No more marks come in a row than there is room for. -/
private theorem marked_run {m : Char} (hw : Terminal.Vt.Ref.width m = 0) (post : List Token) :
    ∀ (k : Nat) {r : Nat}, r < k → ¬Marked r (List.replicate k (.char m) ++ post) := by
  intro k
  induction k with
  | zero =>
    intro r h; exact absurd h (Nat.not_lt_zero r)
  | succ k ih =>
    intro r h hm
    rw [List.replicate_succ, List.cons_append, marked_char, ite_eq_left hw] at hm
    exact
      ih
        (by
          have := hm.1; omega)
        hm.2

/-- After any tokens, at most eight marks have room. -/
private theorem marked_prefix {post : List Token} :
    ∀ (pre : List Token) {r : Nat}, r ≤ 8 → Marked r (pre ++ post) → ∃ s ≤ 8, Marked s post := by
  intro pre
  induction pre with
  | nil =>
    intro r hr h; exact ⟨r, hr, h⟩
  | cons t pre ih =>
    intro r hr h
    cases t
    case char c =>
      rw [List.cons_append, marked_char] at h
      split at h
      · exact ih (by omega) h.2
      · exact ih (Nat.le_refl 8) h
    case text c => exact ih (r := 8) (Nat.le_refl 8) h
    all_goals exact ih (r := 0) (Nat.zero_le 8) h

/-! ## Bytes that only draw, joined -/

private theorem drawing_nil : Drawing [] := ⟨[], rfl, by simp, trivial⟩

private theorem drawing_append {a b : List UInt8} (ha : Drawing a) (hb : Drawing b) :
    Drawing (a ++ b) := by
  obtain ⟨ts, rfl, hts, hmt⟩ := ha
  obtain ⟨us, rfl, hus, hmu⟩ := hb
  refine ⟨ts ++ us, by simp, fun t ht => ?_, marked_append hmu hmt⟩
  rcases List.mem_append.mp ht with h | h
  · exact hts t h
  · exact hus t h

private theorem drawing_tok {t : Token} (h : DrawTok t) (hm : Marked 0 [t]) : Drawing t.bytes :=
  ⟨[t], by simp, fun u hu => by
    rw [List.mem_singleton] at hu
    subst hu
    exact h, hm⟩

private theorem drawing_flatMap {α : Type} {xs : List α} {f : α → List UInt8}
    (h : ∀ x ∈ xs, Drawing (f x)) : Drawing (xs.flatMap f) := by
  induction xs with
  | nil => exact drawing_nil
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact drawing_append (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem drawing_intersperse {sep : List UInt8} {xs : List (List UInt8)} (hs : Drawing sep)
    (h : ∀ x ∈ xs, Drawing x) : Drawing (xs.intersperse sep).flatten := by
  induction xs with
  | nil => exact drawing_nil
  | cons x xs ih =>
    cases xs with
    | nil => simpa using h x (by simp)
    | cons y ys =>
      rw [List.intersperse_cons_cons, List.flatten_cons, List.flatten_cons]
      refine drawing_append (h x (by simp)) (drawing_append hs ?_)
      exact ih fun z hz => h z (by simp_all)

/-! ## A token's verdict -/

/-- XTSAVE, which the terminal reads as one save, reads no sequence that draws. -/
private theorem saves_not {t : Token} {ss : List Terminal.Vt.Ref.Seq} (h : t.verdict = .saves ss) :
    ∃ s ∈ ss, ¬Draws s := by
  unfold Token.verdict at h
  split at h
  · cases h
  · obtain ⟨vs, rfl⟩ := Terminal.Vt.Reads.saves_one t h
    exact ⟨_, List.mem_singleton_self _, fun h => h⟩

/-- A token the terminal reads as sequences that draw is shown to clients as written: it is not
XTSAVE, which clients are shown nothing of. -/
private theorem reads_eq {t : Token} {ss : List Terminal.Vt.Ref.Seq} (h : t.reads = some ss)
    (hd : ∀ s ∈ ss, Draws s) : t.verdict = .reads ss := by
  unfold Token.reads at h
  split at h
  · rename_i ss' hv
    cases h
    exact hv
  · rename_i ss' hv
    cases h
    obtain ⟨s, hs, hn⟩ := saves_not hv
    exact absurd (hd s hs) hn
  · cases h

private theorem drawTok_reads {t : Token} (hok : t.Ok) {ss : List Terminal.Vt.Ref.Seq}
    (hv : t.verdict = .reads ss) (hd : ∀ s ∈ ss, Draws s) : DrawTok t :=
  ⟨hok, .inl ⟨ss, by simp only [Token.reads, hv], hd⟩⟩

private theorem raised_unwritten (u : Token) (i : Nat) :
    (Token.raised u i).verdict.written = false := by
  show (if u.owned then Verdict.owned else u.unowned.lowered u.bytes).written = false
  split
  · rfl
  · unfold Verdict.lowered
    split
    · rfl
    · rename_i h
      simpa using h

private theorem not_raised {t : Token} (h : DrawTok t) (u : Token) (i : Nat) : t ≠ .raised u i := by
  rintro rfl
  obtain ⟨-, ⟨ss, hr, hd⟩ | ⟨c, hc, -⟩⟩ := h
  · have hw := raised_unwritten u i
    rw [reads_eq hr hd] at hw
    cases hw
  · cases hc

/-- A token whose verdict reads no sequence that draws, departs from the model for no reason a
drawing admits and does not widen (`Verdict.widens`) does not only draw. -/
private theorem refute {t : Token} (h : DrawTok t) {v : Verdict} (hv : t.verdict = v)
    (hr : ∀ ss, v = .reads ss → ∃ s ∈ ss, ¬Draws s) (hc : v ≠ .departs .text)
    (hwide : v ≠ .widens) : False := by
  obtain ⟨-, ⟨ss, hrd, hd⟩ | ⟨c, -, htext | hwd⟩⟩ := h
  · obtain ⟨s, hs, hn⟩ := hr ss (hv ▸ reads_eq hrd hd)
    exact hn (hd s hs)
  · exact hc (hv ▸ htext)
  · exact hwide (hv ▸ hwd)

/-! ## The pieces of a frame -/

/-- A control sequence whose final byte ends no request the terminal answers is none of them. -/
private theorem unlisted (body : List UInt8) {f : UInt8}
    (hf : ∀ r ∈ csiRequests, r.getLast? ≠ some f) :
    csiRequests.contains ([0x1B, 0x5B] ++ body ++ [f]) = false := by
  have hn : ([0x1B, 0x5B] ++ body ++ [f] : List UInt8) ∉ csiRequests := fun hm =>
    hf _ hm List.getLast?_concat
  simpa using hn

/-- A control sequence its numbers write, at most 30 of at most 65535, with no private marker,
whose final byte ends no request: the terminal does not own it, and reads it as `csiVerdict`
reads its parameters. -/
private theorem plain_verdict {ps : List Nat} {f : UInt8} (hl : ps.length ≤ 30)
    (hf : ∀ r ∈ csiRequests, r.getLast? ≠ some f)
    (ha : ∀ c : Csi, c.marker = none → c.inters = [] → c.asks f = false) :
    (Token.csi none ps f).verdict = csiVerdict (Terminal.Vt.Ref.params ps) f := by
  have hrc := Terminal.Mediation.read_csi (m := none) (by simp) hl
  simp only [Option.toList_none, List.nil_append] at hrc
  unfold Token.verdict
  have hown : (Token.csi none ps f).owned = false := by
    show csiOwned ((none : Option UInt8).toList ++ Terminal.Vt.Ref.params ps) f = false
    simp only [Option.toList_none, List.nil_append]
    unfold csiOwned
    rw [unlisted _ hf, Bool.false_or, Bool.or_eq_false_iff]
    refine ⟨ha _ hrc.1 hrc.2.1, ?_⟩
    simp [Csi.modeAsked, hrc.2.1]
  rw [hown]
  rfl

private theorem asks_plain (f : UInt8) (hf : f = 0x48 ∨ f = 0x6D) (c : Csi) (hm : c.marker = none)
    (hi : c.inters = []) : c.asks f = false := by
  unfold Csi.asks
  rw [hm, hi]
  rcases hf with rfl | rfl <;> cases c.ignored <;> rfl

/-- CUP, as its numbers write it, each at most 65535, only draws. -/
private theorem tok_cup (a b : Nat) (ha : a ≤ 65535) (hb : b ≤ 65535) :
    DrawTok (.csi none [a, b] 0x48) := by
  have hrc := Terminal.Mediation.read_csi (m := none) (ps := [a, b]) (by simp) (by simp)
  have hrp :=
    Terminal.Mediation.read_params (m := none) (ps := [a, b]) (by simp) (by simp) (by simp [ha, hb])
  simp only [Option.toList_none, List.nil_append] at hrc hrp
  refine
    drawTok_reads ⟨by simp, by simp, by simp [ha, hb], by decide, by decide⟩ (ss := [.cup a b]) ?_
      (by simp [Draws])
  rw [plain_verdict (by simp) (by decide) (asks_plain 0x48 (by decide))]
  unfold csiVerdict
  simp only [hrc.1, hrc.2.1, hrc.2.2, hrp]
  rfl

/-- `CSI row ; col H`, as the renderer writes it, is CUP's token. -/
private theorem csiNum2_tok (a b : Nat) :
    csiNum2 a b 0x48 = (Token.csi none [a, b] 0x48).bytes := by
  simp [csiNum2, csiB, Token.bytes, Terminal.Vt.Ref.params, Terminal.Vt.Conform.dec_eq_digits]

private theorem home_tok : csiPlain 0x48 = (Token.csi none [] 0x48).bytes := rfl

private theorem drawing_home : Drawing (csiPlain 0x48) := by
  rw [home_tok]
  refine
    drawing_tok
      (drawTok_reads
        (by
          unfold Token.Ok; decide)
        (ss := [.cup 0 0]) rfl ?_)
      trivial
  simp [Draws]

private theorem drawing_crlf : Drawing crlfB := by
  refine ⟨[.control 0x0D, .control 0x0A], rfl, ?_, trivial⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact
      drawTok_reads
        (by
          unfold Token.Ok; decide)
        (ss := [.cr]) rfl (by simp [Draws])
  · exact
      drawTok_reads
        (by
          unfold Token.Ok; decide)
        (ss := [.lf]) rfl (by simp [Draws])

private theorem drawing_cup (a b : Nat) (ha : a ≤ 65535) (hb : b ≤ 65535) :
    Drawing (csiNum2 a b 0x48) := by
  rw [csiNum2_tok]
  exact drawing_tok (tok_cup a b ha hb) trivial

/-- A character from U+00A0 is a token that only draws: the model reads it as itself or as a
format character, widens the glyph before it (VS16) or does not state how a terminal draws it. -/
private theorem char_tok (c : Char) (hc : 0xA0 ≤ c.toNat) : DrawTok (.char c) := by
  have hok : (Token.char c).Ok := show 0x80 ≤ c.toNat by omega
  have hv : (Token.char c).verdict = charVerdict c := rfl
  unfold charVerdict at hv
  rw [ite_eq_right (show ¬c.toNat < 0xA0 by omega)] at hv
  split at hv
  · exact drawTok_reads hok hv (by simp [Draws])
  · split at hv
    · exact ⟨hok, .inr ⟨c, rfl, .inr hv⟩⟩
    · split at hv
      · exact drawTok_reads hok hv (by simp [Draws])
      · exact ⟨hok, .inr ⟨c, rfl, .inl hv⟩⟩

/-- A printable character's UTF-8 is a token that only draws: printable ASCII reads as itself, and
a character from U+00A0 is `char_tok`'s. -/
private theorem utf8_tok (c : Char) (h : Terminal.Render.Printable c) :
    ∃ t, Terminal.Render.utf8 c = t.bytes ∧ DrawTok t ∧ (t = .text c ∨ t = .char c) := by
  obtain ⟨h0, h7, h1⟩ := h
  by_cases hc : c.toNat < 0x80
  · refine
      ⟨.text c, ?_, drawTok_reads ⟨h0, by omega⟩ (ss := [.print c]) rfl (by simp [Draws]), .inl rfl⟩
    unfold Terminal.Render.utf8
    rw [show min c.toNat 0x10FFFF = c.toNat from by omega, ite_eq_left hc]
    rfl
  · refine ⟨.char c, ?_, char_tok c (by omega), .inr rfl⟩
    rw [Terminal.Render.utf8_eq_utf8EncodeChar]
    rfl

/-- A character that takes a column leaves room for eight marks. -/
private theorem marked_base {t : Token} {c : Char} (ht : t = .text c ∨ t = .char c)
    (hw : Terminal.Vt.Ref.width c ≠ 0) {r : Nat} {ts : List Token} (h : Marked 8 ts) :
    Marked r (t :: ts) := by
  rcases ht with rfl | rfl
  · exact h
  · rw [marked_char, ite_eq_right hw]
    exact h

/-- A mark is a character from U+0300: every one below takes a column. -/
private theorem mark_high {m : Char} (hw : Terminal.Vt.Ref.width m = 0) : 0x300 ≤ m.toNat := by
  unfold Terminal.Vt.Ref.width at hw
  split at hw
  · exact absurd hw (by decide)
  · omega

/-- A mark, or a regional indicator, is a character from U+00A0. -/
private theorem mark_bound {m : Char}
    (h : Terminal.Vt.charWidth m = 0 ∨ Terminal.Vt.Ref.regional m = true) : 0xA0 ≤ m.toNat := by
  rcases h with h | h
  · have := mark_high (m := m) h
    omega
  · simp only [Terminal.Vt.Ref.regional, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

/-- U+FFFD takes a column, as the character it stands for does. -/
private theorem safe_width {c : Char} (hw : Terminal.Vt.Ref.width c ≠ 0) :
    Terminal.Vt.Ref.width (Terminal.Render.safeChar c) ≠ 0 := by
  unfold Terminal.Render.safeChar
  split
  · decide +kernel
  · exact hw

/-- Marks' UTF-8 is their tokens: each is a character from U+00A0. -/
private theorem utf8s_marks :
    ∀ ms : List Char,
      (∀ m ∈ ms, 0xA0 ≤ m.toNat) →
        Terminal.Render.utf8s ms = (ms.map Token.char).flatMap Token.bytes
  | [], _ => rfl
  | m :: ms, hw => by
    have hm := hw m List.mem_cons_self
    have hs : Terminal.Render.safeChar m = m :=
      Terminal.Render.safeChar_eq_self ⟨by omega, by omega, by omega⟩
    rw [List.map_cons, List.flatMap_cons, ←
      utf8s_marks ms fun x hx => hw x (List.mem_cons_of_mem _ hx)]
    show Terminal.Render.utf8 (Terminal.Render.safeChar m) ++ Terminal.Render.utf8s ms = _
    rw [hs, Terminal.Render.utf8_eq_utf8EncodeChar]
    rfl

/-- A cell's character, which takes a column, and at most eight characters after it from U+00A0,
marks or a flag's second regional indicator, only draw. -/
private theorem drawing_cell (c : Char) (marks : List Char) (hw : Terminal.Vt.Ref.width c ≠ 0)
    (hm : ∀ m ∈ marks, 0xA0 ≤ m.toNat) (hl : marks.length ≤ 8) :
    Drawing (Terminal.Render.utf8 (Terminal.Render.safeChar c) ++ Terminal.Render.utf8s marks) := by
  obtain ⟨t, hb, ht, htc⟩ := utf8_tok _ (Terminal.Render.safeChar_printable c)
  refine
    ⟨t :: marks.map Token.char, ?_, fun u hu => ?_,
      marked_base htc (safe_width hw) (marked_marks marks hl (Nat.le_refl 8))⟩
  · rw [hb, utf8s_marks marks hm, List.flatMap_cons]
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact ht
    · obtain ⟨m, hmm, rfl⟩ := List.mem_map.mp hu
      exact char_tok m (hm m hmm)

/-! ### SGR -/

/-- An SGR code the terminal reads alone, at most 65535, as its one entry with that code for its
parameters, an attribute the model states. -/
private def simpleB (n : Nat) : Bool :=
  decide (n ≤ 65535) && !(n == 38 || n == 48 || n == 58) &&
    (sgrCode n).flatMap SgrEntry.params == [(n, false)] &&
    (sgrCode n).all fun e => e.attr.isSome

private theorem entries_simple :
    ∀ ns : List Nat,
      ns.all simpleB = true →
        (sgrEntries (ns.map (·, false))).flatMap SgrEntry.params = ns.map (·, false) ∧
          (sgrEntries (ns.map (·, false))).all (fun e => e.attr.isSome) = true
  | [], _ => ⟨rfl, rfl⟩
  | n :: ns, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hn, hns⟩ := h
    have ih := entries_simple ns hns
    unfold simpleB at hn
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, beq_iff_eq] at hn
    obtain ⟨⟨⟨-, ⟨h38, h48⟩, h58⟩, hcode⟩, hattr⟩ := hn
    have hhead :
      sgrEntries ((n, false) :: ns.map (·, false)) =
        sgrCode n ++ sgrEntries (ns.map (·, false)) := by
      rw [sgrEntries.eq_def]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right h58]
      cases ns with
      | nil => rfl
      | cons m ms => rfl
    rw [List.map_cons, hhead, List.flatMap_append, hcode, ih.1, List.all_append, hattr, ih.2]
    exact ⟨rfl, rfl⟩

private theorem simple_le {ns : List Nat} (h : ns.all simpleB = true) : ∀ n ∈ ns, n ≤ 65535 := by
  intro n hn
  have hs := List.all_eq_true.mp h n hn
  unfold simpleB at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  exact hs.1.1.1

/-- An SGR its numbers write, at most 30 of at most 65535, whose entries are its parameters as
written, each an attribute the model states: the model reads it. -/
private theorem tok_sgr (codes : List Nat) (hne : codes ≠ []) (hl : codes.length ≤ 30)
    (hv : ∀ n ∈ codes, n ≤ 65535)
    (hes : (sgrEntries (codes.map (·, false))).flatMap SgrEntry.params = codes.map (·, false))
    (hattr : (sgrEntries (codes.map (·, false))).all (fun e => e.attr.isSome) = true) :
    DrawTok (.csi none codes 0x6D) := by
  have hrc := Terminal.Mediation.read_csi (m := none) (by simp) hl
  have hrp := Terminal.Mediation.read_params (m := none) (by simp) hl hv
  simp only [Option.toList_none, List.nil_append] at hrc hrp
  have hok : (Token.csi none codes 0x6D).Ok := ⟨by simp, hl, hv, by decide, by decide⟩
  have hw (space : Bool) :
    subFields ((sgrEntries (codes.map (·, false))).flatMap (SgrEntry.fields space)) =
      Terminal.Vt.Ref.params codes := by
    rw [Terminal.Vt.Reads.entries_fields space hattr, Terminal.Mediation.subFields_some, hes, ←
      Terminal.Mediation.params_subParams]
  have he : sgrEntries (codes.map (·, false)) ≠ [] := by
    intro he
    rw [he] at hes
    cases codes with
    | nil => exact hne rfl
    | cons n ns => simp at hes
  have hverdict := plain_verdict (f := 0x6D) hl (by decide) (asks_plain 0x6D (by decide))
  unfold csiVerdict at hverdict
  simp only [hrc.1, hrc.2.1, hrc.2.2, hrp, Bool.false_eq_true, ↓reduceIte, and_self] at hverdict
  unfold sgrVerdict at hverdict
  rw [ite_eq_right (show ¬codes.map (·, false) = [] by simpa using hne)] at hverdict
  simp only at hverdict
  rw [ite_eq_left ⟨hw _, he⟩] at hverdict
  split at hverdict
  · exact drawTok_reads hok hverdict (by simp [Draws])
  · rename_i hn
    exact absurd hattr hn

/-- `CSI codes m`, as the renderer writes it, is SGR's token. -/
private theorem sgrOf_tok (codes : List Nat) :
    Terminal.Render.sgrOf codes = (Token.csi none codes 0x6D).bytes := by
  simp [Terminal.Render.sgrOf, csiB, Token.bytes, Terminal.Vt.Conform.params_eq_joinSemi]

private theorem drawing_simple (codes : List Nat) (hne : codes ≠ []) (hl : codes.length ≤ 30)
    (hs : codes.all simpleB = true) : Drawing (Terminal.Render.sgrOf codes) := by
  rw [sgrOf_tok]
  obtain ⟨hes, hattr⟩ := entries_simple codes hs
  exact drawing_tok (tok_sgr codes hne hl (simple_le hs) hes hattr) trivial

private theorem drawing_sgr0 : Drawing (csiNum 0 0x6D) := by
  rw [show csiNum 0 0x6D = Terminal.Render.sgrOf [0] by decide +kernel]
  exact drawing_simple [0] (by simp) (by simp) (by decide)

private theorem ite_all (b : Bool) (k : Nat) (hk : simpleB k = true) :
    (if b then [k] else []).all simpleB = true := by
  cases b
  · rfl
  · simp [hk]

private theorem ite_length (b : Bool) (k : Nat) : (if b then [k] else []).length ≤ 1 := by
  cases b <;> simp

private theorem drawing_penAttr (p : Pen) (hp : Plain p) :
    Drawing (Terminal.Render.sgrOf (Terminal.Render.penAttrCodes p)) := by
  obtain ⟨hblink, hstrike, -, -⟩ := hp
  refine drawing_simple _ (by simp [Terminal.Render.penAttrCodes]) ?_ ?_
  · unfold Terminal.Render.penAttrCodes
    simp only [List.length_cons, List.length_append]
    have := ite_length p.bold 1
    have := ite_length p.dim 2
    have := ite_length p.italic 3
    have := ite_length p.underline 4
    have := ite_length p.blink 5
    have := ite_length p.reverse 7
    have := ite_length p.strike 9
    have := ite_length p.conceal 8
    have := ite_length p.doubleUnderline 21
    omega
  · unfold Terminal.Render.penAttrCodes
    simp only [hblink, hstrike, Bool.false_eq_true, ↓reduceIte, List.all_nil, List.all_cons,
      List.all_append, ite_all _ 1 (by decide), ite_all _ 2 (by decide), ite_all _ 3 (by decide),
      ite_all _ 4 (by decide), ite_all _ 7 (by decide), ite_all _ 8 (by decide),
      ite_all _ 21 (by decide), Bool.and_true]
    decide

private theorem sgrColorSeq_eq (c : Terminal.Vt.Color) (isFg : Bool)
    (h : Terminal.Render.colorCodes c isFg ≠ []) :
    Terminal.Render.sgrColorSeq c isFg =
      Terminal.Render.sgrOf (Terminal.Render.colorCodes c isFg) := by
  unfold Terminal.Render.sgrColorSeq
  generalize Terminal.Render.colorCodes c isFg = codes at h ⊢
  cases codes with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-- A plain colour's SGR only draws: none for the default, and one of the eight's code. -/
private theorem drawing_sgrColorSeq (c : Terminal.Vt.Color) (hc : PlainColor c) (isFg : Bool) :
    Drawing (Terminal.Render.sgrColorSeq c isFg) := by
  rcases hc with rfl | ⟨i, rfl, h8⟩
  · exact drawing_nil
  · have hc : Terminal.Render.colorCodes (.idx i) isFg = [(if isFg then 30 else 40) + i.toNat] := by
      simp [Terminal.Render.colorCodes, h8]
    rw [sgrColorSeq_eq _ _ (by simp [hc]), hc]
    refine drawing_simple _ (by simp) (by simp) ?_
    have h30 : ∀ n < 8, simpleB (30 + n) = true := by decide
    have h40 : ∀ n < 8, simpleB (40 + n) = true := by decide
    cases isFg
    · simpa using h40 _ h8
    · simpa using h30 _ h8

private theorem drawing_penSgr (p : Pen) (hp : Plain p) : Drawing (Terminal.Render.penSgr p) :=
  drawing_append (drawing_append (drawing_penAttr p hp) (drawing_sgrColorSeq _ hp.2.2.1 _))
    (drawing_sgrColorSeq _ hp.2.2.2 _)

/-! ## A frame and an update -/

private theorem drawing_rowSlot (acc : List UInt8 × Pen) (c : Cell) (hacc : Drawing acc.1)
    (hc : Fit c) (hp : Plain c.pen) : Drawing (Terminal.Render.rowSlot acc c).1 := by
  obtain ⟨s, pen⟩ := acc
  obtain ⟨-, hmarks, hlen, hbase⟩ := hc
  unfold Terminal.Render.rowSlot
  dsimp only
  split
  · exact hacc
  · rename_i h0
    have h0' : c.width ≠ 0 := by simpa using h0
    refine drawing_append ?_ ?_
    · split
      · exact hacc
      · exact drawing_append hacc (drawing_penSgr _ hp)
    · have hb : Terminal.Vt.Ref.width c.base ≠ 0 := hbase h0'
      show
        Drawing
          (Terminal.Render.utf8 (Terminal.Render.safeChar (Terminal.Render.baseGlyph c.base)) ++
            Terminal.Render.utf8s c.marks)
      rw [Terminal.Render.baseGlyph_of_width hb]
      exact drawing_cell c.base c.marks hb (fun m hm => mark_bound (hmarks m hm).2) hlen

private theorem drawing_rowAnsi (row : Terminal.Vt.Row) (pen : Pen) (h : ∀ c ∈ row.toList, Fit c)
    (hp : ∀ c ∈ row.toList, Plain c.pen) : Drawing (Terminal.Render.rowAnsi row pen).1 := by
  have key :
    ∀ (cells : List Cell) (acc : List UInt8 × Pen),
      Drawing acc.1 →
        (∀ c ∈ cells, Fit c) →
        (∀ c ∈ cells, Plain c.pen) → Drawing (cells.foldl Terminal.Render.rowSlot acc).1 := by
    intro cells
    induction cells with
    | nil =>
      intro acc hacc _ _; exact hacc
    | cons c rest ih =>
      intro acc hacc hcells hpens
      exact
        ih _ (drawing_rowSlot acc c hacc (hcells c (by simp)) (hpens c (by simp)))
          (fun d hd => hcells d (by simp [hd])) fun d hd => hpens d (by simp [hd])
  simp only [Terminal.Render.rowAnsi, ← Array.foldl_toList]
  exact key row.toList _ drawing_nil h hp

/-- **The chooser's frame only draws**, whatever it shows: the pen reset, the cursor home and each
row's paint, joined by CR LF. -/
theorem frame_drawing (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    Drawing (frame state snapshot statusOf loaded paint savedTmux remoteAge cols rows) := by
  unfold frame
  refine
    drawing_append (drawing_append drawing_sgr0 drawing_home)
      (drawing_intersperse drawing_crlf fun bytes hbytes => ?_)
  obtain ⟨row, hrow, q, rfl⟩ := threadRows_mem _ _ bytes hbytes
  exact
    drawing_rowAnsi row q
      (picture_fit state snapshot statusOf loaded paint savedTmux remoteAge cols rows row hrow)
      (picture_plain state snapshot statusOf loaded paint savedTmux remoteAge cols rows row hrow)

private theorem frameRows_drawing (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    ∀ row ∈ frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows,
      Drawing row := by
  intro bytes hbytes
  simp only [frameRows, List.mem_map] at hbytes
  obtain ⟨row, hrow, rfl⟩ := hbytes
  exact
    drawing_append drawing_sgr0
      (drawing_rowAnsi row {}
        (picture_fit state snapshot statusOf loaded paint savedTmux remoteAge cols rows row hrow)
        (picture_plain state snapshot statusOf loaded paint savedTmux remoteAge cols rows row hrow))

private theorem drawing_updateFrom :
    ∀ (y : Nat) (before after : List (List UInt8)),
      (∀ r ∈ after, Drawing r) → y + after.length ≤ 65535 → Drawing (updateFrom y before after)
  | _, _, [], _, _ => by
    rw [updateFrom]; exact drawing_nil
  | y, before, row :: after, h, hl => by
    rw [updateFrom]
    refine
      drawing_append ?_
        (drawing_updateFrom (y + 1) before.tail after (fun r hr => h r (List.mem_cons_of_mem _ hr))
          (by
            simp at hl; omega))
    split
    · exact drawing_nil
    · exact
        drawing_append
          (drawing_cup (y + 1) 1
            (by
              simp at hl; omega)
            (by omega))
          (h row List.mem_cons_self)

/-- **The chooser's update to a frame only draws**, from any rows, on a terminal of at most 65534
rows: CUP to each row that changed and that row's paint. -/
theorem update_drawing (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) (before : List (List UInt8)) (hrows : rows ≤ 65534) :
    Drawing
      (update before
        (frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows)) := by
  refine drawing_updateFrom 0 before _ (frameRows_drawing _ _ _ _ _ _ _ _ _) ?_
  simp only [frameRows, List.length_map,
    picture_length state snapshot statusOf loaded paint savedTmux remoteAge cols rows]
  omega

/-! ## Bytes that do not only draw

A token that only draws is never raised (`not_raised`), so its first byte says what it is, and an
ESC after its first byte begins the ST that ends an OSC or a string. -/

/-- Closes a goal about bytes by reading them, and the bytes the hypotheses bound, as numbers. -/
local macro "u8" : tactic =>
  `(tactic|
    ((try
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj,
              UInt8.reduceToNat, ne_eq] at *) <;>
        omega))

/-- Two byte lists that run to the first byte `p` holds agree up to it, on it and after it. -/
private theorem split_first (p : UInt8 → Prop) :
    ∀ {body B : List UInt8} {f F : UInt8} {R X : List UInt8},
      (∀ b ∈ body, ¬p b) →
        p f → (∀ b ∈ B, ¬p b) → p F → body ++ f :: R = B ++ F :: X → body = B ∧ f = F ∧ R = X
  | [], [], _, _, _, _, _, _, _, _, h => by
    injection h with h1 h2
    exact ⟨rfl, h1, h2⟩
  | [], b :: _, _, _, _, _, _, hf, hB, _, h => by
    injection h with h1 h2
    exact (hB b List.mem_cons_self (h1 ▸ hf)).elim
  | a :: _, [], _, _, _, _, hb, _, _, hF, h => by
    injection h with h1 h2
    exact (hb a List.mem_cons_self (h1 ▸ hF)).elim
  | a :: _, b :: _, _, _, _, _, hb, hf, hB, hF, h => by
    injection h with h1 h2
    obtain ⟨e1, e2, e3⟩ :=
      split_first p (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hf
        (fun x hx => hB x (List.mem_cons_of_mem _ hx)) hF h2
    exact ⟨by rw [h1, e1], e2, e3⟩

/-- A list that holds `x` once, between `L1` and `L2`, splits at it only there. -/
private theorem split_once {x : UInt8} {L1 L2 A c : List UInt8} (h1 : x ∉ L1) (h2 : x ∉ L2)
    (h : L1 ++ x :: L2 = A ++ x :: c) : c = L2 := by
  rcases List.append_eq_append_iff.mp h with ⟨a', -, hx⟩ | ⟨c', hL, hx⟩
  · cases a' with
    | nil =>
      injection hx with _ hx
      exact hx.symm
    | cons y a'' =>
      injection hx with hy hx
      subst hy
      exact absurd (hx ▸ List.mem_append_right _ List.mem_cons_self) h2
  · cases c' with
    | nil => injection hx
    | cons y c'' =>
      injection hx with hy _
      subst hy
      exact absurd (hL ▸ List.mem_append_right _ List.mem_cons_self) h1

/-- The bytes of a control sequence's marker and parameters are parameter bytes, `0` to `?`. -/
private theorem body_range {m : Option UInt8} (hm : ∀ b ∈ m, 0x3C ≤ b ∧ b ≤ 0x3F) (ps : List Nat) :
    ∀ b ∈ m.toList ++ Terminal.Vt.Ref.params ps, 0x30 ≤ b ∧ b < 0x40 := by
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · cases m with
    | none => simp at hb
    | some x =>
      have hx : b = x := by simpa using hb
      subst hx
      have := hm b (by simp)
      constructor <;> u8
  · rcases Terminal.Mediation.params_mem ps b hb with ⟨h0, h9⟩ | rfl
    · constructor <;> u8
    · decide

/-- A token that only draws and begins with ESC is a control sequence, an OSC, a string or an
escape sequence. -/
private theorem esc_kinds {t : Token} (h : DrawTok t) {rest X : List UInt8}
    (hb : t.bytes ++ rest = 0x1B :: X) :
    (∃ m ps f, t = .csi m ps f) ∨
      (∃ p st, t = .osc p st) ∨
      (∃ i d, t = .str i d) ∨
      (∃ f, t = .esc f) ∨ (∃ ps is f, t = .seq ps is f) ∨ ∃ is f, t = .escSeq is f := by
  have hok := h.1
  cases t with
  | text c =>
    simp only [Token.bytes, List.cons_append, List.nil_append, List.cons.injEq] at hb
    have := congrArg UInt8.toNat hb.1
    simp only [UInt8.toNat_ofNat', UInt8.reduceToNat, Nat.reducePow] at this
    obtain ⟨h0, h1⟩ := hok
    omega
  | control
    b =>
    simp only [Token.bytes, List.cons_append, List.nil_append, List.cons.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact
      absurd hok
        (by
          unfold Token.Ok; decide)
  | csi m ps f => exact .inl ⟨m, ps, f, rfl⟩
  | osc p st => exact .inr (.inl ⟨p, st, rfl⟩)
  | str i d => exact .inr (.inr (.inl ⟨i, d, rfl⟩))
  | esc f => exact .inr (.inr (.inr (.inl ⟨f, rfl⟩)))
  | raised u i => exact absurd rfl (not_raised h u i)
  | seq ps is f => exact .inr (.inr (.inr (.inr (.inl ⟨ps, is, f, rfl⟩))))
  | escSeq is f => exact .inr (.inr (.inr (.inr (.inr ⟨is, f, rfl⟩))))
  | char c =>
    obtain ⟨b0, b1, rs, hc, h0, -⟩ := Terminal.Mediation.char_split c hok
    rw [show (Token.char c).bytes = String.utf8EncodeChar c from rfl, hc] at hb
    simp only [List.cons_append, List.cons.injEq] at hb
    rw [hb.1] at h0
    exact absurd h0 (by decide)
  | stray b =>
    simp only [Token.bytes, List.cons_append, List.nil_append, List.cons.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact
      absurd hok
        (by
          unfold Token.Ok; decide)

/-- An ESC after the first byte of a token that only draws begins the ST that ends it. -/
private theorem inner_esc {t : Token} (h : DrawTok t) {A c : List UInt8}
    (hb : t.bytes = A ++ 0x1B :: c) (hA : A ≠ []) : c = [0x5C] := by
  have hok := h.1
  obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hA
  have tail : ∀ {x : UInt8} {tl : List UInt8}, t.bytes = x :: tl → tl = A' ++ 0x1B :: c := by
    intro x tl e
    rw [e] at hb
    injection hb
  have mem : ∀ {tl : List UInt8}, tl = A' ++ 0x1B :: c → (0x1B : UInt8) ∈ tl := fun e =>
    e ▸ List.mem_append_right _ List.mem_cons_self
  cases t with
  | text _ =>
    have := tail rfl
    simp at this
  | control _ =>
    have := tail rfl
    simp at this
  | stray _ =>
    have := tail rfl
    simp at this
  | csi m ps
    f =>
    have hm :=
      mem
        (tail (x := 0x1B) (tl := 0x5B :: (m.toList ++ Terminal.Vt.Ref.params ps ++ [f]))
          (by simp [Token.bytes]))
    exfalso
    rcases List.mem_cons.mp hm with h' | h'
    · exact absurd h' (by decide)
    rcases List.mem_append.mp h' with h' | h'
    · exact absurd (body_range hok.1 ps _ h').1 (by decide)
    · rw [List.mem_singleton] at h'
      have hf := hok.2.2.2.1
      rw [← h'] at hf
      exact absurd hf (by decide)
  | osc p st =>
    cases st with
    | false =>
      have hm := mem (tail (x := 0x1B) (tl := 0x5D :: (p ++ [0x07])) (by simp [Token.bytes]))
      exfalso
      rcases List.mem_cons.mp hm with h' | h'
      · exact absurd h' (by decide)
      rcases List.mem_append.mp h' with h' | h'
      · exact (hok.1 _ h').2.1 rfl
      · simp at h'
    | true =>
      refine
        split_once (L1 := 0x5D :: p) ?_ (by simp)
          (tail (x := 0x1B) (tl := (0x5D :: p) ++ 0x1B :: [0x5C]) (by simp [Token.bytes]))
      intro hm
      rcases List.mem_cons.mp hm with h' | h'
      · exact absurd h' (by decide)
      · exact (hok.1 _ h').2.1 rfl
  | str i
    d =>
    refine
      split_once (L1 := i :: d) ?_ (by simp)
        (tail (x := 0x1B) (tl := (i :: d) ++ 0x1B :: [0x5C]) (by simp [Token.bytes]))
    intro hm
    rcases List.mem_cons.mp hm with h' | h'
    · obtain ⟨hi, -⟩ := hok
      rcases hi with rfl | rfl | rfl | rfl <;> exact absurd h' (by decide)
    · exact (hok.2 _ h').2.1 rfl
  | esc f =>
    have hm := mem (tail (x := 0x1B) (tl := [f]) rfl)
    exfalso
    rw [List.mem_singleton] at hm
    have hf := hok.1
    rw [← hm] at hf
    exact absurd hf (by decide)
  | raised u i => exact absurd rfl (not_raised h u i)
  | seq ps is
    f =>
    have hm := mem (tail (x := 0x1B) (tl := 0x5B :: (ps ++ is ++ [f])) (by simp [Token.bytes]))
    exfalso
    obtain ⟨hps, -, his, hf, -⟩ := hok
    rcases List.mem_cons.mp hm with h' | h'
    · exact absurd h' (by decide)
    rcases List.mem_append.mp h' with h' | h'
    · rcases List.mem_append.mp h' with h' | h'
      · exact absurd (hps _ h').1 (by decide)
      · exact absurd (his _ h').1 (by decide)
    · rw [List.mem_singleton] at h'
      rw [← h'] at hf
      exact absurd hf (by decide)
  | escSeq is
    f =>
    have hm := mem (tail (x := 0x1B) (tl := is ++ [f]) (by simp [Token.bytes]))
    exfalso
    obtain ⟨-, his, hf, -⟩ := hok
    rcases List.mem_append.mp hm with h' | h'
    · exact absurd (his _ h').1 (by decide)
    · rw [List.mem_singleton] at h'
      rw [← h'] at hf
      exact absurd hf (by decide)
  | char c =>
    obtain ⟨b0, b1, rs, hc, -, -, hcont⟩ := Terminal.Mediation.char_split c hok
    have hm := mem (tail (x := b0) (tl := b1 :: rs) hc)
    exact absurd (hcont _ hm).1 (by decide)

/-- The first token of bytes that only draw, and the bytes after it. -/
private theorem first_tok {P X : List UInt8} (hP : P ≠ []) (hd : Drawing (P ++ X)) :
    ∃ t rest, DrawTok t ∧ t.bytes ++ rest = P ++ X := by
  obtain ⟨ts, hts, hall, -⟩ := hd
  cases ts with
  | nil =>
    simp only [List.flatMap_nil, List.append_eq_nil_iff] at hts
    exact absurd hts.1 hP
  | cons t ts =>
    exact ⟨t, ts.flatMap Token.bytes, hall t List.mem_cons_self, by rw [hts, List.flatMap_cons]⟩

/-- A token that only draws and covers the first byte of `CSI`, bytes below `@` and a final byte
from `@` is that sequence, as the terminal reads it. -/
private theorem csi_head {t : Token} (h : DrawTok t) {B : List UInt8} {F : UInt8}
    (hB : ∀ b ∈ B, b < 0x40) (hF : 0x40 ≤ F) (hl : B.length + 2 ≤ Terminal.Mediation.csiCap)
    {rest X : List UInt8} (hb : t.bytes ++ rest = 0x1B :: 0x5B :: (B ++ F :: X)) :
    t.verdict = if csiOwned B F then .owned else csiVerdict B F := by
  have hok := h.1
  have hB' : ∀ b ∈ B, ¬0x40 ≤ b := fun b hb' hle =>
    UInt8.lt_irrefl _ (UInt8.lt_of_lt_of_le (hB b hb') hle)
  rcases esc_kinds h hb with ⟨m, ps, f, rfl⟩ | ⟨p, st, rfl⟩ | ⟨i, d, rfl⟩ | ⟨f, rfl⟩ |
    ⟨ps, is, f, rfl⟩ | ⟨is, f, rfl⟩
  · have e :
      (Token.csi m ps f).bytes ++ rest =
        0x1B :: 0x5B :: ((m.toList ++ Terminal.Vt.Ref.params ps) ++ f :: rest) := by
      simp [Token.bytes]
    rw [e] at hb
    injection hb with _ hb
    injection hb with _ hb
    have hlow : ∀ b ∈ m.toList ++ Terminal.Vt.Ref.params ps, ¬0x40 ≤ b := fun b hb' hle =>
      UInt8.lt_irrefl _ (UInt8.lt_of_lt_of_le (body_range hok.1 ps b hb').2 hle)
    obtain ⟨hbody, rfl, -⟩ := split_first (fun b => 0x40 ≤ b) hlow hok.2.2.2.1 hB' hF hb
    rw [← hbody]
    rfl
  · cases st <;> simp [Token.bytes] at hb
  · obtain ⟨hi, -⟩ := hok
    rcases hi with rfl | rfl | rfl | rfl <;> simp [Token.bytes] at hb
  · obtain ⟨-, -, -, -, h5B, -⟩ := hok
    simp [Token.bytes] at hb
    exact absurd hb.1 h5B
  · have e : (Token.seq ps is f).bytes ++ rest = 0x1B :: 0x5B :: ((ps ++ is) ++ f :: rest) := by
      simp [Token.bytes]
    rw [e] at hb
    injection hb with _ hb
    injection hb with _ hb
    obtain ⟨hps, -, his, hf, -⟩ := hok
    have hlow : ∀ b ∈ ps ++ is, ¬0x40 ≤ b := by
      intro b hb' hle
      rcases List.mem_append.mp hb' with hb' | hb'
      · have := (hps b hb').2
        u8
      · have := (his b hb').2
        u8
    obtain ⟨hbody, rfl, -⟩ := split_first (fun b => 0x40 ≤ b) hlow hf hB' hF hb
    have hlen : 2 + ps.length + is.length ≤ Terminal.Mediation.csiCap := by
      have := congrArg List.length hbody
      simp only [List.length_append] at this
      omega
    show
      (if csiOwned (ps ++ is) f then Verdict.owned
        else
          if 2 + ps.length + is.length ≤ Terminal.Mediation.csiCap then csiVerdict (ps ++ is) f
          else longVerdict (Csi.read (ps ++ is)) f) =
        _
    rw [ite_eq_left hlen, hbody]
  · obtain ⟨hne, his, -⟩ := hok
    obtain ⟨i0, is', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [Token.bytes] at hb
    have := (his i0 (by simp)).2
    rw [hb.1] at this
    exact absurd this (by decide)

/-- No token that only draws covers the first byte of a BEL. -/
private theorem head_bel {t : Token} (h : DrawTok t) {rest X : List UInt8}
    (hb : t.bytes ++ rest = 0x07 :: X) : False := by
  have hok := h.1
  cases t with
  | text c =>
    simp only [Token.bytes, List.cons_append, List.nil_append, List.cons.injEq] at hb
    have := congrArg UInt8.toNat hb.1
    simp only [UInt8.toNat_ofNat', UInt8.reduceToNat, Nat.reducePow] at this
    obtain ⟨h0, h1⟩ := hok
    omega
  | control
    b =>
    simp only [Token.bytes, List.cons_append, List.nil_append, List.cons.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact
      refute h (v := .reads [.bel]) rfl
        (fun _ hs => by
          cases hs; exact ⟨.bel, List.mem_singleton_self _, fun h => h⟩)
        (by
          intro e; cases e)
        (by
          intro e; cases e)
  | raised u i => exact not_raised h u i rfl
  | char c =>
    obtain ⟨b0, b1, rs, hc, h0, -⟩ := Terminal.Mediation.char_split c hok
    rw [show (Token.char c).bytes = String.utf8EncodeChar c from rfl, hc] at hb
    simp only [List.cons_append, List.cons.injEq] at hb
    rw [hb.1] at h0
    exact absurd h0 (by decide)
  | stray b =>
    simp only [Token.bytes, List.cons_append, List.nil_append, List.cons.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact
      absurd hok
        (by
          unfold Token.Ok; decide)
  | csi m ps f => simp [Token.bytes] at hb
  | osc p st => cases st <;> simp [Token.bytes] at hb
  | str i d => simp [Token.bytes] at hb
  | esc f => simp [Token.bytes] at hb
  | seq ps is f => simp [Token.bytes] at hb
  | escSeq is f => simp [Token.bytes] at hb

/-- No token that only draws covers the first byte of DECSC (`ESC 7`). -/
private theorem head_decsc {t : Token} (h : DrawTok t) {rest X : List UInt8}
    (hb : t.bytes ++ rest = 0x1B :: 0x37 :: X) : False := by
  have hok := h.1
  rcases esc_kinds h hb with ⟨m, ps, f, rfl⟩ | ⟨p, st, rfl⟩ | ⟨i, d, rfl⟩ | ⟨f, rfl⟩ |
    ⟨ps, is, f, rfl⟩ | ⟨is, f, rfl⟩
  · simp [Token.bytes] at hb
  · cases st <;> simp [Token.bytes] at hb
  · obtain ⟨hi, -⟩ := hok
    rcases hi with rfl | rfl | rfl | rfl <;> simp [Token.bytes] at hb
  · simp [Token.bytes] at hb
    obtain ⟨rfl, -⟩ := hb
    exact
      refute h (v := .reads [.decsc]) rfl
        (fun _ hs => by
          cases hs; exact ⟨.decsc, List.mem_singleton_self _, fun h => h⟩)
        (by
          intro e; cases e)
        (by
          intro e; cases e)
  · simp [Token.bytes] at hb
  · obtain ⟨hne, his, -⟩ := hok
    obtain ⟨i0, is', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [Token.bytes] at hb
    have := (his i0 (by simp)).2
    rw [hb.1] at this
    exact absurd this (by decide)

/-- OSC 9's `linger`, as the bytes that follow it begin. -/
private theorem notice_bytes (X : List UInt8) :
    (Token.osc "9;linger".toUTF8.data.toList true).bytes ++ X =
      0x1B :: 0x5D :: ([0x39, 0x3B, 0x6C, 0x69, 0x6E, 0x67, 0x65, 0x72] ++ 0x1B :: 0x5C :: X) := by
  rw [show
      (Token.osc "9;linger".toUTF8.data.toList true).bytes =
        [0x1B, 0x5D, 0x39, 0x3B, 0x6C, 0x69, 0x6E, 0x67, 0x65, 0x72, 0x1B, 0x5C]
      by decide]
  rfl

/-- No token that only draws covers the first byte of OSC 9's `linger`: the OSC that does posts a
notification. -/
private theorem head_notice {t : Token} (h : DrawTok t) {rest X : List UInt8}
    (hb : t.bytes ++ rest = (Token.osc "9;linger".toUTF8.data.toList true).bytes ++ X) : False := by
  have hok := h.1
  rw [notice_bytes] at hb
  rcases esc_kinds h hb with ⟨m, ps, f, rfl⟩ | ⟨p, st, rfl⟩ | ⟨i, d, rfl⟩ | ⟨f, rfl⟩ |
    ⟨ps, is, f, rfl⟩ | ⟨is, f, rfl⟩
  · simp [Token.bytes] at hb
  · have e :
      (Token.osc p st).bytes ++ rest =
        0x1B ::
          0x5D :: (p ++ (if st then 0x1B else 0x07) :: ((if st then [0x5C] else []) ++ rest)) := by
      cases st <;> simp [Token.bytes]
    rw [e] at hb
    injection hb with _ hb
    injection hb with _ hb
    have hp : ∀ b ∈ p, ¬(b = 0x07 ∨ b = 0x1B) := fun b hb' hor =>
      hor.elim (hok.1 b hb').1 (hok.1 b hb').2.1
    obtain ⟨rfl, hst, -⟩ :=
      split_first (fun b => b = 0x07 ∨ b = 0x1B) hp (by cases st <;> decide) (by decide) (by decide)
        hb
    cases st with
    | false => exact absurd hst (by decide)
    | true =>
      exact
        refute h (v := .inert) rfl (fun _ hs => by cases hs)
          (by
            intro e; cases e)
          (by
            intro e; cases e)
  · obtain ⟨hi, -⟩ := hok
    rcases hi with rfl | rfl | rfl | rfl <;> simp [Token.bytes] at hb
  · obtain ⟨-, -, -, -, -, h5D, -⟩ := hok
    simp [Token.bytes] at hb
    exact absurd hb.1 h5D
  · simp [Token.bytes] at hb
  · obtain ⟨hne, his, -⟩ := hok
    obtain ⟨i0, is', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [Token.bytes] at hb
    have := (his i0 (by simp)).2
    rw [hb.1] at this
    exact absurd this (by decide)

/-- **No bytes that hold OSC 9's `linger` only draw**, wherever it falls in them: the token that
covers its ESC begins there, since an ESC within a token that only draws begins an ST, and that
token posts a notification. -/
theorem not_drawing_holds_notice (A X : List UInt8) :
    ¬Drawing (A ++ ((Token.osc "9;linger".toUTF8.data.toList true).bytes ++ X)) := by
  rintro ⟨ts, hts, hall, -⟩
  induction ts generalizing A with
  | nil =>
    have := congrArg List.length hts
    simp [Token.bytes] at this
  | cons t ts ih =>
    have ht : DrawTok t := hall t List.mem_cons_self
    have hall' := fun u (hu : u ∈ ts) => hall u (List.mem_cons_of_mem _ hu)
    rw [List.flatMap_cons] at hts
    rcases List.append_eq_append_iff.mp hts.symm with ⟨a', -, hrest⟩ | ⟨c', ht', hN⟩
    · exact ih a' hrest.symm hall'
    · cases c' with
      | nil => exact ih [] (by simpa using hN) hall'
      | cons y c'' =>
        rw [notice_bytes] at hN
        injection hN with hy hN
        subst hy
        have hN' :
          c'' ++ ts.flatMap Token.bytes =
            0x5D :: ([0x39, 0x3B, 0x6C, 0x69, 0x6E, 0x67, 0x65, 0x72] ++ 0x1B :: 0x5C :: X) :=
          hN.symm
        cases A with
        | nil =>
          refine head_notice ht (rest := ts.flatMap Token.bytes) (X := X) ?_
          rw [ht', notice_bytes, List.nil_append, List.cons_append, hN']
        | cons a A' =>
          have hc := inner_esc ht ht' (List.cons_ne_nil _ _)
          subst hc
          injection hN' with h5
          exact absurd h5 (by decide)

/-- **Bytes that begin with OSC 9's `linger` do not only draw**, whatever follows. -/
theorem not_drawing_notified (X : List UInt8) :
    ¬Drawing ((Token.osc "9;linger".toUTF8.data.toList true).bytes ++ X) :=
  not_drawing_holds_notice [] X

/-- **An update from no rows to the chooser's rows, each ending with OSC 9's `linger`, does not
only draw**: it repaints the first row, notification and all. -/
theorem not_drawing_rows_notified (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    ¬Drawing
        (update []
          ((frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
            (· ++ (Token.osc "9;linger".toUTF8.data.toList true).bytes))) := by
  have hne : frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [frameRows, List.length_map,
      picture_length state snapshot statusOf loaded paint savedTmux remoteAge cols rows,
      List.length_nil] at this
    omega
  obtain ⟨r0, rs, hrows⟩ := List.exists_cons_of_ne_nil hne
  rw [hrows]
  intro hd
  refine
    not_drawing_holds_notice (csiNum2 1 1 0x48 ++ r0)
      (updateFrom 1 [] (rs.map (· ++ (Token.osc "9;linger".toUTF8.data.toList true).bytes))) ?_
  simpa [update, updateFrom, List.append_assoc] using hd

/-- **Bytes that begin by stopping the cursor's blinking (DECRST 12) do not only draw**, whatever
follows: a mode's reset draws nothing. -/
theorem not_drawing_unblinked (X : List UInt8) :
    ¬Drawing ((Token.csi (some 0x3F) [12] 0x6C).bytes ++ X) := by
  intro hd
  have hP : (Token.csi (some 0x3F) [12] 0x6C).bytes = [0x1B, 0x5B, 0x3F, 0x31, 0x32, 0x6C] := by
    decide +kernel
  obtain ⟨t, rest, ht, hb⟩ :=
    first_tok
      (by
        rw [hP]; simp)
      hd
  rw [hP] at hb
  have hv :=
    csi_head ht (B := [0x3F, 0x31, 0x32]) (F := 0x6C) (by decide) (by decide) (by decide) hb
  exact
    refute ht (hv.trans rfl : t.verdict = .reads [.set .blink false])
      (fun _ hs => by
        cases hs; exact ⟨_, List.mem_singleton_self _, fun h => h⟩)
      (by
        intro e; cases e)
      (by
        intro e; cases e)

/-- **Bytes that begin a synchronized update (DECSET 2026) do not only draw**, whatever follows:
a mode's set draws nothing. -/
theorem not_drawing_synced (X : List UInt8) :
    ¬Drawing ((Terminal.Vt.Ref.Seq.set .sync true).bytes ++ X) := by
  intro hd
  have hP :
    (Terminal.Vt.Ref.Seq.set .sync true).bytes =
      [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x32, 0x36, 0x68] := by
    decide +kernel
  obtain ⟨t, rest, ht, hb⟩ :=
    first_tok
      (by
        rw [hP]; simp)
      hd
  rw [hP] at hb
  have hv :=
    csi_head ht (B := [0x3F, 0x32, 0x30, 0x32, 0x36]) (F := 0x68) (by decide) (by decide)
      (by decide) hb
  exact
    refute ht (hv.trans rfl : t.verdict = .reads [.set .sync true])
      (fun _ hs => by
        cases hs; exact ⟨_, List.mem_singleton_self _, fun h => h⟩)
      (by
        intro e; cases e)
      (by
        intro e; cases e)

/-- **Bytes that begin with BEL do not only draw**, whatever follows. -/
theorem not_drawing_belled (X : List UInt8) : ¬Drawing (Terminal.Vt.Ref.Seq.bel.bytes ++ X) := by
  intro hd
  obtain ⟨t, rest, ht, hb⟩ := first_tok (by decide) hd
  exact head_bel ht hb

/-- **Bytes that begin by saving the cursor (DECSC) do not only draw**, whatever follows. -/
theorem not_drawing_saved (X : List UInt8) : ¬Drawing (Terminal.Vt.Ref.Seq.decsc.bytes ++ X) := by
  intro hd
  obtain ⟨t, rest, ht, hb⟩ := first_tok (by decide) hd
  exact head_decsc ht hb

/-! ## Marks and the underline's colour

A token that only draws and covers the first byte of a control sequence ends with its final byte
(`csi_extent`), and one that covers the first byte of a character from U+0080 is that character
(`char_head`): UTF-8 is a prefix code, and no byte from `C0` comes after the first byte of a token
that only draws (`inner_high`). So a mark right after a control sequence, the ninth of a run and an
SGR that sets the underline's colour each have a token of their own, and `Marked` or the SGR's
verdict refutes it. -/

/-- A token that only draws and covers the first byte of `CSI`, bytes below `@` and a final byte
from `@` is a control sequence, and ends with that final byte. -/
private theorem csi_extent {t : Token} (h : DrawTok t) {B : List UInt8} {F : UInt8}
    (hB : ∀ b ∈ B, b < 0x40) (hF : 0x40 ≤ F) {rest X : List UInt8}
    (hb : t.bytes ++ rest = 0x1B :: 0x5B :: (B ++ F :: X)) :
    ((∃ m ps f, t = .csi m ps f) ∨ ∃ ps is f, t = .seq ps is f) ∧ rest = X := by
  have hok := h.1
  have hB' : ∀ b ∈ B, ¬0x40 ≤ b := fun b hb' hle =>
    UInt8.lt_irrefl _ (UInt8.lt_of_lt_of_le (hB b hb') hle)
  rcases esc_kinds h hb with ⟨m, ps, f, rfl⟩ | ⟨p, st, rfl⟩ | ⟨i, d, rfl⟩ | ⟨f, rfl⟩ |
    ⟨ps, is, f, rfl⟩ | ⟨is, f, rfl⟩
  · have e :
      (Token.csi m ps f).bytes ++ rest =
        0x1B :: 0x5B :: ((m.toList ++ Terminal.Vt.Ref.params ps) ++ f :: rest) := by
      simp [Token.bytes]
    rw [e] at hb
    injection hb with _ hb
    injection hb with _ hb
    have hlow : ∀ b ∈ m.toList ++ Terminal.Vt.Ref.params ps, ¬0x40 ≤ b := fun b hb' hle =>
      UInt8.lt_irrefl _ (UInt8.lt_of_lt_of_le (body_range hok.1 ps b hb').2 hle)
    obtain ⟨-, -, hX⟩ := split_first (fun b => 0x40 ≤ b) hlow hok.2.2.2.1 hB' hF hb
    exact ⟨.inl ⟨m, ps, f, rfl⟩, hX⟩
  · cases st <;> simp [Token.bytes] at hb
  · obtain ⟨hi, -⟩ := hok
    rcases hi with rfl | rfl | rfl | rfl <;> simp [Token.bytes] at hb
  · obtain ⟨-, -, -, -, h5B, -⟩ := hok
    simp [Token.bytes] at hb
    exact absurd hb.1 h5B
  · have e : (Token.seq ps is f).bytes ++ rest = 0x1B :: 0x5B :: ((ps ++ is) ++ f :: rest) := by
      simp [Token.bytes]
    rw [e] at hb
    injection hb with _ hb
    injection hb with _ hb
    obtain ⟨hps, -, his, hf, -⟩ := hok
    have hlow : ∀ b ∈ ps ++ is, ¬0x40 ≤ b := by
      intro b hb' hle
      rcases List.mem_append.mp hb' with hb' | hb'
      · have := (hps b hb').2
        u8
      · have := (his b hb').2
        u8
    obtain ⟨-, -, hX⟩ := split_first (fun b => 0x40 ≤ b) hlow hf hB' hF hb
    exact ⟨.inr ⟨ps, is, f, rfl⟩, hX⟩
  · obtain ⟨hne, his, -⟩ := hok
    obtain ⟨i0, is', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [Token.bytes] at hb
    have := (his i0 (by simp)).2
    rw [hb.1] at this
    exact absurd this (by decide)

/-- Bytes that only draw and begin with a control sequence, of bytes below `@` and a final byte
from `@`, go on with bytes that only draw: the token that covers its first byte ends with it, and
leaves no room for a mark. -/
private theorem drop_csi {B : List UInt8} {F : UInt8} {X : List UInt8} (hB : ∀ b ∈ B, b < 0x40)
    (hF : 0x40 ≤ F) (hd : Drawing ((0x1B :: 0x5B :: (B ++ [F])) ++ X)) : Drawing X := by
  obtain ⟨ts, hts, hall, hm⟩ := hd
  have e : (0x1B :: 0x5B :: (B ++ [F])) ++ X = 0x1B :: 0x5B :: (B ++ F :: X) := by simp
  rw [e] at hts
  cases ts with
  | nil => simp at hts
  | cons t ts =>
    rw [List.flatMap_cons] at hts
    obtain ⟨hkind, hX⟩ := csi_extent (hall t List.mem_cons_self) hB hF hts.symm
    refine ⟨ts, hX.symm, fun u hu => hall u (List.mem_cons_of_mem _ hu), ?_⟩
    rcases hkind with ⟨m, ps, f, rfl⟩ | ⟨ps, is, f, rfl⟩ <;> exact hm

/-- UTF-8 is a prefix code: a character's bytes that begin the bytes another's begin are its, as
decoding them reads. -/
private theorem char_prefix {c d : Char} {R X : List UInt8}
    (h : String.utf8EncodeChar c ++ R = String.utf8EncodeChar d ++ X) : c = d ∧ R = X := by
  have hc := ByteArray.utf8DecodeChar?_utf8EncodeChar_append (b := R.toByteArray) (c := c)
  have hd := ByteArray.utf8DecodeChar?_utf8EncodeChar_append (b := X.toByteArray) (c := d)
  rw [← List.toByteArray_append, h, List.toByteArray_append, hd] at hc
  have hcd : c = d := (Option.some_inj.mp hc).symm
  subst hcd
  exact ⟨rfl, List.append_cancel_left h⟩

/-- A token that only draws and covers the first byte of a character from U+0080 is that
character, and ends with it. -/
private theorem char_head {t : Token} (h : DrawTok t) {c : Char} (hc : 0x80 ≤ c.toNat)
    {R X : List UInt8} (hb : t.bytes ++ R = (Token.char c).bytes ++ X) : t = .char c ∧ R = X := by
  have hok := h.1
  obtain ⟨b0, b1, rs, hcb, h0, h0', -⟩ := Terminal.Mediation.char_split c hc
  have hb' : t.bytes ++ R = b0 :: (b1 :: rs ++ X) := by
    rw [hb]
    show String.utf8EncodeChar c ++ X = _
    rw [hcb]
    rfl
  have hhi : ∀ {x : UInt8} {tl : List UInt8}, t.bytes = x :: tl → 0xC2 ≤ x ∧ x < 0xF5 := by
    intro x tl e
    rw [e, List.cons_append] at hb'
    injection hb' with hx
    exact hx ▸ ⟨h0, h0'⟩
  cases t with
  | char d =>
    obtain ⟨rfl, hR⟩ := char_prefix hb
    exact ⟨rfl, hR⟩
  | raised u i => exact absurd rfl (not_raised h u i)
  | text d =>
    have hx := (hhi (x := UInt8.ofNat d.toNat) (tl := []) rfl).1
    have hd : d.toNat < 0x7F := hok.2
    rw [UInt8.le_iff_toNat_le, Terminal.Render.u8_ofNat_toNat _ (by omega)] at hx
    simp only [UInt8.reduceToNat] at hx
    omega
  | control d =>
    have hx := (hhi (x := d) (tl := []) rfl).1
    rcases hok with ⟨h1, -⟩ | h1
    · u8
    · subst h1
      exact absurd hx (by decide)
  | stray d =>
    obtain ⟨hx1, hx2⟩ := hhi (x := d) (tl := []) rfl
    rcases hok with ⟨-, h1⟩ | h1 <;> u8
  | csi m ps f =>
    exact
      absurd
        (hhi (x := 0x1B) (tl := 0x5B :: (m.toList ++ Terminal.Vt.Ref.params ps ++ [f]))
            (by simp [Token.bytes])).1
        (by decide)
  | osc p st =>
    cases st with
    | false =>
      exact
        absurd (hhi (x := 0x1B) (tl := 0x5D :: (p ++ [0x07])) (by simp [Token.bytes])).1 (by decide)
    | true =>
      exact
        absurd (hhi (x := 0x1B) (tl := 0x5D :: (p ++ [0x1B, 0x5C])) (by simp [Token.bytes])).1
          (by decide)
  | str i d =>
    exact
      absurd (hhi (x := 0x1B) (tl := i :: (d ++ [0x1B, 0x5C])) (by simp [Token.bytes])).1
        (by decide)
  | esc f => exact absurd (hhi (x := 0x1B) (tl := [f]) rfl).1 (by decide)
  | seq ps is f =>
    exact
      absurd (hhi (x := 0x1B) (tl := 0x5B :: (ps ++ is ++ [f])) (by simp [Token.bytes])).1
        (by decide)
  | escSeq is f =>
    exact absurd (hhi (x := 0x1B) (tl := is ++ [f]) (by simp [Token.bytes])).1 (by decide)

/-- **Bytes that begin with a mark do not only draw**, whatever follows: no character comes before
it. -/
private theorem not_drawing_mark {c : Char} (hw : Terminal.Vt.Ref.width c = 0) (X : List UInt8) :
    ¬Drawing ((Token.char c).bytes ++ X) := by
  rintro ⟨ts, hts, hall, hm⟩
  have hc : 0x80 ≤ c.toNat := by
    have := mark_high hw; omega
  cases ts with
  | nil =>
    obtain ⟨b0, b1, rs, hcb, -⟩ := Terminal.Mediation.char_split c hc
    have h' : String.utf8EncodeChar c ++ X = [] := hts
    rw [hcb] at h'
    simp at h'
  | cons t ts =>
    rw [List.flatMap_cons] at hts
    obtain ⟨rfl, -⟩ := char_head (hall t List.mem_cons_self) hc hts.symm
    rw [marked_char, ite_eq_left hw] at hm
    exact absurd hm.1 (Nat.lt_irrefl 0)

/-- An OSC's verdict reads no sequence that draws: a title's is the only one it reads. -/
private theorem osc_reads (p : List UInt8) (ss : List Terminal.Vt.Ref.Seq)
    (h : oscVerdict p = .reads ss) : ∃ s ∈ ss, ¬Draws s := by
  unfold oscVerdict titleVerdict itermVerdict at h
  repeat' split at h
  all_goals
    first
    | (cases h; exact ⟨_, List.mem_singleton_self _, fun h => h⟩)
    | cases h

/-- No OSC only draws. -/
private theorem osc_not (p : List UInt8) (st : Bool) : ¬DrawTok (.osc p st) := by
  rintro ⟨-, ⟨ss, hr, hd⟩ | ⟨c, hc, -⟩⟩
  · have hv := reads_eq hr hd
    unfold Token.verdict at hv
    split at hv
    · cases hv
    · have shown : oscVerdict p = .reads ss := by
        simp only [Token.unowned] at hv
        split at hv
        · exact hv
        · cases hv
      obtain ⟨s, hs, hn⟩ := osc_reads p ss shown
      exact hn (hd s hs)
  · cases hc

/-- No string only draws: the model reads none. -/
private theorem str_not (i : UInt8) (d : List UInt8) : ¬DrawTok (.str i d) := by
  rintro ⟨-, ⟨ss, hr, hd⟩ | ⟨c, hc, -⟩⟩
  · have hv := reads_eq hr hd
    unfold Token.verdict at hv
    split at hv
    · cases hv
    · change strVerdict i d = .reads ss at hv
      unfold strVerdict at hv
      repeat' split at hv
      all_goals cases hv
  · cases hc

/-- No byte from `C0`, which begins a character from U+0080 or none, comes after the first byte of
a token that only draws. -/
private theorem inner_high {t : Token} (h : DrawTok t) {A c : List UInt8} {b : UInt8}
    (hb : t.bytes = A ++ b :: c) (hA : A ≠ []) (hhi : 0xC0 ≤ b) : False := by
  have hok := h.1
  obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hA
  have mem : ∀ {x : UInt8} {tl : List UInt8}, t.bytes = x :: tl → b ∈ tl := by
    intro x tl e
    rw [e] at hb
    injection hb with _ hb
    exact hb ▸ List.mem_append_right _ List.mem_cons_self
  cases t with
  | text _ =>
    have := mem rfl
    simp at this
  | control _ =>
    have := mem rfl
    simp at this
  | stray _ =>
    have := mem rfl
    simp at this
  | csi m ps
    f =>
    have hm :=
      mem (x := 0x1B) (tl := 0x5B :: (m.toList ++ Terminal.Vt.Ref.params ps ++ [f]))
        (by simp [Token.bytes])
    rcases List.mem_cons.mp hm with h' | h'
    · subst h'
      exact absurd hhi (by decide)
    rcases List.mem_append.mp h' with h' | h'
    · have := (body_range hok.1 ps _ h').2
      u8
    · rw [List.mem_singleton] at h'
      subst h'
      have := hok.2.2.2.2
      u8
  | osc p st => exact osc_not p st h
  | str i d => exact str_not i d h
  | esc f =>
    have hm := mem (x := 0x1B) (tl := [f]) rfl
    rw [List.mem_singleton] at hm
    subst hm
    have := hok.2.1
    u8
  | raised u i => exact not_raised h u i rfl
  | seq ps is
    f =>
    have hm := mem (x := 0x1B) (tl := 0x5B :: (ps ++ is ++ [f])) (by simp [Token.bytes])
    obtain ⟨hps, -, his, -, hf⟩ := hok
    rcases List.mem_cons.mp hm with h' | h'
    · subst h'
      exact absurd hhi (by decide)
    rcases List.mem_append.mp h' with h' | h'
    · rcases List.mem_append.mp h' with h' | h'
      · have := (hps _ h').2
        u8
      · have := (his _ h').2
        u8
    · rw [List.mem_singleton] at h'
      subst h'
      u8
  | escSeq is f =>
    have hm := mem (x := 0x1B) (tl := is ++ [f]) (by simp [Token.bytes])
    obtain ⟨-, his, -, hf⟩ := hok
    rcases List.mem_append.mp hm with h' | h'
    · have := (his _ h').2
      u8
    · rw [List.mem_singleton] at h'
      subst h'
      u8
  | char d =>
    obtain ⟨b0, b1, rs, hcd, -, -, hcont⟩ := Terminal.Mediation.char_split d hok
    have hm := mem (x := b0) (tl := b1 :: rs) hcd
    have := (hcont _ hm).2
    u8

/-- A byte from `C0` among bytes that only draw begins one of their tokens. -/
private theorem find_high {b : UInt8} {Y : List UInt8} (hb : 0xC0 ≤ b) :
    ∀ (ts : List Token) (A : List UInt8),
      (∀ t ∈ ts, DrawTok t) →
        ts.flatMap Token.bytes = A ++ b :: Y →
        ∃ pre post, ts = pre ++ post ∧ post.flatMap Token.bytes = b :: Y := by
  intro ts
  induction ts with
  | nil =>
    intro A _ h
    simp at h
  | cons t ts ih =>
    intro A hall h
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', -, hR⟩ | ⟨c', ht, hN⟩
    · obtain ⟨pre, post, rfl, hp⟩ := ih a' (fun u hu => hall u (List.mem_cons_of_mem _ hu)) hR
      exact ⟨t :: pre, post, rfl, hp⟩
    · cases c' with
      | nil =>
        refine ⟨[t], ts, rfl, ?_⟩
        simpa using hN.symm
      | cons y c'' =>
        injection hN with hy hY
        subst hy
        cases A with
        | nil =>
          refine ⟨[], t :: ts, rfl, ?_⟩
          rw [List.flatMap_cons, ht, List.nil_append, List.cons_append]
          exact congrArg (b :: ·) hY.symm
        | cons a A' =>
          exact (inner_high (hall t List.mem_cons_self) ht (List.cons_ne_nil _ _) hb).elim

/-- Bytes that only draw and begin with `k` copies of a character from U+0080 begin with `k`
tokens of it. -/
private theorem starts_chars {c : Char} (hc : 0x80 ≤ c.toNat) :
    ∀ (k : Nat) (ts : List Token) (X : List UInt8),
      (∀ t ∈ ts, DrawTok t) →
        ts.flatMap Token.bytes = (List.replicate k (Token.char c).bytes).flatten ++ X →
        ∃ post, ts = List.replicate k (.char c) ++ post := by
  intro k
  induction k with
  | zero =>
    intro ts _ _ _; exact ⟨ts, rfl⟩
  | succ k ih =>
    intro ts X hall h
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc] at h
    cases ts with
    | nil =>
      obtain ⟨b0, b1, rs, hcb, -⟩ := Terminal.Mediation.char_split c hc
      have h' :
        [] = String.utf8EncodeChar c ++ ((List.replicate k (Token.char c).bytes).flatten ++ X) := h
      rw [hcb] at h'
      simp at h'
    | cons t ts =>
      rw [List.flatMap_cons] at h
      obtain ⟨rfl, hR⟩ := char_head (hall t List.mem_cons_self) hc h
      obtain ⟨post, rfl⟩ := ih ts X (fun u hu => hall u (List.mem_cons_of_mem _ hu)) hR
      exact ⟨post, rfl⟩

/-- **No bytes that hold nine combining acute accents (U+0301) in a row only draw**, wherever they
fall: a cell holds at most eight marks, and the token that covers the first accent's first byte is
that accent. -/
theorem not_drawing_holds_nine (A X : List UInt8) :
    ¬Drawing (A ++ ((List.replicate 9 [0xCC, 0x81]).flatten ++ X)) := by
  rintro ⟨ts, hts, hall, hm⟩
  have hc : 0x80 ≤ ('́' : Char).toNat := by decide
  have hw : Terminal.Vt.Ref.width '́' = 0 := by decide +kernel
  have hcb : (Token.char '́').bytes = [0xCC, 0x81] := by decide
  have hb :
    (List.replicate 9 [0xCC, 0x81]).flatten ++ X =
      0xCC :: (0x81 :: (List.replicate 8 [0xCC, 0x81]).flatten ++ X) :=
    rfl
  obtain ⟨pre, post, rfl, hpost⟩ :=
    find_high (b := 0xCC) (by decide) ts A hall
      (by
        rw [← hb]; exact hts.symm)
  obtain ⟨post', rfl⟩ :=
    starts_chars hc 9 post X (fun u hu => hall u (List.mem_append_right _ hu))
      (by rw [hpost, hcb, ← hb])
  obtain ⟨r, hr, hmr⟩ := marked_prefix pre (Nat.zero_le 8) hm
  exact marked_run hw post' 9 (by omega) hmr

/-- **Bytes that hold nine combining acute accents in a row, from the `n`th, do not only draw**. -/
theorem not_drawing_nine_at (bytes : List UInt8) (n : Nat)
    (h : (bytes.drop n).take 18 = (List.replicate 9 [0xCC, 0x81]).flatten) : ¬Drawing bytes := by
  have e : bytes = bytes.take n ++ ((bytes.drop n).take 18 ++ (bytes.drop n).drop 18) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [e, h]
  exact not_drawing_holds_nine _ _

/-- A frame paints one row at least. -/
private theorem frameRows_ne_nil (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [frameRows, List.length_map,
    picture_length state snapshot statusOf loaded paint savedTmux remoteAge cols rows,
    List.length_nil] at this
  omega

/-- CUP to the first row's first column, as an update from no rows writes it. -/
private theorem cup_first : csiNum2 1 1 0x48 = [0x1B, 0x5B, 0x31, 0x3B, 0x31, 0x48] := by
  decide +kernel

/-- **An update from no rows to the chooser's rows, each beginning with a mark, does not only
draw**: the first row's mark comes right after the CUP to its row. -/
theorem not_drawing_rows_marked (c : Char) (hw : Terminal.Vt.Ref.width c = 0) (state : State)
    (snapshot : Snapshot) (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    ¬Drawing
        (update []
          ((frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
            ((Token.char c).bytes ++ ·))) := by
  obtain ⟨r0, rs, hrows⟩ :=
    List.exists_cons_of_ne_nil
      (frameRows_ne_nil state snapshot statusOf loaded paint savedTmux remoteAge cols rows)
  rw [hrows]
  intro hd
  have hd' :
    Drawing
      (csiNum2 1 1 0x48 ++
        ((Token.char c).bytes ++
          (r0 ++ updateFrom 1 [] (rs.map ((Token.char c).bytes ++ ·))))) := by
    simpa [update, updateFrom, List.append_assoc] using hd
  rw [cup_first] at hd'
  exact
    not_drawing_mark hw _
      (drop_csi (B := [0x31, 0x3B, 0x31]) (F := 0x48) (by decide) (by decide) hd')

/-- `colourUnderline` after the pen reset that begins a row: the reset, then the underline's
colour. -/
private theorem cu_sgr0 (R : List UInt8) :
    colourUnderline 0 (csiNum 0 0x6D ++ R) =
      csiNum 0 0x6D ++
        ([0x1B, 0x5B, 0x35, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] ++ colourUnderline 0 R) := by
  rw [show csiNum 0 0x6D = [0x1B, 0x5B, 0x30, 0x6D] by decide +kernel]
  simp [colourUnderline]

/-- Whether a verdict rewrites a sequence. -/
private def rewritten : Verdict → Bool
  | .rewrites _ => true
  | _ => false

/-- **Bytes that begin by setting the underline's colour (SGR 58) with semicolons do not only
draw**, whatever follows: the mediator rewrites it in its colon form. -/
private theorem not_drawing_sgr58 (X : List UInt8) :
    ¬Drawing ([0x1B, 0x5B, 0x35, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] ++ X) := by
  intro hd
  obtain ⟨t, rest, ht, hb⟩ := first_tok (by simp) hd
  have hv :=
    csi_head ht (B := [0x35, 0x38, 0x3B, 0x35, 0x3B, 0x31]) (F := 0x6D) (by decide) (by decide)
      (by decide) hb
  have hw : rewritten t.verdict = true := by
    rw [hv]; decide +kernel
  exact
    refute ht rfl
      (fun _ e => by
        rw [e] at hw; cases hw)
      (fun e => by
        rw [e] at hw; cases hw)
      fun e => by
      rw [e] at hw; cases hw

/-- **An update from no rows to the chooser's rows, each setting the underline's colour after each
SGR, does not only draw**: it sets it after the first row's pen reset. -/
theorem not_drawing_rows_coloured (state : State) (snapshot : Snapshot)
    (statusOf : String → Linger.Display.Status.Status) (loaded : Bool)
    (paint : Linger.Display.Listing.Paint) (savedTmux : Bool) (remoteAge : Option Nat)
    (cols rows : Nat) :
    ¬Drawing
        (update []
          ((frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows).map
            (colourUnderline 0))) := by
  obtain ⟨r0, rs, hrows⟩ :=
    List.exists_cons_of_ne_nil
      (frameRows_ne_nil state snapshot statusOf loaded paint savedTmux remoteAge cols rows)
  have hr0 : r0 ∈ frameRows state snapshot statusOf loaded paint savedTmux remoteAge cols rows := by
    rw [hrows]
    exact List.mem_cons_self
  simp only [frameRows, List.mem_map] at hr0
  obtain ⟨row, -, hrow0⟩ := hr0
  rw [hrows]
  intro hd
  have hd' :
    Drawing
      (csiNum2 1 1 0x48 ++
        (colourUnderline 0 r0 ++ updateFrom 1 [] (rs.map (colourUnderline 0)))) := by
    simpa [update, updateFrom, List.append_assoc] using hd
  rw [← hrow0, cu_sgr0, cup_first,
    show csiNum 0 0x6D = [0x1B, 0x5B, 0x30, 0x6D] by decide +kernel] at hd'
  simp only [List.append_assoc] at hd'
  have h1 := drop_csi (B := [0x31, 0x3B, 0x31]) (F := 0x48) (by decide) (by decide) hd'
  have h2 := drop_csi (B := [0x30]) (F := 0x6D) (by decide) (by decide) h1
  exact not_drawing_sgr58 _ h2

end Linger.Selector.Picker
