module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.Parser
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Unread
import all Terminal.Proofs.Vt.Pushes
import all Terminal.Proofs.Mediation
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Conform.Parse
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Keeps
import all Terminal.Proofs.Marked
import all Terminal.Proofs.Conform
public import Terminal.CoreSpec

-- Module-private by default: `Vt`'s fields are sealed (see `packages/terminal/Terminal/Proofs/Vt/State.lean`).

/-! # What the mediator sends of a stream

A stream of whole tokens (`Stream.Token`), fed from any terminal: the program hears each owned
request's reply (`Stream.Token.reply`), read from the terminal once the request has been fed, and
the mediator the shell's marks the stream's OSCs are (`Stream.Token.mark`), as `stream_heard` states
them; its clients see what `Stream.visible` says, every token but the requests the terminal owns
(`Stream.Token.owned`), in order, with each REP the terminal acts on seen as the character it
repeats and a REP of one fewer (`rep_sent`), when the stream is fed between sequences
(`stream_shown`) or holds no REP (`stream_free`); `stream_sent` states all three. Off a boundary the
terminal may not act on a REP at all: `ESC [` leaves a parser inside an OSC or a string there
(`esc_open`). Output that asks to erase no history, fed between control sequences and characters,
tells that it added rows to the history exactly when the history grew, as long as the history stays
below its cap (`feed_lines`), and, at the cap too, exactly when it pushed rows onto the history, the
rows it pushes onto the history of every terminal alike (`feed_pushes`). -/

namespace Terminal.Mediation

open Terminal.Vt Terminal.Render

/-- What a reply reads of the terminal `w`. -/
abbrev seen (w : Vt) : Stream.Seen :=
  Stream.seenOf Vt.colCount Vt.rowCount Vt.cursorPos Vt.getModes stick w

/-! ## A chunk's parts -/

/-- `feed_append`, read through what a chunk sends: to the clients, to the program and the marks
it completes, and where it leaves the scanner. -/
theorem sent_append (v : Vt) (s : Scan) (a b : Bytes) :
    (feed v s (a ++ b)).visible =
        (feed v s a).visible ++ (feed (feed v s a).vt (feed v s a).scan b).visible ∧
      (feed v s (a ++ b)).replies =
        (feed v s a).replies ++ (feed (feed v s a).vt (feed v s a).scan b).replies ∧
      (feed v s (a ++ b)).marks =
        (feed v s a).marks ++ (feed (feed v s a).vt (feed v s a).scan b).marks ∧
      (feed v s (a ++ b)).scan = (feed (feed v s a).vt (feed v s a).scan b).scan := by
  rw [feed_append]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- One byte sends what the scanner's step from the terminal before it to the terminal after it
sends, and completes the mark it hears. -/
theorem sent_one (v : Vt) (s : Scan) (b : UInt8) :
    (feed v s [b]).scan = (s.step (v.step b) b).scan ∧
      (feed v s [b]).visible = (s.advance v (v.step b) b).visible ∧
      (feed v s [b]).replies = (s.advance v (v.step b) b).replies ∧
      (feed v s [b]).marks = (s.mark b).toList := by
  simp [feed, advance_scan]

/-! ## Control sequences -/

/-- XTVERSION's reply is `DCS > | linger`, the version and ST, in UTF-8. -/
theorem versionReply_eq :
    versionReply =
      [0x1B, 0x50, 0x3E, 0x7C] ++
        ("linger " ++ versionNumber).toList.flatMap String.utf8EncodeChar ++
        [0x1B, 0x5C] := by
  decide

theorem classifyCsi_unowned (v : Vt) (seq : Bytes) :
    classifyCsi v seq = .unowned ↔ seq ∉ Stream.csiRequests := by
  by_cases hm : seq ∈ Stream.csiRequests
  · simp only [Stream.csiRequests, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [classifyCsi, Stream.csiRequests, ESC]
  · simp only [Stream.csiRequests, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hm
    simp [classifyCsi, Stream.csiRequests, ESC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14]

/-- A complete control sequence is withheld when the terminal owns it, and answered as
`Stream.csiReply` says, from the terminal's version and the terminal after it. -/
theorem classifyCsi_sent (w : Vt) (seq : Bytes) :
    (complete (classifyCsi w seq) seq).visible =
        (if Stream.csiRequests.contains seq then [] else seq) ∧
      (complete (classifyCsi w seq) seq).replies = Stream.csiReply versionNumber (seen w) seq := by
  by_cases hm : seq ∈ Stream.csiRequests
  · simp only [Stream.csiRequests, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [classifyCsi, complete, Stream.csiRequests, Stream.csiReply, cprReply, cprRow,
        statusReply, textAreaReply, da1Reply, da2Reply, versionReply_eq, Stream.seenOf,
        Stream.Seen.reportRow, Vt.cursorPos, Vt.getModes, Vt.rowCount, Vt.colCount,
        Vt.Conform.dec_eq_digits, ESC] <;>
      rfl
  · rw [(classifyCsi_unowned w seq).mpr hm]
    refine ⟨by simp [complete, hm], ?_⟩
    simp only [Stream.csiRequests, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -, -⟩ := hm
    simp [complete, Stream.csiReply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem dec_length_le : ∀ (k n : Nat), n < 10 ^ (k + 1) → (Ref.dec n).length ≤ k + 1
  | 0, n, h => by
    rw [Vt.Conform.dec_unfold]
    simp at h
    simp [h]
  | k + 1, n, h => by
    rw [Vt.Conform.dec_unfold]
    split
    · simp
    · have hq : n / 10 < 10 ^ (k + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        rw [Nat.pow_succ] at h
        exact h
      have := dec_length_le k (n / 10) hq
      simp only [List.length_append, List.length_singleton]
      omega

theorem params_length_le :
    ∀ ps : List Nat, (∀ n ∈ ps, n ≤ 65535) → (Ref.params ps).length ≤ 6 * ps.length
  | [], _ => by simp [Ref.params]
  | [n], h => by
    have hn : n < 10 ^ (4 + 1) := Nat.lt_of_le_of_lt (h n (by simp)) (by decide)
    have := dec_length_le 4 n hn
    simp only [Ref.params, List.length_singleton]
    omega
  | n :: m :: ns, h => by
    have hn : n < 10 ^ (4 + 1) := Nat.lt_of_le_of_lt (h n (by simp)) (by decide)
    have h1 := dec_length_le 4 n hn
    have h2 := params_length_le (m :: ns) (fun x hx => h x (by simp [hx]))
    simp only [Ref.params, List.length_append, List.length_cons, List.length_nil] at h2 ⊢
    omega

/-- A control sequence's body, held within the cap, is withheld for now, and sends nothing. -/
theorem csi_fill :
    ∀ (bs : Bytes) (v : Vt) (rev : Bytes),
      Body bs →
        rev.length + bs.length ≤ csiCap →
        (feed v (.csi rev) bs).scan = .csi (bs.reverse ++ rev) ∧
          (feed v (.csi rev) bs).visible = [] ∧
          (feed v (.csi rev) bs).replies = [] ∧ (feed v (.csi rev) bs).marks = []
  | [], _, _, _, _ => ⟨by simp [feed], rfl, rfl, rfl⟩
  | b :: bs, v, rev, hb, hcap => by
    obtain ⟨h1, h2⟩ := hb b (by simp)
    have hne : b ≠ ESC := by
      intro h; rw [h] at h1; exact absurd h1 (by decide)
    have hnf : (decide (0x40 ≤ b) && decide (b ≤ 0x7E)) = false := by
      have hlt : ¬(0x40 ≤ b) := by
        intro h
        have := UInt8.le_iff_toNat_le.mp h
        have := UInt8.le_iff_toNat_le.mp h2
        simp at *; omega
      simp [hlt]
    have hlt : rev.length < csiCap := by
      simp only [List.length_cons] at hcap; omega
    have hstep : (Scan.csi rev).step (v.step b) b = { scan := .csi (b :: rev) } := by
      simp [Scan.step, hne, hnf, hlt]
    have h62 : b ≠ 0x62 := by
      intro h; rw [h] at h2; exact absurd h2 (by decide)
    have hadv : (Scan.csi rev).advance v (v.step b) b = { scan := .csi (b :: rev) } :=
      (advance_of_ne_rep _ _ _ h62).trans hstep
    obtain ⟨r1, r2, r3, r4⟩ :=
      csi_fill bs (v.step b) (b :: rev) (fun c hc => hb c (by simp [hc]))
        (by
          simp only [List.length_cons] at hcap ⊢; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (feed (v.step b) ((Scan.csi rev).advance v (v.step b) b).scan bs).scan = _
      rw [hadv, r1]
      simp
    · show
        ((Scan.csi rev).advance v (v.step b) b).visible ++
            (feed (v.step b) ((Scan.csi rev).advance v (v.step b) b).scan bs).visible =
          []
      rw [hadv, r2]
      rfl
    · show
        ((Scan.csi rev).advance v (v.step b) b).replies ++
            (feed (v.step b) ((Scan.csi rev).advance v (v.step b) b).scan bs).replies =
          []
      rw [hadv, r3]
      rfl
    · rw [marks_feed_cons, hstep]
      exact r4

/-! ## What the scanner releases of a control sequence -/

/-- Where the scanner releases no REP, it steps as `Scan.step` does, -/
theorem advance_of_release_none (s : Scan) {u : Vt} (v : Vt) {b : UInt8}
    (h : repRelease u b = none) : s.advance u v b = s.step v b := by
  unfold Scan.advance
  rw [h]
  cases s <;> rfl

/-- …and where it releases one, it ends the control sequence it held, after the controls the
sequence held. -/
theorem advance_release (rev : Bytes) {u : Vt} (v : Vt) {b : UInt8} {out : Bytes}
    (h : repRelease u b = some out) :
    (Scan.csi rev).advance u v b =
      { scan := .ground,
        visible := rev.reverse.filter (fun x => x < 0x20 && x != ESC) ++ out } := by
  unfold Scan.advance
  simp only [h]

/-- No REP is released from a collector whose closed parameters REP's final byte does not take. -/
theorem repRelease_csi {u : Vt} {s : CsiState} (hs : u.pstate = .csi s)
    (ht : s.close.takes 0x62 = false) : repRelease u 0x62 = none := by
  unfold repRelease
  rw [hs]
  simp [ht]

/-- `ESC [` and a body of parameters and markers hold no control the scanner releases with REP. -/
theorem body_controls (body : Bytes) (hb : Body body) :
    (body.reverse ++ [0x5B, ESC]).reverse.filter (fun x => x < 0x20 && x != ESC) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  rw [List.mem_reverse, List.mem_append, List.mem_reverse] at hx
  rcases hx with hx | hx
  · have h1 := UInt8.le_iff_toNat_le.mp (hb x hx).1
    have hlt : ¬x < 0x20 := fun h => by
      have := UInt8.lt_iff_toNat_lt.mp h
      simp at h1 this
      omega
    simp [hlt]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide

/-- A whole control sequence, `ESC [`, a body of parameters and markers and a final byte, sends
what the scanner's step on its final byte sends, from the terminal before that byte and after it,
and completes no mark. -/
theorem csi_last (v : Vt) (body : Bytes) (f : UInt8) (hbody : Body body)
    (hcap : [0x5B, ESC].length + body.length ≤ csiCap) :
    (feed v .ground ([ESC, 0x5B] ++ body ++ [f])).visible =
        ((Scan.csi (body.reverse ++ [0x5B, ESC])).advance (v.feed ([ESC, 0x5B] ++ body))
            (v.feed ([ESC, 0x5B] ++ body ++ [f])) f).visible ∧
      (feed v .ground ([ESC, 0x5B] ++ body ++ [f])).replies =
        ((Scan.csi (body.reverse ++ [0x5B, ESC])).advance (v.feed ([ESC, 0x5B] ++ body))
            (v.feed ([ESC, 0x5B] ++ body ++ [f])) f).replies ∧
      (feed v .ground ([ESC, 0x5B] ++ body ++ [f])).marks = [] := by
  obtain ⟨a1, a2, a3, -⟩ := sent_append v .ground ([ESC, 0x5B] ++ body) [f]
  obtain ⟨b1, b2, b3, b4⟩ := sent_append v .ground [ESC, 0x5B] body
  have o :
    (feed v .ground [ESC, 0x5B]).scan = .csi [0x5B, ESC] ∧
      (feed v .ground [ESC, 0x5B]).visible = [] ∧
      (feed v .ground [ESC, 0x5B]).replies = [] ∧ (feed v .ground [ESC, 0x5B]).marks = [] := by
    simp [feed, advance_of_ne, Scan.step, Scan.mark, ESC]
  rw [o.1] at b1 b2 b3 b4
  obtain ⟨c1, c2, c3, c4⟩ := csi_fill body (feed v .ground [ESC, 0x5B]).vt [0x5B, ESC] hbody hcap
  rw [b4, c1] at a1 a2 a3
  rw [b1, o.2.1, c2] at a1
  rw [b2, o.2.2.1, c3] at a2
  rw [b3, o.2.2.2, c4] at a3
  rw [feed_vt] at a1 a2 a3
  obtain ⟨-, e2, e3, e4⟩ :=
    sent_one (v.feed ([ESC, 0x5B] ++ body)) (.csi (body.reverse ++ [0x5B, ESC])) f
  have hvt : (v.feed ([ESC, 0x5B] ++ body)).step f = v.feed ([ESC, 0x5B] ++ body ++ [f]) := by
    rw [Vt.feed_append v ([ESC, 0x5B] ++ body) [f]]
    rfl
  rw [hvt] at e2 e3
  refine ⟨?_, ?_, ?_⟩
  · rw [a1, e2]
    rfl
  · rw [a2, e3]
    rfl
  · rw [a3, e4]
    rfl

/-- A whole control sequence, `ESC [`, a body of parameters and markers and a final byte the
scanner does not release as REP's, sends what its classification says, from the terminal after
it, and completes no mark. -/
theorem csi_complete (v : Vt) (body : Bytes) (f : UInt8) (hbody : Body body)
    (hcap : [0x5B, ESC].length + body.length ≤ csiCap) (hf : f ≠ ESC)
    (hfinal : (decide (0x40 ≤ f) && decide (f ≤ 0x7E)) = true)
    (hr : repRelease (v.feed ([ESC, 0x5B] ++ body)) f = none) :
    (feed v .ground ([ESC, 0x5B] ++ body ++ [f])).visible =
        (complete (classifyCsi (v.feed ([ESC, 0x5B] ++ body ++ [f])) ([ESC, 0x5B] ++ body ++ [f]))
            ([ESC, 0x5B] ++ body ++ [f])).visible ∧
      (feed v .ground ([ESC, 0x5B] ++ body ++ [f])).replies =
        (complete (classifyCsi (v.feed ([ESC, 0x5B] ++ body ++ [f])) ([ESC, 0x5B] ++ body ++ [f]))
            ([ESC, 0x5B] ++ body ++ [f])).replies ∧
      (feed v .ground ([ESC, 0x5B] ++ body ++ [f])).marks = [] := by
  obtain ⟨k1, k2, k3⟩ := csi_last v body f hbody hcap
  have hstep :
    (Scan.csi (body.reverse ++ [0x5B, ESC])).step (v.feed ([ESC, 0x5B] ++ body ++ [f])) f =
      complete (classifyCsi (v.feed ([ESC, 0x5B] ++ body ++ [f])) ([ESC, 0x5B] ++ body ++ [f]))
        ([ESC, 0x5B] ++ body ++ [f]) := by
    simp [Scan.step, hf, hfinal, ESC]
  rw [advance_of_release_none _ _ hr, hstep] at k1 k2
  exact ⟨k1, k2, k3⟩

/-! ## `ESC [` from any terminal

Fed from any terminal, `ESC [` opens a fresh collector with no character pending, or leaves the
parser inside the OSC or the DCS, SOS, PM or APC string it was in (`esc_open`), where a sequence's
body keeps it (`feed_inside`): no REP is released from there (`repRelease_off`), nor from a
collector a private marker opened (`marked_release`). -/

/-- No REP is released from a terminal outside a control sequence. -/
theorem repRelease_off {u : Vt} (b : UInt8) (h : ∀ s, u.pstate ≠ .csi s) :
    repRelease u b = none := by
  unfold repRelease
  split
  · rename_i s hs
    exact absurd hs (h s)
  · rfl

/-- The parser inside an OSC or a DCS, SOS, PM or APC string, after a byte other than ESC. -/
def InString (p : PState) : Prop := (∃ acc, p = .osc acc false) ∨ p = .str false

/-- A parser inside a string is outside every control sequence. -/
theorem InString.ne_csi {p : PState} (h : InString p) (s : CsiState) : p ≠ .csi s := by
  rcases h with ⟨acc, rfl⟩ | rfl <;> exact fun h => nomatch h

/-- ESC leaves no character pending. -/
theorem abortUtf8_esc (v : Vt) : (v.abortUtf8 ESC).u8need = 0 := by
  unfold Vt.abortUtf8
  split
  · rfl
  · rename_i h
    simp [ESC] at h
    omega

/-- From any terminal, ESC leaves no character pending, and the parser after an ESC: at the start
of a sequence, or inside the OSC or string it was in. -/
theorem step_esc (v : Vt) :
    (v.step ESC).u8need = 0 ∧
      ((v.step ESC).pstate = .esc ∨
        (∃ acc, (v.step ESC).pstate = .osc acc true) ∨ (v.step ESC).pstate = .str true) := by
  have hu := abortUtf8_esc v
  cases h : v.pstate with
  | ground =>
    rw [step_of_ground ESC h]
    show
      ((v.abortUtf8 ESC).stepGround ESC).u8need = 0 ∧
        (((v.abortUtf8 ESC).stepGround ESC).pstate = .esc ∨ _)
    unfold Vt.stepGround
    rw [ite_eq_left (by decide)]
    exact ⟨hu, Or.inl rfl⟩
  | esc =>
    rw [step_of_esc ESC h]
    show
      ((v.abortUtf8 ESC).stepEsc ESC).u8need = 0 ∧
        (((v.abortUtf8 ESC).stepEsc ESC).pstate = .esc ∨ _)
    have he : (v.abortUtf8 ESC).stepEsc ESC = v.abortUtf8 ESC := rfl
    rw [he, ps_abortUtf8, h]
    exact ⟨hu, Or.inl rfl⟩
  | escInter i =>
    rw [step_of_escInter ESC h]
    show
      ((v.abortUtf8 ESC).stepEscInter i ESC).u8need = 0 ∧
        (((v.abortUtf8 ESC).stepEscInter i ESC).pstate = .esc ∨ _)
    refine ⟨(un_stepEscInter _ _ _).trans hu, Or.inl ?_⟩
    unfold Vt.stepEscInter
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  | csi s =>
    rw [step_of_csi ESC h]
    show
      ((v.abortUtf8 ESC).stepCsi s ESC).u8need = 0 ∧
        (((v.abortUtf8 ESC).stepCsi s ESC).pstate = .esc ∨ _)
    refine ⟨(un_stepCsi _ _ _).trans hu, Or.inl ?_⟩
    unfold Vt.stepCsi
    simp [ESC]
  | osc acc e =>
    rw [step_of_osc ESC h]
    show
      ((v.abortUtf8 ESC).stepOsc acc e ESC).u8need = 0 ∧
        (((v.abortUtf8 ESC).stepOsc acc e ESC).pstate = .esc ∨ _)
    refine ⟨(un_stepOsc _ _ _ _).trans hu, Or.inr (Or.inl ⟨acc, ?_⟩)⟩
    unfold Vt.stepOsc
    simp [ESC]
  | str e =>
    rw [step_of_str ESC h]
    show
      ((v.abortUtf8 ESC).stepStr e ESC).u8need = 0 ∧
        (((v.abortUtf8 ESC).stepStr e ESC).pstate = .esc ∨ _)
    refine ⟨(un_stepStr _ _ _).trans hu, Or.inr (Or.inr ?_)⟩
    unfold Vt.stepStr
    simp [ESC]

/-- **From any terminal, `ESC [` opens a fresh collector** with no character pending, or leaves
the parser inside the OSC or string it was in. -/
theorem esc_open (v : Vt) :
    (v.feed [ESC, 0x5B]).u8need = 0 ∧
      ((v.feed [ESC, 0x5B]).pstate = .csi {} ∨ InString (v.feed [ESC, 0x5B]).pstate) := by
  rw [feed_cons, feed_cons, feed_nil]
  obtain ⟨hu, he | ⟨acc, he⟩ | he⟩ := step_esc v
  · rw [step_of_esc 0x5B he, abortUtf8_of_uz 0x5B hu]
    exact ⟨hu, Or.inl rfl⟩
  · rw [step_of_osc 0x5B he, abortUtf8_of_uz 0x5B hu]
    show
      ((v.step ESC).stepOsc acc true 0x5B).u8need = 0 ∧
        (_ ∨ InString ((v.step ESC).stepOsc acc true 0x5B).pstate)
    refine ⟨(un_stepOsc _ _ _ _).trans hu, Or.inr (Or.inl ?_)⟩
    unfold Vt.stepOsc
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · exact ⟨acc, rfl⟩
    · exact ⟨acc.push 0x5B, rfl⟩
  · rw [step_of_str 0x5B he, abortUtf8_of_uz 0x5B hu]
    show
      ((v.step ESC).stepStr true 0x5B).u8need = 0 ∧
        (_ ∨ InString ((v.step ESC).stepStr true 0x5B).pstate)
    refine ⟨(un_stepStr _ _ _).trans hu, Or.inr (Or.inr ?_)⟩
    unfold Vt.stepStr
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]

/-- Inside a string, a byte other than ESC and BEL keeps the parser there, -/
theorem step_inside {v : Vt} (hv : InString v.pstate) {b : UInt8} (h1 : b ≠ ESC) (h7 : b ≠ BEL) :
    InString (v.step b).pstate := by
  rcases hv with ⟨acc, hp⟩ | hp
  · rw [step_of_osc b hp]
    show InString ((v.abortUtf8 b).stepOsc acc false b).pstate
    left
    unfold Vt.stepOsc
    rw [ite_eq_right (by simp), ite_eq_right (by simpa [BEL] using h7),
      ite_eq_right (by simpa [ESC] using h1)]
    split
    · exact ⟨acc, rfl⟩
    · exact ⟨acc.push b, rfl⟩
  · rw [step_of_str b hp]
    show InString ((v.abortUtf8 b).stepStr false b).pstate
    right
    unfold Vt.stepStr
    rw [ite_eq_right (by simp), ite_eq_right (by simpa [ESC] using h1)]

/-- …and so do bytes none of which is ESC or BEL. -/
theorem feed_inside :
    ∀ (bs : Bytes) {v : Vt},
      InString v.pstate → (∀ b ∈ bs, b ≠ ESC ∧ b ≠ BEL) → InString (v.feed bs).pstate
  | [], _, hv, _ => hv
  | b :: bs, v, hv, hb => by
    rw [feed_cons]
    exact
      feed_inside bs (step_inside hv (hb b (by simp)).1 (hb b (by simp)).2) fun c hc =>
        hb c (by simp [hc])

/-- **No REP is released at a marked sequence's `b`**, from any terminal: `ESC [`, a private
marker and parameters leave the parser in a collector the marker opened, which takes no `b`, or
inside a string. -/
theorem marked_release (v : Vt) {k : UInt8} (hk1 : 0x3C ≤ k) (hk2 : k ≤ 0x3F) (ps : List Nat) :
    repRelease (v.feed ([ESC, 0x5B] ++ ((some k).toList ++ Ref.params ps))) 0x62 = none := by
  rw [Vt.feed_append]
  obtain ⟨hu, hc | hin⟩ := esc_open v
  · rw [Marked.feed_body _ hc hu (Marked.body_marked hk1 hk2 ps)]
    refine repRelease_csi rfl (Marked.takes_unimplemented ?_ hk1 ?_)
    · rw [close_priv]
      show ((Ref.params ps).foldl Marked.bodyStep (Marked.bodyStep {} k)).priv = k
      rw [Marked.foldl_priv _ (Marked.params_bytes ps), Marked.bodyStep_marker _ hk1,
        CsiState.mark_fresh]
    · rintro ⟨-, h | h | h | h⟩ <;> exact absurd h (by decide)
  · refine repRelease_off 0x62 (InString.ne_csi (feed_inside _ hin fun b hb => ?_))
    have h := UInt8.le_iff_toNat_le.mp (Marked.body_marked hk1 hk2 ps b hb).1
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> (rw [e] at h; simp [ESC, BEL] at h)

/-- A control sequence other than REP, fed from any terminal, sends its bytes unless the terminal
owns it, its reply, from the terminal after it, and no mark. -/
theorem csi_sent (v : Vt) (m : Option UInt8) (ps : List Nat) (f : UInt8)
    (ht : (Stream.Token.csi m ps f).Ok) (hnr : ¬(m = none ∧ f = 0x62)) :
    (feed v .ground (Stream.Token.csi m ps f).bytes).visible =
        (if (Stream.Token.csi m ps f).owned then [] else (Stream.Token.csi m ps f).bytes) ∧
      (feed v .ground (Stream.Token.csi m ps f).bytes).replies =
        (Stream.Token.csi m ps f).reply versionNumber
          (seen (v.feed (Stream.Token.csi m ps f).bytes)) ∧
      (feed v .ground (Stream.Token.csi m ps f).bytes).marks =
        (Stream.Token.csi m ps f).mark.toList := by
  obtain ⟨hm, hlen, hle, h1, h2⟩ := ht
  have hbody : Body (m.toList ++ Ref.params ps) := body_marker_params m hm ps
  have hplen := params_length_le ps hle
  have hcap : [0x5B, ESC].length + (m.toList ++ Ref.params ps).length ≤ csiCap := by
    have : m.toList.length ≤ 1 := by cases m <;> simp
    simp only [List.length_append, List.length_cons, List.length_nil, csiCap] at this ⊢
    omega
  have hf : f ≠ ESC ∧ (decide (0x40 ≤ f) && decide (f ≤ 0x7E)) = true := by
    have := UInt8.le_iff_toNat_le.mp h1
    refine ⟨fun h => ?_, by simp [h1, h2]⟩
    rw [h] at this; simp [ESC] at this
  have hbytes :
    (Stream.Token.csi m ps f).bytes = [ESC, 0x5B] ++ (m.toList ++ Ref.params ps) ++ [f] := by
    simp [Stream.Token.bytes, ESC]
  have hr : repRelease (v.feed ([ESC, 0x5B] ++ (m.toList ++ Ref.params ps))) f = none := by
    by_cases h62 : f = 0x62
    · subst h62
      cases m with
      | none => exact absurd ⟨rfl, rfl⟩ hnr
      | some k =>
        obtain ⟨hk1, hk2⟩ := hm k (by simp)
        exact marked_release v hk1 hk2 ps
    · exact repRelease_none h62
  obtain ⟨k1, k2, k3⟩ := csi_complete v _ f hbody hcap hf.1 hf.2 hr
  rw [← hbytes] at k1 k2 k3
  obtain ⟨c1, c2⟩ := classifyCsi_sent (v.feed (Stream.Token.csi m ps f).bytes) _
  refine ⟨?_, ?_, ?_⟩
  · rw [k1, c1]
    rfl
  · rw [k2, c2]
    rfl
  · rw [k3]
    rfl

/-! ## REP

The terminal acts on a REP, `CSI n b` with no marker, fed between sequences: its clients see the
character the terminal repeats and a REP of one fewer, at most a screenful (`rep_sent`), as
`Stream.visible` says (`visible_rep`). -/

/-- REP is no request the terminal owns: its final byte, `b`, ends none. -/
theorem rep_unowned (ps : List Nat) :
    (Stream.Token.csi none ps 0x62).bytes ∉ Stream.csiRequests := by
  intro h
  have hl : (Stream.Token.csi none ps 0x62).bytes.getLast? = some 0x62 := List.getLast?_concat
  have hall : ∀ r ∈ Stream.csiRequests, r.getLast? ≠ some 0x62 := by decide
  exact hall _ h hl

/-- …so it has no reply. -/
theorem rep_reply (ps : List Nat) (w : Vt) :
    (Stream.Token.csi none ps 0x62).reply versionNumber (seen w) = [] := by
  show Stream.csiReply versionNumber (seen w) (Stream.Token.csi none ps 0x62).bytes = []
  rw [← (classifyCsi_sent w _).2, (classifyCsi_unowned w _).mpr (rep_unowned ps)]
  rfl

/-- The first parameter of a collector whose parameters begin with `n`, as REP counts it. -/
theorem arg_first {s : CsiState} {n : Nat} {sub : Bool} {rest : List (Nat × Bool)}
    (h : s.params.toList = (n, sub) :: rest) : s.arg 0 1 = Ref.count n := by
  unfold CsiState.arg
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h]
  cases n <;> rfl

/-- `ESC [` and REP's parameters, from a quiet ground state, open a collector that REP's final
byte closes into a REP the terminal acts on, of the count its first parameter gives. -/
theorem rep_open {v : Vt} (hg : v.pstate = .ground) (hu : v.u8need = 0) (ps : List Nat)
    (hlen : ps.length ≤ 16) (hle : ∀ n ∈ ps, n ≤ 65535) :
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
      csi_joinSemi_feed (n :: rest) (v := { v with pstate := .csi {} }) rfl rfl rfl (by simp)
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

/-- What the clients see of a REP of `n` from a terminal that holds `last` for REP and has `cells`
cells, as `Stream.visible` writes it: the character, then a REP of one fewer, at most `cells`
times, and nothing when the terminal holds none. -/
def repSeen (last : Option Char) (n cells : Nat) : Bytes :=
  match last with
  | some c =>
    String.utf8EncodeChar (Render.scrub c) ++
      (if 2 ≤ min n cells then Ref.csi [min n cells - 1] 0x62 else [])
  | none => []

/-- **What the clients see of a REP**, as `Stream.visible` says, is `repSeen`'s. -/
theorem visible_rep (v : Vt) (last : Option Char) (ps : List Nat) (ts : List Stream.Token) :
    Stream.visible Vt.feed Vt.colCount Vt.rowCount v last (.csi none ps 0x62 :: ts) =
      repSeen last (Ref.count (ps.headD 0)) (v.colCount * v.rowCount) ++
        Stream.visible Vt.feed Vt.colCount Vt.rowCount
          (v.feed (Stream.Token.csi none ps 0x62).bytes) none ts := by
  cases last with
  | none => exact Stream.visible.eq_4 _ _ _ _ _ _
  | some c => exact Stream.visible.eq_3 _ _ _ _ _ _ _

/-- **A REP the terminal acts on reaches the clients as `repSeen` writes it**, fed between
sequences, and writes the program nothing. -/
theorem rep_sent {v : Vt} (hb : v.atBoundary = true) (ps : List Nat)
    (ht : (Stream.Token.csi none ps 0x62).Ok) :
    (feed v .ground (Stream.Token.csi none ps 0x62).bytes).visible =
        repSeen v.repeats (Ref.count (ps.headD 0)) (v.colCount * v.rowCount) ∧
      (feed v .ground (Stream.Token.csi none ps 0x62).bytes).replies = [] ∧
      (feed v .ground (Stream.Token.csi none ps 0x62).bytes).marks = [] := by
  obtain ⟨hg, hu⟩ := Conform.boundary hb
  obtain ⟨-, hlen, hle, -, -⟩ := ht
  have hbody : Body (Ref.params ps) := body_marker_params none (by simp) ps
  have hcap : [0x5B, ESC].length + (Ref.params ps).length ≤ csiCap := by
    have := params_length_le ps hle
    simp only [List.length_cons, List.length_nil, csiCap]
    omega
  obtain ⟨k1, k2, k3⟩ := csi_last v (Ref.params ps) 0x62 hbody hcap
  obtain ⟨s, hs, hi, hig, htk, harg⟩ := rep_open hg hu ps hlen hle
  have hutf (c : Char) : utf8s [textChar c] = String.utf8EncodeChar (Render.scrub c) := by
    rw [utf8s_cons, textChar_eq_scrub, safeChar_scrub, utf8_eq_utf8EncodeChar,
      show utf8s [] = [] from rfl, List.append_nil]
  have hcsi (n : Nat) : csiNum n 0x62 = Ref.csi [n] 0x62 := by
    show csiB ++ digits n ++ [0x62] = [0x1B, 0x5B] ++ Ref.dec n ++ [0x62]
    rw [Conform.dec_eq_digits]
    rfl
  have hrel :
    repRelease (v.feed ([ESC, 0x5B] ++ Ref.params ps)) 0x62 =
      some (repSeen v.last (Ref.count (ps.headD 0)) (v.colCount * v.rowCount)) := by
    rw [hs]
    unfold repRelease
    dsimp only
    rw [ite_eq_left (by simp [hi, hig, htk]), harg]
    cases v.last with
    | none => rfl
    | some c =>
      dsimp only
      rw [hutf, hcsi]
      rfl
  rw [advance_release _ _ hrel] at k1 k2
  refine ⟨?_, k2, k3⟩
  rw [show (Stream.Token.csi none ps 0x62).bytes = [ESC, 0x5B] ++ Ref.params ps ++ [0x62] from rfl,
    k1]
  dsimp only
  rw [body_controls _ hbody, List.nil_append]
  rfl

/-- **A REP writes the program nothing**, fed from any terminal, whether the terminal acts on it
or not, and completes no mark. -/
theorem rep_heard (v : Vt) (ps : List Nat) (ht : (Stream.Token.csi none ps 0x62).Ok) :
    (feed v .ground (Stream.Token.csi none ps 0x62).bytes).replies = [] ∧
      (feed v .ground (Stream.Token.csi none ps 0x62).bytes).marks = [] := by
  obtain ⟨-, hlen, hle, -, -⟩ := ht
  have hbody : Body (Ref.params ps) := body_marker_params none (by simp) ps
  have hcap : [0x5B, ESC].length + (Ref.params ps).length ≤ csiCap := by
    have := params_length_le ps hle
    simp only [List.length_cons, List.length_nil, csiCap]
    omega
  rw [show (Stream.Token.csi none ps 0x62).bytes = [ESC, 0x5B] ++ Ref.params ps ++ [0x62] from rfl]
  cases hr : repRelease (v.feed ([ESC, 0x5B] ++ Ref.params ps)) 0x62 with
  | some out =>
    obtain ⟨-, k2, k3⟩ := csi_last v (Ref.params ps) 0x62 hbody hcap
    rw [advance_release _ _ hr] at k2
    exact ⟨k2, k3⟩
  | none =>
    obtain ⟨-, c2, c3⟩ := csi_complete v (Ref.params ps) 0x62 hbody hcap (by decide) (by decide) hr
    refine ⟨?_, c3⟩
    rw [c2, (classifyCsi_sent _ _).2]
    exact rep_reply ps _

/-! ## Operating system commands -/

theorem plain_tail {b : UInt8} {r : Bytes} (h : Plain (b :: r)) : Plain r := fun c hc =>
  h c (List.mem_cons_of_mem b hc)

/-- An OSC's plain payload, held within the cap, is withheld for now, and sends nothing. -/
theorem osc_fill (v : Vt) (rev payload : Bytes) (h : Plain payload)
    (fits : rev.length + payload.length ≤ oscCap) :
    (feed v (.osc rev false) payload).scan = .osc (payload.reverse ++ rev) false ∧
      (feed v (.osc rev false) payload).visible = [] ∧
      (feed v (.osc rev false) payload).replies = [] := by
  induction payload generalizing v rev with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨hbel, hesc⟩ := h b List.mem_cons_self
    simp only [List.length_cons] at fits
    have hfit : rev.length < oscCap := by omega
    have hstep : (Scan.osc rev false).step (v.step b) b = { scan := .osc (b :: rev) false } := by
      simp [Scan.step, hbel, hfit, hesc]
    have hrest :=
      ih (v.step b) (b :: rev) (plain_tail h)
        (by
          simp only [List.length_cons]; omega)
    refine ⟨?_, ?_, ?_⟩
    · show (feed (v.step b) ((Scan.osc rev false).step (v.step b) b).scan bs).scan = _
      rw [hstep, hrest.1]
      simp
    · show
        ((Scan.osc rev false).step (v.step b) b).visible ++
            (feed (v.step b) ((Scan.osc rev false).step (v.step b) b).scan bs).visible =
          []
      rw [hstep, hrest.2.1]
      rfl
    · show
        ((Scan.osc rev false).step (v.step b) b).replies ++
            (feed (v.step b) ((Scan.osc rev false).step (v.step b) b).scan bs).replies =
          []
      rw [hstep, hrest.2.2]
      rfl

theorem terminated_append (r term : Bytes) (hr : Plain r)
    (ht : term = [BEL] ∨ term = [ESC, STFinal]) : terminated (r ++ term) = r.isEmpty := by
  cases r with
  | nil => rcases ht with rfl | rfl <;> rfl
  | cons c r =>
    have hc := hr c List.mem_cons_self
    rcases ht with rfl | rfl <;> simp [terminated, hc.1, hc.2]

theorem selectionQuery_append (term : Bytes) (ht : term = [BEL] ∨ term = [ESC, STFinal]) :
    ∀ r : Bytes, Plain r → selectionQuery (r ++ term) = Stream.selectionAsked r
  | [], _ => by rcases ht with rfl | rfl <;> rfl
  | b :: r, h => by
    have ih := selectionQuery_append term ht r (plain_tail h)
    by_cases hb : b = 0x3B
    · subst hb
      cases r with
      | nil => rcases ht with rfl | rfl <;> rfl
      | cons c r =>
        have hterm := terminated_append r term (plain_tail (plain_tail h)) ht
        by_cases hc : c = 0x3F
        · subst hc
          simp [selectionQuery, Stream.selectionAsked, hterm]
        · have hc' : (c == 0x3F) = false := by simp [hc]
          simp [selectionQuery, Stream.selectionAsked, hc']
    · simp [selectionQuery, Stream.selectionAsked, hb, ih]

theorem digitsQuery_append (term : Bytes) (ht : term = [BEL] ∨ term = [ESC, STFinal]) :
    ∀ r : Bytes, Plain r → digitsQuery (r ++ term) = Stream.digitsAsked r
  | [], _ => by rcases ht with rfl | rfl <;> rfl
  | b :: r, h => by
    have ih := digitsQuery_append term ht r (plain_tail h)
    by_cases hb : b = 0x3B
    · subst hb
      cases r with
      | nil => rcases ht with rfl | rfl <;> rfl
      | cons c r =>
        have hterm := terminated_append r term (plain_tail (plain_tail h)) ht
        by_cases hc : c = 0x3F
        · subst hc
          simp [digitsQuery, Stream.digitsAsked, hterm]
        · have hc' : (c == 0x3F) = false := by simp [hc]
          simp [digitsQuery, Stream.digitsAsked, hc']
    · simp [digitsQuery, Stream.digitsAsked, hb, ih]

theorem indexQuery_append (term : Bytes) (ht : term = [BEL] ∨ term = [ESC, STFinal]) :
    ∀ r : Bytes, Plain r → indexQuery (r ++ term) = Stream.indexAsked r
  | [], _ => by rcases ht with rfl | rfl <;> rfl
  | b :: r, h => by
    simp [indexQuery, Stream.indexAsked, digitsQuery_append term ht r (plain_tail h)]

/-- The queries `unansweredOsc` owns with no reply, by their payloads. -/
def unQ : List UInt8 → Bool
  | 0x35 :: 0x32 :: 0x3B :: rest => Stream.selectionAsked rest
  | 0x34 :: 0x3B :: rest => Stream.indexAsked rest
  | 0x35 :: 0x3B :: rest => Stream.indexAsked rest
  | [0x31, d, 0x3B, 0x3F] => 0x33 ≤ d && d ≤ 0x39
  | _ => false

theorem peel {p term rest : Bytes} {x : UInt8} (ht : term = [BEL] ∨ term = [ESC, STFinal])
    (hx1 : x ≠ BEL) (hx2 : x ≠ ESC) (h : p ++ term = x :: rest) :
    ∃ p', p = x :: p' ∧ p' ++ term = rest := by
  cases p with
  | nil =>
    rcases ht with rfl | rfl
    · simp at h; exact absurd h.1.symm hx1
    · simp at h; exact absurd h.1.symm hx2
  | cons a p' =>
    simp at h
    exact ⟨p', by rw [h.1], h.2⟩

theorem unQ_complete (p term : Bytes) (hp : Plain p) (ht : term = [BEL] ∨ term = [ESC, STFinal])
    (h : unQ p = true) : unansweredOsc (p ++ term) = true := by
  unfold unQ at h
  split at h
  · rename_i rest
    simp [unansweredOsc,
      selectionQuery_append term ht rest (plain_tail (plain_tail (plain_tail hp))), h]
  · rename_i rest
    simp [unansweredOsc, indexQuery_append term ht rest (plain_tail (plain_tail hp)), h]
  · rename_i rest
    simp [unansweredOsc, indexQuery_append term ht rest (plain_tail (plain_tail hp)), h]
  · rcases ht with rfl | rfl <;> simp_all [unansweredOsc, terminated]
  · cases h

theorem unQ_sound (p term : Bytes) (hp : Plain p) (ht : term = [BEL] ∨ term = [ESC, STFinal])
    (h : unansweredOsc (p ++ term) = true) : unQ p = true := by
  unfold unansweredOsc at h
  split at h
  · rename_i rest heq
    obtain ⟨p1, rfl, h1⟩ := peel ht (by decide) (by decide) heq
    obtain ⟨p2, rfl, h2⟩ := peel ht (by decide) (by decide) h1
    obtain ⟨p3, rfl, rfl⟩ := peel ht (by decide) (by decide) h2
    rw [selectionQuery_append term ht p3 (plain_tail (plain_tail (plain_tail hp)))] at h
    simpa [unQ] using h
  · rename_i rest heq
    obtain ⟨p1, rfl, h1⟩ := peel ht (by decide) (by decide) heq
    obtain ⟨p2, rfl, rfl⟩ := peel ht (by decide) (by decide) h1
    rw [indexQuery_append term ht p2 (plain_tail (plain_tail hp))] at h
    simpa [unQ] using h
  · rename_i rest heq
    obtain ⟨p1, rfl, h1⟩ := peel ht (by decide) (by decide) heq
    obtain ⟨p2, rfl, rfl⟩ := peel ht (by decide) (by decide) h1
    rw [indexQuery_append term ht p2 (plain_tail (plain_tail hp))] at h
    simpa [unQ] using h
  · rename_i d rest heq
    have hd : (0x33 ≤ d ∧ d ≤ 0x39) ∧ terminated rest = true := by simpa using h
    have hd1 : d ≠ BEL := by
      intro e; rw [e] at hd; exact absurd hd.1.1 (by decide)
    have hd2 : d ≠ ESC := by
      intro e; rw [e] at hd; exact absurd hd.1.1 (by decide)
    obtain ⟨p1, rfl, h1⟩ := peel ht (by decide) (by decide) heq
    obtain ⟨p2, rfl, h2⟩ := peel ht hd1 hd2 h1
    obtain ⟨p3, rfl, h3⟩ := peel ht (by decide) (by decide) h2
    obtain ⟨p4, rfl, rfl⟩ := peel ht (by decide) (by decide) h3
    have ht4 := terminated_append p4 term (plain_tail (plain_tail (plain_tail (plain_tail hp)))) ht
    rw [ht4] at hd
    cases p4 with
    | nil => simp [unQ, hd.1.1, hd.1.2]
    | cons => simp at hd
  · cases h

theorem unanswered_eq (p term : Bytes) :
    unanswered ([ESC, 0x5D] ++ p ++ term) = unansweredOsc (p ++ term) := by simp [unanswered, ESC]

theorem unQ_oscQuery (p : Bytes) (h : unQ p = true) : Stream.oscQuery p = true := by
  unfold unQ at h
  split at h
  · simpa [Stream.oscQuery] using h
  · simpa [Stream.oscQuery] using h
  · simpa [Stream.oscQuery] using h
  · rename_i d
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := UInt8.le_iff_toNat_le.mp h.1
    have h2 := UInt8.le_iff_toNat_le.mp h.2
    simp only [Stream.oscQuery, Bool.and_eq_true, decide_eq_true_eq]
    exact
      ⟨UInt8.le_iff_toNat_le.mpr
          (by
            simp at h1 ⊢; omega),
        UInt8.le_iff_toNat_le.mpr
          (by
            simp at h2 ⊢; omega)⟩
  · cases h

theorem append_term_eq {p q term term' : Bytes} (hp : Plain p) (hq : Plain q)
    (ht : term = [BEL] ∨ term = [ESC, STFinal]) (ht' : term' = [BEL] ∨ term' = [ESC, STFinal])
    (h : p ++ term = q ++ term') : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons c q =>
      exfalso
      have hc := hq c List.mem_cons_self
      rcases ht with rfl | rfl
      · simp at h; exact hc.1 h.1.symm
      · simp at h; exact hc.2 h.1.symm
  | cons a p ih =>
    cases q with
    | nil =>
      exfalso
      have ha := hp a List.mem_cons_self
      rcases ht' with rfl | rfl
      · simp at h; exact ha.1 h.1
      · simp at h; exact ha.2 h.1
    | cons c q =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [ih (plain_tail hp) (plain_tail hq) h]

/-- A whole OSC with a plain payload, ended by BEL or ST, is withheld when its payload is a query
the terminal owns, and answered as `Stream.oscReply` says. -/
theorem classifyOsc_sent (p term : Bytes) (hp : Plain p)
    (ht : term = [BEL] ∨ term = [ESC, STFinal]) :
    (complete (classifyOsc ([ESC, 0x5D] ++ p ++ term)) ([ESC, 0x5D] ++ p ++ term)).visible =
        (if Stream.oscQuery p then [] else [ESC, 0x5D] ++ p ++ term) ∧
      (complete (classifyOsc ([ESC, 0x5D] ++ p ++ term)) ([ESC, 0x5D] ++ p ++ term)).replies =
        Stream.oscReply p := by
  by_cases e10 : p = [0x31, 0x30, 0x3B, 0x3F]
  · subst e10
    rcases ht with rfl | rfl <;> decide
  by_cases e11 : p = [0x31, 0x31, 0x3B, 0x3F]
  · subst e11
    rcases ht with rfl | rfl <;> decide
  by_cases e12 : p = [0x31, 0x32, 0x3B, 0x3F]
  · subst e12
    rcases ht with rfl | rfl <;> decide
  have hreply : Stream.oscReply p = [] := by simp [Stream.oscReply, e10, e11, e12]
  rw [hreply]
  have row :
    ∀ q : Bytes,
      Plain q → p ≠ q → p ++ term = q ++ [BEL] ∨ p ++ term = q ++ [ESC, STFinal] → False := by
    intro q hq hne e
    rcases e with e | e
    · exact hne (append_term_eq hp hq ht (.inl rfl) e)
    · exact hne (append_term_eq hp hq ht (.inr rfl) e)
  unfold classifyOsc
  split
  · rename_i hA
    exfalso
    simp only [Bool.or_eq_true, beq_iff_eq] at hA
    exact
      row [0x31, 0x30, 0x3B, 0x3F]
        (by
          unfold Plain; decide)
        e10 (by simpa [ESC] using hA)
  split
  · rename_i hA
    exfalso
    simp only [Bool.or_eq_true, beq_iff_eq] at hA
    exact
      row [0x31, 0x31, 0x3B, 0x3F]
        (by
          unfold Plain; decide)
        e11 (by simpa [ESC] using hA)
  split
  · rename_i hA
    exfalso
    simp only [Bool.or_eq_true, beq_iff_eq] at hA
    exact
      row [0x31, 0x32, 0x3B, 0x3F]
        (by
          unfold Plain; decide)
        e12 (by simpa [ESC] using hA)
  rename_i h10 h11 h12
  rw [unanswered_eq]
  cases hq : Stream.oscQuery p with
  | true =>
    have hun : unQ p = true := by
      unfold Stream.oscQuery at hq
      split at hq
      · simpa [unQ] using hq
      · simpa [unQ] using hq
      · simpa [unQ] using hq
      · rename_i d
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        have h1 := UInt8.le_iff_toNat_le.mp hq.1
        by_cases hd : (0x33 : UInt8) ≤ d
        · simp [unQ, hd, hq.2]
        · exfalso
          have h3 : ¬(0x33 : UInt8).toNat ≤ d.toNat := fun e => hd (UInt8.le_iff_toNat_le.mpr e)
          have : d = 0x30 ∨ d = 0x31 ∨ d = 0x32 := by
            simp at h1 h3
            have : d.toNat = 0x30 ∨ d.toNat = 0x31 ∨ d.toNat = 0x32 := by omega
            rcases this with e | e | e
            · exact .inl (UInt8.toNat_inj.mp (by simp [e]))
            · exact .inr (.inl (UInt8.toNat_inj.mp (by simp [e])))
            · exact .inr (.inr (UInt8.toNat_inj.mp (by simp [e])))
          rcases this with rfl | rfl | rfl
          · exact e10 rfl
          · exact e11 rfl
          · exact e12 rfl
      · cases hq
    rw [unQ_complete p term hp ht hun]
    exact ⟨rfl, rfl⟩
  | false =>
    have hu' : unansweredOsc (p ++ term) = false := by
      cases h : unansweredOsc (p ++ term)
      · rfl
      · have := unQ_oscQuery p (unQ_sound p term hp ht h)
        rw [hq] at this
        cases this
    rw [hu']
    exact ⟨rfl, rfl⟩

theorem osc_sent (v : Vt) (pl : Bytes) (st : Bool) (ht : (Stream.Token.osc pl st).Ok) :
    (feed v .ground (Stream.Token.osc pl st).bytes).visible =
        (if (Stream.Token.osc pl st).owned then [] else (Stream.Token.osc pl st).bytes) ∧
      (feed v .ground (Stream.Token.osc pl st).bytes).replies =
        (Stream.Token.osc pl st).reply versionNumber
          (seen (v.feed (Stream.Token.osc pl st).bytes)) ∧
      (feed v .ground (Stream.Token.osc pl st).bytes).marks =
        (Stream.Token.osc pl st).mark.toList := by
  obtain ⟨hp, hcap⟩ := ht
  have hplain : Plain pl := hp
  have hterm :
    (if st = true then [ESC, STFinal] else [BEL]) = [BEL] ∨
      (if st = true then [ESC, STFinal] else [BEL]) = [ESC, STFinal] := by
    cases st <;> simp
  rw [show
      (Stream.Token.osc pl st).bytes =
        [ESC, 0x5D] ++ pl ++ (if st = true then [ESC, STFinal] else [BEL])
      from rfl]
  have hmarks := feed_osc_mark v pl hplain hcap (if st = true then [ESC, STFinal] else [BEL]) hterm
  obtain ⟨a1, a2, -, -⟩ :=
    sent_append v .ground ([ESC, 0x5D] ++ pl) (if st = true then [ESC, STFinal] else [BEL])
  obtain ⟨b1, b2, -, b4⟩ := sent_append v .ground [ESC, 0x5D] pl
  have o :
    (feed v .ground [ESC, 0x5D]).scan = .osc [0x5D, ESC] false ∧
      (feed v .ground [ESC, 0x5D]).visible = [] ∧ (feed v .ground [ESC, 0x5D]).replies = [] := by
    simp [feed, advance_of_ne, Scan.step, ESC]
  rw [o.1] at b1 b2 b4
  obtain ⟨c1, c2, c3⟩ :=
    osc_fill (feed v .ground [ESC, 0x5D]).vt [0x5D, ESC] pl hplain
      (by
        simp [oscCap] at hcap ⊢; omega)
  rw [b4, c1] at a1 a2
  rw [b1, o.2.1, c2] at a1
  rw [b2, o.2.2, c3] at a2
  generalize (feed v .ground ([ESC, 0x5D] ++ pl)).vt = u at a1 a2
  have hfit : pl.length + 2 < oscCap := by
    simp [oscCap] at hcap ⊢; omega
  have key :
    (feed u (.osc (pl.reverse ++ [0x5D, ESC]) false)
            (if st = true then [ESC, STFinal] else [BEL])).visible =
        (complete (classifyOsc ([ESC, 0x5D] ++ pl ++ (if st = true then [ESC, STFinal] else [BEL])))
            ([ESC, 0x5D] ++ pl ++ (if st = true then [ESC, STFinal] else [BEL]))).visible ∧
      (feed u (.osc (pl.reverse ++ [0x5D, ESC]) false)
            (if st = true then [ESC, STFinal] else [BEL])).replies =
        (complete (classifyOsc ([ESC, 0x5D] ++ pl ++ (if st = true then [ESC, STFinal] else [BEL])))
            ([ESC, 0x5D] ++ pl ++ (if st = true then [ESC, STFinal] else [BEL]))).replies := by
    cases st
    · simp [feed, advance_of_ne, Scan.step, ESC, BEL]
    · simp [feed, advance_of_ne, Scan.step, ESC, BEL, STFinal, hfit]
  obtain ⟨s1, s2⟩ := classifyOsc_sent pl _ hplain hterm
  refine ⟨?_, ?_, ?_⟩
  · rw [a1, key.1, s1]
    rfl
  · rw [a2, key.2, s2]
    rfl
  · rw [hmarks]
    rfl

/-! ## Strings -/

theorem noEsc_free : ∀ bs : Bytes, (∀ b ∈ bs, b ≠ ESC) → StFree false bs ∧ escAfter false bs = false
  | [], _ => ⟨trivial, rfl⟩
  | b :: bs, h => by
    have hb : (b == ESC) = false := by simpa using h b List.mem_cons_self
    obtain ⟨f1, f2⟩ := noEsc_free bs (fun c hc => h c (List.mem_cons_of_mem b hc))
    refine ⟨⟨by simp, ?_⟩, ?_⟩
    · rw [hb]; exact f1
    · simp only [escAfter, hb]; exact f2

/-- A passthrough string body completes no mark. -/
theorem strPass_free_marks (v : Vt) (escSeen : Bool) (body : Bytes) (h : StFree escSeen body) :
    (feed v (.strPass escSeen) body).marks = [] := by
  induction body generalizing v escSeen with
  | nil => rfl
  | cons b bs ih =>
    simp only [StFree] at h
    obtain ⟨ht, hrest⟩ := h
    rw [marks_feed_cons]
    simp [Scan.mark, Scan.step, ht, ih (v.step b) (b == ESC) hrest]

/-- A passthrough string body and its ST complete no mark. -/
theorem strPass_st_marks (v : Vt) (escSeen : Bool) (body : Bytes) (h : StFree escSeen body) :
    (feed v (.strPass escSeen) (body ++ [ESC, STFinal])).marks = [] := by
  have hf := feed_strPass_free v escSeen body h
  simp only at hf
  rw [feed_append_marks, strPass_free_marks v escSeen body h, hf.1]
  simp [feed, advance_of_ne, Scan.step, Scan.mark, ESC, STFinal]

/-- A string's data and ST, from a passthrough state, are released as they are. -/
theorem pass_rest (v : Vt) (d : Bytes) (hd : ∀ b ∈ d, b ≠ ESC) :
    (feed v (.strPass false) (d ++ [ESC, STFinal])).visible = d ++ [ESC, STFinal] ∧
      (feed v (.strPass false) (d ++ [ESC, STFinal])).replies = [] ∧
      (feed v (.strPass false) (d ++ [ESC, STFinal])).marks = [] := by
  have := feed_strPass_st v false d (noEsc_free d hd).1
  simp only at this
  exact ⟨this.2.1, this.2.2, strPass_st_marks v false d (noEsc_free d hd).1⟩

/-- A DCS request's payload, held within the cap, is withheld for now; past it, the request is
released as it is, and passes through. Neither sends a reply or completes a mark. -/
theorem dcs_fill (k : UInt8) :
    ∀ (payload : Bytes) (v : Vt) (rev : Bytes),
      (∀ b ∈ payload, b ≠ ESC) →
        rev.length + 4 ≤ dcsCap →
        (rev.length + payload.length + 4 ≤ dcsCap →
            (feed v (.dcs k rev false) payload).scan = .dcs k (payload.reverse ++ rev) false ∧
              (feed v (.dcs k rev false) payload).visible = []) ∧
          (¬rev.length + payload.length + 4 ≤ dcsCap →
            (feed v (.dcs k rev false) payload).scan = .strPass false ∧
              (feed v (.dcs k rev false) payload).visible =
                [ESC, 0x50, k, 0x71] ++ rev.reverse ++ payload) ∧
          (feed v (.dcs k rev false) payload).replies = [] ∧
          (feed v (.dcs k rev false) payload).marks = []
  | [], v, rev, _, hrev =>
    ⟨fun _ => ⟨by simp [feed], rfl⟩, fun h => absurd (by simpa using hrev) h, rfl, rfl⟩
  | b :: bs, v, rev, h, hrev => by
    have hb : b ≠ ESC := h b List.mem_cons_self
    have hbs : ∀ c ∈ bs, c ≠ ESC := fun c hc => h c (List.mem_cons_of_mem b hc)
    by_cases hfit : (b :: rev).length + 4 ≤ dcsCap
    · have hstep :
        (Scan.dcs k rev false).step (v.step b) b = { scan := .dcs k (b :: rev) false } := by
        simp only [List.length_cons] at hfit
        simp [Scan.step, hb, hfit]
      obtain ⟨r1, r2, r3, r4⟩ := dcs_fill k bs (v.step b) (b :: rev) hbs hfit
      refine ⟨fun hc => ?_, fun hc => ?_, ?_, ?_⟩
      · have :=
          r1
            (by
              simp only [List.length_cons] at hc ⊢; omega)
        refine ⟨?_, ?_⟩
        · show (feed (v.step b) ((Scan.dcs k rev false).step (v.step b) b).scan bs).scan = _
          rw [hstep, this.1]
          simp
        · show
            ((Scan.dcs k rev false).step (v.step b) b).visible ++
                (feed (v.step b) ((Scan.dcs k rev false).step (v.step b) b).scan bs).visible =
              []
          rw [hstep, this.2]
          rfl
      · have :=
          r2
            (by
              simp only [List.length_cons] at hc ⊢; omega)
        refine ⟨?_, ?_⟩
        · show (feed (v.step b) ((Scan.dcs k rev false).step (v.step b) b).scan bs).scan = _
          rw [hstep, this.1]
        · show
            ((Scan.dcs k rev false).step (v.step b) b).visible ++
                (feed (v.step b) ((Scan.dcs k rev false).step (v.step b) b).scan bs).visible =
              _
          rw [hstep, this.2]
          simp
      · show
          ((Scan.dcs k rev false).step (v.step b) b).replies ++
              (feed (v.step b) ((Scan.dcs k rev false).step (v.step b) b).scan bs).replies =
            []
        rw [hstep, r3]
        rfl
      · rw [marks_feed_cons, hstep]
        exact r4
    · have hstep :
        (Scan.dcs k rev false).step (v.step b) b =
          { scan := .strPass false, visible := [ESC, 0x50, k, 0x71] ++ rev.reverse ++ [b] } := by
        simp only [List.length_cons] at hfit
        simp [Scan.step, hb, hfit, Scan.pending]
      obtain ⟨f1, f2⟩ := noEsc_free bs hbs
      have hp := feed_strPass_free (v.step b) false bs f1
      refine
        ⟨fun hc =>
          absurd
            (by
              simp only [List.length_cons] at hc ⊢; omega)
            hfit,
          fun _ => ?_, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · show (feed (v.step b) ((Scan.dcs k rev false).step (v.step b) b).scan bs).scan = _
          rw [hstep, hp.1, f2]
        · show
            ((Scan.dcs k rev false).step (v.step b) b).visible ++
                (feed (v.step b) ((Scan.dcs k rev false).step (v.step b) b).scan bs).visible =
              _
          rw [hstep, hp.2.1]
          simp
      · show
          ((Scan.dcs k rev false).step (v.step b) b).replies ++
              (feed (v.step b) ((Scan.dcs k rev false).step (v.step b) b).scan bs).replies =
            []
        rw [hstep, hp.2.2]
        rfl
      · rw [marks_feed_cons, hstep]
        exact strPass_free_marks _ _ _ f1

/-- `ESC P`, `+` or `$`, `q`, a payload and ST: an XTGETTCAP or DECRQSS request, withheld and
answered when the request held before its final byte fits `dcsCap`, and otherwise released as it
is, unanswered. It completes no mark. -/
theorem dcs_request (v : Vt) (k : UInt8) (hk : k = 0x2B ∨ k = 0x24) (payload : Bytes)
    (hp : ∀ b ∈ payload, b ≠ ESC) :
    (feed v .ground ([ESC, 0x50, k, 0x71] ++ payload ++ [ESC, STFinal])).visible =
        (if payload.length + 5 ≤ dcsCap then []
        else [ESC, 0x50, k, 0x71] ++ payload ++ [ESC, STFinal]) ∧
      (feed v .ground ([ESC, 0x50, k, 0x71] ++ payload ++ [ESC, STFinal])).replies =
        (if payload.length + 5 ≤ dcsCap then Stream.dcsReply k payload else []) ∧
      (feed v .ground ([ESC, 0x50, k, 0x71] ++ payload ++ [ESC, STFinal])).marks = [] := by
  have hk1 : k ≠ ESC := by rcases hk with rfl | rfl <;> decide
  obtain ⟨a1, a2, a3, -⟩ := sent_append v .ground ([ESC, 0x50, k, 0x71] ++ payload) [ESC, STFinal]
  obtain ⟨b1, b2, b3, b4⟩ := sent_append v .ground [ESC, 0x50, k, 0x71] payload
  have o :
    (feed v .ground [ESC, 0x50, k, 0x71]).scan = .dcs k [] false ∧
      (feed v .ground [ESC, 0x50, k, 0x71]).visible = [] ∧
      (feed v .ground [ESC, 0x50, k, 0x71]).replies = [] ∧
      (feed v .ground [ESC, 0x50, k, 0x71]).marks = [] := by
    rcases hk with rfl | rfl <;> simp [feed, advance_of_ne, Scan.step, Scan.mark, ESC]
  rw [o.1] at b1 b2 b3 b4
  have fill := dcs_fill k payload (feed v .ground [ESC, 0x50, k, 0x71]).vt [] hp (by simp [dcsCap])
  rw [a1, a2, a3, b1, b2, b3, b4, o.2.1, o.2.2.1, o.2.2.2, fill.2.2.1, fill.2.2.2]
  generalize (feed v .ground ([ESC, 0x50, k, 0x71] ++ payload)).vt = u
  by_cases h4 : payload.length + 4 ≤ dcsCap
  · obtain ⟨c1, c2⟩ := fill.1 (by simpa using h4)
    rw [c1, c2]
    by_cases h5 : payload.length + 5 ≤ dcsCap
    · simp only [h5, ↓reduceIte]
      have hcb : capByte = Stream.capByte := rfl
      rcases hk with rfl | rfl <;>
        simp [feed, advance_of_ne, Scan.step, Scan.mark, h5, complete, xtgetcapReply, decrqssReply,
          Stream.dcsReply, hcb, ESC, STFinal]
    · simp only [h5, ↓reduceIte]
      rcases hk with rfl | rfl <;>
        simp [feed, advance_of_ne, Scan.step, Scan.mark, h5, Scan.pending]
  · obtain ⟨c1, c2⟩ := fill.2.1 (by simpa using h4)
    rw [c1, c2]
    have h5 : ¬payload.length + 5 ≤ dcsCap := by omega
    simp only [h5, ↓reduceIte]
    simp [feed, advance_of_ne, Scan.step, Scan.mark]

theorem str_sent (v : Vt) (i : UInt8) (d : Bytes) (ht : (Stream.Token.str i d).Ok) :
    (feed v .ground (Stream.Token.str i d).bytes).visible =
        (if (Stream.Token.str i d).owned then [] else (Stream.Token.str i d).bytes) ∧
      (feed v .ground (Stream.Token.str i d).bytes).replies =
        (Stream.Token.str i d).reply versionNumber (seen (v.feed (Stream.Token.str i d).bytes)) ∧
      (feed v .ground (Stream.Token.str i d).bytes).marks = (Stream.Token.str i d).mark.toList := by
  obtain ⟨hi, hd⟩ := ht
  rw [show (Stream.Token.str i d).bytes = [ESC, i] ++ d ++ [ESC, STFinal] from rfl]
  have pass :
    ∀ (pre : Bytes) (rest : Bytes),
      (∀ b ∈ rest, b ≠ ESC) →
        (feed v .ground pre).scan = .strPass false →
        (feed v .ground pre).visible = pre →
        (feed v .ground pre).replies = [] →
        (feed v .ground pre).marks = [] →
        (feed v .ground (pre ++ rest ++ [ESC, STFinal])).visible = pre ++ rest ++ [ESC, STFinal] ∧
          (feed v .ground (pre ++ rest ++ [ESC, STFinal])).replies = [] ∧
          (feed v .ground (pre ++ rest ++ [ESC, STFinal])).marks = [] := by
    intro pre rest hr hs hv hrep hm
    obtain ⟨a1, a2, a3, -⟩ := sent_append v .ground pre (rest ++ [ESC, STFinal])
    obtain ⟨p1, p2, p3⟩ := pass_rest (feed v .ground pre).vt rest hr
    rw [List.append_assoc, a1, a2, a3, hs, hv, hrep, hm, p1, p2, p3]
    simp
  have strs :
    ∀ j : UInt8,
      (j = 0x58 ∨ j = 0x5E ∨ j = 0x5F) →
        (feed v .ground ([ESC, j] ++ d ++ [ESC, STFinal])).visible =
            [ESC, j] ++ d ++ [ESC, STFinal] ∧
          (feed v .ground ([ESC, j] ++ d ++ [ESC, STFinal])).replies = [] ∧
          (feed v .ground ([ESC, j] ++ d ++ [ESC, STFinal])).marks = [] := by
    intro j hj
    have hpre :
      (feed v .ground [ESC, j]).scan = .strPass false ∧
        (feed v .ground [ESC, j]).visible = [ESC, j] ∧
        (feed v .ground [ESC, j]).replies = [] ∧ (feed v .ground [ESC, j]).marks = [] := by
      rcases hj with rfl | rfl | rfl <;> simp [feed, advance_of_ne, Scan.step, Scan.mark, ESC]
    exact pass [ESC, j] d hd hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2
  rcases hi with rfl | rfl | rfl | rfl
  · -- DCS
    cases d with
    | nil =>
      simp [feed, advance_of_ne, Scan.step, Scan.mark, Stream.Token.owned, Stream.Token.reply,
        Stream.Token.mark, ESC]
    | cons k d' =>
      have hk : k ≠ ESC := hd k List.mem_cons_self
      have hd' : ∀ b ∈ d', b ≠ ESC := fun b hb => hd b (List.mem_cons_of_mem k hb)
      by_cases hkind : k = 0x2B ∨ k = 0x24
      · cases d' with
        | nil =>
          rcases hkind with rfl | rfl <;>
            simp [feed, advance_of_ne, Scan.step, Scan.mark, Stream.Token.owned, Stream.Token.reply,
              Stream.Token.mark, ESC]
        | cons c d'' =>
          have hc : c ≠ ESC := hd' c List.mem_cons_self
          have hd'' : ∀ b ∈ d'', b ≠ ESC := fun b hb => hd' b (List.mem_cons_of_mem c hb)
          by_cases hq : c = 0x71
          · subst hq
            have hown :
              (Stream.Token.str 0x50 (k :: 0x71 :: d'')).owned =
                decide (d''.length + 5 ≤ dcsCap) := by
              rcases hkind with rfl | rfl <;> simp [Stream.Token.owned]
            have hrep :
              (Stream.Token.str 0x50 (k :: 0x71 :: d'')).reply versionNumber
                  (seen (v.feed ([ESC, 0x50] ++ k :: 0x71 :: d'' ++ [ESC, STFinal]))) =
                if d''.length + 5 ≤ dcsCap then Stream.dcsReply k d'' else [] := by
              rcases hkind with rfl | rfl <;> simp [Stream.Token.reply]
            rw [hown, hrep]
            have := dcs_request v k hkind d'' hd''
            simp only [List.cons_append, List.nil_append] at this ⊢
            rw [this.1, this.2.1, this.2.2]
            refine ⟨?_, rfl, rfl⟩
            by_cases h5 : d''.length + 5 ≤ dcsCap <;> simp [h5]
          · have hown : (Stream.Token.str 0x50 (k :: c :: d'')).owned = false := by
              simp [Stream.Token.owned, hq]
            have hrep :
              (Stream.Token.str 0x50 (k :: c :: d'')).reply versionNumber
                  (seen (v.feed ([ESC, 0x50] ++ k :: c :: d'' ++ [ESC, STFinal]))) =
                [] := by
              simp [Stream.Token.reply, hq]
            rw [hown, hrep]
            have hpre :
              (feed v .ground [ESC, 0x50, k, c]).scan = .strPass false ∧
                (feed v .ground [ESC, 0x50, k, c]).visible = [ESC, 0x50, k, c] ∧
                (feed v .ground [ESC, 0x50, k, c]).replies = [] ∧
                (feed v .ground [ESC, 0x50, k, c]).marks = [] := by
              rcases hkind with rfl | rfl <;>
                simp [feed, advance_of_ne, Scan.step, Scan.mark, ESC, hq, hc]
            have := pass [ESC, 0x50, k, c] d'' hd'' hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2
            simp only [List.cons_append, List.nil_append] at this ⊢
            exact ⟨by simpa using this.1, this.2.1, this.2.2⟩
      · have hown : (Stream.Token.str 0x50 (k :: d')).owned = false := by
          cases d' with
          | nil => rfl
          | cons c d'' =>
            simp only [not_or] at hkind
            by_cases hq : c = 0x71
            · subst hq; simp [Stream.Token.owned, hkind.1, hkind.2]
            · simp [Stream.Token.owned, hq]
        have hrep :
          (Stream.Token.str 0x50 (k :: d')).reply versionNumber
              (seen (v.feed ([ESC, 0x50] ++ k :: d' ++ [ESC, STFinal]))) =
            [] := by
          cases d' with
          | nil => rfl
          | cons c d'' =>
            simp only [not_or] at hkind
            by_cases hq : c = 0x71
            · subst hq; simp [Stream.Token.reply, hkind.1, hkind.2]
            · simp [Stream.Token.reply, hq]
        rw [hown, hrep]
        simp only [not_or] at hkind
        have hpre :
          (feed v .ground [ESC, 0x50, k]).scan = .strPass false ∧
            (feed v .ground [ESC, 0x50, k]).visible = [ESC, 0x50, k] ∧
            (feed v .ground [ESC, 0x50, k]).replies = [] ∧
            (feed v .ground [ESC, 0x50, k]).marks = [] := by
          simp [feed, advance_of_ne, Scan.step, Scan.mark, ESC, hkind.1, hkind.2, hk]
        have := pass [ESC, 0x50, k] d' hd' hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2
        simp only [List.cons_append, List.nil_append] at this ⊢
        exact ⟨by simpa using this.1, this.2.1, this.2.2⟩
  · obtain ⟨e1, e2, e3⟩ := strs 0x58 (.inl rfl)
    exact
      ⟨by
        rw [e1]; rfl, by
        rw [e2]; rfl, by
        rw [e3]; rfl⟩
  · obtain ⟨e1, e2, e3⟩ := strs 0x5E (.inr (.inl rfl))
    exact
      ⟨by
        rw [e1]; rfl, by
        rw [e2]; rfl, by
        rw [e3]; rfl⟩
  · obtain ⟨e1, e2, e3⟩ := strs 0x5F (.inr (.inr rfl))
    exact
      ⟨by
        rw [e1]; rfl, by
        rw [e2]; rfl, by
        rw [e3]; rfl⟩

/-! ## Characters, controls and escape sequences -/

theorem text_sent (v : Vt) (c : Char) (ht : (Stream.Token.text c).Ok) :
    (feed v .ground (Stream.Token.text c).bytes).visible = (Stream.Token.text c).bytes ∧
      (feed v .ground (Stream.Token.text c).bytes).replies = [] ∧
      (feed v .ground (Stream.Token.text c).bytes).marks = [] := by
  obtain ⟨h1, h2⟩ := ht
  have hb' : (UInt8.ofNat c.toNat).toNat = c.toNat := by
    simp [UInt8.toNat_ofNat']; omega
  have hne : UInt8.ofNat c.toNat ≠ ESC := by
    intro h; have := congrArg UInt8.toNat h; rw [hb'] at this; simp [ESC] at this; omega
  simp [feed, advance_of_ne, Scan.step, Scan.mark, hne, Stream.Token.bytes]

theorem control_sent (v : Vt) (b : UInt8) (ht : (Stream.Token.control b).Ok) :
    (feed v .ground (Stream.Token.control b).bytes).visible = (Stream.Token.control b).bytes ∧
      (feed v .ground (Stream.Token.control b).bytes).replies = [] ∧
      (feed v .ground (Stream.Token.control b).bytes).marks = [] := by
  obtain ⟨_, h2⟩ := ht
  simp [feed, advance_of_ne, Scan.step, Scan.mark, h2, Stream.Token.bytes, ESC]

theorem esc_sent (v : Vt) (f : UInt8) (ht : (Stream.Token.esc f).Ok) :
    (feed v .ground (Stream.Token.esc f).bytes).visible = (Stream.Token.esc f).bytes ∧
      (feed v .ground (Stream.Token.esc f).bytes).replies = [] ∧
      (feed v .ground (Stream.Token.esc f).bytes).marks = [] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ht
  have hf : f ≠ ESC := by
    have := UInt8.le_iff_toNat_le.mp h1
    intro h; rw [h] at this; simp [ESC] at this
  simp [feed, advance_of_ne, Scan.step, Scan.mark, Stream.Token.bytes, ESC, hf, h3, h4, h5, h6, h7,
    h8]

/-! ## A stream -/

/-- What the clients see of a token that is neither a character nor REP, as `Stream.visible`
says. -/
theorem visible_other (v : Vt) (last : Option Char) (t : Stream.Token) (ts : List Stream.Token)
    (h1 : ∀ c, t = .text c → False) (h2 : ∀ ps, t = .csi none ps 0x62 → False) :
    Stream.visible Vt.feed Vt.colCount Vt.rowCount v last (t :: ts) =
      (if t.owned then [] else t.bytes) ++
        Stream.visible Vt.feed Vt.colCount Vt.rowCount (v.feed t.bytes) none ts :=
  Stream.visible.eq_5 _ _ _ _ _ _ _ h1 h2

/-- **What the clients see of one token**, fed between sequences, is what `Stream.visible` says
of it, before what they see of the tokens after it. -/
theorem token_visible {v : Vt} (hb : v.atBoundary = true) (t : Stream.Token) (ht : t.Ok)
    (ts : List Stream.Token) :
    (feed v .ground t.bytes).visible ++
        Stream.visible Vt.feed Vt.colCount Vt.rowCount (v.feed t.bytes) (Conform.lastOf t) ts =
      Stream.visible Vt.feed Vt.colCount Vt.rowCount v v.repeats (t :: ts) := by
  cases t with
  | text c =>
    rw [(text_sent v c ht).1, Stream.visible.eq_2]
    rfl
  | control b =>
    rw [(control_sent v b ht).1]
    rw [visible_other v v.repeats (.control b) ts (fun _ h => nomatch h) (fun _ h => nomatch h)]
    rfl
  | csi m ps f =>
    by_cases hrep : m = none ∧ f = 0x62
    · obtain ⟨rfl, rfl⟩ := hrep
      rw [(rep_sent hb ps ht).1, visible_rep]
      rfl
    · rw [(csi_sent v m ps f ht hrep).1,
        visible_other v v.repeats (.csi m ps f) ts (fun _ h => nomatch h) fun _ h =>
          hrep ⟨(Stream.Token.csi.inj h).1, (Stream.Token.csi.inj h).2.2⟩]
      rfl
  | osc pl st =>
    rw [(osc_sent v pl st ht).1]
    rw [visible_other v v.repeats (.osc pl st) ts (fun _ h => nomatch h) (fun _ h => nomatch h)]
    rfl
  | str i d =>
    rw [(str_sent v i d ht).1]
    rw [visible_other v v.repeats (.str i d) ts (fun _ h => nomatch h) (fun _ h => nomatch h)]
    rfl
  | esc f =>
    rw [(esc_sent v f ht).1]
    rw [visible_other v v.repeats (.esc f) ts (fun _ h => nomatch h) (fun _ h => nomatch h)]
    rfl

/-- **What one token writes the program and the marks it completes**, fed from any terminal: its
reply, from the terminal after it, and the mark it is. -/
theorem token_sent (v : Vt) (t : Stream.Token) (ht : t.Ok) :
    (feed v .ground t.bytes).replies = t.reply versionNumber (seen (v.feed t.bytes)) ∧
      (feed v .ground t.bytes).marks = t.mark.toList := by
  cases t with
  | text c =>
    obtain ⟨-, e2, e3⟩ := text_sent v c ht
    exact
      ⟨by
        rw [e2]; rfl, by
        rw [e3]; rfl⟩
  | control b =>
    obtain ⟨-, e2, e3⟩ := control_sent v b ht
    exact
      ⟨by
        rw [e2]; rfl, by
        rw [e3]; rfl⟩
  | csi m ps f =>
    by_cases hrep : m = none ∧ f = 0x62
    · obtain ⟨rfl, rfl⟩ := hrep
      obtain ⟨e2, e3⟩ := rep_heard v ps ht
      exact
        ⟨by rw [e2, rep_reply], by
          rw [e3]; rfl⟩
    · exact (csi_sent v m ps f ht hrep).2
  | osc pl st => exact (osc_sent v pl st ht).2
  | str i d => exact (str_sent v i d ht).2
  | esc f =>
    obtain ⟨-, e2, e3⟩ := esc_sent v f ht
    exact
      ⟨by
        rw [e2]; rfl, by
        rw [e3]; rfl⟩

/-- **What the clients see of a stream fed between sequences** is what `Stream.visible` says. -/
theorem stream_shown (v : Vt) (ts : List Stream.Token) (hb : v.atBoundary = true)
    (ok : ∀ t ∈ ts, t.Ok) :
    (feed v .ground (ts.flatMap Stream.Token.bytes)).visible =
      Stream.visible Vt.feed Vt.colCount Vt.rowCount v v.repeats ts := by
  induction ts generalizing v with
  | nil => rfl
  | cons t ts ih =>
    have okt := ok t (by simp)
    obtain ⟨a1, -, -, -⟩ := sent_append v .ground t.bytes (ts.flatMap Stream.Token.bytes)
    have hl : (v.feed t.bytes).repeats = Conform.lastOf t := Conform.token_last hb t okt
    rw [List.flatMap_cons, a1, (token_heard v t okt).1, feed_vt,
      ih (v.feed t.bytes) (Conform.token_title hb t okt).2 fun t' ht' => ok t' (by simp [ht']), hl]
    exact token_visible hb t okt ts

/-- What the clients see of a token that is no REP, fed from any terminal: its bytes, unless the
terminal owns it. -/
theorem token_shown (v : Vt) (t : Stream.Token) (ht : t.Ok) (h : ∀ ps, t ≠ .csi none ps 0x62) :
    (feed v .ground t.bytes).visible = if t.owned then [] else t.bytes := by
  cases t with
  | text c =>
    rw [(text_sent v c ht).1]
    rfl
  | control b =>
    rw [(control_sent v b ht).1]
    rfl
  | csi m ps f =>
    refine (csi_sent v m ps f ht ?_).1
    rintro ⟨rfl, rfl⟩
    exact h ps rfl
  | osc pl st => exact (osc_sent v pl st ht).1
  | str i d => exact (str_sent v i d ht).1
  | esc f =>
    rw [(esc_sent v f ht).1]
    rfl

/-- What the clients see of a token that is no REP, as `Stream.visible` says, whatever the
terminal holds for REP. -/
theorem visible_free (v : Vt) (last : Option Char) (t : Stream.Token) (ts : List Stream.Token)
    (h : ∀ ps, t ≠ .csi none ps 0x62) :
    Stream.visible Vt.feed Vt.colCount Vt.rowCount v last (t :: ts) =
      (if t.owned then [] else t.bytes) ++
        Stream.visible Vt.feed Vt.colCount Vt.rowCount (v.feed t.bytes) (Conform.lastOf t) ts := by
  cases t with
  | text c =>
    rw [Stream.visible.eq_2]
    rfl
  | csi m ps f => exact visible_other v last _ ts (fun _ h' => nomatch h') fun ps' h' => h ps' h'
  | control b => exact visible_other v last _ ts (fun _ h' => nomatch h') fun _ h' => nomatch h'
  | osc pl st => exact visible_other v last _ ts (fun _ h' => nomatch h') fun _ h' => nomatch h'
  | str i d => exact visible_other v last _ ts (fun _ h' => nomatch h') fun _ h' => nomatch h'
  | esc f => exact visible_other v last _ ts (fun _ h' => nomatch h') fun _ h' => nomatch h'

/-- **On a stream that holds no REP, `Stream.visible` is every token but the requests the
terminal owns**, in order, whatever the terminal holds for REP. -/
theorem visible_free_eq (v : Vt) (last : Option Char) (ts : List Stream.Token)
    (free : ∀ t ∈ ts, ∀ ps, t ≠ .csi none ps 0x62) :
    Stream.visible Vt.feed Vt.colCount Vt.rowCount v last ts =
      (ts.filter fun t => !t.owned).flatMap Stream.Token.bytes := by
  induction ts generalizing v last with
  | nil => rfl
  | cons t ts ih =>
    rw [visible_free v last t ts (free t (by simp))]
    rw [ih _ _ fun t' ht' => free t' (by simp [ht'])]
    cases h : t.owned <;> simp [h]

/-- **What the clients see of a stream that holds no REP**, fed from any terminal: every token but
the requests the terminal owns, in order, as `Stream.visible` says. -/
theorem stream_free (v : Vt) (last : Option Char) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok)
    (free : ∀ t ∈ ts, ∀ ps, t ≠ .csi none ps 0x62) :
    (feed v .ground (ts.flatMap Stream.Token.bytes)).visible =
      Stream.visible Vt.feed Vt.colCount Vt.rowCount v last ts := by
  rw [visible_free_eq v last ts free]
  induction ts generalizing v with
  | nil => rfl
  | cons t ts ih =>
    have okt := ok t (by simp)
    obtain ⟨a1, -, -, -⟩ := sent_append v .ground t.bytes (ts.flatMap Stream.Token.bytes)
    rw [List.flatMap_cons, a1, (token_heard v t okt).1, feed_vt,
      token_shown v t okt (free t (by simp)),
      ih (v.feed t.bytes) (fun t' ht' => ok t' (by simp [ht'])) fun t' ht' =>
        free t' (by simp [ht'])]
    cases h : t.owned <;> simp [h]

/-- **What a stream writes the program and the marks it completes**, fed from any terminal: each
request's reply, in order, from the terminal once that request has been fed, and the shell's marks
the stream's OSCs are. -/
theorem stream_heard (v : Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    (feed v .ground (ts.flatMap Stream.Token.bytes)).replies =
        Stream.replies Vt.feed Vt.colCount Vt.rowCount Vt.cursorPos Vt.getModes stick versionNumber
          v ts ∧
      (feed v .ground (ts.flatMap Stream.Token.bytes)).marks = ts.filterMap Stream.Token.mark := by
  induction ts generalizing v with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    have okt := ok t (by simp)
    obtain ⟨-, a2, a3, -⟩ := sent_append v .ground t.bytes (ts.flatMap Stream.Token.bytes)
    obtain ⟨t2, t3⟩ := token_sent v t okt
    obtain ⟨r2, r3⟩ := ih (v.feed t.bytes) fun t' ht' => ok t' (by simp [ht'])
    rw [List.flatMap_cons, a2, a3, (token_heard v t okt).1, feed_vt, r2, r3, t2, t3]
    refine ⟨rfl, ?_⟩
    cases h : t.mark <;> simp [h]

/-- **What a stream sends**, fed from any terminal: the program hears each request's reply, in
order, from the terminal once that request has been fed, and the mediator hears the shell's marks
the stream's OSCs are; fed between sequences, or holding no REP, its clients see what
`Stream.visible` says, every token but the requests the terminal owns, in order, with each REP the
terminal acts on seen as the character it repeats and a REP of one fewer. -/
theorem stream_sent (v : Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    ((v.atBoundary = true ∨ ∀ t ∈ ts, ∀ ps, t ≠ .csi none ps 0x62) →
        (feed v .ground (ts.flatMap Stream.Token.bytes)).visible =
          Stream.visible Vt.feed Vt.colCount Vt.rowCount v v.repeats ts) ∧
      (feed v .ground (ts.flatMap Stream.Token.bytes)).replies =
        Stream.replies Vt.feed Vt.colCount Vt.rowCount Vt.cursorPos Vt.getModes stick versionNumber
          v ts ∧
      (feed v .ground (ts.flatMap Stream.Token.bytes)).marks = ts.filterMap Stream.Token.mark :=
  ⟨fun h => h.elim (fun hb => stream_shown v ts hb ok) (stream_free v v.repeats ts ok),
    stream_heard v ts ok⟩

/-! ## Lines that enter the history -/

/-- One step's `addedLines`, while the ring stays below its cap: whether the step pushed a
row. -/
theorem addedLines_of_grows {v w : Vt} (hv : v.sb.data.size ≤ sbCap) (hg : Grows v w)
    (hw : w.sb.data.size < sbCap) :
    addedLines v w = decide (v.sb.data.size < w.sb.data.size) ∧
      v.sb.data.size ≤ w.sb.data.size := by
  obtain ⟨added, he⟩ := hg
  have hsize := ring_size_pushAll v.sb added hv
  rw [← he] at hsize
  have heq : w.sb.data.size = v.sb.data.size + added.length := by omega
  cases added with
  | nil =>
    simp only [List.foldl_nil] at he
    simp [addedLines, he]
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
      rw [← he] at this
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
theorem addedLines_pushAll {v w : Vt} (hv : v.sb.data.size ≤ sbCap) (rows : List Row)
    (hw : w.sb = rows.foldl Ring.push v.sb) (hl : rows.length < sbCap) :
    addedLines v w = decide (rows ≠ []) := by
  have hc : sbCap = 10000 := rfl
  cases rows with
  | nil =>
    simp only [List.foldl_nil] at hw
    simp [addedLines, hw]
  | cons row rest =>
    have hsize := ring_size_pushAll v.sb (row :: rest) hv
    have hfull := fun hf => ring_pushAll_full v.sb hf (row :: rest) (List.cons_ne_nil _ _)
    unfold addedLines
    rw [hw]
    generalize (row :: rest).foldl Ring.push v.sb = res at hsize hfull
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
    (bytes : Bytes) (hb : scan.finds bytes = false) (r : Ring) (t : String) (bl : Bool) (m : Nat) :
    ∃ rows : List Row,
      (feed v s bytes).lines = decide (rows ≠ []) ∧
        ((alike v r t bl m).feed bytes).sb = rows.foldl Ring.push r := by
  induction bytes generalizing v scan s r t bl m with
  | nil => exact ⟨[], by simp [feed], rfl⟩
  | cons b bs
    ih =>
    simp only [EraseScan.finds, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
    obtain ⟨⟨hnot, hnot'⟩, hrest⟩ := hb
    have hsafe : ∀ s, v.pstate = .csi s → b = 0x4A → ¬Grows.Dangerous s := by
      intro s hs hJ hd
      apply hnot
      obtain ⟨three, hscan, hthree⟩ := ht.1 s hs
      exact ⟨by rw [hscan, hthree hd], hJ⟩
    obtain ⟨rb, lb, eb, ab⟩ := Pushes.step h b hsafe (fun he hc => hnot' ⟨ht.2 he, hc⟩) r t bl m
    have he :=
      eq_alike (x := (alike v r t bl m).step b) (y := v.step b)
        (by rw [respects_step b (alike v r t bl m), ← respects_step b v])
    obtain ⟨rs, ls, es⟩ :=
      ih (Good.step b h) (tracks_step ht b) (s.advance v (v.step b) b).scan hrest
        ((alike v r t bl m).step b).sb ((alike v r t bl m).step b).title
        ((alike v r t bl m).step b).bell ((alike v r t bl m).step b).modes.mouse
    refine ⟨rb ++ rs, ?_, ?_⟩
    · show
        (addedLines v (v.step b) || (feed (v.step b) (s.advance v (v.step b) b).scan bs).lines) = _
      have hc : sbCap = 10000 := rfl
      rw [addedLines_pushAll h.sbLe rb eb (by omega), ls]
      cases rb <;> cases rs <;> simp
    · rw [feed_cons, congrArg (fun w => (w.feed bs).sb) he, es, ab, List.foldl_append]

end Terminal.Mediation
