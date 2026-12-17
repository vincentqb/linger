module

public import Input.CoreCode
import all Input.CoreCode

public section

/-! Decoder contracts for arbitrary states and input bytes.

The state has finite control tags and at most three stored byte fields. Lean's
UTF-8 validator interprets a completed prefix of at most four bytes; the
theorems characterize that boundary and prove the subsequent control filter.
No claim is made about terminal IO, poll timing or a pasted end marker's origin.
-/

namespace Input

private theorem stored_bound (mode : Mode) : (stored mode).size ≤ 3 := by
  cases mode <;> simp [stored]

/-- The actual buffer passed to UTF-8 conversion is bounded independently of
how many bytes have already arrived. CSI never stores parameter text. -/
private theorem completed_bound (mode : Mode) (byte : UInt8) :
    ((stored mode).push byte).size ≤ 4 := by
  have := stored_bound mode
  simp only [Array.size_push]
  omega

theorem pending_iff (state : State) :
    pending state = false ↔ state.paste = true ∨ state.mode = .idle := by
  cases state with
  | mk paste mode => cases paste <;> cases mode <;> simp [pending]

theorem init_idle : pending init = false ∧ init.paste = false := by simp [pending, init]

private theorem advance_other (byte : UInt8) : advance .other byte = .other := by simp [advance]

/-- A paste marker's parameter cannot be recognized as a subsequence of a
longer, malformed or overflowing parameter. -/
private theorem advance_pasteStart (parameter : Parameter) (byte : UInt8) :
    advance parameter byte = .pasteStart ↔ parameter = .twenty ∧ byte = 0x30 := by
  cases parameter <;> unfold advance <;> split <;> simp_all

private theorem advance_pasteEnd (parameter : Parameter) (byte : UInt8) :
    advance parameter byte = .pasteEnd ↔ parameter = .twenty ∧ byte = 0x31 := by
  cases parameter <;> unfold advance <;> split <;> simp_all

private theorem cursor_exact (byte : UInt8) (key : Key) :
    cursor byte = some key ↔
      (byte = 0x41 ∧ key = .up) ∨
        (byte = 0x42 ∧ key = .down) ∨ (byte = 0x48 ∧ key = .home) ∨ (byte = 0x46 ∧ key = .end) := by
  unfold cursor
  split <;> simp_all [eq_comm]

private theorem decode_validated (bytes : Array UInt8) (char : Char)
    (h : decode bytes = some char) :
    ∃ text, String.fromUTF8? (ByteArray.mk bytes) = some text ∧ text.toList = [char] := by
  unfold decode at h
  split at h
  · rename_i text htext
    split at h
    · rename_i actual hchars
      cases h
      exact ⟨text, htext, hchars⟩
    · cases h
  · cases h

private theorem idle_paste (paste : Bool) (byte : UInt8) : (idle paste byte).1.paste = paste := by
  unfold idle
  repeat'
    (first
      | rfl
      | split)

private theorem idle_ascii (paste : Bool) (byte : UInt8) (h : 32 ≤ byte ∧ byte < 127) :
    idle paste byte = ({ paste }, some (.text (Char.ofUInt8 byte))) := by
  unfold idle
  repeat'
    (first
      | rfl
      | split)
  all_goals simp_all [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt]
  all_goals omega

private theorem utf8Step_paste (state : State) (byte : UInt8) :
    (utf8Step state byte).1.paste = state.paste := by
  unfold utf8Step
  split
  · cases state.mode <;> rfl
  · exact idle_paste _ _

/-- Completing a scalar invokes the validator with exactly the retained bytes
and the new continuation; the scalar is never assembled by unchecked casts. -/
private theorem utf8Step_completed (paste : Bool) (mode : Mode) (byte : UInt8)
    (hbyte : 0x80 ≤ byte ∧ byte ≤ 0xbf)
    (hmode :
      (∃ a, mode = .utf2 a) ∨ (∃ a b, mode = .utf3Last a b) ∨ (∃ a b c, mode = .utf4Last a b c)) :
    utf8Step { paste, mode } byte = ({ paste }, (decode ((stored mode).push byte)).map .text) := by
  rcases hmode with ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ <;> simp [utf8Step, hbyte]

private theorem valued_paste (paste : Bool) (left : Fin 3) : (valued paste left).paste = paste := by
  rcases left with ⟨_ | _ | _, h⟩ <;> rfl

private theorem mouseStep_paste (paste : Bool) (left : Fin 3) (byte : UInt8) :
    (mouseStep paste left byte).paste = paste := by
  unfold mouseStep
  split
  · rfl
  · split
    · rfl
    · exact valued_paste _ _

private theorem leadStep_paste (paste : Bool) (left : Fin 3) (byte : UInt8) :
    (leadStep paste left byte).1.paste = paste := by
  unfold leadStep
  split
  · exact valued_paste _ _
  · rcases left with ⟨_ | k, h⟩
    · exact idle_paste _ _
    · exact mouseStep_paste _ _ _

/-- Only the final byte of a recognized bracket marker changes paste mode. -/
private theorem step_paste (state : State) (byte : UInt8) :
    (step state byte).1.paste =
      if state.mode = .csi .pasteEnd ∧ byte = 0x7e then false
      else if state.mode = .csi .pasteStart ∧ byte = 0x7e then true else state.paste := by
  rcases state with ⟨paste, mode⟩
  cases mode <;>
    simp only [step, idle_paste, utf8Step_paste, init, Mode.csi.injEq, mouseStep_paste,
      leadStep_paste] <;>
    grind

theorem printable_iff (char : Char) :
    printable char = true ↔ 32 ≤ char.toNat ∧ (char.toNat < 127 ∨ 160 ≤ char.toNat) := by
  simp [printable]

/-- Delivery preserves the decoded key exactly and drops precisely the forbidden
events. Printable text remains available in either paste mode. -/
private theorem deliver_mem (paste : Bool) (event : Option Key) (key : Key) :
    key ∈ deliver paste event ↔
      event = some key ∧
        match key with
        | .text char => 32 ≤ char.toNat ∧ (char.toNat < 127 ∨ 160 ≤ char.toNat)
        | _ => paste = false := by
  cases key <;> simp [deliver, printable]

private theorem deliver_length (paste : Bool) (event : Option Key) :
    (deliver paste event).length ≤ 1 := Option.length_toList_le

private theorem deliver_text (paste : Bool) (event : Option Key) (char : Char)
    (h : .text char ∈ deliver paste event) :
    32 ≤ char.toNat ∧ (char.toNat < 127 ∨ 160 ≤ char.toNat) :=
  ((deliver_mem paste event (.text char)).mp h).2

private theorem deliver_paste (event : Option Key) (key : Key) (h : key ∈ deliver true event) :
    ∃ char, key = .text char := by
  have allowed := ((deliver_mem true event key).mp h).2
  cases key <;> simp_all

/-- At most one key is emitted per byte, including malformed input. -/
theorem feed_length (state : State) (byte : UInt8) : (feed state byte).2.length ≤ 1 := by
  unfold feed
  exact deliver_length _ _

private theorem feed_storage_bound (state : State) (byte : UInt8) :
    (stored (feed state byte).1.mode).size ≤ 3 := stored_bound _

/-- Text crossing the decoder boundary cannot contain C0, DEL or C1 controls. -/
theorem feed_text_valid (state : State) (byte : UInt8) (char : Char)
    (h : .text char ∈ (feed state byte).2) :
    32 ≤ char.toNat ∧ (char.toNat < 127 ∨ 160 ≤ char.toNat) := by
  unfold feed at h
  exact deliver_text _ _ _ h

/-- The filter consults the state before the byte, so a pasted control key is
suppressed even on a byte that finishes a control sequence. -/
theorem feed_paste_only_text (state : State) (byte : UInt8) (key : Key)
    (hpaste : state.paste = true) (h : key ∈ (feed state byte).2) : ∃ char, key = .text char := by
  unfold feed at h
  rw [hpaste] at h
  exact deliver_paste _ _ h

theorem feed_paste_no_controls (state : State) (byte : UInt8) (hpaste : state.paste = true) :
    .enter ∉ (feed state byte).2 ∧
      .escape ∉ (feed state byte).2 ∧
      .up ∉ (feed state byte).2 ∧
      .down ∉ (feed state byte).2 ∧
      .home ∉ (feed state byte).2 ∧
      .end ∉ (feed state byte).2 ∧
      .backspace ∉ (feed state byte).2 ∧
      .tab ∉ (feed state byte).2 ∧ (∀ control, .control control ∉ (feed state byte).2) := by
  have h := feed_paste_only_text state byte
  repeat' constructor
  all_goals
    repeat' intro
    rename_i member
    obtain ⟨char, impossible⟩ := h _ hpaste member
    cases impossible

theorem feed_paste_sticky (state : State) (byte : UInt8) (hpaste : state.paste = true)
    (hmarker : ¬(state.mode = .csi .pasteEnd ∧ byte = 0x7e)) :
    (feed state byte).1.paste = true := by
  change (step state byte).1.paste = true
  rw [step_paste]
  simp [hmarker, hpaste]

theorem feed_paste_end (paste : Bool) :
    feed { paste, mode := .csi .pasteEnd } 0x7e = (init, []) := by simp [feed, step, deliver]

theorem feed_paste_start (paste : Bool) :
    feed { paste, mode := .csi .pasteStart } 0x7e = ({ paste := true }, []) := by
  simp [feed, step, deliver]

/-- Dedicated ASCII keys retain their physical meanings, without application
commands. Escape waits for a continuation or an explicit flush. -/
theorem feed_special (byte : UInt8) (key : Key)
    (h :
      (byte, key) ∈ [(8, .backspace), (127, .backspace), (9, .tab), (13, .enter), (10, .enter)]) :
    feed init byte = (init, [key]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h
  all_goals rcases h with ⟨rfl, rfl⟩; rfl

/-- At idle, every byte has its physical meaning before any application binds it: Backspace,
Tab, Enter, another control byte or printable ASCII text. Escape and the lead byte of a longer
scalar wait for the bytes after them, and any other byte is dropped. -/
theorem feed_init_keys (byte : UInt8) :
    (feed init byte).2 =
      match byte with
      | 8 | 127 => [.backspace]
      | 9 => [.tab]
      | 10 | 13 => [.enter]
      | 27 => []
      | _ =>
        if byte < 32 then [.control byte]
        else if byte < 127 then [.text (Char.ofUInt8 byte)] else [] := by
  simp only [feed, init, step, idle]
  repeat'
    (first
      | rfl
      | split)
  all_goals
    simp_all [deliver, printable, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, Char.ofUInt8]
  all_goals try simp_all [Option.filter]
  all_goals omega

/-- Every other C0 byte is reported unchanged, including unbound controls.
Paste suppresses these events without changing decoder state. -/
theorem feed_control (paste : Bool) (byte : UInt8) (hbyte : byte < 32)
    (hspecial : byte ≠ 8 ∧ byte ≠ 9 ∧ byte ≠ 10 ∧ byte ≠ 13 ∧ byte ≠ 27) :
    feed { paste } byte = ({ paste }, if paste then [] else [.control byte]) := by
  rcases hspecial with ⟨h8, h9, h10, h13, h27⟩
  have hi : byte < 128 := by
    simp [UInt8.lt_iff_toNat_lt] at *
    omega
  have hlo : ¬32 ≤ byte := by
    simp [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at *
    omega
  have hdel : byte ≠ 127 := by
    intro h
    simp [h, UInt8.lt_iff_toNat_lt] at hbyte
  cases paste <;> simp [feed, step, idle, deliver, h27, hi, hlo]

theorem feed_escape (paste : Bool) : feed { paste } 27 = ({ paste, mode := .escape }, []) := by
  simp [feed, step, idle, deliver]

theorem feed_ascii (paste : Bool) (byte : UInt8) (h : 32 ≤ byte ∧ byte < 127) :
    feed { paste } byte = ({ paste }, [.text (Char.ofUInt8 byte)]) := by
  have lo : 32 ≤ byte.toNat := by simpa [UInt8.le_iff_toNat_le] using h.1
  have hi : byte.toNat < 127 := by simpa [UInt8.lt_iff_toNat_lt] using h.2
  simp [feed, step, idle_ascii paste byte h, deliver, printable, Char.ofUInt8, lo, hi]

/-- Completing any UTF-8 prefix validates at most four bytes and returns to idle.
A character is emitted exactly when those bytes validate as that single scalar
and it passes the printable-text filter. This holds in either paste mode. -/
theorem feed_utf8_complete (paste : Bool) (mode : Mode) (bytes : Array UInt8) (byte : UInt8)
    (hmode :
      (∃ a, mode = .utf2 a ∧ bytes = #[a]) ∨
        (∃ a b, mode = .utf3Last a b ∧ bytes = #[a, b]) ∨
        (∃ a b c, mode = .utf4Last a b c ∧ bytes = #[a, b, c]))
    (hbyte : 0x80 ≤ byte ∧ byte ≤ 0xbf) :
    (bytes.push byte).size ≤ 4 ∧
      (feed { paste, mode } byte).1 = { paste } ∧
      (∀ char,
        .text char ∈ (feed { paste, mode } byte).2 ↔
          (∃ text,
              String.fromUTF8? (ByteArray.mk (bytes.push byte)) = some text ∧
                text.toList = [char]) ∧
            32 ≤ char.toNat ∧ (char.toNat < 127 ∨ 160 ≤ char.toNat)) := by
  have hstored : stored mode = bytes := by
    rcases hmode with ⟨a, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, c, rfl, rfl⟩ <;> rfl
  have hstep : step { paste, mode } byte = ({ paste }, (decode (bytes.push byte)).map .text) := by
    rcases hmode with ⟨a, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨a, b, c, rfl, rfl⟩
    all_goals simp [step, utf8Step, stored, hbyte]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hstored]
    exact completed_bound mode byte
  · simp [feed, hstep]
  · intro char
    have validated :
      decode (bytes.push byte) = some char ↔
        ∃ text,
          String.fromUTF8? (ByteArray.mk (bytes.push byte)) = some text ∧ text.toList = [char] := by
      constructor
      · exact decode_validated _ _
      · rintro ⟨text, htext, hchars⟩
        simp [decode, htext, hchars]
    simp only [feed, hstep, deliver_mem]
    simp [validated]

/-- CSI and SS3 navigation have the same physical meaning. A pasted navigation
sequence completes normally, with its event suppressed. -/
theorem feed_navigation (paste : Bool) (mode : Mode) (byte : UInt8) (key : Key)
    (hmode : mode = .csi .empty ∨ mode = .ss3)
    (hkey : (byte, key) ∈ [(0x41, .up), (0x42, .down), (0x48, .home), (0x46, .end)]) :
    feed { paste, mode } byte = ({ paste }, if paste then [] else [key]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hkey
  rcases hmode with rfl | rfl <;> rcases hkey with h | h | h | h
  all_goals rcases h with ⟨rfl, rfl⟩; cases paste <;> rfl

theorem feed_numeric_navigation (paste : Bool) (parameter : Parameter) (key : Key)
    (hkey : (parameter, key) ∈ [(.one, .home), (.seven, .home), (.four, .end), (.eight, .end)]) :
    feed { paste, mode := .csi parameter } 0x7e = ({ paste }, if paste then [] else [key]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hkey
  rcases hkey with h | h | h | h
  all_goals rcases h with ⟨rfl, rfl⟩; cases paste <;> rfl

/-- A CSI parameter that has become unsupported stays in discard mode until a
final byte arrives, including when a control byte occurs inside it. -/
theorem feed_csi_discard (paste : Bool) (byte : UInt8) (hescape : byte ≠ 0x1b)
    (hfinal : ¬(0x40 ≤ byte ∧ byte ≤ 0x7e)) :
    feed { paste, mode := .csi .other } byte = ({ paste, mode := .csi .other }, []) := by
  simp [feed, step, advance_other, deliver, hescape, hfinal]

/-- A flush inside a paste changes nothing: the decoder keeps what it holds, and no key comes. -/
theorem flush_pasting (state : State) (pasting : state.paste = true) :
    flush state = (state, []) := by simp [flush, pasting]

theorem flush_paste (mode : Mode) :
    flush { paste := true, mode } = ({ paste := true, mode }, []) := flush_pasting _ rfl

theorem flush_init : flush init = (init, []) := by simp [flush, init]

theorem flush_idle (paste : Bool) : flush { paste } = ({ paste }, []) := by
  cases paste <;> simp [flush]

theorem flush_state (state : State) :
    pending (flush state).1 = false ∧ (flush state).1.paste = state.paste := by
  cases state with
  | mk paste mode => cases paste <;> simp [flush, pending]

/-- A timeout can only report a lone escape outside paste. -/
theorem flush_emits (state : State) (key : Key) (h : key ∈ (flush state).2) :
    key = .escape ∧ state.mode = .escape ∧ state.paste = false := by
  cases state with
  | mk paste mode =>
    cases paste with
    | true => simp [flush] at h
    | false =>
      by_cases hmode : mode = .escape
      · simp_all [flush]
      · simp [flush, hmode] at h

theorem flush_escape (state : State) :
    (flush state).2 = [.escape] ↔ state.mode = .escape ∧ state.paste = false := by
  cases state with
  | mk paste mode =>
    cases paste with
    | true => simp [flush]
    | false =>
      by_cases hmode : mode = .escape
      · simp [flush, hmode]
      · simp [flush, hmode]

theorem flush_no_enter (state : State) : .enter ∉ (flush state).2 := by
  intro h
  have hkey := (flush_emits state .enter h).1
  cases hkey

theorem flush_idempotent (state : State) : flush (flush state).1 = ((flush state).1, []) := by
  cases state with
  | mk paste mode => cases paste <;> simp [flush]

/-! ## Mouse reports

A mouse report is `CSI M` and three values, each one byte, or two as one UTF-8 scalar (private
mode 1005); the decoder counts the values it awaits and keeps none of their bytes, and reports
no key. -/

/-- A decoder's steps over two lists of bytes are its steps over the first and then the second. -/
theorem run_append (f : State → UInt8 → State × List Key) (s : State) (xs ys : List UInt8) :
    run f s (xs ++ ys) =
      ((run f (run f s xs).1 ys).1, (run f s xs).2 ++ (run f (run f s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons b bs ih => simp [run, ih, List.append_assoc]

/-- A byte of a mouse report that neither is ESC nor leads a two-byte scalar is a value. -/
private theorem feed_mouse_value (left : Fin 3) (byte : UInt8) (h : 0x1b < byte ∧ byte < 0xc2) :
    feed { mode := .mouse left } byte = (valued false left, []) := by
  have h1 : byte ≠ 0x1b := by
    intro e
    subst e
    simp at h
  have h2 : (0xc2 ≤ byte) = False := by
    simp [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at *
    omega
  simp [feed, step, mouseStep, deliver, h1, h2]

/-- A lead and a continuation are one value of a mouse report. -/
private theorem run_mouse_two (left : Fin 3) (lead cont : UInt8) (hl : 0xc2 ≤ lead ∧ lead ≤ 0xdf)
    (hc : 0x80 ≤ cont ∧ cont ≤ 0xbf) :
    run feed { mode := .mouse left } [lead, cont] = (valued false left, []) := by
  have h1 : lead ≠ 0x1b := by
    intro e
    subst e
    simp at hl
  simp [run, feed, step, mouseStep, leadStep, deliver, h1, hl, hc]

/-- A value in UTF-8 (private mode 1005) is one value of a mouse report. -/
private theorem run_wide (left : Fin 3) (v : Nat) (hv : v < 2016) :
    run feed { mode := .mouse left } (Seq.wide v) = (valued false left, []) := by
  unfold Seq.wide
  split
  · simp only [run]
    rw [feed_mouse_value left _
        (by
          simp [UInt8.lt_iff_toNat_lt]; omega)]
    simp
  · apply run_mouse_two
    · simp [UInt8.le_iff_toNat_le]
      omega
    · simp [UInt8.le_iff_toNat_le]
      omega

/-- `CSI M` outside paste begins a mouse report, its three values awaited. -/
theorem run_csi_mouse : run feed {} [0x1B, 0x5B, 0x4D] = ({ mode := .mouse 2 }, []) := by rfl

/-- A mouse report in X10's encoding is no key, and leaves the decoder idle. -/
theorem reads_mouse (b x y : Fin 162) : reads feed flush (.mouse b x y) = ({}, []) := by
  have hv : ∀ v : Fin 162, 0x1b < UInt8.ofNat (32 + v.val) ∧ UInt8.ofNat (32 + v.val) < 0xc2 := by
    intro v
    have := v.isLt
    simp [UInt8.lt_iff_toNat_lt]
    omega
  simp only [reads, Seq.waits, Seq.pasting, Seq.bytes, Bool.false_eq_true, ↓reduceIte]
  rw [show
      ([0x1B, 0x5B, 0x4D, UInt8.ofNat (32 + b.val), UInt8.ofNat (32 + x.val),
            UInt8.ofNat (32 + y.val)] :
          List UInt8) =
        [0x1B, 0x5B, 0x4D] ++
          [UInt8.ofNat (32 + b.val), UInt8.ofNat (32 + x.val), UInt8.ofNat (32 + y.val)]
      from rfl,
    run_append, run_csi_mouse]
  simp only [run]
  rw [feed_mouse_value 2 _ (hv b)]
  simp only [valued]
  rw [feed_mouse_value ⟨1, by omega⟩ _ (hv x)]
  simp only [valued]
  rw [feed_mouse_value ⟨0, by omega⟩ _ (hv y)]
  simp [valued]

/-- A mouse report in UTF-8 (private mode 1005) is no key, and leaves the decoder idle. -/
theorem reads_mouseWide (b x y : Fin 2016) : reads feed flush (.mouseWide b x y) = ({}, []) := by
  simp only [reads, Seq.waits, Seq.pasting, Seq.bytes, Bool.false_eq_true, ↓reduceIte]
  rw [List.append_assoc, List.append_assoc, run_append, run_csi_mouse, run_append,
    run_wide 2 _ b.isLt]
  simp only [valued]
  rw [run_append, run_wide ⟨1, by omega⟩ _ x.isLt]
  simp only [valued]
  rw [run_wide ⟨0, by omega⟩ _ y.isLt]
  simp [valued]

/-- How many more bytes a mouse report can hold the decoder: two for each value it awaits, one
less when the lead of the next has come, and none outside a report. -/
def Mode.reportLeft : Mode → Nat
  | .mouse k => 2 * k.val + 2
  | .mouseLead k => 2 * k.val + 1
  | _ => 0

private theorem valued_left (paste : Bool) (k : Fin 3) :
    (valued paste k).mode.reportLeft < 2 * k.val + 1 := by
  rcases k with ⟨_ | _ | _ | _, h⟩
  · simp [valued, Mode.reportLeft]
  · simp [valued, Mode.reportLeft]
  · simp [valued, Mode.reportLeft]
  · omega

private theorem mouseStep_left (paste : Bool) (k : Fin 3) (byte : UInt8) :
    (mouseStep paste k byte).mode.reportLeft < 2 * k.val + 2 := by
  unfold mouseStep
  split
  · simp [Mode.reportLeft]
  · split
    · simp [Mode.reportLeft]
    · have := valued_left paste k
      omega

private theorem idle_left (paste : Bool) (byte : UInt8) :
    (idle paste byte).1.mode.reportLeft = 0 := by
  unfold idle
  repeat'
    (first
      | rfl
      | split)

/-- **A mouse report holds the decoder at most six bytes after its `CSI M`**: each byte of one
lowers `Mode.reportLeft`, which is 6 once `CSI M` has come and 0 outside a report. -/
theorem feed_report_bounded (state : State) (byte : UInt8) (h : 0 < state.mode.reportLeft) :
    (feed state byte).1.mode.reportLeft < state.mode.reportLeft := by
  rcases state with ⟨paste, mode⟩
  cases mode <;> simp [Mode.reportLeft] at h
  case mouse k =>
    have := mouseStep_left paste k byte
    simpa [feed, step, Mode.reportLeft] using this
  case mouseLead k =>
    simp only [feed, step, leadStep]
    split
    · have := valued_left paste k
      simpa [Mode.reportLeft] using this
    · rcases k with ⟨_ | k, hk⟩
      · dsimp only
        rw [idle_left]
        simp [Mode.reportLeft]
      · have := mouseStep_left paste ⟨k, by omega⟩ byte
        simp [Mode.reportLeft] at this ⊢
        omega

/-! ## Control sequences no key sends

A control sequence with a private marker, a mouse report in urxvt's encoding and a focus report
deliver no key and leave the decoder idle: their parameter and intermediate bytes keep a parameter
it no longer recognizes unrecognized (`run_csi_other`). -/

/-- A parameter or intermediate byte of a control sequence, 0x20 to 0x3F, advances its parameter
and delivers no key. -/
private theorem feed_csi_param (paste : Bool) (p : Parameter) (byte : UInt8)
    (h : 0x20 ≤ byte ∧ byte ≤ 0x3F) :
    feed { paste, mode := .csi p } byte = ({ paste, mode := .csi (advance p byte) }, []) := by
  have h1 : byte ≠ 0x1b := by
    intro e
    subst e
    simp at h
  have h2 : ¬(0x40 ≤ byte ∧ byte ≤ 0x7e) := by
    simp only [UInt8.le_iff_toNat_le] at *
    simp only [UInt8.toNat_ofNat] at *
    omega
  simp [feed, step, deliver, h1, h2]

/-- A run of parameter and intermediate bytes advances a control sequence's parameter over each
and delivers no key. -/
private theorem run_csi_params (paste : Bool) (p : Parameter) (bytes : List UInt8)
    (h : ∀ b ∈ bytes, 0x20 ≤ b ∧ b ≤ 0x3F) :
    run feed { paste, mode := .csi p } bytes =
      ({ paste, mode := .csi (bytes.foldl advance p) }, []) := by
  induction bytes generalizing p with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    simp only [run, feed_csi_param paste p b hb, List.foldl_cons]
    rw [ih (advance p b) fun x hx => h x (by simp [hx])]
    simp

private theorem foldl_advance_other (bytes : List UInt8) : bytes.foldl advance .other = .other := by
  induction bytes with
  | nil => rfl
  | cons b bs ih => simp [List.foldl_cons, advance_other, ih]

/-- **A control sequence's parameter and intermediate bytes, 0x20 to 0x3F, keep a parameter it no
longer recognizes unrecognized**: from `.csi .other`, any run of them stays there and delivers no
key. -/
theorem run_csi_other (paste : Bool) (bytes : List UInt8) (h : ∀ b ∈ bytes, 0x20 ≤ b ∧ b ≤ 0x3F) :
    run feed { paste, mode := .csi .other } bytes = ({ paste, mode := .csi .other }, []) := by
  rw [run_csi_params paste .other bytes h, foldl_advance_other]

/-- `;` makes any parameter unrecognized. -/
private theorem advance_semicolon (p : Parameter) : advance p 0x3B = .other := by cases p <;> rfl

/-- A final byte, `@` to `~`, ends a control sequence whose parameter is unrecognized and delivers
no key. -/
private theorem feed_csi_other_final (paste : Bool) (byte : UInt8) (h : 0x40 ≤ byte ∧ byte ≤ 0x7e) :
    feed { paste, mode := .csi .other } byte = ({ paste }, []) := by
  have h1 : byte ≠ 0x1b := by
    intro e
    subst e
    simp at h
  simp [feed, step, deliver, h1, h]

/-- The bytes of a decimal number are digits, parameter bytes of a control sequence. -/
private theorem decimal_params (n : Nat) : ∀ b ∈ Seq.decimal n, 0x20 ≤ b ∧ b ≤ 0x3F := by
  intro b hb
  simp only [Seq.decimal, List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
  have h48 : 48 ≤ c.toNat := hd.1
  have h57 : c.toNat ≤ 57 := hd.2
  simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, UInt8.toNat_ofNat', Nat.reducePow]
  omega

/-- A run of steps that delivers no key, followed by more bytes. -/
private theorem run_append_quiet (s s' : State) (xs ys : List UInt8)
    (h : run feed s xs = (s', [])) : run feed s (xs ++ ys) = run feed s' ys := by
  rw [run_append, h]
  simp

/-- A control sequence with a private marker is no key, and leaves the decoder idle. -/
theorem reads_privateCsi (m : Fin 4) (body : List (Fin 32)) (f : Fin 63) :
    reads feed flush (.privateCsi m body f) = ({}, []) := by
  simp only [reads, Seq.waits, Seq.pasting, Seq.bytes, Bool.false_eq_true, ↓reduceIte]
  have hm : 0x20 ≤ UInt8.ofNat (0x3C + m.val) ∧ UInt8.ofNat (0x3C + m.val) ≤ 0x3F := by
    have := m.isLt
    simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, UInt8.toNat_ofNat', Nat.reducePow]
    omega
  have hbody : ∀ b ∈ body.map (fun b => UInt8.ofNat (0x20 + b.val)), 0x20 ≤ b ∧ b ≤ 0x3F := by
    intro b hb
    simp only [List.mem_map] at hb
    obtain ⟨v, _, rfl⟩ := hb
    have := v.isLt
    simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, UInt8.toNat_ofNat', Nat.reducePow]
    omega
  have hf : 0x40 ≤ UInt8.ofNat (0x40 + f.val) ∧ UInt8.ofNat (0x40 + f.val) ≤ 0x7e := by
    have := f.isLt
    simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, UInt8.toNat_ofNat', Nat.reducePow]
    omega
  have hmarker : advance .empty (UInt8.ofNat (0x3C + m.val)) = .other := by
    rcases m with ⟨_ | _ | _ | _ | _, h⟩ <;>
      first
      | rfl
      | omega
  rw [show
      ([0x1B, 0x5B, UInt8.ofNat (0x3C + m.val)] ++ body.map (fun b => UInt8.ofNat (0x20 + b.val)) ++
            [UInt8.ofNat (0x40 + f.val)] :
          List UInt8) =
        [0x1B, 0x5B] ++
          ((UInt8.ofNat (0x3C + m.val) :: body.map (fun b => UInt8.ofNat (0x20 + b.val))) ++
            [UInt8.ofNat (0x40 + f.val)])
      by simp]
  rw [run_append_quiet {} { mode := .csi .empty } _ _ (by rfl)]
  rw [run_append_quiet _ { mode := .csi .other } _ _
      (by
        rw [run_csi_params false .empty _
            (by
              intro b hb
              simp only [List.mem_cons] at hb
              rcases hb with rfl | hb
              · exact hm
              · exact hbody b hb)]
        simp only [List.foldl_cons, hmarker, foldl_advance_other])]
  simp only [run, feed_csi_other_final false _ hf]
  rfl

/-- A mouse report in urxvt's encoding (private mode 1015) is no key, and leaves the decoder
idle. -/
theorem reads_mouseDecimal (b x y : Nat) : reads feed flush (.mouseDecimal b x y) = ({}, []) := by
  simp only [reads, Seq.waits, Seq.pasting, Seq.bytes, Bool.false_eq_true, ↓reduceIte]
  have hmid :
    ∀ v ∈ Seq.decimal b ++ [0x3B] ++ Seq.decimal x ++ [0x3B] ++ Seq.decimal y,
      0x20 ≤ v ∧ v ≤ 0x3F := by
    intro v hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (((hv | rfl) | hv) | rfl) | hv
    · exact decimal_params b v hv
    · decide
    · exact decimal_params x v hv
    · decide
    · exact decimal_params y v hv
  rw [show
      ([0x1B, 0x5B] ++ Seq.decimal b ++ [0x3B] ++ Seq.decimal x ++ [0x3B] ++ Seq.decimal y ++
            [0x4D] :
          List UInt8) =
        [0x1B, 0x5B] ++
          ((Seq.decimal b ++ [0x3B] ++ Seq.decimal x ++ [0x3B] ++ Seq.decimal y) ++ [0x4D])
      by simp]
  rw [run_append_quiet {} { mode := .csi .empty } _ _ (by rfl)]
  rw [run_append_quiet _ { mode := .csi .other } _ _
      (by
        rw [run_csi_params false .empty _ hmid]
        simp [List.foldl_append, advance_semicolon, foldl_advance_other])]
  simp only [run, feed_csi_other_final false 0x4D (by decide)]
  rfl

end Input
