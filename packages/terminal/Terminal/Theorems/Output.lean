module

public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreCode.Title
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Wrong
public import Terminal.CoreSpec.Controls
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Pushes
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Vt.Unfinished
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Render.Modes
import all Terminal.Proofs.Leave
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Render.History
import all Terminal.Proofs.Render.Grid
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Render.Scrollback
import all Terminal.Proofs.Render.Shows
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Title
import all Terminal.Proofs.Conform
import all Terminal.Proofs.Marked
import all Terminal.Proofs.Stream
import all Terminal.Proofs.Sent
import all Terminal.Proofs.Repeat
import all Terminal.Proofs.Controls
import all Terminal.Proofs.Decode
import all Terminal.Proofs.Held
import all Terminal.Proofs.Lockstep
import all Terminal.Proofs.Reads
import all Terminal.Proofs.Hidden

/-! # Part 4 of `Challenge.lean`: bounded work, texts and writes

The proofs of its headline theorems, from the toolkit's theorems they restate, and of their
kills. `Challenge.lean` states them, and `Terminal.Solution` gathers every part for
`lake comparator`. -/

public section

namespace Terminal

theorem repeatAtMost_eq_repeat (v : Vt.Vt) (cap count : Nat) (f : Vt.Vt → Vt.Vt) :
    v.repeatAtMost cap count f = Nat.repeat f (min count cap) v :=
  Vt.repeatAtMost_eq_repeat v cap count f

theorem repeatAtMost_eq_repeat_rejects_uncapped :
    ¬∀ (v : Vt.Vt) (cap count : Nat) (f : Vt.Vt → Vt.Vt),
        (fun (v : Vt.Vt) (_ count : Nat) (f : Vt.Vt → Vt.Vt) => Nat.repeat f count v) v cap count
            f =
          Nat.repeat f (min count cap) v := by
  intro h
  have same := congrArg Vt.Vt.colCount (h (Vt.Vt.init 1 1) 0 1 (fun _ => Vt.Vt.init 2 1))
  exact absurd same (by decide +kernel)

theorem next_bounded {budget : Nat} {p q : Replay.Plan} {bytes : Render.Bytes}
    (h : Replay.next budget p = some (bytes, q)) : bytes.length ≤ budget := Replay.next_bounded h

theorem next_bounded_rejects_overrun :
    ¬∀ {budget : Nat} {p q : Replay.Plan} {bytes : Render.Bytes},
        Replay.overrun budget p = some (bytes, q) → bytes.length ≤ budget := by
  intro h
  exact
    absurd (@h 0 (Replay.start (Vt.Vt.init 1 1)) (Replay.start (Vt.Vt.init 1 1)) [0] rfl)
      (by decide)

theorem screenText_text (v : Vt.Vt) :
    ∃ cs : List Char,
      Render.screenText v = cs.flatMap String.utf8EncodeChar ∧
        ∀ c ∈ cs,
          c = '\n' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  obtain ⟨cs, text, safe⟩ := Render.screenText_text v
  refine ⟨cs, ?_, safe⟩
  rw [text]
  exact congrArg (cs.flatMap ·) (funext Render.utf8_eq_utf8EncodeChar)

theorem screenText_text_rejects_escape :
    ¬∀ (v : Vt.Vt),
        ∃ cs : List Char,
          Render.escape v = cs.flatMap String.utf8EncodeChar ∧
            ∀ c ∈ cs,
              c = '\n' ∨
                (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  intro h
  obtain ⟨cs, text, safe⟩ := h (Vt.Vt.init 1 1)
  have escape : (0x1B : UInt8) ∈ cs.flatMap String.utf8EncodeChar := by
    rw [← text]
    exact List.mem_singleton_self _
  obtain ⟨c, member, byte⟩ := List.mem_flatMap.mp escape
  rcases safe c member with newline | ⟨printable, notDel, -⟩
  · subst newline
    revert byte
    decide
  · rw [← Render.utf8_eq_utf8EncodeChar] at byte
    exact absurd (Render.utf8_no_ctl c printable notDel _ byte).1 (by decide)

theorem screenText_rows (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Render.screenText v =
      ((List.range v.rowCount).flatMap fun y => Render.rowLine (v.getRow y) ++ ['\n']).flatMap
        String.utf8EncodeChar :=
  Render.screenText_rowLines (Vt.renderable_of_liveReachable hv).main.1

theorem screenText_rows_rejects_blank :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          (fun (_ : Vt.Vt) => ([] : Render.Bytes)) v =
            ((List.range v.rowCount).flatMap fun y => Render.rowLine (v.getRow y) ++ ['\n']).flatMap
              String.utf8EncodeChar := by
  intro h
  -- a fresh terminal of one row, whose capture holds that row's line feed
  have blank := h (Vt.Vt.init 1 1) (.init 1 1)
  have one : (Vt.Vt.init 1 1).rowCount = 1 := rfl
  rw [one] at blank
  simp [List.flatMap_append] at blank

theorem history_text (v : Vt.Vt) :
    ∃ cs : List Char,
      Render.history v = cs.flatMap String.utf8EncodeChar ∧
        ∀ c ∈ cs,
          c = '\n' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  obtain ⟨cs, text, safe⟩ := Render.history_text v
  refine ⟨cs, ?_, safe⟩
  rw [text]
  exact congrArg (cs.flatMap ·) (funext Render.utf8_eq_utf8EncodeChar)

theorem history_text_rejects_escape :
    ¬∀ (v : Vt.Vt),
        ∃ cs : List Char,
          Render.escape v = cs.flatMap String.utf8EncodeChar ∧
            ∀ c ∈ cs,
              c = '\n' ∨
                (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  intro h
  obtain ⟨cs, text, safe⟩ := h (Vt.Vt.init 1 1)
  have escape : (0x1B : UInt8) ∈ cs.flatMap String.utf8EncodeChar := by
    rw [← text]
    exact List.mem_singleton_self _
  obtain ⟨c, member, byte⟩ := List.mem_flatMap.mp escape
  rcases safe c member with newline | ⟨printable, notDel, -⟩
  · subst newline
    revert byte
    decide
  · rw [← Render.utf8_eq_utf8EncodeChar] at byte
    exact absurd (Render.utf8_no_ctl c printable notDel _ byte).1 (by decide)

theorem history_rows (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Render.history v =
      ((v.scrollback ++ (List.range v.rowCount).map v.getRow).flatMap fun row =>
            Render.rowLine row ++ ['\n']).flatMap
        String.utf8EncodeChar := Render.history_rowLines (Vt.renderable_of_liveReachable hv).main.1

theorem history_rows_rejects_blank :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          (fun (_ : Vt.Vt) => ([] : Render.Bytes)) v =
            ((v.scrollback ++ (List.range v.rowCount).map v.getRow).flatMap fun row =>
                  Render.rowLine row ++ ['\n']).flatMap
              String.utf8EncodeChar := by
  intro h
  -- a fresh terminal of one row and no history, whose transcript holds that row's line feed
  have blank := h (Vt.Vt.init 1 1) (.init 1 1)
  have one : (Vt.Vt.init 1 1).rowCount = 1 := rfl
  have none : (Vt.Vt.init 1 1).scrollback = [] := rfl
  rw [one, none] at blank
  simp [List.flatMap_append] at blank

theorem writes_stated (v : Vt.Vt) (title : String) :
    Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
      Title.update v title =
        (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
      Render.leaveAnsi = Render.handback.flatMap Render.Write.bytes ∧
      ∀ (b : Bool), Render.leaveFrom b = (Render.leaveWrites b).flatMap Render.Write.bytes :=
  ⟨Title.ansi_stated title, Title.update_stated v title, Render.leave_stated,
    Render.leaveFrom_stated⟩

theorem writes_stated_rejects_escape :
    ¬∀ (v : Vt.Vt) (title : String),
        Title.passesEscape title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi = Render.handback.flatMap Render.Write.bytes ∧
          ∀ (b : Bool), Render.leaveFrom b = (Render.leaveWrites b).flatMap Render.Write.bytes := by
  intro h
  -- `ESC \` would end the title, and `ESC ] 52 ; c ; aGk= ESC \` set the clipboard to `hi`
  exact absurd (h (Vt.Vt.init 1 1) "\x1b\\\x1b]52;c;aGk=\x1b\\").1 (by decide +kernel)

theorem writes_stated_rejects_bell :
    ¬∀ (v : Vt.Vt) (title : String),
        Title.passesBell title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi = Render.handback.flatMap Render.Write.bytes ∧
          ∀ (b : Bool), Render.leaveFrom b = (Render.leaveWrites b).flatMap Render.Write.bytes := by
  intro h
  -- BEL would end the title at `x`, and `y` show as text
  exact absurd (h (Vt.Vt.init 1 1) "x\x07y").1 (by decide +kernel)

theorem writes_stated_rejects_c1 :
    ¬∀ (v : Vt.Vt) (title : String),
        Title.passesC1 title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi = Render.handback.flatMap Render.Write.bytes ∧
          ∀ (b : Bool), Render.leaveFrom b = (Render.leaveWrites b).flatMap Render.Write.bytes := by
  intro h
  -- a terminal that executes C1 controls would end the title at U+009C, ST, and take U+009D, OSC,
  -- `52;c;aGk=` and U+009C for a write of `hi` to the clipboard
  exact absurd (h (Vt.Vt.init 1 1) "\u009C\u009D52;c;aGk=\u009C").1 (by decide +kernel)

theorem writes_stated_rejects_eager :
    ¬∀ (v : Vt.Vt) (title : String),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.eager v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi = Render.handback.flatMap Render.Write.bytes ∧
          ∀ (b : Bool), Render.leaveFrom b = (Render.leaveWrites b).flatMap Render.Write.bytes := by
  intro h
  -- after `ESC [ 3`, the start of a program's `ESC [ 31 m`, the title's ESC would cut the SGR
  -- short, and the program's `1m` would show as text
  exact absurd (h ((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x33]) "linger").2.1 (by decide +kernel)

theorem writes_stated_rejects_soft_reset :
    ¬∀ (v : Vt.Vt) (title : String),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.softReset Render.leaveAnsi = Render.handback.flatMap Render.Write.bytes ∧
          ∀ (b : Bool), Render.leaveFrom b = (Render.leaveWrites b).flatMap Render.Write.bytes := by
  intro h
  have same := congrArg List.length (h (Vt.Vt.init 1 1) "").2.2.1
  rw [Render.softReset, Render.leave_stated, List.length_append] at same
  simp [Render.Write.bytes] at same

theorem writes_stated_rejects_earlier :
    ¬∀ (v : Vt.Vt) (title : String),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.earlier = Render.handback.flatMap Render.Write.bytes ∧
          ∀ (b : Bool), Render.leaveFrom b = (Render.leaveWrites b).flatMap Render.Write.bytes := by
  intro h
  -- the handback linger wrote before it reset reverse video, the cursor's blinking, X10's mouse
  -- reports, the meta key's eighth bit and a synchronized update
  exact absurd (h (Vt.Vt.init 1 1) "").2.2.1 (by decide +kernel)

theorem leave_canonical_all (w : Vt.Vt) (h2 : 2 ≤ w.rowCount) :
    (w.feed Render.leaveAnsi).atBoundary = true ∧
      (w.feed Render.leaveAnsi).getModes = ({} : Vt.Modes) ∧
      Vt.stick (w.feed Render.leaveAnsi) =
        { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
          so := false, alt := false } ∧
      (w.feed Render.leaveAnsi).getPen = ({} : Vt.Pen) ∧
      (w.feed Render.leaveAnsi).windowTitle = "" := by
  obtain ⟨_, modes, sticky, pen, title⟩ := Render.leave_canonical_all w h2
  obtain ⟨ground, settled, _⟩ := Render.leave_boundary_title w
  exact ⟨by simp [Vt.Vt.atBoundary, ground, settled], modes, sticky, pen, title⟩

theorem leave_canonical_all_rejects_escape :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          (w.feed ([0x1B] : Render.Bytes)).atBoundary = true ∧
            (w.feed ([0x1B] : Render.Bytes)).getModes = ({} : Vt.Modes) ∧
            Vt.stick (w.feed ([0x1B] : Render.Bytes)) =
              { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                so := false, alt := false } ∧
            (w.feed ([0x1B] : Render.Bytes)).getPen = ({} : Vt.Pen) ∧
            (w.feed ([0x1B] : Render.Bytes)).windowTitle = "" := by
  intro h
  exact absurd (h (Vt.Vt.init 2 2) (by decide +kernel)).1 (by decide +kernel)

theorem leave_canonical_all_rejects_without_paste :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          (w.feed (Render.leaveWithout .paste)).atBoundary = true ∧
            (w.feed (Render.leaveWithout .paste)).getModes = ({} : Vt.Modes) ∧
            Vt.stick (w.feed (Render.leaveWithout .paste)) =
              { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                so := false, alt := false } ∧
            (w.feed (Render.leaveWithout .paste)).getPen = ({} : Vt.Pen) ∧
            (w.feed (Render.leaveWithout .paste)).windowTitle = "" := by
  intro h
  -- bracketed paste on (`CSI ? 2004 h`), which the handback turns off with `?2004l` alone
  exact
    absurd
      (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x30, 0x34, 0x68])
          (by decide +kernel)).2.1
      (by decide +kernel)

theorem leave_canonical_all_rejects_without_main_screen :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          (w.feed (Render.leaveWithout .mainScreen)).atBoundary = true ∧
            (w.feed (Render.leaveWithout .mainScreen)).getModes = ({} : Vt.Modes) ∧
            Vt.stick (w.feed (Render.leaveWithout .mainScreen)) =
              { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                so := false, alt := false } ∧
            (w.feed (Render.leaveWithout .mainScreen)).getPen = ({} : Vt.Pen) ∧
            (w.feed (Render.leaveWithout .mainScreen)).windowTitle = "" := by
  intro h
  -- the alternate screen (`CSI ? 1049 h`), which the handback leaves with `?1049l` alone
  have sticky :=
    (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x34, 0x39, 0x68])
        (by decide +kernel)).2.2.1
  exact absurd (congrArg Vt.Sticky.alt sticky) (by decide +kernel)

theorem leave_canonical_all_rejects_without_pen :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          (w.feed (Render.leaveWithout .pen)).atBoundary = true ∧
            (w.feed (Render.leaveWithout .pen)).getModes = ({} : Vt.Modes) ∧
            Vt.stick (w.feed (Render.leaveWithout .pen)) =
              { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                so := false, alt := false } ∧
            (w.feed (Render.leaveWithout .pen)).getPen = ({} : Vt.Pen) ∧
            (w.feed (Render.leaveWithout .pen)).windowTitle = "" := by
  intro h
  -- a bold pen (`SGR 1`), which the handback resets with `SGR 0` alone
  exact
    absurd (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5B, 0x31, 0x6D]) (by decide +kernel)).2.2.2.1
      (by decide +kernel)

theorem leave_canonical_all_rejects_without_title :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          (w.feed (Render.leaveWithout .title)).atBoundary = true ∧
            (w.feed (Render.leaveWithout .title)).getModes = ({} : Vt.Modes) ∧
            Vt.stick (w.feed (Render.leaveWithout .title)) =
              { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                so := false, alt := false } ∧
            (w.feed (Render.leaveWithout .title)).getPen = ({} : Vt.Pen) ∧
            (w.feed (Render.leaveWithout .title)).windowTitle = "" := by
  intro h
  -- a title (`OSC 2 ; x BEL`), which the handback clears with the empty title alone
  exact
    absurd
      (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07]) (by decide +kernel)).2.2.2.2
      (by decide +kernel)

theorem leave_canonical_all_rejects_earlier :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          (w.feed Render.earlier).atBoundary = true ∧
            (w.feed Render.earlier).getModes = ({} : Vt.Modes) ∧
            Vt.stick (w.feed Render.earlier) =
              { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                so := false, alt := false } ∧
            (w.feed Render.earlier).getPen = ({} : Vt.Pen) ∧
            (w.feed Render.earlier).windowTitle = "" := by
  intro h
  -- reverse video, which the earlier handback leaves on
  have modes := (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5B, 0x3F, 0x35, 0x68]) (by decide +kernel)).2.1
  exact absurd (congrArg Vt.Modes.reverseVideo modes) (by decide +kernel)

theorem leave_titles_last (w : Vt.Vt) (k : Nat) (h : k < (Render.leaveFrom w.atBoundary).length) :
    (w.feed ((Render.leaveFrom w.atBoundary).take k)).windowTitle = w.windowTitle :=
  Render.leave_titles_last_holds w k h

theorem leave_titles_last_rejects_st_first :
    ¬∀ (w : Vt.Vt) (k : Nat),
        k < (Render.stFirst w.atBoundary).length →
          (w.feed ((Render.stFirst w.atBoundary).take k)).windowTitle = w.windowTitle := by
  intro h
  -- a program's `OSC 2 ; A`, cut short: the handback's ST ends it, and the title is `A` until the
  -- handback's own empty title
  exact
    absurd (h ((Vt.Vt.init 1 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x41]) 2 (by decide +kernel))
      (by decide +kernel)

end Terminal
