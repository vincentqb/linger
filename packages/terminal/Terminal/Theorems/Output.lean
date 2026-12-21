module

public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Replay
public import Terminal.CoreCode.Title
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Wrong
public import Terminal.CoreSpec.Controls
public import Terminal.CoreSpec.Keys
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Cut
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
import all Terminal.Proofs.Render.Tabs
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
import all Terminal.Proofs.Cut
import all Terminal.Proofs.Lockstep
import all Terminal.Proofs.Reads
import all Terminal.Proofs.Hidden
import all Terminal.Proofs.Keys
import all Terminal.Proofs.Erasing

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

theorem writes_stated (v : Vt.Parser) (title : String) (width : Nat) :
    Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
      Title.update v title =
        (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
      Render.leaveAnsi width = (Render.handback width).flatMap Render.Write.bytes ∧
      ∀ (b : Bool),
        Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes :=
  ⟨Title.ansi_stated title, Title.update_stated v title, Render.leave_stated width,
    Render.leaveFrom_stated width⟩

theorem writes_stated_rejects_escape :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.passesEscape title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- `ESC \` would end the title, and `ESC ] 52 ; c ; aGk= ESC \` set the clipboard to `hi`
  exact
    absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "\x1b\\\x1b]52;c;aGk=\x1b\\" 0).1 (by decide +kernel)

theorem writes_stated_rejects_bell :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.passesBell title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- BEL would end the title at `x`, and `y` show as text
  exact absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "x\x07y" 0).1 (by decide +kernel)

theorem writes_stated_rejects_c1 :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.passesC1 title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- a terminal that executes C1 controls would end the title at U+009C, ST, and take U+009D, OSC,
  -- `52;c;aGk=` and U+009C for a write of `hi` to the clipboard
  exact
    absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "\u009C\u009D52;c;aGk=\u009C" 0).1 (by decide +kernel)

theorem writes_stated_rejects_split :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.splits title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  have e :=
    (h (Vt.Parser.of (Vt.Vt.init 1 1))
        (String.ofList (List.replicate 499 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat)) 0).1
  rw [Title.splits, Title.shown, String.toList_ofList, ← Cut.glyphs_eq] at e
  exact absurd e (by decide +kernel)

theorem writes_stated_rejects_eager :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.eager v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- after `ESC [ 3`, the start of a program's `ESC [ 31 m`, the title's ESC would cut the SGR
  -- short, and the program's `1m` would show as text
  exact
    absurd (h ((Vt.Parser.of (Vt.Vt.init 1 1)).feed [0x1B, 0x5B, 0x33]) "linger" 0).2.1
      (by decide +kernel)

theorem writes_stated_rejects_soft_reset :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.softReset Render.leaveAnsi width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  have same := congrArg List.length (h (Vt.Parser.of (Vt.Vt.init 1 1)) "" 0).2.2.1
  rw [Render.softReset, Render.leave_stated, List.length_append] at same
  simp [Render.Write.bytes] at same

theorem writes_stated_rejects_earlier :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.earlier width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- the handback linger wrote before it ended a hyperlink and reset reverse video, the cursor's
  -- blinking, X10's mouse reports, a synchronized update, the margins,
  -- the colours and the tab stops
  exact absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "" 0).2.2.1 (by decide +kernel)

theorem writes_stated_rejects_without_margins :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveWithout .margins width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- the handback without `?69l`, after which a program's left and right margins outlast it
  exact absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "" 0).2.2.1 (by decide +kernel)

theorem writes_stated_rejects_without_visit :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveWithout .alternateScreen width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- the handback without the visit's `?1049h`, after which a terminal that keeps each screen's
  -- tab stops apart keeps those a program set on its alternate screen
  exact absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "" 0).2.2.1 (by decide +kernel)

theorem writes_stated_rejects_stops_late :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.stopsLate width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- the handback without the DECST8C of its visit to the alternate screen
  exact absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "" 0).2.2.1 (by decide +kernel)

theorem writes_stated_rejects_link_first :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveMoved .link .mainScreen width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- the handback with the end of a hyperlink before `?1049l`, at which tmux gives back the
  -- hyperlink it saved at `?1049h`
  exact absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "" 0).2.2.1 (by decide +kernel)

theorem writes_stated_rejects_without_palette :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveWithout .palette width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- the handback without `OSC 104`, after which a program's palette outlasts it
  exact absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "" 0).2.2.1 (by decide +kernel)

theorem writes_stated_rejects_without_foreground :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveWithout .foreground width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- the handback without `OSC 110`, after which a program's default foreground outlasts it
  exact absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "" 0).2.2.1 (by decide +kernel)

theorem writes_stated_rejects_without_background :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveWithout .background width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- the handback without `OSC 111`, after which a program's default background outlasts it
  exact absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "" 0).2.2.1 (by decide +kernel)

theorem writes_stated_rejects_without_cursor_colour :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveWithout .cursorColour width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- the handback without `OSC 112`, after which a program's cursor colour outlasts it
  exact absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "" 0).2.2.1 (by decide +kernel)

theorem writes_stated_rejects_shape_first :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveMoved .shape .steady width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  intro h
  -- the handback with `0 SP q` before `?12l`, after which tmux, VTE and kitty hold the cursor
  -- steady
  exact absurd (h (Vt.Parser.of (Vt.Vt.init 1 1)) "" 0).2.2.1 (by decide +kernel)

theorem leave_canonical_all (w : Vt.Vt) (h2 : 2 ≤ w.rowCount) (width : Nat) :
    (w.feed (Render.leaveAnsi width)).atBoundary = true ∧
      (w.feed (Render.leaveAnsi width)).getModes = ({} : Vt.Modes) ∧
      Vt.stick (w.feed (Render.leaveAnsi width)) =
        { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
          so := false, alt := false } ∧
      (w.feed (Render.leaveAnsi width)).getPen = ({} : Vt.Pen) ∧
      (w.feed (Render.leaveAnsi width)).windowTitle = "" ∧
      (w.colCount ≤ 65536 →
        ∀ (tabs : Nat),
          ((w.feed (Render.leaveAnsi w.colCount)).feed
                (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
            min (8 * tabs) (w.colCount - 1)) := by
  obtain ⟨_, modes, sticky, pen, title⟩ := Render.leave_canonical_all w h2 width
  obtain ⟨ground, settled, _⟩ := Render.leave_boundary_title w width
  refine ⟨by simp [Vt.Vt.atBoundary, ground, settled], modes, sticky, pen, title, fun hc tabs => ?_⟩
  -- at the terminal's own width, a stop every eight columns, from which HT after CR moves
  obtain ⟨cols, ground', settled', stops⟩ := Render.leave_tabs w hc
  show
    ((w.feed (Render.leaveAnsi w.cols)).feed (0x0D :: List.replicate tabs 0x09)).cursor.x =
      min (8 * tabs) (w.cols - 1)
  rw [Vt.Reads.cr_tabs_x _ ground' settled'
      (by
        rw [cols]; exact stops)
      tabs,
    cols]

theorem leave_canonical_all_rejects_escape :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.escape width)).atBoundary = true ∧
              (w.feed (Render.escape width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.escape width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.escape width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.escape width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.escape w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  intro h
  exact absurd (h (Vt.Vt.init 2 2) (by decide +kernel) 0).1 (by decide +kernel)

theorem leave_canonical_all_rejects_without_paste :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.leaveWithout .paste width)).atBoundary = true ∧
              (w.feed (Render.leaveWithout .paste width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.leaveWithout .paste width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.leaveWithout .paste width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.leaveWithout .paste width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.leaveWithout .paste w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  intro h
  -- bracketed paste on (`CSI ? 2004 h`), which the handback turns off with `?2004l` alone
  exact
    absurd
      (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x30, 0x34, 0x68])
          (by decide +kernel) 0).2.1
      (by decide +kernel)

theorem leave_canonical_all_rejects_without_main_screen :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.leaveWithout .mainScreen width)).atBoundary = true ∧
              (w.feed (Render.leaveWithout .mainScreen width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.leaveWithout .mainScreen width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.leaveWithout .mainScreen width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.leaveWithout .mainScreen width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.leaveWithout .mainScreen w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  intro h
  -- the alternate screen (`CSI ? 1049 h`), which the handback leaves with `?1049l` alone
  have sticky :=
    (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x34, 0x39, 0x68]) (by decide +kernel)
        0).2.2.1
  exact absurd (congrArg Vt.Sticky.alt sticky) (by decide +kernel)

theorem leave_canonical_all_rejects_without_pen :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.leaveWithout .pen width)).atBoundary = true ∧
              (w.feed (Render.leaveWithout .pen width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.leaveWithout .pen width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.leaveWithout .pen width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.leaveWithout .pen width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.leaveWithout .pen w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  intro h
  -- a bold pen (`SGR 1`), which the handback resets with `SGR 0` alone
  exact
    absurd (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5B, 0x31, 0x6D]) (by decide +kernel) 0).2.2.2.1
      (by decide +kernel)

theorem leave_canonical_all_rejects_without_title :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.leaveWithout .title width)).atBoundary = true ∧
              (w.feed (Render.leaveWithout .title width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.leaveWithout .title width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.leaveWithout .title width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.leaveWithout .title width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.leaveWithout .title w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  intro h
  -- a title (`OSC 2 ; x BEL`), which the handback clears with the empty title alone
  exact
    absurd
      (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07]) (by decide +kernel)
          0).2.2.2.2.1
      (by decide +kernel)

theorem leave_canonical_all_rejects_earlier :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.earlier width)).atBoundary = true ∧
              (w.feed (Render.earlier width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.earlier width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.earlier width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.earlier width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.earlier w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  intro h
  -- reverse video, which the earlier handback leaves on
  have modes := (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5B, 0x3F, 0x35, 0x68]) (by decide +kernel) 0).2.1
  exact absurd (congrArg Vt.Modes.reverseVideo modes) (by decide +kernel)

theorem leave_canonical_all_rejects_without_own_shape :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.leaveWithout .ownShape width)).atBoundary = true ∧
              (w.feed (Render.leaveWithout .ownShape width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.leaveWithout .ownShape width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.leaveWithout .ownShape width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.leaveWithout .ownShape width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.leaveWithout .ownShape w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  intro h
  -- a steady bar (`CSI 6 SP q`), which the handback without `7 SP q` leaves a blinking block, as
  -- `0 SP q` reads to xterm and to linger's terminal
  have modes := (h ((Vt.Vt.init 2 2).feed [0x1B, 0x5B, 0x36, 0x20, 0x71]) (by decide +kernel) 0).2.1
  exact absurd (congrArg Vt.Modes.cursorBlink modes) (by decide +kernel)

theorem leave_canonical_all_rejects_widthless :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.widthless width)).atBoundary = true ∧
              (w.feed (Render.widthless width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.widthless width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.widthless width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.widthless width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.widthless w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  intro h
  -- ten columns with stops at the fourth and the ninth alone (`CSI 3 g`, then `CSI 4 G` and HTS,
  -- and `CSI 9 G` and HTS), which DECST8C alone leaves to linger's terminal, so that HT after CR
  -- stops at the fourth column
  have tab :=
    (h
          ((Vt.Vt.init 10 2).feed
            [0x1B, 0x5B, 0x33, 0x67, 0x1B, 0x5B, 0x34, 0x47, 0x1B, 0x48, 0x1B, 0x5B, 0x39, 0x47,
              0x1B, 0x48])
          (by decide +kernel) 0).2.2.2.2.2
      (by decide +kernel) 1
  exact absurd tab (by decide +kernel)

theorem leave_titles_last (w : Vt.Vt) (width k : Nat)
    (h : k < (Render.leaveFrom w.atBoundary width).length) :
    (w.feed ((Render.leaveFrom w.atBoundary width).take k)).windowTitle = w.windowTitle :=
  Render.leave_titles_last_holds w width k h

theorem leave_titles_last_rejects_st_first :
    ¬∀ (w : Vt.Vt) (width k : Nat),
        k < (Render.stFirst w.atBoundary width).length →
          (w.feed ((Render.stFirst w.atBoundary width).take k)).windowTitle = w.windowTitle := by
  intro h
  -- a program's `OSC 2 ; A`, cut short: the handback's ST ends it, and the title is `A` until the
  -- handback's own empty title
  exact
    absurd (h ((Vt.Vt.init 1 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x41]) 0 2 (by decide +kernel))
      (by decide +kernel)

theorem leave_keys (width : Nat) : Keys.QuietsBoth (Render.leaveAnsi width) := by
  rw [Render.leave_stated width]
  exact Keys.handback_quiets width

theorem leave_keys_rejects_without_reset :
    ¬∀ (width : Nat), Keys.QuietsBoth (Render.leaveWithout .keysReset width) := by
  intro h
  -- the handback without `CSI > 4 m`, after which xterm keeps sending keys with their modifiers
  -- as a program set it to
  exact absurd (h 0 Keys.modified).1 (by decide +kernel)

theorem leave_keys_rejects_alt_flags_kept :
    ¬∀ (width : Nat), Keys.QuietsBoth (Render.altFlagsKept width) := by
  intro h
  -- the handback without the pop of its visit to the alternate screen, after which kitty keeps
  -- encoding keys there with the flags a program pushed
  exact absurd (h 0 Keys.pushedAlt).2 (by decide +kernel)

theorem leave_keys_rejects_main_flags_kept :
    ¬∀ (width : Nat), Keys.QuietsBoth (Render.mainFlagsKept width) := by
  intro h
  -- the handback without its pop on the main screen, after which kitty keeps encoding keys for
  -- the shell with the flags a program pushed
  exact absurd (h 0 Keys.pushedMain).1 (by decide +kernel)

theorem leave_history (w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt) (width : Nat) :
    (w.atBoundary = true →
        (Vt.keeping keeps keep Vt.Vt.feed w (Render.leaveFrom w.atBoundary width)).scrollback =
          w.scrollback) ∧
      (w.atBoundary = false →
        (Vt.keeping keeps keep Vt.Vt.feed w (Render.leaveFrom w.atBoundary width)).scrollback =
          (w.feed [0x18]).scrollback) := Render.leave_history_holds w keeps keep width

theorem leave_history_rejects_cleared :
    ¬∀ (w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt) (width : Nat),
        (w.atBoundary = true →
            (Vt.keeping keeps keep Vt.Vt.feed w
                  (Render.leaveCleared w.atBoundary width)).scrollback =
              w.scrollback) ∧
          (w.atBoundary = false →
            (Vt.keeping keeps keep Vt.Vt.feed w
                  (Render.leaveCleared w.atBoundary width)).scrollback =
              (w.feed [0x18]).scrollback) := by
  intro h
  -- a fresh cell, handed back with ED 2 first, to a cell that moves its screen into its history
  -- there, as VTE does: the line feed it writes there scrolls the cell's one row into its history
  exact
    absurd
      (congrArg List.length ((h (Vt.Vt.init 1 1) Vt.vteKeeps (fun u => u.feed [0x0A]) 0).1 rfl))
      (by decide +kernel)

end Terminal
