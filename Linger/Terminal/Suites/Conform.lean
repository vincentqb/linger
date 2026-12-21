module

public import Verify.Harness
public import Terminal.CoreSpec
import Terminal.CoreCode.Vt

public section

/-! # Linger.Terminal.Suites.Conform — the emulator against the reference, and against tmux

One fixture of the reference's core sequences, `fixture`, fed through the real emulator as the
daemon feeds a session's output. The emulator must show what the reference model
(`Terminal.Vt.Ref`) computes for it, cell by cell with each cell's pen, with the cursor, the pen
and the title, and it must show what tmux 3.8 showed for the same bytes, captured once with
`tmux capture-pane` on a 10×6 pane: an independent emulator, since no X server on the host runs
xterm. The fixture keeps to what tmux and the reference agree on: it enters no alternate screen
and runs no IL or DL, whose cursor tmux leaves where ECMA-48 moves it to the line home. Beside it,
DECSTBM with each parameter written 0 (`CSI 0 ; 0 r`), which the reference writes with none
(`CSI r`): it makes the whole screen the scroll region and homes the cursor, as the VT510 reads a
parameter of 0 as its default, where tmux 3.8 reads its bottom as 1 and keeps the region. Then
xterm's ED 3, Erase Saved Lines (`CSI 3 J`), which the reference leaves out: fed a screen with a
row of history, it empties the history and leaves the rows and the cursor as they were. And three
sequences linger does not implement, which do nothing: xterm's XTSMGRAPHICS
(`CSI ? 1 ; 1 ; 0 S`) and XTHIMOUSE (`CSI 2 ; 1 ; 1 ; 1 ; 2 T`), whose final bytes are SU's and
SD's, scroll nothing, and a private marker after a sequence's first byte voids the sequence, as
xterm's parser ignores it: `CSI 1 ? h` sets no mode, nor `CSI > ? 25 l` resets one.

Then what the advertised terminal draws, each as the standard that defines it says or, where it is
silent, as the reference model reads it, against the reference's own bytes: REP (`CSI Pn b`)
repeats the character before it, at most a screenful of times, and nothing after DEL, a control or
a sequence, REP among them; DECSTR (`CSI ! p`) resets the pen, the modes it names, the region, the
saved cursor and the character sets, keeping autowrap on and the cursor where it is; RIS (`ESC c`)
erases the history and what XTSAVE saved and keeps the title; SGR 8 and 28 conceal and reveal, 21
underlines doubly and 24 ends both underlines, and `4:0` to `4:5` set the underline's style, no
sub-parameter read as a parameter of its own; DEC Special Graphics draws the VT100's table, `_` as a
blank and `0` as itself; `CSI s` with a parameter does nothing and `CSI u` with one restores as
DECRC does; HP's memory lock and unlock (`ESC l`, `ESC m`) do nothing; after autowrap is set again,
a print over a hold laid with autowrap off overwrites the last column; DECRC and leaving the
alternate screen with 1049 restore the character sets, and a row saved above the scroll region under
origin mode; CAN and SUB cancel a sequence or a string, SUB drawing `␦`; a C1 control is ignored;
inside a sequence a byte from A0 to FE reads as the byte 0x80 below it, a C1 byte waits for the byte
after it and FF drops the sequence; after a string's ESC a control executes, `\` and, in an OSC, BEL
end the string, and any other byte abandons it; and malformed UTF-8 prints one U+FFFD for each
maximal subpart, a format character attaching to the character before it. -/

namespace Linger.Terminal.Suites.Conform

open Verify.Harness
open Terminal.Vt Terminal.Vt.Ref

/-- The fixture: printing with autowrap and a deferred wrap at the right margin, CR, LF, HT, BS,
the cursor movements, ICH, DCH, ECH, EL, ED, SGR with 8, 256 and 24-bit colours, DECSC and DECRC,
DECSTBM with IND and RI inside the region, DECAWM off and on, and an OSC 2 title. -/
def fixture : List Seq :=
  [.print 'h', .print 'i', .cr, .lf, .sgr [.bold, .fg8 1], .print 'X', .sgr [], .ht, .print 'T',
    .cup 3 2, .print 'a', .print 'b', .print 'c', .cub 2, .el 0, .cup 1 9, .print 'w', .print 'r',
    .print 'p', .bs, .print 'Q', .cup 2 4, .ich 2, .print 'Z', .cha 1, .dch 1, .vpa 4, .print 'v',
    .ech 3, .cuf 1, .print 'f', .cuu 1, .print 'u', .cud 5, .print 'd', .decsc, .cup 1 1,
    .sgr [.inverse, .bg256 200, .fgRgb 1 2 3], .print 'R', .decrc, .print 'S', .decstbm 2 4,
    .cup 4 1, .lf, .print 'q', .ri, .ri, .ri, .print 'r', .decstbm 0 0, .cup 6 1, .print 'e', .el 2,
    .print 'E', .cup 5 3, .ed 0, .cup 1 5, .ed 1, .set .wrap false, .cup 2 1, .print '1',
    .print '2', .print '3', .print '4', .print '5', .print '6', .print '7', .print '8', .print '9',
    .print '0', .print '!', .set .wrap true, .ind, .title false "fixture"]

/-- The screen a fresh terminal of this size shows, as the reference holds it: blank, homed, the
default pen and modes, the whole screen as the region, a tab stop every eight columns and an
empty history that keeps the emulator's `sbCap` rows. -/
def fresh (cols rows : Nat) : Screen :=
  { cols, rows, cell := fun _ _ => {}, x := 0, y := 0, pending := false, pen := {}, modes := {},
    top := 0, bot := rows - 1, tabs := fun i => i % 8 == 0 && i != 0, saved := {}, main := none,
    title := "", bell := false, cap := sbCap }

/-- What tmux 3.8 showed for the fixture's bytes on a 10×6 pane: its rows, as `capture-pane -p`
printed them padded to the width, the cursor and the title. -/
def tmuxRows :
    List
      String := ["        wr", "123456789!", " a u      ", "v f       ", "          ", "          "]

/-- …the cursor tmux reported, column then row. -/
def tmuxCursor : Nat × Nat := (9, 2)

/-- A row's characters. -/
def rowChars (row : Row) (cols : Nat) : String :=
  String.ofList ((List.range cols).map fun x => (row.getD x default).base)

/-- The base character of a terminal's cell. -/
def baseAt (v : Vt) (x y : Nat) : Char := ((v.getRow y).getD x default).base

/-- What the advertised terminal draws: REP, DECSTR, RIS, the SGR attributes and underline
styles, DEC Special Graphics, `CSI s` and `CSI u` with a parameter, HP's memory lock, a print over
a hold laid with autowrap off, the character sets DECRC and 1049 restore, and what it makes of CAN,
SUB, a C1 control, a high byte inside a sequence, the byte after a string's ESC and malformed
UTF-8. -/
def drawn : IO Unit := do
  let rep := (Vt.init 4 2).feed ([0x61] ++ Seq.bytes (.rep 2))
  let capped := (Vt.init 2 2).feed ([0x61] ++ Seq.bytes (.rep 65535))
  expect
      (rowChars (rep.getRow 0) 4 == "aaa " && rep.cursorPos == (3, 0) &&
        capped.scrollback.length == 1 &&
        rowChars (capped.getRow 0) 2 == "aa" &&
        rowChars (capped.getRow 1) 2 == "a " &&
        capped.cursorPos == (1, 1))
      "REP repeats the character before it, as ECMA-48 says, at most a screenful of times: a then CSI 2 b prints aaa, and a then CSI 65535 b on a 2×2 screen prints four more a"
  let afterDel := (Vt.init 4 2).feed ([0x61, 0x7F] ++ Seq.bytes (.rep 1))
  let afterLf := (Vt.init 4 2).feed ([0x61, 0x0A] ++ Seq.bytes (.rep 1))
  let afterSeq := (Vt.init 4 2).feed ([0x61] ++ Seq.bytes .decsc ++ Seq.bytes (.rep 1))
  let twice := (Vt.init 4 2).feed ([0x61] ++ Seq.bytes (.rep 1) ++ Seq.bytes (.rep 1))
  expect
      (rowChars (afterDel.getRow 0) 4 == "a   " && rowChars (afterLf.getRow 1) 4 == "    " &&
        rowChars (afterSeq.getRow 0) 4 == "a   " &&
        rowChars (twice.getRow 0) 4 == "aa  ")
      "REP repeats nothing after DEL, a control or a sequence, REP among them, as in xterm"
  let set :=
    [0x61, 0x62] ++ Seq.bytes (.sgr [.bold, .faint]) ++ Seq.bytes (.set .wrap false) ++
      csi [4] 0x68 ++
      [0x1B, 0x5B, 0x3F, 0x31, 0x68] ++
      [0x1B, 0x3D] ++
      Seq.bytes (.set .cursor false) ++
      [0x1B, 0x5B, 0x32, 0x20, 0x71] ++
      Seq.bytes (.decstbm 2 3) ++
      [0x1B, 0x5B, 0x3F, 0x36, 0x68] ++
      Seq.bytes (.cup 1 3) ++
      Seq.bytes .decsc ++
      Seq.bytes (.designate false true) ++
      Seq.bytes (.designate true true) ++
      Seq.bytes (.shift true)
  let soft := (Vt.init 4 3).feed (set ++ Seq.bytes .decstr)
  let m := soft.getModes
  let homed := soft.feed (Seq.bytes .decrc)
  expect
      (soft.getPen == {} && m.wrap && !m.origin && !m.insert && m.cursorVisible && !m.appCursor &&
        !m.appKeypad &&
        m.cursorShape == 0 &&
        (stick soft).top == 0 &&
        (stick soft).bot == 2 &&
        !(stick soft).g0 &&
        !(stick soft).g1 &&
        !(stick soft).so &&
        soft.cursorPos == (2, 1) &&
        rowChars (soft.getRow 0) 4 == "ab  " &&
        homed.cursorPos == (0, 0))
      "DECSTR resets the pen, the modes, the region, the saved cursor and the character sets, as DEC STD 070 says, keeps autowrap on, as the terminfo entry's am, and leaves the cursor and the screen"
  let titled :=
    (Vt.init 4 2).feed
      (Seq.bytes (.title false "t") ++ Seq.bytes (.save [7]) ++
        [0x61, 0x0D, 0x0A, 0x62, 0x0D, 0x0A, 0x63])
  let reset := titled.feed (Seq.bytes .ris)
  expect
      (titled.scrollback.length == 1 && titled.getSlots.wrap && reset.scrollback.isEmpty &&
        reset.getSlots == ({} : Slots) &&
        reset.windowTitle == "t" &&
        rowChars (reset.getRow 0) 4 == "    " &&
        reset.cursorPos == (0, 0))
      "RIS erases the history, as xterm's does, empties what XTSAVE saved, as Ghostty's, kitty's and VTE's do, and keeps the window title, as Ghostty's, kitty's and tmux's do"
  let pen (bytes : List UInt8) : Pen := ((Vt.init 2 1).feed bytes).getPen
  let p8 := pen (Seq.bytes (.sgr [.conceal]))
  let p28 := pen (Seq.bytes (.sgr [.conceal]) ++ Seq.bytes (.sgr [.reveal]))
  let p21 := pen (Seq.bytes (.sgr [.bold]) ++ Seq.bytes (.sgr [.doubleUnderline]))
  let p24 :=
    pen (Seq.bytes (.sgr [.underline, .doubleUnderline]) ++ Seq.bytes (.sgr [.notUnderlined]))
  expect
      (p8.conceal && !p28.conceal && p21.doubleUnderline && p21.bold && !p21.underline &&
        !p24.underline &&
        !p24.doubleUnderline)
      "SGR 8 conceals and 28 reveals, SGR 21 underlines doubly and keeps bold, as ECMA-48 says, and SGR 24 ends both underlines"
  let u2 := pen (Seq.bytes (.underlineStyle 2))
  let u3 := pen (Seq.bytes (.underlineStyle 3))
  let u0 := pen (Seq.bytes (.sgr [.underline]) ++ Seq.bytes (.underlineStyle 0))
  expect
      (u2.doubleUnderline && !u2.underline && !u2.dim && u3.underline && !u3.doubleUnderline &&
        !u3.italic &&
        !u0.underline &&
        !u0.doubleUnderline)
      "SGR 4:2 underlines doubly, 4:3 singly and 4:0 not at all, as kitty's underline styles, and no sub-parameter reads as a parameter of its own: 4:2 is not faint, nor 4:3 italic"
  let graphics := (Vt.init 4 1).feed (Seq.bytes (.designate false true) ++ [0x5F, 0x30, 0x70, 0x7B])
  expect
      (baseAt graphics 0 0 == ' ' && baseAt graphics 1 0 == '0' && baseAt graphics 2 0 == '⎻' &&
        baseAt graphics 3 0 == 'π')
      "DEC Special Graphics draws the VT100's table: _ as a blank, 0 as itself, p as scan line 3 and { as pi"
  let moved :=
    (Vt.init 4 2).feed
      (Seq.bytes .decsc ++ [0x61] ++ Seq.bytes (.scosc [1]) ++ [0x62] ++ Seq.bytes (.scorc [1]))
  expect (moved.cursorPos == (0, 0))
      "CSI s with a parameter saves nothing, as Ghostty, kitty and xterm read it without left and right margins, and CSI u with one restores what DECSC saved, as DEC STD 070 ignores the parameter"
  let locked :=
    (Vt.init 2 3).feed
      ([0x61, 0x0D, 0x0A] ++ [0x1B, 0x6C] ++ [0x62, 0x0D, 0x0A, 0x63, 0x0D, 0x0A, 0x64])
  let unlocked := locked.feed ([0x1B, 0x6D] ++ [0x0D, 0x0A, 0x65])
  expect
      (rowChars (locked.getRow 0) 2 == "b " && rowChars (locked.getRow 1) 2 == "c " &&
        rowChars (locked.getRow 2) 2 == "d " &&
        locked.scrollback.length == 1 &&
        rowChars (unlocked.getRow 0) 2 == "c " &&
        unlocked.scrollback.length == 2)
      "ESC l and ESC m do nothing, as Ghostty, kitty, VTE and tmux ignore HP's memory lock and unlock: the rows above the cursor scroll"
  let held :=
    (Vt.init 3 1).feed
      (Seq.bytes (.set .wrap false) ++ [0x61, 0x62, 0x63] ++ Seq.bytes (.set .wrap true) ++ [0x64])
  expect
      (rowChars (held.getRow 0) 3 == "abd" && held.scrollback.isEmpty && held.cursorPos == (2, 0))
      "after autowrap is set again, a print over a hold laid with autowrap off overwrites the last column, as DEC STD 070's D.6 and tmux have it: CSI ? 7 l abc CSI ? 7 h d on a 3×1 screen shows abd"
  let restored :=
    (Vt.init 2 1).feed
      (Seq.bytes (.designate false true) ++ Seq.bytes .decsc ++
        Seq.bytes (.designate false false) ++
        Seq.bytes .decrc ++
        [0x71])
  let left :=
    (Vt.init 2 1).feed
      (Seq.bytes (.set .alt true) ++ Seq.bytes (.designate false true) ++
        Seq.bytes (.set .alt false) ++
        [0x71])
  expect (baseAt restored 0 0 == '─' && baseAt left 0 0 == 'q')
      "DECRC and leaving the alternate screen with 1049 restore the character sets DECSC and 1049 saved, as DEC and xterm do"
  let restoredAbove :=
    (Vt.init 1 5).feed
      (Seq.bytes (.set .origin true) ++ Seq.bytes .decsc ++ Seq.bytes (.decstbm 3 5) ++
        Seq.bytes .decrc)
  let leftAbove :=
    (Vt.init 1 5).feed
      (Seq.bytes (.set .origin true) ++ Seq.bytes (.set .alt true) ++ Seq.bytes (.decstbm 3 5) ++
        Seq.bytes (.set .alt false))
  expect
      (restoredAbove.cursorPos == (0, 0) && restoredAbove.getModes.origin &&
        (stick restoredAbove).top == 2 &&
        leftAbove.cursorPos == (0, 0) &&
        leftAbove.getModes.origin &&
        (stick leftAbove).top == 2)
      "DECRC and leaving the alternate screen with 1049 restore a row saved above the scroll region under origin mode, as Ghostty, kitty, VTE and tmux restore it"
  let red (v : Vt) : Bool := ((v.getRow 0).getD 0 default).pen.fg == .idx 1
  let cancelled := (Vt.init 4 1).feed [0x1B, 0x5B, 0x33, 0x31, 0x18, 0x6D]
  let escCancelled := (Vt.init 4 1).feed [0x61, 0x1B, 0x18, 0x62]
  expect
      (rowChars (cancelled.getRow 0) 4 == "m   " && cancelled.getPen == {} &&
        rowChars (escCancelled.getRow 0) 4 == "ab  " &&
        cancelled.atBoundary)
      "CAN cancels a sequence in progress and prints nothing, as ECMA-48 says: ESC [ 3 1 CAN m prints m in the default pen"
  let subbed := (Vt.init 4 1).feed ([0x1B, 0x5B, 0x33, 0x1A] ++ Seq.bytes (.rep 1))
  let subTitled := (Vt.init 4 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1A]
  expect
      (rowChars (subbed.getRow 0) 4 == "\u2426   " && subbed.cursorPos == (1, 0) &&
        rowChars (subTitled.getRow 0) 4 == "\u2426   " &&
        subTitled.windowTitle == "")
      "SUB cancels a sequence or a string and prints ␦, as xterm draws it, which REP does not repeat"
  let c1 := (Vt.init 4 1).feed ([0x61, 0xC2, 0x85, 0x62, 0xC2, 0x9B] ++ Seq.bytes (.rep 1))
  expect (rowChars (c1.getRow 0) 4 == "ab  " && c1.cursorPos == (2, 0))
      "a C1 control, U+0080 to U+009F, is ignored, as xterm ignores one in UTF-8 mode, and REP repeats nothing after it"
  let folded := (Vt.init 4 1).feed [0x1B, 0x5B, 0xB3, 0xB1, 0x6D, 0x58]
  let escFolded := (Vt.init 4 1).feed [0x61, 0x1B, 0xB7, 0x0D, 0x1B, 0xB8, 0x62]
  expect (red folded && baseAt folded 0 0 == 'X' && rowChars (escFolded.getRow 0) 4 == "ab  ")
      "inside a sequence a byte from A0 to FE reads as the byte 0x80 below it, as ECMA-48 §9 and xterm's decoder fold it: ESC [ B3 B1 m is SGR 31 and ESC B7 is DECSC"
  let kept := (Vt.init 4 1).feed [0x1B, 0x5B, 0x33, 0x9B, 0x31, 0x6D, 0x58]
  let dropped := (Vt.init 4 1).feed [0x1B, 0x5B, 0x33, 0x9B, 0x20, 0x58]
  let ended := (Vt.init 4 1).feed [0x1B, 0x5B, 0x33, 0xFF, 0x31, 0x6D]
  expect
      (red kept && rowChars (dropped.getRow 0) 4 == " X  " && !red dropped &&
        rowChars (ended.getRow 0) 4 == "1m  ")
      "a C1 byte inside a sequence is ignored before a byte from 21 to 7F and drops the sequence before any other, and FF drops it, as xterm reads one read"
  let stEnded :=
    (Vt.init 4 1).feed [0x61, 0x62, 0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C, 0x63]
  let belEnded := (Vt.init 4 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x79, 0x1B, 0x07]
  let abandoned :=
    (Vt.init 4 1).feed [0x61, 0x1B, 0x5D, 0x32, 0x3B, 0x7A, 0x1B, 0x37, 0x0D, 0x1B, 0x38, 0x62]
  expect
      (stEnded.windowTitle == "x" && rowChars (stEnded.getRow 0) 4 == "cb  " &&
        belEnded.windowTitle == "y" &&
        abandoned.windowTitle == "" &&
        rowChars (abandoned.getRow 0) 4 == "ab  ")
      "after a string's ESC, as in xterm, a C0 control executes and \\ still ends the string, BEL ends an OSC, and any other byte abandons the string and begins its own escape sequence"
  let subparts := (Vt.init 8 1).feed [0x61, 0xE2, 0x82, 0x62, 0xF0, 0x80, 0x80, 0x41]
  let marked := (Vt.init 4 1).feed [0x61, 0xE2, 0x80, 0x8E, 0x62]
  expect
      (rowChars (subparts.getRow 0) 8 == "a\uFFFDb\uFFFD\uFFFD\uFFFDA " &&
        ((marked.getRow 0).getD 0 default).marks == ['\u200E'] &&
        baseAt marked 1 0 == 'b' &&
        marked.cursorPos == (2, 0))
      "malformed UTF-8 prints one U+FFFD for each maximal subpart, as Unicode §3.9 says, and a format character such as U+200E attaches to the character before it, taking no column, as xterm's tables make it zero width"

/-- The checks: the emulator against the reference, cell by cell, and against tmux, its DECSTBM
of zeros and its ED 3 against xterm's, the sequences it does not implement, which do nothing, and
what the advertised terminal draws (`drawn`). -/
def checks : IO Unit := do
  let bytes := fixture.flatMap Seq.bytes
  let v := (Vt.init 10 6).feed bytes
  let r := fixture.foldl Seq.apply (fresh 10 6)
  let cells :=
    (List.range 6).all fun y =>
      (List.range 10).all fun x => (v.getRow y).getD x default == r.cell x y
  expect
      (cells && v.cursorPos == (r.x, r.y) && v.getPen == r.pen && v.getModes == r.modes &&
        v.windowTitle == r.title &&
        v.atBoundary)
      "the emulator shows the reference's cells, pens, cursor, modes and title for the fixture"
  expect
      ((List.range 6).map (fun y => rowChars (v.getRow y) 10) == tmuxRows &&
        v.cursorPos == tmuxCursor &&
        v.windowTitle == "fixture")
      "the emulator shows what tmux 3.8 showed for the fixture's bytes"
  let narrowed := (Vt.init 4 3).feed (Seq.bytes (.decstbm 2 3) ++ Seq.bytes (.cup 3 2))
  let zeros := narrowed.feed (csi [0, 0] 0x72)
  expect
      ((stick narrowed).top == 1 && (stick narrowed).bot == 2 && (stick zeros).top == 0 &&
        (stick zeros).bot == 2 &&
        zeros.cursorPos == (0, 0) &&
        Seq.bytes (.decstbm 0 0) == csi [] 0x72)
      "CSI 0 ; 0 r, DECSTBM with each parameter 0, makes the whole screen the scroll region and homes the cursor, as xterm reads it, and the reference writes it CSI r, which tmux 3.8 reads so too"
  let scrolled :=
    (Vt.init 4 2).feed
      (([.print 'a', .print 'b', .cr, .lf, .print 'c', .print 'd', .cr, .lf, .print 'e',
              .print 'f'] :
            List Seq).flatMap
        Seq.bytes)
  let erased := scrolled.feed (csi [3] 0x4A)
  expect
      (scrolled.scrollback.length == 1 && rowChars (scrolled.getRow 0) 4 == "cd  " &&
        rowChars (scrolled.getRow 1) 4 == "ef  " &&
        (List.range 2).all (fun y => erased.getRow y == scrolled.getRow y) &&
        erased.cursorPos == scrolled.cursorPos &&
        erased.scrollback.isEmpty)
      "CSI 3 J erases the saved lines and keeps the screen's rows and the cursor, as xterm's ED 3 does"
  let full :=
    (Vt.init 4 2).feed
      (([.print 'a', .print 'b', .cr, .lf, .print 'c', .print 'd'] : List Seq).flatMap Seq.bytes)
  let asked := full.feed (Terminal.Stream.Token.csi (some 0x3F) [1, 1, 0] 0x53).bytes
  expect
      (full.scrollback.isEmpty && rowChars (full.getRow 0) 4 == "ab  " &&
        rowChars (full.getRow 1) 4 == "cd  " &&
        (List.range 2).all (fun y => asked.getRow y == full.getRow y) &&
        asked.cursorPos == full.cursorPos &&
        asked.getPen == full.getPen &&
        asked.getModes == full.getModes &&
        asked.scrollback.isEmpty)
      "CSI ? 1 ; 1 ; 0 S, xterm's XTSMGRAPHICS, scrolls nothing into the history and keeps the rows, the cursor, the pen and the modes"
  let late :=
    (Vt.init 4 2).feed
      ([0x1B, 0x5B, 0x31, 0x3F, 0x68] ++ [0x1B, 0x5B, 0x3E, 0x3F, 0x32, 0x35, 0x6C])
  expect (late.getModes == (Vt.init 4 2).getModes && late.atBoundary)
      "a marker after a sequence's first byte voids it, as in xterm: CSI 1 ? h leaves DECCKM off and CSI > ? 25 l leaves the cursor shown"
  let tracked := full.feed (csi [2, 1, 1, 1, 2] 0x54)
  expect
      ((List.range 2).all (fun y => tracked.getRow y == full.getRow y) &&
        tracked.cursorPos == full.cursorPos &&
        tracked.scrollback.isEmpty)
      "CSI 2 ; 1 ; 1 ; 1 ; 2 T, xterm's XTHIMOUSE, scrolls nothing down and keeps the rows and the cursor"
  drawn

end Linger.Terminal.Suites.Conform
