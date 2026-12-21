module

-- These fixtures read the fields they assert about and run compiled under `native_decide`.
import all Terminal.CoreCode.Vt
import Terminal.CoreCode.Render
meta import Terminal.CoreCode.Render
import Terminal.Tests.Relay
import all Terminal.Proofs.Conform.Screen

/-! # Vt behavior tests

The theorems say the emulator cannot crash or grow; these pin what it
actually *does* — golden semantics for the sequences real programs
emit. All `native_decide`: `Vt` ops are data-structure-heavy and the
kernel evaluator would crawl.
-/

namespace Terminal.Vt.Tests

open Terminal.Render

def feedStr (v : Vt) (s : String) : Vt := v.feedBytes s.toUTF8

def screen (cols rows : Nat) (s : String) : Vt := feedStr (Vt.init cols rows) s

def plain (row : Row) : String := (String.fromUTF8? ⟨(rowText row).toArray⟩).getD ""

/-- `rowText` builds bytes rather than a `String`, which does not reduce in the kernel, so
`linger capture --history`'s framing is provable (`Render.history_lines`). The
fixtures still read better against string literals, so the decode lives here in the
harness rather than in the production path. -/
def rowStr (v : Vt) (y : Nat) : String := plain (v.getRow y)

/-- Plain echo with newline: CR+LF discipline. -/
example : (let v := screen 10 3 "hi\r\nyo"
           rowStr v 0 == "hi" && rowStr v 1 == "yo"
             && v.cursor.x == 2 && v.cursor.y == 1) = true := by native_decide

/-- LF alone moves down without resetting the column. -/
example :
          (let v := screen 10 3 "ab\nc"
           rowStr v 0 == "ab" && rowStr v 1 == "  c") =
      true := by
  native_decide

/-- Wrap at the right margin (DECAWM), wrap-pending style: the cursor
holds at the margin until the next glyph. -/
example : (let v := screen 3 2 "abcd"
           rowStr v 0 == "abc" && rowStr v 1 == "d"
             && v.cursor.x == 1 && v.cursor.y == 1) = true := by native_decide

/-- With wrap off, glyphs overwrite the last column. -/
example :
          (let v := screen 3 2 "\x1b[?7labcd"
           rowStr v 0 == "abd" && v.cursor.y == 0) =
      true := by
  native_decide

/-- RM applies both DECCKM and DECAWM, including the visible no-wrap effect. -/
example :
    (let v := screen 3 2 "\x1b[?1h\x1b[?1;7labcd"
     !v.modes.appCursor && !v.modes.wrap && rowStr v 0 == "abd" && v.cursor.y == 0) =
      true := by
  native_decide

/-- SM applies every private mode, even after an unknown or omitted parameter. -/
example :
    (let v := screen 10 6 "\x1b[2;5r\x1b[?7;25l\x1b[?9999;;1;7;25;1004;1006;2004;6h"
     v.modes.appCursor && v.modes.wrap && v.modes.cursorVisible &&
       v.modes.focusEvents && v.modes.mouseEncoding == .sgr && v.modes.bracketedPaste &&
       v.modes.origin && v.cursor.y == 1) = true := by
  native_decide

/-- Standard SM reaches IRM after an unknown parameter; insertion moves cells. -/
example :
    (let v := screen 5 2 "abc\r\x1b[9999;4hX"
     v.modes.insert && rowStr v 0 == "Xabc") =
      true := by
  native_decide

/-- Standard RM reaches IRM too, returning printing to replacement. -/
example :
    (let v := screen 5 2 "abc\r\x1b[4h\x1b[9999;4lX"
     !v.modes.insert && rowStr v 0 == "Xbc") =
      true := by
  native_decide

/-- Mode order is observable: the last requested mouse mode wins, and DECOM
homes the cursor before a following DECSC saves it. -/
example :
    (let v := screen 10 6 "\x1b[2;5r\x1b[4;4H\x1b[?1000;1003;1002;6;1048h"
     v.modes.mouse == 1002 && v.modes.origin &&
       v.cursor.x == 0 && v.cursor.y == 1 &&
       v.saved.cur.x == 0 && v.saved.cur.y == 1) = true := by
  native_decide

/-- A later screen switch takes effect, and a repeated 1049 acts on the screen shown: the second
`?1049h` clears the alternate screen again, and each `?1049l` restores what DECSC saved for the
main screen, where `main` left the cursor. The switch keeps the cursor where it is, so `alt` is
written from column 4. -/
example :
    (let v := screen 10 3 "main\x1b[?1;1049;1049halt"
     let w := feedStr v "\x1b[?1;1049;1049l"
     v.inAlt && rowStr v 0 == "    alt" && !w.inAlt &&
       !w.modes.appCursor && rowStr w 0 == "main" && w.cursor.x == 4) = true := by
  native_decide

/-- CUP is 1-based; ED 2 clears. -/
example : (let v := screen 10 4 "xxxx\x1b[2J\x1b[3;2Hok"
           rowStr v 0 == "" && rowStr v 2 == " ok"
             && v.cursor.y == 2 && v.cursor.x == 3) = true := by native_decide

/-- VPA uses the scroll-region origin just as CUP does. The first row is `top`. -/
example :
    (let v := screen 10 6 "\x1b[2;5r\x1b[?6h\x1b[1d"
     v.modes.origin && v.top == 1 && v.bot == 4 && v.cursor.y == 1) = true := by
  native_decide

/-- VPA preserves the column, clears pending wrap, defaults omitted/zero to row
one, and clamps to the active origin's bottom. Without DECOM it uses the screen. -/
example :
    (let v := screen 10 6 "\x1b[2;5r\x1b[?6h0123456789"
     let omitted := feedStr v "\x1b[d"
      let zero := feedStr v "\x1b[0d"
      let clamped := feedStr v "\x1b[999d"
      let absolute := feedStr v "\x1b[?6l\x1b[4G\x1b[999d"
      v.cursor.pending && omitted.cursor.x == 9 && omitted.cursor.y == 1 &&
        !omitted.cursor.pending &&
        zero.cursor == omitted.cursor &&
        clamped.cursor.x == 9 &&
        clamped.cursor.y == 4 &&
        !clamped.cursor.pending &&
        absolute.cursor.x == 3 &&
        absolute.cursor.y == 5) =
      true := by
  native_decide

/-- DECRC and `?1049l` restore a row saved above the scroll region under the origin mode they
restore, and CUD from there stops at the region's bottom. -/
example :
    (let v := screen 1 5 "\x1b[?6h\x1b7\x1b[3;5r\x1b8"
     let w := screen 1 5 "\x1b[?6h\x1b[?1049h\x1b[3;5r\x1b[?1049l"
     v.modes.origin && v.top == 2 && v.cursor.y == 0 && w.modes.origin && w.top == 2 &&
       w.cursor.y == 0 && (feedStr v "\x1b[9B").cursor.y == 4) = true := by
  native_decide

/-- SGR survives into cells: fg color + bold recorded, reset clears. -/
example :
          (let v := screen 10 2 "\x1b[1;31mA\x1b[0mB"
           let a := v.getCell 0 0
           let b := v.getCell 1 0
           a.pen.bold && a.pen.fg == .idx 1 && !b.pen.bold && b.pen.fg == .default) =
      true := by
  native_decide

/-- An omitted first CUP parameter keeps its position and uses the row default. -/
example :
    (let v := screen 10 6 "\x1b[;5HX"
     v.cursor.y == 0 && v.cursor.x == 5 && (v.getCell 4 0).base == 'X') = true := by
  native_decide

/-- An empty first SGR parameter resets the pen before the following color. -/
example :
    (let v := screen 10 2 "\x1b[1m\x1b[;31mA"
     let a := v.getCell 0 0
     !a.pen.bold && a.pen.fg == .idx 1) = true := by
  native_decide

/-- A trailing empty SGR parameter resets the pen too. -/
example :
    (let v := screen 10 2 "\x1b[31;mA"
     (v.getCell 0 0).pen == ({} : Pen)) =
      true := by
  native_decide

/-- Empty parameters consume slots too. Overflow ignores the whole SGR sequence;
the next sequence starts with a fresh accumulator. -/
example :
    (let v := screen 10 2 "\x1b[1m\x1b[;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;mA\x1b[;31mB"
     let a := v.getCell 0 0
      let b := v.getCell 1 0
      a.pen.bold && !b.pen.bold && b.pen.fg == .idx 1) =
      true := by
  native_decide

/-- The thirtieth field still dispatches; only a thirty-first field overflows. -/
example :
    (let v := screen 10 2 "\x1b[1m\x1b[;;;;;;;;;;;;;;;;;;;;;;;;;;;;;mA"
     (v.getCell 0 0).pen == ({} : Pen)) =
      true := by
  native_decide

/-- A sequence with an intermediate byte overflows as one without does: with a thirty-first
field, omitted or not, DECSTR resets nothing and DECSCUSR sets no shape, where with thirty they
act. -/
example :
    (let v := screen 10 2 "\x1b[1m\x1b[2 q"
     (feedStr v "\x1b[;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;!p").pen == v.pen &&
       (feedStr v "\x1b[;;;;;;;;;;;;;;;;;;;;;;;;;;;;;!p").pen == ({} : Pen) &&
       (feedStr v "\x1b[;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;5 q").modes.cursorShape == 2 &&
       (feedStr v "\x1b[5;;;;;;;;;;;;;;;;;;;;;;;;;;;;;; q").modes.cursorShape == 2 &&
       (feedStr v "\x1b[5;;;;;;;;;;;;;;;;;;;;;;;;;;;;; q").modes.cursorShape == 5) =
      true := by
  native_decide

/-- A parameter byte after an intermediate byte, a digit, `;` or `:`, leaves a sequence with no
effect, as DEC's parser and xterm read it: DECSCUSR sets no shape and DECSTR resets nothing. -/
example :
    (let v := screen 10 2 "\x1b[1m\x1b[2 q"
     (feedStr v "\x1b[ 3q").modes.cursorShape == 2 && (feedStr v "\x1b[ ;q").modes.cursorShape == 2 &&
       (feedStr v "\x1b[!5p").pen == v.pen && (feedStr v "\x1b[!;p").pen == v.pen &&
       (feedStr v "\x1b[!:p").pen == v.pen && (feedStr v "\x1b[3 q").modes.cursorShape == 3) =
      true := by
  native_decide

/-- Numeric saturation is observable while collecting, before the final-byte
dispatch discards the parser state. A separator clears the accumulated digits. -/
example :
    (let v := screen 10 2 "\x1b[999999999999999999999999"
     let w := feedStr v ";"
      match v.pstate, w.pstate with
      | .csi s, .csi t =>
        s.cur == 65535 && s.haveCur && t.params == #[(65535, false)] && t.cur == 0 && !t.haveCur
      | _, _ => false) =
      true := by
  native_decide

/-- 256-color and truecolor, both syntaxes. -/
example :
          (let v := screen 10 2 "\x1b[38;5;196mX\x1b[48:2::10:20:30mY"
           (v.getCell 0 0).pen.fg == .idx 196 && (v.getCell 1 0).pen.bg == .rgb 10 20 30) =
      true := by
  native_decide

/-- 58, the underline's colour, is read with its colour as one attribute, as kitty, VTE and tmux
read it, and changes nothing linger draws: `58;5;9` sets neither blink nor strike, and a direct
colour's values set no attribute either; with sub-parameters it takes its colour from them alone,
and with too few is skipped with them, as xterm reads it too, so that `58:5;3` sets italic; and with
no colour it is skipped alone, as xterm reads it. -/
example :
    (let v := screen 10 2 "\x1b[1m"
     (feedStr v "\x1b[58;5;9m").pen == v.pen && (feedStr v "\x1b[58:5:9m").pen == v.pen &&
       (feedStr v "\x1b[58;2;1;2;3m").pen == v.pen && (feedStr v "\x1b[58:2::1:2:3m").pen == v.pen &&
       (feedStr v "\x1b[58:5;3m").pen == { v.pen with italic := true } &&
       (feedStr v "\x1b[58;5;9;3m").pen == { v.pen with italic := true } &&
       (feedStr v "\x1b[58;3m").pen == { v.pen with italic := true }) =
      true := by
  native_decide

/-- Alt screen: 1049 enter clears, leave restores the main screen. -/
example :
          (let v := screen 10 2 "main\x1b[?1049halt"
           let w := feedStr v "\x1b[?1049l"
           rowStr v 0 == "    alt" && v.altGrid.isSome && rowStr w 0 == "main" &&
        w.altGrid.isNone &&
        w.cursor.x == 4) =
      true := by
  native_decide

/-- Mode 47 keeps the alternate screen: leaving it and coming back shows what was written there,
where 1049 clears it on entry. -/
example :
    (let v := screen 10 2 "main\x1b[?47halt\x1b[?47l"
     rowStr v 0 == "main" && rowStr (feedStr v "\x1b[?47h") 0 == "    alt" &&
       rowStr (feedStr v "\x1b[?1049h") 0 == "") = true := by
  native_decide

/-- Mode 1047 reset clears the alternate screen before it shows the main one; 47 reset does
not. -/
example :
    (rowStr (screen 10 2 "\x1b[?1047halt\x1b[?1047l\x1b[?47h") 0 == "" &&
        rowStr (screen 10 2 "\x1b[?1047halt\x1b[?47l\x1b[?1047h") 0 == "alt") =
      true := by
  native_decide

/-- A switch keeps the cursor and the pen, and 1049 clears in the pen's background, as ED 2
does. -/
example :
    (let v := screen 10 2 "ab\x1b[31;44m\x1b[?1049h"
     v.cursor.x == 2 && v.cursor.y == 0 && v.pen.fg == .idx 1 && (v.getCell 0 0).pen.bg == .idx 4 &&
       (screen 10 2 "ab\x1b[?47h").cursor.x == 2) = true := by
  native_decide

/-- Each screen has its own DECSC slot: `ESC 8` on the alternate screen restores what was saved
there, the home and the default pen when nothing was, and back on the main screen, the main
screen's. -/
example :
    (let v := screen 10 4 "\x1b[2;3H\x1b7\x1b[31m\x1b[?47h\x1b[3;5H\x1b8"
     let w := feedStr (screen 10 4 "\x1b[2;3H\x1b7\x1b[?47h\x1b[3;5H\x1b7\x1b[?47l") "\x1b8"
     v.cursor.x == 0 && v.cursor.y == 0 && v.pen == {} && w.cursor.x == 2 && w.cursor.y == 1) =
      true := by
  native_decide

/-- `?1049h` on the alternate screen saves the cursor in that screen's slot, and `?1049l` on the
main screen restores the main screen's slot. -/
example :
    ((screen 10 4 "\x1b[?1049h\x1b[2;3H\x1b[?1049h\x1b[4;1H\x1b8").cursor == ⟨2, 1, false, false⟩ &&
        (screen 10 4 "\x1b[2;3H\x1b7\x1b[4;5H\x1b[?1049l").cursor == ⟨2, 1, false, false⟩) =
      true := by
  native_decide

/-- DECSTR resets the slot of the screen shown only, and RIS both screens and both slots. -/
example :
    ((screen 10 4 "\x1b[2;3H\x1b7\x1b[?47h\x1b[!p\x1b[?47l\x1b8").cursor == ⟨2, 1, false, false⟩ &&
        rowStr (screen 10 4 "\x1b[?47hX\x1b[2;3H\x1b7\x1b[?47l\x1bc\x1b[?47h") 0 == "" &&
        (screen 10 4 "\x1b[?47h\x1b[2;3H\x1b7\x1b[?47l\x1bc\x1b[?47h\x1b8").cursor ==
          ⟨0, 0, false, false⟩) =
      true := by
  native_decide

/-- The two screens share one set of tab stops: stops cleared on the alternate screen are
cleared on the main one. -/
example : (screen 10 2 "\x1b[?47h\x1b[3g\x1b[?47l\t").cursor.x = 9 := by native_decide

/-- A resize reshapes the alternate screen kept while the main one is shown. -/
example :
    (let v := (screen 6 3 "\x1b[?47h\x1b[2;1Habcdef\x1b[?47l").resize 4 2
     rowStr (feedStr v "\x1b[?47h") 1 == "abcd") =
      true := by
  native_decide

/-! ### The width tables, behaviourally

The tables are xterm 414's (`Terminal/CoreSpec/Width.lean` names them). These pin the
**composite** — `charWidth`, which is what the emulator, `CellOk` and the row painter actually
call — at the boundaries where the naive expectation is wrong: where the tables *touch*, "just
outside a wide range" is width 0, not 1, and "just past a zero-width range" is width 2, not 1. -/

/-- Edges of the width tables, paired with the width `charWidth` must give each. **One table,
two consumers** — the claim below and its non-vacuity check — so the probe list cannot drift
between them, which is how a boundary suite rots: a codepoint gets corrected in one fixture and
not the other.

The entries that matter most are `0xFE2F → 0` and `0xFE30 → 2`, where the tables touch, the
format characters, such as `0x200E → 0`, `0xFF00 → 1`, unassigned and of no default width, and
the unassigned points UAX #11 makes wide by default, such as `0xFA6E → 2` and `0x2FFFD → 2`, each
beside a point past them, `0xFB00 → 1` and `0x2FFFE → 1`. -/
def widthProbes : List (Nat × Nat) :=
  [(0x00AD, 1), (0x02FF, 1), (0x0300, 0), (0x036F, 0), (0x0370, 1), (0x0483, 0), (0x061C, 0),
    (0x10FF, 1), (0x1100, 2), (0x115F, 2), (0x1160, 0), (0x200A, 1), (0x200B, 0), (0x200C, 0),
    (0x200D, 0), (0x200E, 0), (0x200F, 0), (0x2060, 0), (0x206F, 0), (0x231A, 2), (0x2329, 2),
    (0x2614, 2), (0x2E7F, 1), (0x2E80, 2), (0x3000, 2), (0x303E, 2), (0x303F, 1), (0xABFF, 1),
    (0xAC00, 2), (0xD7A3, 2), (0xD7A4, 1), (0xFE2F, 0), (0xFE30, 2), (0xFE4F, 2), (0xFE50, 2),
    (0xFA6D, 2), (0xFA6E, 2), (0xFAFF, 2), (0xFB00, 1), (0xFEFE, 1), (0xFEFF, 0), (0xFF00, 1),
    (0xFF60, 2), (0xFF61, 1), (0x1F004, 2), (0x1F2FF, 1), (0x1F300, 2), (0x1F64F, 2), (0x1F650, 1),
    (0x1F680, 2), (0x1FFFF, 1), (0x20000, 2), (0x2A6E0, 2), (0x2FFFD, 2), (0x2FFFE, 1),
    (0x30000, 2), (0x3347A, 2), (0x3FFFD, 2), (0x3FFFE, 1), (0xE0001, 0), (0xE0020, 0),
    (0xE007F, 0), (0xE0100, 0), (0xE01EF, 0)]

/-- The claim: `charWidth` — the composite the emulator, `CellOk` and the row
painter all call — agrees with the tables at every edge. -/
example : (widthProbes.all (fun p => charWidth (Char.ofNat p.1) == p.2)) = true := by native_decide

/-- **Non-vacuity for the probes above.** `Char.ofNat` silently yields `'\0'` on
an invalid scalar value, and `charWidth '\0' = 1` — so a typo'd probe (a
surrogate, or anything past U+10FFFF) would pass for the wrong reason wherever the
expected width is 1. Every codepoint round-trips, so none is `'\0'` in disguise. -/
example : (widthProbes.all (fun p => (Char.ofNat p.1).toNat == p.1)) = true := by native_decide

/-- Wide char occupies two columns; the shadow cell has width 0. -/
example : (let v := screen 10 2 "日x"
           (v.getCell 0 0).width == 2 && (v.getCell 1 0).width == 0
             && (v.getCell 2 0).base == 'x') = true := by native_decide

/-- A combining mark after a wide char attaches to the **base**, not to the
width-0 shadow: a shadow is a blank column re-created from its base, so a mark
parked there is invisible to `linger capture --history` and unaddressable at the right
margin. -/
example :
          (let v := screen 10 2 "漢\u0301"
           (v.getCell 0 0).marks == ['\u0301'] && (v.getCell 1 0).marks == []) =
      true := by
  native_decide

/-- …including at the right margin, where the cursor sits on the shadow with
wrap pending. -/
example :
          (let v := screen 4 2 "ab漢\u0301"
           (v.getCell 2 0).marks == ['\u0301'] && (v.getCell 3 0).marks == []) =
      true := by
  native_decide

/-- A character two columns wide that does not fit in the last column wraps early under autowrap:
the last cell becomes a pad, blank in the pen's background alone, the row ends padded, and the
character takes the first two cells of the row below in the whole pen (`Ref.WrapsEarly`). -/
example :
    (let v := screen 3 2 "\x1b[31;44mab漢"
     let p : Pen := { fg := .idx 1, bg := .idx 4 }
     v.rowEnd 0 == .padded && v.getCell 2 0 == ({ pen := { bg := .idx 4 } } : Cell) &&
       v.getCell 0 1 == ({ base := '漢', width := 2, pen := p } : Cell) &&
       v.getCell 1 1 == ({ width := 0, pen := p } : Cell)) =
      true := by
  native_decide

/-- A padded row keeps its pad only before a glyph of two columns (`Ref.padsBefore`): a print over
the glyph the early wrap laid, or EL over it, ends the row soft, and a print past it keeps the pad
(`pad_softens`). -/
example :
    ((screen 3 2 "ab漢\x1b[2;1Hx").rowEnd 0 == .soft &&
        (screen 3 2 "ab漢\x1b[2;1H\x1b[K").rowEnd 0 == .soft &&
        (screen 4 2 "abc漢\x1b[2;3Hx").rowEnd 0 == .padded) =
      true := by
  native_decide

/-- The history's newest row, padded before the glyph on the main screen's row 0, ends soft once
ED 2 erases that row, and a soft one stays soft when RI moves row 0 away. -/
example :
    ((screen 3 1 "ab漢").historyEnds == [.padded] &&
        (screen 3 1 "ab漢\x1b[2J").historyEnds == [.soft] &&
        (screen 3 1 "abcd\x1bM").historyEnds == [.soft]) =
      true := by
  native_decide

/-- The row above a region keeps its wrap when SU moves the region, and the row above the cursor's
when IL moves that row. -/
example :
    ((screen 3 3 "abcd\x1b[2;3r\x1b[S").rowEnd 0 == .soft &&
        (screen 3 3 "abcd\x1b[2;1H\x1b[L").rowEnd 0 == .soft) =
      true := by
  native_decide

/-- The row above a region, padded before the glyph of two columns the region's top row begins
with, keeps its pad when a scroll brings up a row that begins with another, in the emulator and in
the reference (`Ref.Screen.scrollUp`). -/
example :
    (let v :=
        (Vt.init 4 4).feed
          [0x1b, 0x5b, 0x32, 0x3b, 0x34, 0x72, 0x61, 0x62, 0x63, 0xE4, 0xB8, 0xAD, 0x1b, 0x5b, 0x33,
            0x3b, 0x31, 0x48, 0xE4, 0xB8, 0xAD, 0x1b, 0x5b, 0x34, 0x3b, 0x31, 0x48, 0x77, 0x78,
            0x79, 0x7a]
     (v.feed [0x71]).rowEnd 0 == .padded && ((Conform.screenOf v).type 'q').ends 0 == .padded) =
      true := by
  decide +kernel

/-- SU keeps the pad of the row above a region, padded before the glyph of two columns the region's
top row begins with, only when the row it brings up begins with another, in the emulator and in
the reference (`Ref.Screen.scrollUp`). -/
example :
    (let wide :=
       (Vt.init 4 4).feed
         [0x1b, 0x5b, 0x32, 0x3b, 0x34, 0x72, 0x61, 0x62, 0x63, 0xE4, 0xB8, 0xAD, 0x1b, 0x5b, 0x33,
           0x3b, 0x31, 0x48, 0xE4, 0xB8, 0xAD]
     let narrow :=
       (Vt.init 4 4).feed
         [0x1b, 0x5b, 0x32, 0x3b, 0x34, 0x72, 0x61, 0x62, 0x63, 0xE4, 0xB8, 0xAD, 0x1b, 0x5b, 0x33,
           0x3b, 0x31, 0x48, 0x78]
     (wide.feed [0x1b, 0x5b, 0x53]).rowEnd 0 == .padded &&
       (Ref.Seq.act (Conform.screenOf wide) (.su 1)).ends 0 == .padded &&
       (narrow.feed [0x1b, 0x5b, 0x53]).rowEnd 0 == .soft &&
       (Ref.Seq.act (Conform.screenOf narrow) (.su 1)).ends 0 == .soft) =
      true := by
  decide +kernel

/-- The row above the cursor's, padded before the glyph of two columns the cursor's row begins
with, keeps its pad when DL brings up a row that begins with another, as the history's newest row
does above the main screen's row 0, in the emulator and in the reference (`Ref.Screen.keepsDl`). -/
example :
    (let v :=
       (Vt.init 4 3).feed
         [0x61, 0x62, 0x63, 0xE4, 0xB8, 0xAD, 0x1b, 0x5b, 0x33, 0x3b, 0x31, 0x48, 0xE4, 0xB8, 0xAD,
           0x1b, 0x5b, 0x32, 0x3b, 0x31, 0x48]
     let h :=
       (Vt.init 4 2).feed
         [0x61, 0x62, 0x63, 0xE4, 0xB8, 0xAD, 0x0d, 0x0a, 0xE4, 0xB8, 0xAD, 0x1b, 0x5b, 0x31, 0x3b,
           0x31, 0x48]
     (v.feed [0x1b, 0x5b, 0x4d]).rowEnd 0 == .padded &&
       (Ref.Seq.act (Conform.screenOf v) (.dl 1)).ends 0 == .padded &&
       (h.feed [0x1b, 0x5b, 0x4d]).historyEnds == [.padded] &&
       (Ref.Seq.act (Conform.screenOf h) (.dl 1)).history.map Prod.snd == [.padded]) =
      true := by
  decide +kernel

/-- DL 2 keeps the row above's pad only when each row it brings up begins with a glyph of two
columns, in the emulator and in the reference (`Ref.Screen.keepsDl`). -/
example :
    (let mixed :=
       (Vt.init 4 4).feed
         [0x61, 0x62, 0x63, 0xE4, 0xB8, 0xAD, 0x1b, 0x5b, 0x33, 0x3b, 0x31, 0x48, 0x78, 0x1b, 0x5b,
           0x34, 0x3b, 0x31, 0x48, 0xE4, 0xB8, 0xAD, 0x1b, 0x5b, 0x32, 0x3b, 0x31, 0x48]
     let wide :=
       (Vt.init 4 4).feed
         [0x61, 0x62, 0x63, 0xE4, 0xB8, 0xAD, 0x1b, 0x5b, 0x33, 0x3b, 0x31, 0x48, 0xE4, 0xB8, 0xAD,
           0x1b, 0x5b, 0x34, 0x3b, 0x31, 0x48, 0xE4, 0xB8, 0xAD, 0x1b, 0x5b, 0x32, 0x3b, 0x31, 0x48]
     (mixed.feed [0x1b, 0x5b, 0x32, 0x4d]).rowEnd 0 == .soft &&
       (Ref.Seq.act (Conform.screenOf mixed) (.dl 2)).ends 0 == .soft &&
       (wide.feed [0x1b, 0x5b, 0x32, 0x4d]).rowEnd 0 == .padded &&
       (Ref.Seq.act (Conform.screenOf wide) (.dl 2)).ends 0 == .padded) =
      true := by
  decide +kernel

/-- A shrink to another width moves rows into the history with their ends, but for the newest, which
ends hard (`resizedHistory`); a padded row a grow takes back whose pad the fit cuts off ends hard
(`takenEnd`). -/
example :
    (((screen 3 3 "abcdefg").resize 2 1).historyEnds == [.soft, .hard] &&
        (((screen 3 1 "ab漢c\r\n").resize 2 1).resize 2 3).rowEnd 0 == .hard) =
      true := by
  native_decide

/-- No half wide pairs, whatever the mutation. A narrow glyph over a wide
base blanks the orphaned shadow; a wide glyph over a shadow blanks the
orphaned base; `ICH`/`DCH`/`ECH` and a truncating resize do the same. Half a
glyph is not displayable, and `Render.rowAnsi` cannot express it — so the
emulator does not reach it (`Row.mend`). -/
example : (let v := screen 6 2 "漢b\x1b[1;1HA"
           (v.getCell 0 0).width == 1 && (v.getCell 0 0).base == 'A'
             && (v.getCell 1 0).width == 1 && (v.getCell 1 0).base == ' ') = true := by
  native_decide

example : (let v := screen 6 2 "漢\x1b[1;2H漢"
           (v.getCell 0 0).width == 1 && (v.getCell 1 0).width == 2
             && (v.getCell 2 0).width == 0) = true := by native_decide

example : (let v := screen 6 2 "漢ab\x1b[1;1H\x1b[1P"
           (v.getCell 0 0).width == 1 && (v.getCell 0 0).base == ' '
             && (v.getCell 1 0).base == 'a') = true := by native_decide

example :
          (let v := screen 6 2 "ab漢cd\x1b[1;1H\x1b[3@"
           (List.range 6).all
        (fun x => (v.getCell x 0).width != 0 || ((v.getCell (x - 1) 0).width == 2 && x != 0))) =
      true := by
  native_decide

/-- Truncating resize through the middle of a pair leaves no orphan base in
the final column. -/
example :
          (let v := (screen 6 2 "ab漢cd").resize 3 2
           (v.getCell 2 0).width == 1) =
      true := by
  native_decide

/-- DEL is ignored in ground state, as after ESC, after an intermediate and inside
CSI: nothing is stored and the cursor stays (tmux 3.7c shows `ab|` for
`printf 'a\177b|'`). -/
example :
          (let v := screen 10 2 "a\x7fb"
           rowStr v 0 == "ab" && v.cursor.x == 2) =
      true := by
  native_decide

/-- The C0 controls the emulator ignores store nothing and move no cursor either: NUL,
SOH, ACK, DLE, CAN, FS and US between two letters leave `ab`. -/
example :
    (let v := screen 10 2 "a\x00\x01\x06\x10\x18\x1c\x1fb"
     rowStr v 0 == "ab" && v.cursor.x == 2) =
      true := by
  native_decide

/-- A malformed UTF-8 sequence prints one U+FFFD for each maximal subpart, as Unicode §3.9
(Table 3-7) has a decoder replace it, and the DEL before it is ignored: `C0` cannot lead any
character and `80` follows nothing, so each is one. Fed as raw bytes — a Lean `"\xc0"` literal is
a *character*, which `toUTF8` re-encodes, so a string cannot express a malformed sequence. -/
example :
          (let v := (Vt.init 6 2).feed [0x61, 0x7F, 0xC0, 0x80, 0x62]
           (v.getCell 1 0).base == '\uFFFD' && (v.getCell 2 0).base == '\uFFFD' &&
             (v.getCell 3 0).base == 'b' && v.cursor.x == 4) =
      true := by
  native_decide

/-- The maximal subparts of Table 3-7: a truncated three-byte character is one U+FFFD; `F0`
takes no `80`, so `F0 80 80` is three; `ED` takes no `A0`, the start of a surrogate, so
`ED A0 80` is three; `F4` takes no `90`, past U+10FFFF, so `F4 90 80 80` is four. -/
example :
    ((((Vt.init 8 2).feed [0x61, 0xE2, 0x82, 0x62]).getRow 0).toList.take 3).map (·.base) =
      ['a', '\uFFFD', 'b'] := by
  native_decide

example :
    ((((Vt.init 8 2).feed [0xF0, 0x80, 0x80, 0x41]).getRow 0).toList.take 4).map (·.base) =
      ['\uFFFD', '\uFFFD', '\uFFFD', 'A'] := by
  native_decide

example : ((Vt.init 8 2).feed [0xED, 0xA0, 0x80]).cursor.x = 3 := by native_decide

example : ((Vt.init 8 2).feed [0xF4, 0x90, 0x80, 0x80]).cursor.x = 4 := by native_decide

/-- A whole four-byte character still decodes: U+1F600 takes two columns. -/
example :
    (let v := (Vt.init 8 2).feed [0xF0, 0x9F, 0x98, 0x80]
     (v.getCell 0 0).base == Char.ofNat 0x1F600 && v.cursor.x == 2) =
      true := by
  native_decide

/-- A replacement character is what REP repeats after it. -/
example : ((Vt.init 8 2).feed [0x80, 0x1B, 0x5B, 0x32, 0x62]).cursor.x = 3 := by native_decide

/-- A C1 control, U+0080 to U+009F, is ignored as xterm ignores one in UTF-8 mode: nothing is
stored, the cursor stays, and REP has nothing to repeat after it. -/
example :
    (let v := screen 10 2 "a\u0085b"
     rowStr v 0 == "ab" && v.cursor.x == 2) =
      true := by
  native_decide

example : (screen 10 2 "a\u0085\x1b[b").cursor.x = 1 := by native_decide

/-- CAN cancels a sequence in progress and prints nothing: `ESC [ 3 1 CAN m X` leaves `mX` in
the default pen. -/
example :
    (let v := screen 10 2 "\x1b[31\x18mX"
     rowStr v 0 == "mX" && (v.getCell 0 0).pen == {}) =
      true := by
  native_decide

/-- CAN after a lone ESC cancels it. -/
example :
    (let v := screen 10 2 "ab\x1b\x18c"
     rowStr v 0 == "abc" && v.cursor.x == 3) =
      true := by
  native_decide

/-- SUB cancels a string and prints `␦`, as xterm draws it: the title is not set. -/
example :
    (let v := screen 10 2 "\x1b]2;x\x1ay"
     rowStr v 0 == "\u2426y" && v.title == "") =
      true := by
  native_decide

/-- SUB in ground prints `␦` and leaves REP nothing to repeat. -/
example :
    (let v := screen 10 2 "a\x1a\x1b[2b"
     rowStr v 0 == "a\u2426" && v.cursor.x == 2) =
      true := by
  native_decide

/-- Inside a control sequence a byte from A0 to FE reads as the byte 0x80 below it, as xterm's
decoder and ECMA-48 §9 fold it: `ESC [ B3 B1 m` is SGR 31. -/
example :
    (let v := (Vt.init 10 2).feed [0x1B, 0x5B, 0xB3, 0xB1, 0x6D, 0x58]
     (v.getCell 0 0).base == 'X' && (v.getCell 0 0).pen.fg == .idx 1) =
      true := by
  native_decide

/-- After ESC too: `ESC B7` is DECSC and `ESC B8` DECRC. -/
example :
    (let v := (Vt.init 10 2).feed [0x61, 0x1B, 0xB7, 0x0D, 0x1B, 0xB8, 0x62]
     rowStr v 0 == "ab") =
      true := by
  native_decide

/-- A C1 byte inside a control sequence followed by a byte from 21 to 7F is ignored and the
sequence continues, as xterm reads it in one read: `ESC [ 3 9B 1 m` is SGR 31. -/
example :
    (let v := (Vt.init 10 2).feed [0x1B, 0x5B, 0x33, 0x9B, 0x31, 0x6D, 0x58]
     (v.getCell 0 0).base == 'X' && (v.getCell 0 0).pen.fg == .idx 1) =
      true := by
  native_decide

/-- After ESC too: `ESC 85 7` is DECSC. -/
example :
    (let v := (Vt.init 10 2).feed [0x61, 0x1B, 0x85, 0x37, 0x0D, 0x1B, 0x38, 0x62]
     rowStr v 0 == "ab") =
      true := by
  native_decide

/-- Followed by any other byte, the C1 byte drops the sequence and that byte is read in ground:
`ESC [ 3 9B SP X` prints ` X` in the default pen. -/
example :
    (let v := (Vt.init 10 2).feed [0x1B, 0x5B, 0x33, 0x9B, 0x20, 0x58]
     rowStr v 0 == " X" && (v.getCell 1 0).pen == {}) =
      true := by
  native_decide

/-- FF drops the sequence, consumed: `ESC [ 3 FF 1 m` prints `1m`. -/
example :
    (let v := (Vt.init 10 2).feed [0x1B, 0x5B, 0x33, 0xFF, 0x31, 0x6D]
     rowStr v 0 == "1m") =
      true := by
  native_decide

/-- A C0 control after ESC executes and the ESC stays pending: `ESC CR 7` is a carriage return
and DECSC. -/
example :
    (let v := screen 10 2 "ab\x1b\r7cd\x1b8e"
     rowStr v 0 == "ed" && v.cursor.x == 1) =
      true := by
  native_decide

/-- After an intermediate byte too: `ESC ( CR 0` is a carriage return and the designation of DEC
Special Graphics, which draws the `q` after it as `─`. -/
example :
    (let v := screen 10 2 "ab\x1b(\r0q"
     (v.getCell 0 0).base == '\u2500' && (v.getCell 1 0).base == 'b') =
      true := by
  native_decide

/-- ESC inside a string, then a byte from 20 to 7E but `\`, abandons the string and begins its
own escape sequence: the title is not set, and `ESC 7` saves the cursor. -/
example :
    (let v := screen 10 2 "ab\x1b]2;x\x1b7\r\x1b8c"
     rowStr v 0 == "abc" && v.title == "") =
      true := by
  native_decide

/-- A C0 control after a string's ESC executes and the string stays pending, so `\` still ends
it: `ESC ] 2 ; x ESC CR \` sets the title after the carriage return. -/
example :
    (let v := screen 10 2 "ab\x1b]2;x\x1b\r\\c"
     rowStr v 0 == "cb" && v.title == "x") =
      true := by
  native_decide

example :
    (let v := screen 10 2 "ab\x1bP1\x1b\r\x1b\\c"
     rowStr v 0 == "cb" && v.pstate == .ground) =
      true := by
  native_decide

/-- `ESC BEL` ends an OSC as ST does, and rings nothing. -/
example :
    (let v := screen 10 2 "\x1b]2;x\x1b\x07"
     v.title == "x" && !v.bell && v.pstate == .ground) =
      true := by
  native_decide

/-- BEL inside a DCS, PM or APC string rings and the string stays pending, as xterm reads it. -/
example :
    (let v := screen 10 2 "\x1bPq\x07\x1b\\"
     v.bell && v.pstate == .ground) =
      true := by
  native_decide

example : (screen 10 2 "\x1b_q\x07").bell = true := by native_decide

example : (screen 10 2 "\x1b^q\x07").bell = true := by native_decide

/-- BEL inside an SOS string is data, as ECMA-48 makes its content a character string. -/
example :
    (let v := screen 10 2 "\x1bXq\x07\x1b\\"
     !v.bell && v.pstate == .ground) =
      true := by
  native_decide

/-- A format character attaches as an invisible mark and takes no column: `a LRM b` keeps `a`
in column 0 with the mark. -/
example :
    (let v := screen 10 2 "a\u200Eb"
     (v.getCell 0 0).marks == ['\u200E'] && (v.getCell 1 0).base == 'b' && v.cursor.x == 2) =
      true := by
  native_decide

/-- REP after a format character has nothing to repeat. -/
example : (screen 10 2 "a\u200D\x1b[b").cursor.x = 1 := by native_decide

/-- The door keeps REP's character only when REP may repeat it: a mark (U+0301) or a control
(BEL), which only an older width table or a damaged record holds, loads as none, as a fresh
terminal holds, and `a` loads kept. -/
example :
    (let v := (Vt.init 4 2).feed [0x61]
     let door := fun (l : Option Char) =>
       (Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb
           v.altGrid v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell l v.slots v.altKept
           v.altSaved v.ends v.stashEnds v.keptEnds v.pushed v.taken v.erased).map (·.last)
     door (some '\u0301') == some none && door (some '\x07') == some none &&
       door (some 'a') == some (some 'a')) = true := by
  native_decide

/-- UTF-8 split across feeds decodes identically (re-chunking invariance in action). -/
example :
          (let bytes := "é".toUTF8.toList
           let v1 := (Vt.init 10 2).feed bytes
           let v2 := (Vt.init 10 2).feed [bytes[0]!] |>.feed [bytes[1]!]
           rowStr v1 0 == "é" && rowStr v2 0 == "é") =
      true := by
  native_decide

/-- Scroll region: lines outside [top,bot] stay put. -/
example : (let v := screen 10 4 "a\r\nb\r\nc\r\nd\x1b[2;3r\x1b[3;1H\nX"
           rowStr v 0 == "a" && rowStr v 3 == "d"
             && rowStr v 1 == "c" && rowStr v 2 == "X") = true := by native_decide

/-- Scrollback: lines pushed off the top are retained (ring, capped). -/
example :
          (let v := screen 5 2 "1\r\n2\r\n3\r\n4"
           v.sb.size == 2 && (v.sb.toList.map plain) == ["1", "2"]) =
      true := by
  native_decide

/-- SU scrolls at most the region's height: with two rows of history on a five-row screen,
`CSI 65535 S` pushes the five screen rows and stops, so history grows by five and keeps
its older rows. -/
example :
    (let v := screen 20 5 "1\r\n2\r\n3\r\n4\r\n5\r\n6\r\n7\x1b[65535S"
     v.sb.toList.map plain == ["1", "2", "3", "4", "5", "6", "7"] && (history v).count 0x0A == 12) =
      true := by
  native_decide

/-- SD blanks the whole region, so a huge count leaves no row behind and no history. -/
example :
    (let v := screen 10 3 "a\r\nb\r\nc\x1b[999T"
     (List.range 3).all (fun y => rowStr v y == "") && v.sb.size == 0) =
      true := by
  native_decide

/-- IL and DL at the largest count blank from the cursor row to the region's bottom and
stop there: the rows above stay, and DL adds no history. -/
example :
    (let v := screen 5 5 "1\r\n2\r\n3\r\n4\r\n5\x1b[3;1H"
     let il := feedStr v "\x1b[65535L"
      let dl := feedStr v "\x1b[65535M"
      [il, dl].all fun w =>
        rowStr w 0 == "1" && rowStr w 1 == "2" &&
          (List.range 3).all (fun y => rowStr w (y + 2) == "") &&
          w.sb.size == 0) =
      true := by
  native_decide

/-- CUD from above the scroll region stops at its bottom margin, and CUU from below it at its
top margin, as the VT510 manual and xterm do: a cursor outside the region stops at the screen's
edge only on the side away from the region. -/
example :
    (let v := screen 5 6 "\x1b[2;3r"
     (feedStr v "\x1b[1;1H\x1b[10B").cursor.y == 2 && (feedStr v "\x1b[6;1H\x1b[10A").cursor.y == 1 &&
       (feedStr v "\x1b[1;1H\x1b[10A").cursor.y == 0 && (feedStr v "\x1b[6;1H\x1b[10B").cursor.y == 5 &&
       (feedStr v "\x1b[2;1H\x1b[10A").cursor.y == 1 && (feedStr v "\x1b[3;1H\x1b[10B").cursor.y == 2) =
      true := by
  native_decide

/-- IL and DL move the cursor to the line home position, column 0, as ECMA-48 (8.3.67, 8.3.32)
says, and a deferred wrap goes with it. -/
example :
    (let v := screen 5 3 "ab"
     let il := feedStr v "\x1b[LX"
      let dl := feedStr v "\x1b[MX"
      let w := feedStr (screen 3 3 "abc") "\x1b[L"
      rowStr il 0 == "X" && rowStr il 1 == "ab" && il.cursor.x == 1 && rowStr dl 0 == "X" &&
        dl.cursor.x == 1 &&
        w.cursor.x == 0 &&
        !w.cursor.pending) =
      true := by
  native_decide

/-- With a stop in every column, CHT and CBT need `cols - 1` moves to cross the screen,
so their clamped counts still reach the margins. -/
example :
    (let v := screen 8 2 (String.join (List.replicate 8 "\x1bH\x1b[C"))
     (feedStr v "\x1b[G\x1b[999I").cursor.x == 7 && (feedStr v "\x1b[999Z").cursor.x == 0) =
      true := by
  native_decide

/-- **A reachable client can be mid-character.** This fixture is why
`Render.restore_grid_reachable` takes no `u8need = 0`: being fed a UTF-8 lead byte is an
ordinary thing for a live terminal to have happened to it, so reachability does *not*
supply that hypothesis — and the claim holds anyway, because `restore` opens with `ESC`
and `abortUtf8` discards the pending sequence. -/
example : (((Vt.init 80 24).feed [0xC3]).u8need == 1) = true := by native_decide

/-- ED 3 wipes scrollback. -/
example :
          (let v := screen 5 2 "1\r\n2\r\n3\r\n4\x1b[3J"
           v.sb.size == 0) =
      true := by
  native_decide

/-- ED and EL with a mode neither ECMA-48 nor xterm defines erase nothing, as xterm 414's
`do_erase_display` and `do_erase_line` have no case for one: ED 4, EL 3, DECSED 4 and DECSEL 3
leave the screen as it was, where ED 2 and EL 2 erase it. -/
example :
    (let v := screen 5 2 "ab\r\ncd"
     [feedStr v "\x1b[4J", feedStr v "\x1b[3K", feedStr v "\x1b[?4J", feedStr v "\x1b[?3K"].all
         (fun w => rowStr w 0 == "ab" && rowStr w 1 == "cd") &&
       rowStr (feedStr v "\x1b[2J") 0 == "" && rowStr (feedStr v "\x1b[2K") 1 == "") =
      true := by
  native_decide

/-- **Why `Render.OffRow` carries an `sb` field, at the one height that shows it.** With a
single row, a full-screen line feed pushes the evicted line to scrollback and rewrites row
0 — and there is no *other* row. So `OffRow.cells`, which quantifies over rows other than
the one being painted, is vacuous here while the ring grows underneath it: the two facts
are independent, and only a field can carry the second one. -/
example :
          (let v := screen 5 1 "1\r\n2"
           v.sb.size == 1 && (v.sb.toList.map plain) == ["1"] && rowStr v 0 == "2") =
      true := by
  native_decide

/-- ICH/DCH shift within the row. -/
example :
          (let v := screen 10 2 "abcdef\x1b[1;3H\x1b[2@XY"
           rowStr v 0 == "abXYcdef") =
      true := by
  native_decide

/-- DECSC/DECRC round-trips cursor and pen. -/
example : (let v := screen 10 3 "\x1b[31m\x1b7\x1b[0m\x1b[3;5Hzz\x1b8A"
           (v.getCell 0 0).base == 'A' && (v.getCell 0 0).pen.fg == .idx 1
             && v.cursor.x == 1 && v.cursor.y == 0) = true := by native_decide

/-- Kitty's private `CSI ? u` query is state-neutral; public ANSI `CSI u`
still performs DECRC. -/
example :
          (let v := screen 10 3 "\x1b[31m\x1b[s\x1b[0m\x1b[3;5H"
           let queried := feedStr v "\x1b[?u"
           let restored := feedStr v "\x1b[u"
           queried.cursor == v.cursor && queried.pen == v.pen && restored.cursor == v.saved.cur &&
        restored.pen == v.saved.pen) =
      true := by
  native_decide

/-- A shrink keeps the cursor's row on the screen, moving the rows above it into history, and
clamps its column. -/
example : (let v := (screen 10 4 "hello\x1b[4;9H").resize 6 2
           v.cols == 6 && v.rows == 2
             && v.cursor.x == 5 && v.cursor.y == 1) = true := by native_decide

/-- A shrink drops the rows below the cursor first: the rows through the cursor's stay where
they are, and none goes into history. -/
example :
    (let v := (screen 4 4 "a\r\nb").resize 4 2
     rowStr v 0 == "a" && rowStr v 1 == "b" && v.cursor.y == 1 && v.sb.toList.isEmpty) =
      true := by
  native_decide

/-- A shrink past the cursor moves the rows above it into history, oldest first, and a grow takes
them back onto the top, above the cursor's row. -/
example :
    (let v := (screen 4 3 "a\r\nb\r\nc").resize 4 1
     let w := v.resize 4 3
     rowStr v 0 == "c" && v.cursor.y == 0 && v.sb.toList.map plain == ["a", "b"] &&
       rowStr w 0 == "a" && rowStr w 1 == "b" && rowStr w 2 == "c" && w.cursor.y == 2 &&
       w.sb.toList.isEmpty) =
      true := by
  native_decide

/-- A pending wrap stays pending on a narrower screen, at its last column, as in xterm, and on a
wider one the cursor moves past the character that armed it, as in tmux: either way the next
character lands after it. -/
example :
    (let v := screen 4 2 "abcd"
     let narrow := v.resize 3 2
      let wide := v.resize 6 2
      narrow.cursor.x == 2 && narrow.cursor.pending && rowStr (feedStr narrow "e") 1 == "e" &&
        wide.cursor.x == 4 &&
        !wide.cursor.pending &&
        rowStr (feedStr wide "e") 0 == "abcde") =
      true := by
  native_decide

/-- A resize to the same size changes nothing: the scroll region and the tab stops stay. -/
example :
    (let v := screen 10 4 "\x1b[2;3r\x1b[3g"
     let w := v.resize 10 4
     w.top == 1 && w.bot == 2 && w.tabs == v.tabs && w.cursor == v.cursor) = true := by
  native_decide

/-- A change of height alone keeps the tab stops, as xterm and tmux do, and a change of width
resets them to every eighth column, as tmux does; either resets the scroll region, as xterm
does. -/
example :
    (let v := screen 20 4 "\x1b[2;3r\x1b[3g"
     let taller := v.resize 20 6
      let wider := v.resize 24 4
      taller.tabs == v.tabs && taller.top == 0 && taller.bot == 5 && wider.tabs == defaultTabs 24 &&
        wider.top == 0 &&
        wider.bot == 3) =
      true := by
  native_decide

/-- On the alternate screen a shrink drops the rows that leave it, keeping no history of them, as
tmux does, and resizes the main screen behind it at its saved cursor, whose rows above that
cursor's go into history; leaving shows the main screen at the new size. -/
example :
    (let v := (screen 4 3 "a\r\nb\r\nc\x1b[?1049h\x1b[3;1Hz").resize 4 1
     rowStr v 0 == "z" && v.sb.toList.map plain == ["a", "b"] &&
       rowStr (feedStr v "\x1b[?1049l") 0 == "c") =
      true := by
  native_decide

/-- DECSCUSR keeps the cursor's shape, as xterm reads it: `CSI 6 SP q` sets a steady bar, an
omitted parameter the terminal's own shape, 7 xterm's cursor as its resources set it, a steady
block by default, and a number past 7 nothing; a private marker, a second intermediate and
`CSI 6 q` without one are other sequences and leave it. Nothing else moves. -/
example :
          (let bar := screen 10 2 "ab\x1b[6 q"
           bar.modes.cursorShape == 6 && bar.cursor == (screen 10 2 "ab").cursor &&
             rowStr bar 0 == "ab" && bar.atBoundary &&
             (feedStr bar "\x1b[ q").modes.cursorShape == 0 &&
             (feedStr bar "\x1b[7 q").modes.cursorShape == 0 &&
             !(feedStr bar "\x1b[5 q\x1b[7 q").modes.cursorBlink &&
             (feedStr bar "\x1b[8 q").modes.cursorShape == 6 &&
             (feedStr bar "\x1b[?2 q").modes.cursorShape == 6 &&
             (feedStr bar "\x1b[2 !q").modes.cursorShape == 6 &&
             (feedStr bar "\x1b[2q").modes.cursorShape == 6 &&
             (feedStr bar "\x1b[1;5 q").modes.cursorShape == 1) =
      true := by
  native_decide

/-- DEC line-drawing charset maps q to ─. -/
example :
          (let v := screen 10 2 "\x1b(0qx\x1b(B"
           rowStr v 0 == "─│") =
      true := by
  native_decide

/-- OSC title (BEL-terminated) is captured, not printed. -/
example :
          (let v := screen 20 2 "\x1b]2;my title\x07ok"
           v.title == "my title" && rowStr v 0 == "ok") =
      true := by
  native_decide

/-- The title an OSC payload leaves, as its text split at the first `;` sets it: what the
emulator did before it split the payload as bytes. -/
def splitTitle (old : String) (payload : List UInt8) : String :=
  let txt := (String.fromUTF8? ⟨payload.toArray⟩).getD ""
  match txt.splitOn ";" with
  | code :: rest => if code == "0" || code == "2" then String.intercalate ";" rest else old
  | [] => old

/-- Splitting the payload as bytes sets the title its text split at the first `;` sets: OSC 0 and
OSC 2 with and without text, several `;`, other codes, codes that only start with 0 or 2, text that
is not UTF-8, and multibyte text. -/
example :
    ([[0x30], [0x32], [0x31], [], [0x3B], [0x32, 0x3B], [0x30, 0x3B, 0x61],
            [0x32, 0x3B, 0x61, 0x3B, 0x62], [0x32, 0x3B, 0x3B], [0x30, 0x32, 0x3B, 0x78],
            [0x32, 0x30, 0x3B, 0x78], [0x31, 0x3B, 0x78], [0x32, 0x3B, 0xFF],
            [0xFF, 0x32, 0x3B, 0x78], [0x32, 0x3B, 0xC3, 0xA9, 0xE4, 0xB8, 0xAD],
            [0x32, 0x3B, 0xC3]].all
        fun payload =>
        let v : Vt := { Vt.init 4 1 with title := "old" }
        (v.oscFinish payload.toArray).title == splitTitle "old" payload) =
      true := by
  native_decide

/-- Bracketed paste + mouse modes recorded for restore. -/
example : (let v := screen 10 2 "\x1b[?2004h\x1b[?1002h\x1b[?1006h"
           v.modes.bracketedPaste && v.modes.mouse == 1002
             && v.modes.mouseEncoding == .sgr) = true := by native_decide

/-- Bell is sticky until cleared (the runtime's activity signal). -/
example :
          (let v := screen 10 2 "a\x07b"
           v.bell) =
      true := by
  native_decide

/-- Adversarial garbage: truncated CSI, orphan continuation bytes, junk
ESC — the screen still takes the next printable. (Totality, concretely.) -/
example :
          (let v := screen 10 2 "\x1b[999;999;999\xFF\x80\x80\x1b]\x07\x1b[<>=?zok"
           (rowStr v 0 ++ rowStr v 1).contains "ok") =
      true := by
  native_decide

/-- History dump contains scrollback plus screen, oldest first. -/
example :
          (let v := screen 5 2 "1\r\n2\r\n3\r\n4"
           String.fromUTF8! ⟨(history v).toArray⟩ == "1\n2\n3\n4\n") =
      true := by
  native_decide

/-- **`mend` is not the identity** (a compiled check, not a proof: a module-file kernel
`decide` cannot reduce a derived `DecidableEq` whose body is unexposed, and this check is
an evaluation anyway):
a lone width-2 base is repaired away, so `mend_of_pairOk`'s hypothesis is
load-bearing rather than decorative. -/
example :
    (Row.mend #[{ base := 'x', marks := [], width := 2, pen := {} }] !=
        #[{ base := 'x', marks := [], width := 2, pen := {} }]) =
      true := by
  native_decide

/-- The sweep keeps a shadow that already is its base's and rewrites one that carries a
pen, base or mark of its own: compiled code skips only the first (`Row.keptShadow`). -/
example :
    (let base : Cell := { base := '漢', marks := [], width := 2, pen := { fg := .idx 1 } }
     let kept := #[base, Cell.shadow base]
     [{ Cell.shadow base with pen := {} }, { Cell.shadow base with base := 'z' },
         { Cell.shadow base with marks := ['\u0301'] }].all (fun s => Row.mend #[base, s] == kept) &&
       Row.mend kept == kept) =
      true := by
  native_decide

/-- Every ESC intermediate keeps both the session and observer away from a
title-write boundary. The final is consumed without printing it. -/
example :
    ((List.range 16).all fun n =>
        let v := screen 10 2 "\x1b]2;application\x07"
        let bytes := [0x1B, UInt8.ofNat (0x20 + n)]
        let pending := v.feed bytes
        let observer := v.observe bytes
        let done := pending.feed [0x47, 0x6F, 0x6B]
        !pending.atBoundary && !observer.atBoundary && done.atBoundary &&
          done.windowTitle == "application" &&
          rowStr done 0 == "ok") =
      true := by
  native_decide

/-- The actual split ESC % G remains pending until G, including when observed
one chunk at a time. A following title is still parsed as an OSC. -/
example :
    (let v := Vt.init 10 2
     let pending := v.observe [0x1B, 0x25]
      let done := pending.observe [0x47]
      let titled := done.observe "\x1b]2;linger\x07".toUTF8.toList
      !pending.atBoundary && done.atBoundary && titled.atBoundary &&
        titled.windowTitle == "linger" &&
        rowStr titled 0 == "") =
      true := by
  native_decide

/-- Unknown compound ESC sequences must consume all intermediates and the
final without treating a trailing '(' or ')' as a single-byte designation. -/
example :
    ((List.range 16).all fun a =>
        (List.range 16).all fun b =>
          let v := screen 10 2 "\x1b(0\x1b)0"
          let pending := v.feed [0x1B, UInt8.ofNat (0x20 + a), UInt8.ofNat (0x20 + b)]
          let done := pending.feed [0x47]
          !pending.atBoundary && done.atBoundary && done.g0Line && done.g1Line &&
            rowStr done 0 == "") =
      true := by
  native_decide

/-- DEL does not finish CSI or discard its accumulated SGR parameters. -/
example :
    (let pending := screen 10 2 "\x1b[31"
     let ignored := pending.feed [0x7F]
      let done := feedStr ignored ";1mX"
      !ignored.atBoundary && done.atBoundary && done.pen.fg == .idx 1 && done.pen.bold &&
        rowStr done 0 == "X") =
      true := by
  native_decide

/-- DEL after a CSI intermediate remains inside that ignored control sequence;
its final must not leak onto the screen. -/
example :
    (let pending := screen 10 2 "\x1b[1 "
     let ignored := pending.observe [0x7F]
      let done := ignored.observe [0x71]
      !ignored.atBoundary && done.atBoundary && rowStr done 0 == "") =
      true := by
  native_decide

/-- DEL after ESC is ignored, so the next '[' still opens CSI. -/
example :
    (let pending := (Vt.init 10 2).feed [0x1B, 0x7F]
     let done := feedStr pending "[31mX"
     !pending.atBoundary && done.atBoundary && done.pen.fg == .idx 1 &&
       rowStr done 0 == "X") = true := by
  native_decide

/-- DEL within either charset designation preserves the pending bank and
allows its eventual final to select line drawing. -/
example :
    ([0x28, 0x29].all fun i =>
        let pending := (Vt.init 10 2).feed [0x1B, i, 0x7F]
        let done := pending.feed [0x30, if i == 0x29 then 0x0E else 0x0F, 0x71]
        !pending.atBoundary && done.atBoundary && rowStr done 0 == "─") =
      true := by
  native_decide

/-- A new ESC abandons an incomplete designation and starts a fresh OSC;
the boundary stays closed until that OSC's terminator. -/
example :
    (let pending := (Vt.init 10 2).observe "\x1b(\x1b]2;new".toUTF8.toList
     let done := pending.observe [0x07]
     !pending.atBoundary && done.atBoundary && done.windowTitle == "new" &&
       rowStr done 0 == "") = true := by
  native_decide

/-- Long runs of intermediates and DEL remain pending without a growing
accumulator; a final completes them even after thousands of chunks. -/
example :
    (let start := (Vt.init 1 1).observe [0x1B, 0x23]
     let result := (List.replicate 4096 [0x20, 0x7F, 0x2F]).foldl
       (fun (ok, v) bytes =>
         let w := v.observe bytes
         (ok && !w.atBoundary, w)) (true, start)
     result.1 && (result.2.observe [0x38]).atBoundary &&
       rowStr result.2 0 == "" && result.2.sb.size == 0) = true := by
  native_decide

/-- Every ESC final byte completes an intermediate sequence; nonfinal bytes
cannot publish a false boundary before it. -/
example :
    ((List.range (0x7F - 0x30)).all fun n =>
        let pending := (Vt.init 1 1).observe [0x1B, 0x25, 0x00, 0x7F, 0x80]
        !pending.atBoundary && (pending.observe [UInt8.ofNat (0x30 + n)]).atBoundary) =
      true := by
  native_decide

/-! ### The columns a text takes

`x`, a heart, VS16 and `y` sum to 3 columns a character at a time but draw in 4, since VS16 widens
the heart to two columns. `Ref.columns` counts the 4 the emulator advances, where a clip that
measured by the sum would overflow a room of 3. -/

/-- `x`, a heart, VS16 and `y`. -/
def heart : List Char := ['x', Char.ofNat 0x2764, Char.ofNat 0xFE0F, 'y']

/-- A character at a time, the text sums to 3 columns. -/
example : (heart.map charWidth).sum = 3 := by decide +kernel

/-- `Ref.columns` counts the 4 columns it draws in. -/
example : Ref.columns heart = 4 := by decide +kernel

/-- The emulator draws it in 4: after a blank and the text, the cursor stands at column 5. -/
example : ((Vt.init 10 1).feed ((' ' :: heart).flatMap String.utf8EncodeChar)).cursorPos.1 = 5 := by
  decide +kernel

end Terminal.Vt.Tests
