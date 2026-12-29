module

import all Terminal.CoreCode.Vt
import Terminal.CoreCode.Render
meta import Terminal.CoreCode.Render
import Terminal.Tests.Relay
import all Terminal.Proofs.Conform.Screen

namespace Terminal.Vt.Tests

open Terminal.Render

def feedStr (v : Vt) (s : String) : Vt := v.feedBytes s.toUTF8

def screen (cols rows : Nat) (s : String) : Vt := feedStr (Vt.init cols rows) s

def plain (row : Row) : String := (String.fromUTF8? ⟨(rowText row).toArray⟩).getD ""

def rowStr (v : Vt) (y : Nat) : String := plain (v.getRow y)

example : (let v := screen 10 3 "hi\r\nyo"
           rowStr v 0 == "hi" && rowStr v 1 == "yo"
             && v.cursor.x == 2 && v.cursor.y == 1) = true := by native_decide

example :
          (let v := screen 10 3 "ab\nc"
           rowStr v 0 == "ab" && rowStr v 1 == "  c") =
      true := by
  native_decide

example : (let v := screen 3 2 "abcd"
           rowStr v 0 == "abc" && rowStr v 1 == "d"
             && v.cursor.x == 1 && v.cursor.y == 1) = true := by native_decide

example :
          (let v := screen 3 2 "\x1b[?7labcd"
           rowStr v 0 == "abd" && v.cursor.y == 0) =
      true := by
  native_decide

example :
    (let v := screen 3 2 "\x1b[?1h\x1b[?1;7labcd"
     !v.modes.appCursor && !v.modes.wrap && rowStr v 0 == "abd" && v.cursor.y == 0) =
      true := by
  native_decide

example :
    (let v := screen 10 6 "\x1b[2;5r\x1b[?7;25l\x1b[?9999;;1;7;25;1004;1006;2004;6h"
     v.modes.appCursor && v.modes.wrap && v.modes.cursorVisible &&
       v.modes.focusEvents && v.modes.mouseEncoding == .sgr && v.modes.bracketedPaste &&
       v.modes.origin && v.cursor.y == 1) = true := by
  native_decide

example :
    (let v := screen 5 2 "abc\r\x1b[9999;4hX"
     v.modes.insert && rowStr v 0 == "Xabc") =
      true := by
  native_decide

example :
    (let v := screen 5 2 "abc\r\x1b[4h\x1b[9999;4lX"
     !v.modes.insert && rowStr v 0 == "Xbc") =
      true := by
  native_decide

example :
    (let v := screen 10 6 "\x1b[2;5r\x1b[4;4H\x1b[?1000;1003;1002;6;1048h"
     v.modes.mouse == 1002 && v.modes.origin &&
       v.cursor.x == 0 && v.cursor.y == 1 &&
       v.saved.cur.x == 0 && v.saved.cur.y == 1) = true := by
  native_decide

example :
    (let v := screen 10 3 "main\x1b[?1;1049;1049halt"
     let w := feedStr v "\x1b[?1;1049;1049l"
     v.inAlt && rowStr v 0 == "    alt" && !w.inAlt &&
       !w.modes.appCursor && rowStr w 0 == "main" && w.cursor.x == 4) = true := by
  native_decide

example : (let v := screen 10 4 "xxxx\x1b[2J\x1b[3;2Hok"
           rowStr v 0 == "" && rowStr v 2 == " ok"
             && v.cursor.y == 2 && v.cursor.x == 3) = true := by native_decide

example :
    (let v := screen 10 6 "\x1b[2;5r\x1b[?6h\x1b[1d"
     v.modes.origin && v.top == 1 && v.bot == 4 && v.cursor.y == 1) = true := by
  native_decide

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

example :
    (let v := screen 1 5 "\x1b[?6h\x1b7\x1b[3;5r\x1b8"
     let w := screen 1 5 "\x1b[?6h\x1b[?1049h\x1b[3;5r\x1b[?1049l"
     v.modes.origin && v.top == 2 && v.cursor.y == 0 && w.modes.origin && w.top == 2 &&
       w.cursor.y == 0 && (feedStr v "\x1b[9B").cursor.y == 4) = true := by
  native_decide

example :
          (let v := screen 10 2 "\x1b[1;31mA\x1b[0mB"
           let a := v.getCell 0 0
           let b := v.getCell 1 0
           a.pen.bold && a.pen.fg == .idx 1 && !b.pen.bold && b.pen.fg == .default) =
      true := by
  native_decide

example :
    (let v := screen 10 6 "\x1b[;5HX"
     v.cursor.y == 0 && v.cursor.x == 5 && (v.getCell 4 0).base == 'X') = true := by
  native_decide

example :
    (let v := screen 10 2 "\x1b[1m\x1b[;31mA"
     let a := v.getCell 0 0
     !a.pen.bold && a.pen.fg == .idx 1) = true := by
  native_decide

example :
    (let v := screen 10 2 "\x1b[31;mA"
     (v.getCell 0 0).pen == ({} : Pen)) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "\x1b[1m\x1b[;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;mA\x1b[;31mB"
     let a := v.getCell 0 0
      let b := v.getCell 1 0
      a.pen.bold && !b.pen.bold && b.pen.fg == .idx 1) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "\x1b[1m\x1b[;;;;;;;;;;;;;;;;;;;;;;;;;;;;;mA"
     (v.getCell 0 0).pen == ({} : Pen)) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "\x1b[1m\x1b[2 q"
     (feedStr v "\x1b[;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;!p").pen == v.pen &&
       (feedStr v "\x1b[;;;;;;;;;;;;;;;;;;;;;;;;;;;;;!p").pen == ({} : Pen) &&
       (feedStr v "\x1b[;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;5 q").modes.cursorShape == 2 &&
       (feedStr v "\x1b[5;;;;;;;;;;;;;;;;;;;;;;;;;;;;;; q").modes.cursorShape == 2 &&
       (feedStr v "\x1b[5;;;;;;;;;;;;;;;;;;;;;;;;;;;;; q").modes.cursorShape == 5) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "\x1b[1m\x1b[2 q"
     (feedStr v "\x1b[ 3q").modes.cursorShape == 2 && (feedStr v "\x1b[ ;q").modes.cursorShape == 2 &&
       (feedStr v "\x1b[!5p").pen == v.pen && (feedStr v "\x1b[!;p").pen == v.pen &&
       (feedStr v "\x1b[!:p").pen == v.pen && (feedStr v "\x1b[3 q").modes.cursorShape == 3) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "\x1b[999999999999999999999999"
     let w := feedStr v ";"
      match v.pstate, w.pstate with
      | .csi s, .csi t =>
        s.cur == 65535 && s.haveCur && t.params == #[(65535, false)] && t.cur == 0 && !t.haveCur
      | _, _ => false) =
      true := by
  native_decide

example :
          (let v := screen 10 2 "\x1b[38;5;196mX\x1b[48:2::10:20:30mY"
           (v.getCell 0 0).pen.fg == .idx 196 && (v.getCell 1 0).pen.bg == .rgb 10 20 30) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "\x1b[1m"
     (feedStr v "\x1b[58;5;9m").pen == v.pen && (feedStr v "\x1b[58:5:9m").pen == v.pen &&
       (feedStr v "\x1b[58;2;1;2;3m").pen == v.pen && (feedStr v "\x1b[58:2::1:2:3m").pen == v.pen &&
       (feedStr v "\x1b[58:5;3m").pen == { v.pen with italic := true } &&
       (feedStr v "\x1b[58;5;9;3m").pen == { v.pen with italic := true } &&
       (feedStr v "\x1b[58;3m").pen == { v.pen with italic := true }) =
      true := by
  native_decide

example :
          (let v := screen 10 2 "main\x1b[?1049halt"
           let w := feedStr v "\x1b[?1049l"
           rowStr v 0 == "    alt" && v.altGrid.isSome && rowStr w 0 == "main" &&
        w.altGrid.isNone &&
        w.cursor.x == 4) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "main\x1b[?47halt\x1b[?47l"
     rowStr v 0 == "main" && rowStr (feedStr v "\x1b[?47h") 0 == "    alt" &&
       rowStr (feedStr v "\x1b[?1049h") 0 == "") = true := by
  native_decide

example :
    (rowStr (screen 10 2 "\x1b[?1047halt\x1b[?1047l\x1b[?47h") 0 == "" &&
        rowStr (screen 10 2 "\x1b[?1047halt\x1b[?47l\x1b[?1047h") 0 == "alt") =
      true := by
  native_decide

example :
    (let v := screen 10 2 "ab\x1b[31;44m\x1b[?1049h"
     v.cursor.x == 2 && v.cursor.y == 0 && v.pen.fg == .idx 1 && (v.getCell 0 0).pen.bg == .idx 4 &&
       (screen 10 2 "ab\x1b[?47h").cursor.x == 2) = true := by
  native_decide

example :
    (let v := screen 10 4 "\x1b[2;3H\x1b7\x1b[31m\x1b[?47h\x1b[3;5H\x1b8"
     let w := feedStr (screen 10 4 "\x1b[2;3H\x1b7\x1b[?47h\x1b[3;5H\x1b7\x1b[?47l") "\x1b8"
     v.cursor.x == 0 && v.cursor.y == 0 && v.pen == {} && w.cursor.x == 2 && w.cursor.y == 1) =
      true := by
  native_decide

example :
    ((screen 10 4 "\x1b[?1049h\x1b[2;3H\x1b[?1049h\x1b[4;1H\x1b8").cursor == ⟨2, 1, false, false⟩ &&
        (screen 10 4 "\x1b[2;3H\x1b7\x1b[4;5H\x1b[?1049l").cursor == ⟨2, 1, false, false⟩) =
      true := by
  native_decide

example :
    ((screen 10 4 "\x1b[2;3H\x1b7\x1b[?47h\x1b[!p\x1b[?47l\x1b8").cursor == ⟨2, 1, false, false⟩ &&
        rowStr (screen 10 4 "\x1b[?47hX\x1b[2;3H\x1b7\x1b[?47l\x1bc\x1b[?47h") 0 == "" &&
        (screen 10 4 "\x1b[?47h\x1b[2;3H\x1b7\x1b[?47l\x1bc\x1b[?47h\x1b8").cursor ==
          ⟨0, 0, false, false⟩) =
      true := by
  native_decide

example : (screen 10 2 "\x1b[?47h\x1b[3g\x1b[?47l\t").cursor.x = 9 := by native_decide

example :
    (let v := (screen 6 3 "\x1b[?47h\x1b[2;1Habcdef\x1b[?47l").resize 4 2
     rowStr (feedStr v "\x1b[?47h") 1 == "abcd") =
      true := by
  native_decide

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

example : (widthProbes.all (fun p => charWidth (Char.ofNat p.1) == p.2)) = true := by native_decide

example : (widthProbes.all (fun p => (Char.ofNat p.1).toNat == p.1)) = true := by native_decide

example : (let v := screen 10 2 "日x"
           (v.getCell 0 0).width == 2 && (v.getCell 1 0).width == 0
             && (v.getCell 2 0).base == 'x') = true := by native_decide

example :
          (let v := screen 10 2 "漢\u0301"
           (v.getCell 0 0).marks == ['\u0301'] && (v.getCell 1 0).marks == []) =
      true := by
  native_decide

example :
          (let v := screen 4 2 "ab漢\u0301"
           (v.getCell 2 0).marks == ['\u0301'] && (v.getCell 3 0).marks == []) =
      true := by
  native_decide

example :
    (let v := screen 3 2 "\x1b[31;44mab漢"
     let p : Pen := { fg := .idx 1, bg := .idx 4 }
     v.rowEnd 0 == .padded && v.getCell 2 0 == ({ pen := { bg := .idx 4 } } : Cell) &&
       v.getCell 0 1 == ({ base := '漢', width := 2, pen := p } : Cell) &&
       v.getCell 1 1 == ({ width := 0, pen := p } : Cell)) =
      true := by
  native_decide

example :
    ((screen 3 2 "ab漢\x1b[2;1Hx").rowEnd 0 == .soft &&
        (screen 3 2 "ab漢\x1b[2;1H\x1b[K").rowEnd 0 == .soft &&
        (screen 4 2 "abc漢\x1b[2;3Hx").rowEnd 0 == .padded) =
      true := by
  native_decide

example :
    ((screen 3 1 "ab漢").historyEnds == [.padded] &&
        (screen 3 1 "ab漢\x1b[2J").historyEnds == [.soft] &&
        (screen 3 1 "abcd\x1bM").historyEnds == [.soft]) =
      true := by
  native_decide

example :
    ((screen 3 3 "abcd\x1b[2;3r\x1b[S").rowEnd 0 == .soft &&
        (screen 3 3 "abcd\x1b[2;1H\x1b[L").rowEnd 0 == .soft) =
      true := by
  native_decide

example :
    (let v :=
        (Vt.init 4 4).feed
          [0x1b, 0x5b, 0x32, 0x3b, 0x34, 0x72, 0x61, 0x62, 0x63, 0xE4, 0xB8, 0xAD, 0x1b, 0x5b, 0x33,
            0x3b, 0x31, 0x48, 0xE4, 0xB8, 0xAD, 0x1b, 0x5b, 0x34, 0x3b, 0x31, 0x48, 0x77, 0x78,
            0x79, 0x7a]
     (v.feed [0x71]).rowEnd 0 == .padded && ((Conform.screenOf v).type 'q').ends 0 == .padded) =
      true := by
  decide +kernel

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

example :
    (((screen 3 3 "abcdefg").resize 2 1).historyEnds == [.soft, .hard] &&
        (((screen 3 1 "ab漢c\r\n").resize 2 1).resize 2 3).rowEnd 0 == .hard) =
      true := by
  native_decide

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

example :
          (let v := (screen 6 2 "ab漢cd").resize 3 2
           (v.getCell 2 0).width == 1) =
      true := by
  native_decide

example :
          (let v := screen 10 2 "a\x7fb"
           rowStr v 0 == "ab" && v.cursor.x == 2) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "a\x00\x01\x06\x10\x18\x1c\x1fb"
     rowStr v 0 == "ab" && v.cursor.x == 2) =
      true := by
  native_decide

example :
          (let v := (Vt.init 6 2).feed [0x61, 0x7F, 0xC0, 0x80, 0x62]
           (v.getCell 1 0).base == '\uFFFD' && (v.getCell 2 0).base == '\uFFFD' &&
             (v.getCell 3 0).base == 'b' && v.cursor.x == 4) =
      true := by
  native_decide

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

example :
    (let v := (Vt.init 8 2).feed [0xF0, 0x9F, 0x98, 0x80]
     (v.getCell 0 0).base == Char.ofNat 0x1F600 && v.cursor.x == 2) =
      true := by
  native_decide

example : ((Vt.init 8 2).feed [0x80, 0x1B, 0x5B, 0x32, 0x62]).cursor.x = 3 := by native_decide

example :
    (let v := screen 10 2 "a\u0085b"
     rowStr v 0 == "ab" && v.cursor.x == 2) =
      true := by
  native_decide

example : (screen 10 2 "a\u0085\x1b[b").cursor.x = 1 := by native_decide

example :
    (let v := screen 10 2 "\x1b[31\x18mX"
     rowStr v 0 == "mX" && (v.getCell 0 0).pen == {}) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "ab\x1b\x18c"
     rowStr v 0 == "abc" && v.cursor.x == 3) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "\x1b]2;x\x1ay"
     rowStr v 0 == "\u2426y" && v.title == "") =
      true := by
  native_decide

example :
    (let v := screen 10 2 "a\x1a\x1b[2b"
     rowStr v 0 == "a\u2426" && v.cursor.x == 2) =
      true := by
  native_decide

example :
    (let v := (Vt.init 10 2).feed [0x1B, 0x5B, 0xB3, 0xB1, 0x6D, 0x58]
     (v.getCell 0 0).base == 'X' && (v.getCell 0 0).pen.fg == .idx 1) =
      true := by
  native_decide

example :
    (let v := (Vt.init 10 2).feed [0x61, 0x1B, 0xB7, 0x0D, 0x1B, 0xB8, 0x62]
     rowStr v 0 == "ab") =
      true := by
  native_decide

example :
    (let v := (Vt.init 10 2).feed [0x1B, 0x5B, 0x33, 0x9B, 0x31, 0x6D, 0x58]
     (v.getCell 0 0).base == 'X' && (v.getCell 0 0).pen.fg == .idx 1) =
      true := by
  native_decide

example :
    (let v := (Vt.init 10 2).feed [0x61, 0x1B, 0x85, 0x37, 0x0D, 0x1B, 0x38, 0x62]
     rowStr v 0 == "ab") =
      true := by
  native_decide

example :
    (let v := (Vt.init 10 2).feed [0x1B, 0x5B, 0x33, 0x9B, 0x20, 0x58]
     rowStr v 0 == " X" && (v.getCell 1 0).pen == {}) =
      true := by
  native_decide

example :
    (let v := (Vt.init 10 2).feed [0x1B, 0x5B, 0x33, 0xFF, 0x31, 0x6D]
     rowStr v 0 == "1m") =
      true := by
  native_decide

example :
    (let v := screen 10 2 "ab\x1b\r7cd\x1b8e"
     rowStr v 0 == "ed" && v.cursor.x == 1) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "ab\x1b(\r0q"
     (v.getCell 0 0).base == '\u2500' && (v.getCell 1 0).base == 'b') =
      true := by
  native_decide

example :
    (let v := screen 10 2 "ab\x1b]2;x\x1b7\r\x1b8c"
     rowStr v 0 == "abc" && v.title == "") =
      true := by
  native_decide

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

example :
    (let v := screen 10 2 "\x1b]2;x\x1b\x07"
     v.title == "x" && !v.bell && v.pstate == .ground) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "\x1bPq\x07\x1b\\"
     v.bell && v.pstate == .ground) =
      true := by
  native_decide

example : (screen 10 2 "\x1b_q\x07").bell = true := by native_decide

example : (screen 10 2 "\x1b^q\x07").bell = true := by native_decide

example :
    (let v := screen 10 2 "\x1bXq\x07\x1b\\"
     !v.bell && v.pstate == .ground) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "a\u200Eb"
     (v.getCell 0 0).marks == ['\u200E'] && (v.getCell 1 0).base == 'b' && v.cursor.x == 2) =
      true := by
  native_decide

example : (screen 10 2 "a\u200D\x1b[b").cursor.x = 1 := by native_decide

example :
    (let v := (Vt.init 4 2).feed [0x61]
     let door := fun (l : Option Char) =>
       (Vt.ofDecoded v.cols v.rows v.grid v.cursor v.pen v.modes v.top v.bot v.tabs v.sb
           v.altGrid v.saved v.title v.g0Line v.g1Line v.shiftOut v.bell l v.slots v.altKept
           v.altSaved v.ends v.stashEnds v.keptEnds v.pushed v.taken v.erased).map (·.last)
     door (some '\u0301') == some none && door (some '\x07') == some none &&
       door (some 'a') == some (some 'a')) = true := by
  native_decide

example :
          (let bytes := "é".toUTF8.toList
           let v1 := (Vt.init 10 2).feed bytes
           let v2 := (Vt.init 10 2).feed [bytes[0]!] |>.feed [bytes[1]!]
           rowStr v1 0 == "é" && rowStr v2 0 == "é") =
      true := by
  native_decide

example : (let v := screen 10 4 "a\r\nb\r\nc\r\nd\x1b[2;3r\x1b[3;1H\nX"
           rowStr v 0 == "a" && rowStr v 3 == "d"
             && rowStr v 1 == "c" && rowStr v 2 == "X") = true := by native_decide

example :
          (let v := screen 5 2 "1\r\n2\r\n3\r\n4"
           v.sb.size == 2 && (v.sb.toList.map plain) == ["1", "2"]) =
      true := by
  native_decide

example :
    (let v := screen 20 5 "1\r\n2\r\n3\r\n4\r\n5\r\n6\r\n7\x1b[65535S"
     v.sb.toList.map plain == ["1", "2", "3", "4", "5", "6", "7"] && (history v).count 0x0A == 12) =
      true := by
  native_decide

example :
    (let v := screen 10 3 "a\r\nb\r\nc\x1b[999T"
     (List.range 3).all (fun y => rowStr v y == "") && v.sb.size == 0) =
      true := by
  native_decide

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

example :
    (let v := screen 5 6 "\x1b[2;3r"
     (feedStr v "\x1b[1;1H\x1b[10B").cursor.y == 2 && (feedStr v "\x1b[6;1H\x1b[10A").cursor.y == 1 &&
       (feedStr v "\x1b[1;1H\x1b[10A").cursor.y == 0 && (feedStr v "\x1b[6;1H\x1b[10B").cursor.y == 5 &&
       (feedStr v "\x1b[2;1H\x1b[10A").cursor.y == 1 && (feedStr v "\x1b[3;1H\x1b[10B").cursor.y == 2) =
      true := by
  native_decide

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

example :
    (let v := screen 8 2 (String.join (List.replicate 8 "\x1bH\x1b[C"))
     (feedStr v "\x1b[G\x1b[999I").cursor.x == 7 && (feedStr v "\x1b[999Z").cursor.x == 0) =
      true := by
  native_decide

example : (((Vt.init 80 24).feed [0xC3]).u8need == 1) = true := by native_decide

example :
          (let v := screen 5 2 "1\r\n2\r\n3\r\n4\x1b[3J"
           v.sb.size == 0) =
      true := by
  native_decide

example :
    (let v := screen 5 2 "ab\r\ncd"
     [feedStr v "\x1b[4J", feedStr v "\x1b[3K", feedStr v "\x1b[?4J", feedStr v "\x1b[?3K"].all
         (fun w => rowStr w 0 == "ab" && rowStr w 1 == "cd") &&
       rowStr (feedStr v "\x1b[2J") 0 == "" && rowStr (feedStr v "\x1b[2K") 1 == "") =
      true := by
  native_decide

example :
          (let v := screen 5 1 "1\r\n2"
           v.sb.size == 1 && (v.sb.toList.map plain) == ["1"] && rowStr v 0 == "2") =
      true := by
  native_decide

example :
          (let v := screen 10 2 "abcdef\x1b[1;3H\x1b[2@XY"
           rowStr v 0 == "abXYcdef") =
      true := by
  native_decide

example : (let v := screen 10 3 "\x1b[31m\x1b7\x1b[0m\x1b[3;5Hzz\x1b8A"
           (v.getCell 0 0).base == 'A' && (v.getCell 0 0).pen.fg == .idx 1
             && v.cursor.x == 1 && v.cursor.y == 0) = true := by native_decide

example :
          (let v := screen 10 3 "\x1b[31m\x1b[s\x1b[0m\x1b[3;5H"
           let queried := feedStr v "\x1b[?u"
           let restored := feedStr v "\x1b[u"
           queried.cursor == v.cursor && queried.pen == v.pen && restored.cursor == v.saved.cur &&
        restored.pen == v.saved.pen) =
      true := by
  native_decide

example : (let v := (screen 10 4 "hello\x1b[4;9H").resize 6 2
           v.cols == 6 && v.rows == 2
             && v.cursor.x == 5 && v.cursor.y == 1) = true := by native_decide

example :
    (let v := (screen 4 4 "a\r\nb").resize 4 2
     rowStr v 0 == "a" && rowStr v 1 == "b" && v.cursor.y == 1 && v.sb.toList.isEmpty) =
      true := by
  native_decide

example :
    (let v := (screen 4 3 "a\r\nb\r\nc").resize 4 1
     let w := v.resize 4 3
     rowStr v 0 == "c" && v.cursor.y == 0 && v.sb.toList.map plain == ["a", "b"] &&
       rowStr w 0 == "a" && rowStr w 1 == "b" && rowStr w 2 == "c" && w.cursor.y == 2 &&
       w.sb.toList.isEmpty) =
      true := by
  native_decide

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

example :
    (let v := screen 10 4 "\x1b[2;3r\x1b[3g"
     let w := v.resize 10 4
     w.top == 1 && w.bot == 2 && w.tabs == v.tabs && w.cursor == v.cursor) = true := by
  native_decide

example :
    (let v := screen 20 4 "\x1b[2;3r\x1b[3g"
     let taller := v.resize 20 6
      let wider := v.resize 24 4
      taller.tabs == v.tabs && taller.top == 0 && taller.bot == 5 && wider.tabs == defaultTabs 24 &&
        wider.top == 0 &&
        wider.bot == 3) =
      true := by
  native_decide

example :
    (let v := (screen 4 3 "a\r\nb\r\nc\x1b[?1049h\x1b[3;1Hz").resize 4 1
     rowStr v 0 == "z" && v.sb.toList.map plain == ["a", "b"] &&
       rowStr (feedStr v "\x1b[?1049l") 0 == "c") =
      true := by
  native_decide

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

example :
          (let v := screen 10 2 "\x1b(0qx\x1b(B"
           rowStr v 0 == "─│") =
      true := by
  native_decide

example :
          (let v := screen 20 2 "\x1b]2;my title\x07ok"
           v.title == "my title" && rowStr v 0 == "ok") =
      true := by
  native_decide

def splitTitle (old : String) (payload : List UInt8) : String :=
  let txt := (String.fromUTF8? ⟨payload.toArray⟩).getD ""
  match txt.splitOn ";" with
  | code :: rest => if code == "0" || code == "2" then String.intercalate ";" rest else old
  | [] => old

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

example : (let v := screen 10 2 "\x1b[?2004h\x1b[?1002h\x1b[?1006h"
           v.modes.bracketedPaste && v.modes.mouse == 1002
             && v.modes.mouseEncoding == .sgr) = true := by native_decide

example :
          (let v := screen 10 2 "a\x07b"
           v.bell) =
      true := by
  native_decide

example :
          (let v := screen 10 2 "\x1b[999;999;999\xFF\x80\x80\x1b]\x07\x1b[<>=?zok"
           (rowStr v 0 ++ rowStr v 1).contains "ok") =
      true := by
  native_decide

example :
          (let v := screen 5 2 "1\r\n2\r\n3\r\n4"
           String.fromUTF8! ⟨(history v).toArray⟩ == "1\n2\n3\n4\n") =
      true := by
  native_decide

example :
    (Row.mend #[{ base := 'x', marks := [], width := 2, pen := {} }] !=
        #[{ base := 'x', marks := [], width := 2, pen := {} }]) =
      true := by
  native_decide

example :
    (let base : Cell := { base := '漢', marks := [], width := 2, pen := { fg := .idx 1 } }
     let kept := #[base, Cell.shadow base]
     [{ Cell.shadow base with pen := {} }, { Cell.shadow base with base := 'z' },
         { Cell.shadow base with marks := ['\u0301'] }].all (fun s => Row.mend #[base, s] == kept) &&
       Row.mend kept == kept) =
      true := by
  native_decide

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

example :
    (let pending := screen 10 2 "\x1b[31"
     let ignored := pending.feed [0x7F]
      let done := feedStr ignored ";1mX"
      !ignored.atBoundary && done.atBoundary && done.pen.fg == .idx 1 && done.pen.bold &&
        rowStr done 0 == "X") =
      true := by
  native_decide

example :
    (let pending := screen 10 2 "\x1b[1 "
     let ignored := pending.observe [0x7F]
      let done := ignored.observe [0x71]
      !ignored.atBoundary && done.atBoundary && rowStr done 0 == "") =
      true := by
  native_decide

example :
    (let pending := (Vt.init 10 2).feed [0x1B, 0x7F]
     let done := feedStr pending "[31mX"
     !pending.atBoundary && done.atBoundary && done.pen.fg == .idx 1 &&
       rowStr done 0 == "X") = true := by
  native_decide

example :
    ([0x28, 0x29].all fun i =>
        let pending := (Vt.init 10 2).feed [0x1B, i, 0x7F]
        let done := pending.feed [0x30, if i == 0x29 then 0x0E else 0x0F, 0x71]
        !pending.atBoundary && done.atBoundary && rowStr done 0 == "─") =
      true := by
  native_decide

example :
    (let pending := (Vt.init 10 2).observe "\x1b(\x1b]2;new".toUTF8.toList
     let done := pending.observe [0x07]
     !pending.atBoundary && done.atBoundary && done.windowTitle == "new" &&
       rowStr done 0 == "") = true := by
  native_decide

example :
    (let start := (Vt.init 1 1).observe [0x1B, 0x23]
     let result := (List.replicate 4096 [0x20, 0x7F, 0x2F]).foldl
       (fun (ok, v) bytes =>
         let w := v.observe bytes
         (ok && !w.atBoundary, w)) (true, start)
     result.1 && (result.2.observe [0x38]).atBoundary &&
       rowStr result.2 0 == "" && result.2.sb.size == 0) = true := by
  native_decide

example :
    ((List.range (0x7F - 0x30)).all fun n =>
        let pending := (Vt.init 1 1).observe [0x1B, 0x25, 0x00, 0x7F, 0x80]
        !pending.atBoundary && (pending.observe [UInt8.ofNat (0x30 + n)]).atBoundary) =
      true := by
  native_decide

def heart : List Char := ['x', Char.ofNat 0x2764, Char.ofNat 0xFE0F, 'y']

example : (heart.map charWidth).sum = 3 := by decide +kernel

example : Ref.columns heart = 4 := by decide +kernel

example : ((Vt.init 10 1).feed ((' ' :: heart).flatMap String.utf8EncodeChar)).cursorPos.1 = 5 := by
  decide +kernel

end Terminal.Vt.Tests
