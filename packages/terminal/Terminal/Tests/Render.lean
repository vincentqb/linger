module

import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Replay
import all Terminal.CoreCode.Cut
import all Terminal.CoreSpec
import all Init.Data.Array.Basic
import Terminal.CoreSpec.Wrong
meta import Terminal.CoreCode.Render
meta import Terminal.CoreSpec.Wrong

namespace Terminal.Render.Tests

open Terminal.Vt

def replayEq (r v : Vt) : Bool :=
  r.cols == v.cols && r.rows == v.rows && r.grid == v.grid && r.cursor.x == v.cursor.x &&
    r.cursor.y == v.cursor.y &&
    r.cursor.pending == v.cursor.pending &&
    r.pen == v.pen &&
    r.top == v.top &&
    r.bot == v.bot &&
    r.modes == v.modes &&
    r.title == v.title &&
    r.tabs == v.tabs &&
    r.g0Line == v.g0Line &&
    r.g1Line == v.g1Line &&
    r.shiftOut == v.shiftOut &&
    r.saved.cur.x == v.saved.cur.x &&
    r.saved.cur.y == v.saved.cur.y &&
    r.saved.cur.pending == v.saved.cur.pending &&
    r.saved.pen == v.saved.pen &&
    r.saved.origin == v.saved.origin &&
    (match r.altGrid, v.altGrid with
    | none, none => true
    | some (g1, s1), some (g2, s2) =>
      g1 == g2 && s1.cur.x == s2.cur.x && s1.cur.y == s2.cur.y &&
        s1.cur.pending == s2.cur.pending &&
        s1.pen == s2.pen &&
        s1.origin == s2.origin
    | _, _ => false) &&
    r.altKept == v.altKept &&
    r.altSaved == v.altSaved &&
    r.pstate == PState.ground &&
    v.pstate == PState.ground &&
    r.u8need == 0 &&
    r.sb.toList == (sbRows v).toList

def feedStr (v : Vt) (s : String) : Vt := v.feedBytes s.toUTF8

def rowStr (r : Row) : String := String.fromUTF8! ⟨(rowText r).toArray⟩

def screen (cols rows : Nat) (s : String) : Vt := feedStr (Vt.init cols rows) s

def roundtrips (v : Vt) : Bool := replayEq ((Vt.init v.cols v.rows).feed (restore v)) v

example :
    let v := (screen 4 2 "abcd\x1b[?1049h").resize 6 2
    !v.cursor.pending && !v.saved.cur.pending &&
      !(feedStr v "\x1b[?1049l").cursor.pending = true := by
  native_decide

example :
    let v := screen 4 2 "abcd"
    let r := (Vt.init 4 2).feed (restore v)
    r.cursor.pending == v.cursor.pending &&
      (feedStr r "X").grid == (feedStr v "X").grid = true := by
  native_decide

example :
    let v := screen 4 2 "abcd\x1b7\r"
    let r := (Vt.init 4 2).feed (restore v)
    r.saved.cur.pending == v.saved.cur.pending &&
      (feedStr r "\x1b8X").grid == (feedStr v "\x1b8X").grid = true := by
  native_decide

example :
    let v := screen 4 2 "abcd\x1b[?1049h"
    let r := (Vt.init 4 2).feed (restore v)
    (feedStr r "\x1b[?1049lX").grid == (feedStr v "\x1b[?1049lX").grid = true := by
  native_decide

example :
    let w := screen 4 2 "\r\nabcd"
    let v := { w with top := 1, bot := 1, modes := { w.modes with origin := true } }
    ((Vt.init 4 2).feed (restore v)).grid == v.grid = true := by
  native_decide

example :
    roundtrips (screen 20 5 "\x1b[31;1mred bold\x1b[0m\r\nplain \x1b[4munder\x1b[24m\x1b[2;3H") =
      true := by
  native_decide

example : roundtrips (screen 12 3 "\x1b[38;5;196mX\x1b[48;2;10;20;30mY") = true := by native_decide

example : roundtrips (screen 10 4 "\x1b[44m\x1b[2J\x1b[1;1Hx") = true := by native_decide

example : roundtrips (screen 10 6 "\x1b[2;4r\x1b[2;1Haaa\r\nbbb\r\nccc\r\nddd") = true := by
  native_decide

example : roundtrips (screen 12 3 "漢字e\u0301x") = true := by native_decide

example : roundtrips (screen 12 3 "漢\u0301x") = true := by native_decide

example : roundtrips (screen 12 3 "\x1b(0lqk\x1b(B ab\x1b)0\x0e") = true := by native_decide

example : roundtrips (screen 12 5 "\x1b[36m\x1b[3;7H\x1b7\x1b[0m\x1b[1;1Hz") = true := by
  native_decide

example :
    roundtrips (screen 10 3 "\x1b[1;2;3;4;5;7;9m\x1b[38;2;10;20;30m\x1b[48;2;40;50;60mX") =
      true := by
  native_decide

example : roundtrips (screen 10 3 "\x1b[1;2;3;4;5;7;9m\x1b[38;5;123m\x1b[48;5;200mY") = true := by
  native_decide

example : roundtrips (screen 12 3 "\u6f22\x1b[2G\u0301") = true := by native_decide

example : roundtrips (screen 4 2 "ab\u6f22\u0301") = true := by native_decide

example : roundtrips (screen 6 3 "\u6f22\u0301\u6f22\u0301") = true := by native_decide

example : roundtrips (screen 6 3 "\x1b[?2004h\u6f22\u0301\u6f22\u0301\x1b[L") = true := by
  native_decide

example : roundtrips (screen 6 3 "\u6f22b\x1b[1;1HA") = true := by native_decide

example : roundtrips (screen 4 2 "\u6f22\u0301\x1b[1;1Hb") = true := by native_decide

example : roundtrips (screen 6 3 "\u6f22\x1b[1;2H\u6f22") = true := by native_decide

example :
    let v := screen 6 1 "\x1b[1;3H\u6f22\x1b[1;2H\u6f22"
    (v.getCell 3 0).width == 1 && roundtrips v = true := by
  native_decide

example : roundtrips (screen 6 2 "ab\u6f22cd\x1b[1;1H\x1b[3@") = true := by native_decide

example : roundtrips (screen 6 2 "\u6f22ab\x1b[1;1H\x1b[1P") = true := by native_decide

example : roundtrips (screen 6 2 "a\u6f22b\x1b[1;2H\x1b[1@") = true := by native_decide

example : roundtrips (screen 6 2 "a\u6f22b\x1b[1;3H\x1b[2@") = true := by native_decide

example : roundtrips (screen 6 2 "a\u6f22b\x1b[1;2H\x1b[1X") = true := by native_decide

example : roundtrips (screen 6 2 "a\u6f22b\x1b[1;3H\x1b[K") = true := by native_decide

example : roundtrips (screen 6 2 "abc\u6f22\x1b[1;1H\x1b[4hxy") = true := by native_decide

example : roundtrips (screen 6 2 "a\x7fb") = true := by native_decide

example : roundtrips ((Vt.init 6 2).feed [0x61, 0xC0, 0x80, 0x62]) = true := by native_decide

example : roundtrips ((Vt.init 6 2).feed [0x61, 0xC1, 0xBF, 0x62]) = true := by native_decide

example :
    let v := screen 6 1 "a\u009b31mb"
    screenText v == "a31mb\n".toUTF8.toList && history v == screenText v &&
      roundtrips v = true := by
  native_decide

example : roundtrips ((screen 6 2 "ab\u6f22cd").resize 4 2) = true := by native_decide

example : roundtrips (screen 1 1 "\x1b[7m\x1b[?1049h") = true := by native_decide

example : roundtrips (screen 6 3 "\x1b[41mm\x1b[?1049h\x1b[0mA\x1b[32mB") = true := by native_decide

example :
    roundtrips
        (screen 8 3 "\x1b[1;2;3;4;5;7;9m\x1b[38;2;10;20;30m\x1b[48;2;40;50;60mm\x1b[?1049h") =
      true := by
  native_decide

example :
    roundtrips (screen 8 3 "main\x1b[?47h\x1b[32malt\x1b[2;3H\x1b[4m\x1b7\x1b[?47l") = true := by
  native_decide

example : roundtrips (screen 10 6 "\x1b[2;4r\x1b[?6h\x1b[4h\x1b[2;2H") = true := by native_decide

example :
    let v := screen 4 5 "\x1b[?6h\x1b7\x1b[3;5r\x1b8\x1b[B\x1b[3G\x1b[31m\x1b(0"
    let r := (Vt.init 4 5).feed (restore v)
    v.modes.origin && v.top == 2 && v.cursor.y == 1 && v.cursor.x == 2 && roundtrips v &&
      (feedStr r "q").grid == (feedStr v "q").grid = true := by
  native_decide

example :
    let v := screen 4 5 "\x1b[?6h\x1b[5;1H\x1b7\x1b[1;3r\x1b8\x1b[A"
    v.modes.origin && v.bot == 2 && v.cursor.y == 3 && roundtrips v = true := by
  native_decide

example :
    let v := screen 4 5 "\x1b[?47h\x1b[?6h\x1b7\x1b[3;5r\x1b8\x1b[?47l"
    v.altGrid.isNone && v.modes.origin && v.cursor.y == 0 && !v.saved.origin &&
      roundtrips v = true := by
  native_decide

example :
    let v := screen 4 5 "\x1b[?6h\x1b7\x1b[3;5r\x1b8\x1b[?1049h"
    v.altGrid.isSome && v.modes.origin && v.cursor.y == 0 && !v.saved.origin &&
      roundtrips v = true := by
  native_decide

example :
    let v := screen 4 5 "\x1b[?6h\x1b7\x1b[3;5r\x1b8abcd"
    let r := (Vt.init 4 5).feed (restore v)
    v.cursor.y == 0 && v.cursor.pending && roundtrips v &&
      (feedStr r "X").grid == (feedStr v "X").grid = true := by
  native_decide

example :
    let v := screen 4 5 "\x1b)0\x0e\x1b[?6h\x1b7\x1b[3;5r\x1b8\x0f"
    v.cursor.y == 0 && !v.shiftOut && v.saved.shiftOut && roundtrips v = true := by
  native_decide

example :
    roundtrips
        (screen 10 3 "\x1b[?2004h\x1b[?1002h\x1b[?1006h\x1b[?1h\x1b[?25l\x1b[?7l\x1b[?1004h\x1b=") =
      true := by
  native_decide

example : roundtrips (screen 20 3 "\x1b[3g\x1b[1;6H\x1bH\x1b[1;10H\x1bH\x1b[1;1H") = true := by
  native_decide

example :
    roundtrips (screen 12 6 "main1\r\nmain2\x1b[35m\x1b[5;3H\x1b[?1049h\x1b[33malt\x1b[3;2H") =
      true := by
  native_decide

example :
          (let v := { screen 6 2 "ab" with modes := { (screen 6 2 "ab").modes with mouse := 1049 } }
           let w := (Vt.init v.cols v.rows).feed (restore v)
           w.grid == v.grid && w.altGrid.isNone) =
      true := by
  native_decide

example :
          (let v := { screen 6 2 "ab" with modes := { (screen 6 2 "ab").modes with mouse := 47 } }
           let w := (Vt.init v.cols v.rows).feed (restore v)
           w.grid == v.grid && w.altGrid.isNone) =
      true := by
  native_decide

example : roundtrips (screen 6 2 "\x1b[?1002h\x1b[?1006hab") = true := by native_decide

example : roundtrips (screen 10 3 "\x1b]2;my title\x07hey") = true := by native_decide

example :
    roundtrips
        (screen 24 8
          ("\x1b]0;sink\x07\x1b[2;7r\x1b[36m\x1b[3;7H\x1b7\x1b[38;5;40mok 漢字\r\n" ++
            "\x1b[?2004h\x1b[44mBCE\x1b[K\x1b[4;2H")) =
      true := by
  native_decide

def dirty (cols rows : Nat) : Vt :=
  feedStr (Vt.init cols rows)
    "\x1b[4h\x1b[?6h\x1b[?1000h\x1b[?1006h\x1b[?1004h\x1b[?2004h\x1b[?25l\x1b[2 q\x1b[?1h\x1b=\x1b[?1049h\x1b(0\x0e\x1b[2;3r"

def roundtripsFrom (start v : Vt) : Bool := replayEq (start.feed (restore v)) v

example : roundtripsFrom (dirty 6 3) (screen 6 3 "hi") = true := by native_decide

example : roundtripsFrom (dirty 8 4) (screen 8 4 "\x1b[31mab\r\ncd") = true := by native_decide

example :
    ((dirty 6 3).modes.insert && (dirty 6 3).modes.origin && (dirty 6 3).modes.mouse == 1000 &&
        (dirty 6 3).shiftOut) =
      true := by
  native_decide

example :
          (let v := screen 6 3 "hi"
           let w := (dirty 6 3).feed (restore v)
           w.modes == v.modes && w.g0Line == v.g0Line && w.shiftOut == v.shiftOut &&
        w.top == v.top &&
        w.bot == v.bot &&
        w.altGrid.isNone) =
      true := by
  native_decide

example : roundtripsFrom (dirty 6 3) (screen 6 3 "\u6f22e\u0301") = true := by native_decide

example : roundtripsFrom (dirty 6 3) (screen 6 3 "ab\x1b[?1049hcd") = true := by native_decide

example :
    ((dirty 6 3).modes.cursorShape == 2 &&
        ((dirty 6 3).feed (restore (screen 6 3 "hi\x1b[6 q"))).modes.cursorShape == 6 &&
        ((dirty 6 3).feed (restore (screen 6 3 "hi"))).modes.cursorShape == 0 &&
        ((screen 6 3 "hi\x1b[6 q").feed (leaveAnsi 6)).modes.cursorShape == 0) =
      true := by
  native_decide

def dirtyTabs (cols rows : Nat) : Vt :=
  feedStr (Vt.init cols rows) "\x1b[3g\x1b[5G\x1bH\x1b[9G\x1bH\x1b[13G\x1bH\x1b[17G\x1bH"

example : ((dirtyTabs 20 3).tabs == defaultTabs 20) = false := by native_decide

example :
    (((dirtyTabs 20 3).feed (restore (screen 20 3 "hi"))).tabs == (screen 20 3 "hi").tabs) =
      true := by
  native_decide

example : roundtripsFrom (dirtyTabs 20 3) (screen 20 3 "hi") = true := by native_decide

example : roundtripsFrom (dirtyTabs 20 3) (screen 20 3 "\x1b[3g\x1b[7G\x1bHhi") = true := by
  native_decide

example : (tabsAnsi (screen 20 3 "hi")).isEmpty = false := by native_decide

example :
    (((dirtyTabs 20 3).feed (prologueAnsi (screen 20 3 "hi") ++ csiNum 0 0x6D ++ cleanAnsi)).tabs ==
        (dirtyTabs 20 3).tabs) =
      true := by
  native_decide

example :
          (let v := screen 20 3 "hi"
           let w := dirty 20 3
           (w.top != v.top) && (w.g0Line != v.g0Line) && (w.shiftOut != v.shiftOut) &&
        (w.altGrid.isSome != v.altGrid.isSome)) =
      true := by
  native_decide

example : (let v := screen 20 3 "hi"
           decide (v.top < v.bot) && decide (v.bot < v.rows)
             && decide (v.rows < 65535)) = true := by native_decide

example :
    (let v := screen 20 1 "hi";
      (v.top == v.bot)) =
      true := by
  native_decide

def midOsc (cols rows : Nat) : Vt := feedStr (Vt.init cols rows) "\x1b]2;unfinished"

def midDcs (cols rows : Nat) : Vt := feedStr (Vt.init cols rows) "\x1bPq#0;2;0;0;0"

def midCsi (cols rows : Nat) : Vt := feedStr (Vt.init cols rows) "\x1b[38;5"

def midEscInter (cols rows : Nat) : Vt := feedStr (Vt.init cols rows) "\x1b("

def midUtf8 (cols rows : Nat) : Vt := (Vt.init cols rows).feedBytes ⟨#[0xE6, 0xBC]⟩

example : roundtripsFrom (midOsc 6 3) (screen 6 3 "hi") = true := by native_decide

example : roundtripsFrom (midDcs 6 3) (screen 6 3 "hi") = true := by native_decide

example : roundtripsFrom (midCsi 6 3) (screen 6 3 "hi") = true := by native_decide

example : roundtripsFrom (midEscInter 6 3) (screen 6 3 "hi") = true := by native_decide

example : roundtripsFrom (midUtf8 6 3) (screen 6 3 "hi") = true := by native_decide

example : ((midOsc 6 3).pstate == PState.ground) = false := by native_decide

example :
          (let v := screen 6 3 "hi"
           let w := (feedStr (Vt.init 6 3) "\x1b]2;stale\x07").feed (restore v)
           w.title == v.title && v.title.isEmpty) =
      true := by
  native_decide

def scrolled : Vt := screen 6 2 "aa\r\nbb\r\ncc\r\ndd\r\nee"

example : (scrolled.sb.size == 3 && (sbRows scrolled).size == 3) = true := by native_decide

example : ((sbRows scrolled).toList.map rowStr == ["aa", "bb", "cc"]) = true := by native_decide

example : ((sbRows scrolled).toList == scrolled.sb.toList) = true := by native_decide

example :
    ((sbTake 6 20 (scrolled.scrollback.reverse.zip scrolled.historyEnds.reverse)).reverse.map
          (rowStr ·.1) ==
        ["bb", "cc"]) =
      true := by
  native_decide

example :
    ((sbTake 6 20 (scrolled.scrollback.zip scrolled.historyEnds)).map (rowStr ·.1) ==
        ["aa", "bb"]) =
      true := by
  native_decide

def dirtySb (cols rows : Nat) : Vt := feedStr (Vt.init cols rows) "OLD1\r\nOLD2\r\nOLD3\r\nJUNK"

example : ((dirtySb 6 2).sb.size == 2) = true := by native_decide

example : (((dirtySb 6 2).sb.toList) == (sbRows scrolled).toList) = false := by native_decide

example :
    (String.fromUTF8! ⟨(history ((dirtySb 6 2).feed (restore scrolled))).toArray⟩ ==
        "aa\nbb\ncc\ndd\nee\n") =
      true := by
  native_decide

example : roundtripsFrom (dirtySb 6 2) scrolled = true := by native_decide

example : roundtrips scrolled = true := by native_decide

example : roundtripsFrom (midOsc 6 2) scrolled = true := by native_decide

example : roundtripsFrom (dirty 6 2) scrolled = true := by native_decide

example :
    ((((dirtySb 6 2).feed (restore scrolled)).feed (restore scrolled)).sb.toList ==
        (sbRows scrolled).toList) =
      true := by
  native_decide

example :
    (((dirtySb 6 2).feed (restore (screen 6 2 "hi"))).sb.toList == (dirtySb 6 2).sb.toList) =
      true := by
  native_decide

example :
    (let push := fun u : Vt => u.feed (List.replicate (2 * u.rowCount - 1) 0x0A)
     let shown := synced (screen 6 2 "hi")
     (Vt.keeping vteKeeps push Vt.feed (dirtySb 6 2) shown).sb.toList ==
         (dirtySb 6 2).sb.toList &&
       ((Vt.keeping vteKeeps push Vt.feed (dirtySb 6 2) (wholeErased shown)).sb.toList.map
           rowStr ==
         ["OLD1", "OLD2", "OLD3", "JUNK"])) =
      true := by
  native_decide

example :
    ([vteKeeps, tmuxKeeps, ghosttyKeeps, kittyKeeps].all fun keeps =>
        !keeps (Stream.Csi.read [0x31]) && !keeps (Stream.Csi.read [0x33])) =
      true := by
  decide

example : ((sbRows (screen 6 2 "hi")).isEmpty && (sbRows (screen 6 4 "hi")).isEmpty) = true := by
  native_decide

example :
    ((((dirtySb 6 4).feed (restore (screen 6 4 "hi"))).feed
            (restore (screen 6 4 "hi"))).sb.toList ==
        (dirtySb 6 4).sb.toList) =
      true := by
  native_decide

example : (let r := restore scrolled
           let idx := fun (needle : Bytes) =>
             (List.range (r.length + 1 - needle.length)).find?
               (fun i => (r.drop i).take needle.length == needle)
           match idx cleanAnsi, idx (csiNum 3 0x4A) with
           | some a, some b => decide (a < b)
           | _, _ => false) = true := by native_decide

example : roundtripsFrom (dirtySb 8 2) (screen 8 2 "a漢b\r\néx\r\nzz\r\nq1\r\nq2") = true := by
  native_decide

def colScrolled : Vt := screen 6 2 "\x1b[48;5;196mAA\r\nBB\r\nCC\r\nDD\r\nEE"

example : roundtripsFrom (dirtySb 6 2) colScrolled = true := by native_decide

example :
          (let r := (dirtySb 6 2).feed (restore colScrolled)
           (r.sb.toList.getLast!.at 0).pen == (colScrolled.sb.toList.getLast!.at 0).pen &&
        !((r.sb.toList.getLast!.at 0).pen == ({} : Pen))) =
      true := by
  native_decide

def shrunk : Vt := (screen 8 2 "abcdefgh\r\n22\r\n33\r\n44").resize 4 2

example : (shrunk.sb.toList.all (fun r => r.size == 4)) = false := by native_decide

example : ((sbRows shrunk).toList.all (fun r => r.size == 4)) = true := by native_decide

example : roundtripsFrom (dirtySb 4 2) shrunk = true := by native_decide

def wideRing : Vt := screen 8 2 "a漢b\r\néx\r\nzz\r\nq1\r\nq2"

example : ((sbRows wideRing).toList.map rowStr == ["a漢b", "éx", "zz"]) = true := by native_decide

example :
    (((sbRows wideRing).toList.head!.toList.map (fun c => c.width)).take 3 == [1, 2, 0]) =
      true := by
  native_decide

example : roundtripsFrom (dirtySb 8 2) wideRing = true := by native_decide

def twoRis : Vt :=
  (Vt.init 4 1).feed
    [0x1B, 0x5B, 0x33, 0x47, 0xF0, 0x9F, 0x87, 0xB7, 0x0D, 0xF0, 0x9F, 0x87, 0xAB, 0x0A]

def syncedByCells (v : Vt) : Bytes :=
  syncBegin ++ lead.flatMap Write.bytes ++ (historyHead v.rowCount).flatMap Write.bytes ++
    historyLines rowAnsi (sbLines v) {} ++
    (synced v).drop
      (syncBegin ++ lead.flatMap Write.bytes ++ (historyHead v.rowCount).flatMap Write.bytes ++
          historyLines rowPaint (sbLines v) {}).length

example :
    ((Vt.init 4 1).feed (syncedByCells twoRis)).scrollback.map
          (fun r => r.toList.map fun c => (c.base, c.marks, c.width)) =
        [[(Char.ofNat 0x1F1EB, [Char.ofNat 0x1F1F7], 2), (' ', [], 0), (' ', [], 1),
            (' ', [], 1)]] ∧
      ((Vt.init 4 1).feed (syncedByCells twoRis)).scrollback ≠ (sbRows twoRis).toList := by
  decide +kernel

example :
    (sbRows twoRis).toList.map (fun r => r.toList.map fun c => (c.base, c.marks, c.width)) =
        [[(Char.ofNat 0x1F1EB, [], 2), (' ', [], 0), (Char.ofNat 0x1F1F7, [], 2), (' ', [], 0)]] ∧
      ((Vt.init 4 1).feed (synced twoRis)).scrollback = (sbRows twoRis).toList := by
  decide +kernel

def hostileRing : Vt :=
  { screen 4 2 "hi" with
    sb :=
      {
        data :=
          #[#[{ base := '\x01', width := 1 }, { base := 'x', marks := ['A'], width := 1 },
              { base := 'y', width := 1 }, { base := 'z', width := 1 }]],
        start := 0 } }

example : (let r := (sbRows hostileRing).toList.head!
           (r.at 0).base == '�' && (r.at 1).marks.isEmpty && r.size == 4) = true := by
  native_decide

def ringOf (cols rows : Nat) (mk : Nat → Row) (n : Nat) : Vt :=
  { screen cols rows "" with sb := { data := (Array.range n).map mk, start := 0 } }

def costSum (v : Vt) : Nat := ((sbLines v).map fun l => sbRowCost l.1 l.2).sum

def stageInBudget (v : Vt) : Bool :=
  decide ((scrollbackAnsi v).length ≤ costSum v + 2 * (v.rows - 1) + 21) &&
    decide (costSum v ≤ sbReplayBytes)

def heavyRow (cols : Nat) (i : Nat) : Row :=
  (Array.range cols).map
    (fun j =>
      { base := 'x', width := 1,
        pen :=
          { fg := .rgb (UInt8.ofNat ((i + j) % 256)) 20 30,
            bg := .rgb 40 (UInt8.ofNat (j % 251)) 60 } })

def heavyRing : Vt := ringOf 40 24 (heavyRow 40) 300

example :
    (decide ((sbRows heavyRing).size < heavyRing.sb.size) && (sbRows heavyRing).size == 174) =
      true := by
  native_decide

def fstFg (r : Row) :
    Nat := match (r.at 0).pen.fg with
  | .rgb a _ _ => a.toNat
  | _ => 999

example :
    (((sbRows heavyRing).toList.map fstFg).take 2 == [126, 127] &&
        ((sbRows heavyRing).toList.map fstFg).reverse.take 2 == [43, 42]) =
      true := by
  native_decide

example :
    (costSum heavyRing == 261540 && (scrollbackAnsi heavyRing).length == 260915 &&
        (restore heavyRing).length == 263265 &&
        stageInBudget heavyRing) =
      true := by
  native_decide

def advRow (cols : Nat) : Row :=
  (Array.range cols).map
    (fun i =>
      if i + 1 < cols then ({ base := 'a', width := 1 } : Cell)
      else { base := 'z', width := 1, pen := { fg := .rgb 1 2 3 } })

def advRing : Vt := ringOf 85 24 (fun _ => advRow 85) 3000

example :
    (let emitted := (scrollbackAnsi advRing).length
     let counted := costSum advRing
     decide (emitted > sbReplayBytes) && emitted == 262183 && counted == 262116 &&
       emitted == counted + 2 * (advRing.rows - 1) + 21 && decide (counted ≤ sbReplayBytes)) =
      true := by
  native_decide

example :
    (stageInBudget (screen 80 24 "hi") &&
        stageInBudget (ringOf 80 24 (fun _ => blankRow 80 {}) 10000) &&
        stageInBudget scrolled) =
      true := by
  native_decide

example :
    ((scrollbackAnsi (screen 80 24 "hi")).length == 14 && (sbRows (screen 80 24 "hi")).isEmpty) =
      true := by
  native_decide

def sane (rows : Nat) (w : Vt) : Bool :=
  w.pstate == PState.ground && w.modes == ({} : Modes) && !w.g0Line && !w.g1Line && !w.shiftOut &&
    w.top == 0 &&
    w.bot == rows - 1 &&
    w.altGrid.isNone &&
    w.pen == ({} : Pen) &&
    w.cursor.x == 0 &&
    w.cursor.y == rows - 1

example : sane 3 (dirty 6 3) = false := by native_decide

example : sane 3 ((dirty 6 3).feed (leaveAnsi 6)) = true := by native_decide

example : sane 3 ((midOsc 6 3).feed (leaveAnsi 6)) = true := by native_decide

example : sane 3 ((midDcs 6 3).feed (leaveAnsi 6)) = true := by native_decide

example : sane 3 ((midCsi 6 3).feed (leaveAnsi 6)) = true := by native_decide

example : sane 3 ((midEscInter 6 3).feed (leaveAnsi 6)) = true := by native_decide

example : sane 3 ((midUtf8 6 3).feed (leaveAnsi 6)) = true := by native_decide

def dirtyMidOsc (cols rows : Nat) : Vt := feedStr (dirty cols rows) "\x1b]2;half"

example : sane 3 ((dirtyMidOsc 6 3).feed (leaveAnsi 6)) = true := by native_decide

example :
    (let w := (dirtyMidOsc 6 3).feed "ab".toUTF8.toList
     w.pstate != .ground && rowStr (w.getRow 0) == rowStr ((dirtyMidOsc 6 3).getRow 0)) =
      true := by
  native_decide

example : sane 3 ((dirtyMidOsc 6 3).feed ((leaveAnsi 6).drop 2)) = true := by native_decide

example : screenText (screen 4 2 "ab") = [0x61, 0x62, 0x0A, 0x0A] := by native_decide

example :
    (let v := screen 20 5 (String.intercalate "\r\n" ((List.range 8).map (fun i => s!"l{i}")))
     (screenText v).count 0x0A == 5 && (history v).count 0x0A == 8) =
      true := by
  native_decide

example :
    (let v := screen 10 2 "ab"
     let row := (v.grid.getD 0 #[]).setIfInBounds 1 { base := '\x0A' }
      let v2 := { v with grid := v.grid.setIfInBounds 0 row }
      (screenText v2).count 0x0A == 2) =
      true := by
  native_decide

example : linesLF [0x61, 0x0A, 0x62, 0x63, 0x0A] = [[0x61], [0x62, 0x63]] := by native_decide

example : linesLF [0x61, 0x0A, 0x62] = [[0x61], [0x62]] := by native_decide

example : linesLF [0x0A, 0x0A] = [[], []] := by native_decide

example : linesLF [] = [] := by native_decide

example :
    (linesLF (screenText (screen 20 3 "one\r\ntwo")) ==
          [(screen 20 3 "one\r\ntwo").grid.toList.map rowText].flatten &&
        (String.fromUTF8?
                (ByteArray.mk
                  (linesLF (screenText (screen 20 3 "one\r\ntwo")) |>.getD 1 []).toArray)).getD
            "" ==
          "two") =
      true := by
  native_decide

example :
    let kept (c : Replay.Cache) := c.entries.size - c.first
    let few := screen 4 2 "a\r\nb\r\nc\r\nd"
    let many := feedStr few "\r\ne\r\nf\r\ng"
    let c := (Replay.Cache.empty.follow (Vt.init 4 2)).follow few
    (kept c, kept (c.follow many), kept (c.fill many)) = (2, 0, 5) := by
  native_decide

end Terminal.Render.Tests
