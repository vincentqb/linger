module

import all Terminal.CoreCode.Vt
import all Linger.Session.CoreCode.Checkpoint
import Terminal.CoreCode.Render
meta import Terminal.CoreCode.Render
meta import Linger.Session.CoreCode.Checkpoint

namespace Linger.Session.Checkpoint.Tests

open Terminal
open Terminal.Vt

example :
    (let blank : Row := blankRow 80 {}
     (wRow blank).length < 20) =
      true := by
  native_decide

example :
    (let single := wRow (blankRow 5 {})
     let mixed := wList (wPair wNat wCell) [(3, Cell.erased {}), (2, { base := 'x' })]
     (rRow single (some 4)).isNone && (rRow mixed (some 4)).isNone) =
      true := by
  native_decide

example :
    ((rList rBool (wList wBool [true, false, true, false, true]) (some 4)).isNone) = true := by
  native_decide

example :
    (let xs := [true, false, true, false]
     let rest : List UInt8 := [0xAA, 0xBB]
     rList rBool (wList wBool xs ++ rest) (some 4) == some (xs, rest)) =
      true := by
  native_decide

example :
    (let a : Cell := { base := 'a' }
     let b : Cell := { base := 'b' }
      let rest : List UInt8 := [0xAA]
      let bytes := wList (wPair wNat wCell) [(0, b), (1, a), (1, a), (2, b)]
      rRow (bytes ++ rest) (some 4) == some (#[a, a, b, b], rest) &&
        rRow (wList (wPair wNat wCell) [(0, a)] ++ rest) (some 0) == some (#[], rest)) =
      true := by
  native_decide

example :
    (let ring : Ring := { data := #[blankRow 5 {}, blankRow 3 {}], start := 1 }
     let rest : List UInt8 := [0xAA]
      let bytes := wRing ring ++ rest
      (rRing bytes (some 1)).isNone &&
        (match rRing bytes (some 2) with
        | some (decoded, tail) =>
          decoded.data == ring.data && decoded.start == ring.start && tail == rest
        | none => false)) =
      true := by
  native_decide

example :
    (let rest : List UInt8 := [0xAA]
     let good : Option (Array Row × Saved) := some (#[blankRow 2 {}, blankRow 2 {}], {})
      let tall : Option (Array Row × Saved) :=
        some (#[blankRow 2 {}, blankRow 2 {}, blankRow 2 {}], {})
      let wide : Option (Array Row × Saved) := some (#[blankRow 3 {}, blankRow 2 {}], {})
      rAlt (wAlt good ++ rest) (some 2) (some 2) == some (good, rest) &&
        (rAlt (wAlt tall) (some 2) (some 2)).isNone &&
        (rAlt (wAlt wide) (some 2) (some 2)).isNone) =
      true := by
  native_decide

example :
    (let v := { Vt.init 4 2 with sb := { data := #[blankRow 1000 {}], start := 0 } }
     match load (save { vt := v, cwd := "", fields := [] }) with
      | some c => c.vt.sb.data == v.sb.data
      | none => false) =
      true := by
  native_decide

example :
    (let v := (Vt.init 10 2).feedBytes "1\r\n2\r\n3\r\n4\r\n5".toUTF8
     match load (save { vt := v, cwd := "", fields := [] }) with
      | some ck' =>
        ck'.vt.sb.toList == v.sb.toList &&
          ck'.vt.sb.toList.map (fun r => (r.at 0).base) == ['1', '2', '3']
      | none => false) =
      true := by
  native_decide

example :
    ([[0x78, 0x1B, 0x5B, 0x33, 0x31], [0x78, 0xE2, 0x82]] : List (List UInt8)).all
        (fun bytes =>
          let v := (Vt.init 4 2).feed bytes
          !(v.pstate == .ground && v.u8need == 0) &&
            (match load (save { vt := v, cwd := "/tmp/checkpoint", fields := [("k", "v")] }) with
            | some c =>
              c.vt.pstate == .ground && c.vt.u8need == 0 && c.vt.u8acc == 0 &&
                c.vt.grid == v.grid &&
                c.vt.cursor == v.cursor &&
                c.cwd == "/tmp/checkpoint" &&
                c.fields == [("k", "v")]
            | none => false)) =
      true := by
  native_decide

example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "", fields := [] }
     [[0], [0xFF], magic, save c].all (fun rest => (load (save c ++ rest)).isNone)) =
      true := by
  native_decide

example : (magic == [0x4C, 0x4E, 0x47, 0x52, 13]) = true := by native_decide

example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "", fields := [] }
     let body := (save c).drop 5
     ([12, 1, 14, 0] : List UInt8).all
         (fun v => (load ([0x4C, 0x4E, 0x47, 0x52, v] ++ body)).isNone)
       && (load ([0x00, 0x00, 0x00, 0x00, 0] ++ body)).isNone) = true := by
  native_decide

example :
    (let v := { Vt.init 4 1 with last := some '\u200E' }
     (load (save { vt := v, cwd := "", fields := [] })).map (·.vt.last) == some none) =
      true := by
  native_decide

def narrow : Ckpt Vt.Vt :=
  let row := fun (text : String) => (text.toList.map fun c => ({ base := c } : Cell)).toArray
  { vt :=
      { Vt.init 4 3 with
        grid := #[row "wxyz", row "ab\uFA6E\uFA6F", row "cdef"], top := 1, bot := 2,
        modes := { origin := true }, cursor := { y := 1 } }
    cwd := "", fields := [] }

example :
    (let cells := fun (r : Row) => r.toList.map fun x => (x.base, x.width)
     let sp := (' ', 1)
      match load (save narrow) with
      | some c =>
        (List.range c.vt.rows).map (fun y => cells (c.vt.getRow y)) ==
            [[('a', 1), ('b', 1), ('\uFA6E', 2), (' ', 0)], [('\uFA6F', 2), (' ', 0), sp, sp],
              [('c', 1), ('d', 1), ('e', 1), ('f', 1)]] &&
          (Render.sbRows c.vt).toList.map cells == [[('w', 1), ('x', 1), ('y', 1), ('z', 1)]] &&
          (c.vt.cursor.x, c.vt.cursor.y, c.vt.cursor.pending) == (0, 1, false) &&
          c.vt.modes.origin &&
          (c.vt.top, c.vt.bot) == (1, 2)
      | none => false) =
      true := by
  native_decide

example :
    (let S := narrow.vt.grid.toList.map (·, End.hard)
     match load (save narrow) with
      | some c =>
        (List.range c.vt.rows).map (fun y => (c.vt.getRow y, c.vt.rowEnd y)) ==
            Ref.mainShown 2 [] S &&
          ended c.vt.scrollback c.vt.historyEnds == Ref.mainKept sbCap 2 [] S
      | none => false) =
      true := by
  native_decide

example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "/tmp", fields := [("k", "v")] }
     (load (save c)).isSome) =
      true := by
  native_decide

example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "/tmp", fields := [("k", "v")] }
     let bytes := save c
     bytes[9]? == some 4
       && (load (bytes.set 9 0)).isNone) =
      true := by
  native_decide

example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "/tmp", fields := [("k", "v")] }
     let bytes := save c
     bytes[10]? == some 2
       && (load (bytes.set 10 0)).isNone) =
      true := by
  native_decide

example :
    (let v := { Vt.init 4 2 with cols := 1001 }
     (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

example :
    (let v := { Vt.init 4 2 with cursor := { x := 9, y := 0 } }
     (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

example :
    ([{ Vt.init 4 2 with altSaved := { cur := { x := 9, y := 0 } } },
            { Vt.init 4 2 with
              altGrid := some (Array.replicate 2 (blankRow 4 {}), {}), altKept := #[],
              altSaved := { cur := { x := 1 } } }].all
        fun (v : Vt) => (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

example :
    (let v :=
        { Vt.init 4 2 with
          top := 1, bot := 0 }
     (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "/tmp", fields := [("k", "v")] }
     let bytes := save c
     bytes[10]? == some 2
       && (load (bytes.set 10 3)).map (fun c => (c.vt.rows, c.vt.grid, c.vt.altKept)) ==
         some (3, Array.replicate 3 (blankRow 4 {}), Array.replicate 3 (blankRow 4 {}))) =
      true := by
  native_decide

example :
    (let v :=
        { Vt.init 4 3 with
          rows := 2, bot := 1 }
     (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

example :
    (let short : Row := blankRow 3 {}
     let v := { Vt.init 4 2 with grid := #[short, blankRow 4 {}] }
     (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

example :
    (let bad : Row := (blankRow 4 {}).set! 0 { base := '\x0A', marks := [], width := 1, pen := {} }
     let v := { Vt.init 4 2 with grid := #[bad, blankRow 4 {}] }
     (load (save { vt := v, cwd := "", fields := [] })).map (·.vt.grid) ==
       some #[blankRow 4 {}, blankRow 4 {}]) =
      true := by
  native_decide

example :
    (let bad : Row := (blankRow 4 {}).set! 1 { base := '中', marks := [], width := 2, pen := {} }
     let v := { Vt.init 4 2 with grid := #[bad, blankRow 4 {}] }
     (load (save { vt := v, cwd := "", fields := [] })).map (·.vt.grid) ==
       some #[((blankRow 4 {}).set! 1 { base := '中', width := 2 }).set! 2 { width := 0 },
         blankRow 4 {}]) =
      true := by
  native_decide

example :
    (let v :=
        { Vt.init 4 2 with
          altGrid := some (#[blankRow 4 {}], { cur := { x := 0, y := 0 } }), altKept := #[] }
     (load (save { vt := v, cwd := "", fields := [] })).map (·.vt.altGrid.map (·.1)) ==
        some (some (Array.replicate 2 (blankRow 4 {})))) =
      true := by
  native_decide

example :
    (let v := { Vt.init 4 2 with tabs := #[false, false] }
     (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

example :
    (let loaded := fun (v : Vt) => load (save { vt := v, cwd := "", fields := [] })
     (loaded { Vt.init 4 2 with altKept := #[blankRow 4 {}] }).map (·.vt.altKept) ==
          some (Array.replicate 2 (blankRow 4 {})) &&
        (loaded
            { Vt.init 4 2 with altGrid := some (Array.replicate 2 (blankRow 4 {}), {}) }).isNone) =
      true := by
  native_decide

example :
    ([{ Vt.init 4 2 with altKept := #[(blankRow 4 {}).set! 0 { base := 'k' }, blankRow 4 {}] },
            { Vt.init 4 2 with
              altGrid := some (Array.replicate 2 (blankRow 4 {}), {}), altKept := #[] }].all
        fun (v : Vt) => (load (save { vt := v, cwd := "", fields := [] })).isSome) =
      true := by
  native_decide

example :
    (let v := ((Vt.init 10 2).feedBytes "1\r\n2\r\n3\r\n4\r\n5".toUTF8).resize 6 2
     match load (save { vt := v, cwd := "", fields := [] }) with
      | some ck' => ck'.vt.sb.toList.any (fun r => r.size != 6) && ck'.vt.colCount == 6
      | none => false) =
      true := by
  native_decide

example :
    (let withRow := fun (n : Nat) =>
        ({ vt := { Vt.init 4 2 with sb := { data := #[Array.replicate n {}], start := 0 } },
            cwd := "", fields := [] } : Ckpt Vt.Vt)
     (load (save (withRow 1001))).isNone && (loadBytes (saveBytes (withRow 1001))).isNone &&
       (load (save (withRow 1000))).isSome && (loadBytes (saveBytes (withRow 1000))).isSome) =
      true := by
  native_decide

def withHistory (row : Row) : Ckpt Vt.Vt :=
  { vt := { Vt.init 4 2 with sb := { data := #[row], start := 0 } }, cwd := "", fields := [] }

def withHistoryCell (c : Cell) : Ckpt Vt.Vt := withHistory ((blankRow 4 {}).set! 1 c)

def refused (c : Ckpt Vt.Vt) : Bool :=
  (load (save c)).isNone && (loadBytes (saveBytes c)).isNone && !within c.vt

def loadedHistory (c : Ckpt Vt.Vt) : Option (List Row) × Option (List Row) :=
  ((load (save c)).map (·.vt.sb.toList), (loadBytes (saveBytes c)).map (·.vt.sb.toList))

example : refused (withHistoryCell { base := 'e', marks := ['\x01'] }) = true := by native_decide

example : refused (withHistoryCell { base := 'e', marks := ['\u0085'] }) = true := by native_decide

example : refused (withHistoryCell { base := 'e', marks := List.replicate 9 '\u0301' }) = true := by
  native_decide

example : refused (withHistoryCell { base := 'e', width := 3 }) = true := by native_decide

example :
    (let v : Vt := { Vt.init 1 1 with grid := #[#[{ width := 3 }]] }
     refused { vt := v, cwd := "", fields := [] } && within v.fit &&
       (load (save { vt := v.fit, cwd := "", fields := [] })).isSome) =
      true := by
  native_decide

example :
    ([withHistoryCell { base := 'e', marks := List.replicate 8 '\u0301' },
            withHistoryCell { base := 'e', marks := ['\u0301'] },
            withHistory
              (((blankRow 4 {}).set! 1 { base := '中', width := 2 }).set! 2 { width := 0 })].all
        fun c => (load (save c)).isSome && (loadBytes (saveBytes c)).isSome && within c.vt) =
      true := by
  native_decide

example :
    (let bold : Pen := { bold := true }
     let blank := (blankRow 4 {}).set! 1 { pen := bold }
     [withHistoryCell { base := '\x01', pen := bold },
           withHistoryCell { base := '\x7F', pen := bold }].all
       fun c => loadedHistory c == (some [blank], some [blank])) =
      true := by
  native_decide

example :
    (let row : Row :=
        #[{ base := 'a' }, { base := '中', width := 2 }, { base := 'b' }, { base := 'c' }]
     let laid : List Row :=
       [#[{ base := 'a' }, { base := '中', width := 2 }, { width := 0 }, { base := 'b' }],
         (blankRow 4 {}).set! 0 { base := 'c' }]
     !Ref.laid row && loadedHistory (withHistory row) == (some laid, some laid)) =
      true := by
  native_decide

example :
    (let row : Row :=
        #[{ base := 'a' }, { base := '\u0085' }, { base := '中', width := 2 }, { width := 0 },
          { base := 'b' }, { base := 'c' }]
     !Ref.laid row &&
        loadedHistory (withHistory row) == (some [row.set! 1 {}], some [row.set! 1 {}])) =
      true := by
  native_decide

example :
    (let above := fun (s : Saved) =>
        let v : Vt :=
          { Vt.init 4 3 with
            modes := { origin := true }, top := 1, bot := 2, saved := s }
        (load (save { vt := v, cwd := "", fields := [] })).map (·.vt.cursor.y)
     above {} == some 1 && above { origin := true } == some 0) =
      true := by
  native_decide

example :
    ([{ Vt.init 4 3 with cursor := { x := 1, pending := true } },
            { Vt.init 4 3 with saved := { cur := { x := 1, pending := true } } },
            { Vt.init 4 3 with
              altGrid :=
                some (Array.replicate 3 (blankRow 4 {}), { cur := { x := 1, pending := true } }),
              altKept := #[] },
            { Vt.init 4 3 with altSaved := { cur := { x := 1, pending := true } } },
            { Vt.init 4 3 with
              top := 1, bot := 1 }].all
        fun (v : Vt) => (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

example :
    ([{ Vt.init 4 3 with
              modes := { origin := true }, top := 1, bot := 2, cursor := { y := 1 } },
            { Vt.init 4 3 with cursor := { x := 3, pending := true } },
            { Vt.init 4 3 with saved := { cur := { x := 3, pending := true } } },
            { Vt.init 4 3 with
              altGrid :=
                some (Array.replicate 3 (blankRow 4 {}), { cur := { x := 3, pending := true } }),
              altKept := #[] },
            { Vt.init 4 3 with altSaved := { cur := { x := 3, pending := true } } },
            { Vt.init 4 3 with
              top := 1, bot := 2 }].all
        fun (v : Vt) => (load (save { vt := v, cwd := "", fields := [] })).isSome) =
      true := by
  native_decide

example :
    ([{ Vt.init 4 2 with modes := { mouse := 5 } }, { Vt.init 4 2 with slots := { x10 := 5 } },
              { Vt.init 4 2 with slots := { mouse := 5 } }].all
          (fun (v : Vt) => (load (save { vt := v, cwd := "", fields := [] })).isNone) &&
        [0, 9, 1000, 1002, 1003].all fun (p : Nat) =>
          [{ Vt.init 4 2 with modes := { mouse := p } }, { Vt.init 4 2 with slots := { x10 := p } },
                { Vt.init 4 2 with slots := { mouse := p } }].all
            fun (v : Vt) => (load (save { vt := v, cwd := "", fields := [] })).isSome) =
      true := by
  native_decide

example :
    (let title := fun (t : String) =>
        (load (save { vt := { Vt.init 4 2 with title := t }, cwd := "", fields := [] })).map
          (·.vt.title)
     let ascii := fun (n : Nat) => String.ofList (List.replicate n 'a')
     ["a\x07b", "a\x1Bb", "a\x18b", "a\x1Ab", ascii 2043].all (fun t => title t == none) &&
       title (ascii 2042) == some (ascii 2042)) =
      true := by
  native_decide

example :
    (let odd : Row := (blankRow 4 {}).set! 0 { base := '\uFA6E' }
     let at_ := fun (c : Cursor) =>
       { Vt.init 4 2 with grid := #[odd, blankRow 4 {}], cursor := c }
     !Ref.laid odd &&
       (load (save { vt := at_ { x := 9 }, cwd := "", fields := [] })).isNone &&
       (load (save { vt := at_ {}, cwd := "", fields := [] })).isSome) =
      true := by
  native_decide

example :
    (let odd : Row := (blankRow 4 {}).set! 0 { base := '\uFA6E' }
     let rows3 : Array Row := #[odd, blankRow 4 {}, blankRow 4 {}]
      let each := fun (c : Cursor) =>
        [{ Vt.init 4 3 with
            grid := rows3, cursor := c },
          { Vt.init 4 3 with
            grid := rows3, saved := { cur := c } },
          { Vt.init 4 3 with
            altGrid := some (rows3, { cur := c }), altKept := #[] },
          { Vt.init 4 3 with
            altKept := rows3, altSaved := { cur := c } }]
      let loads := fun (v : Vt) => (load (save { vt := v, cwd := "", fields := [] })).isSome
      !Ref.laid odd && (each { x := 1, pending := true }).all (!loads ·) &&
        (each { x := 3, pending := true }).all loads) =
      true := by
  native_decide

def golden : Ckpt Vt.Vt :=
  { vt :=
      (Vt.init 3 2).feedBytes
        ("\x1b[0;1;3;5;9;38;5;3;48;2;1;2;3mA\x1b[0;2;3;7;9mB\x1b[0;4;5;7;9mC\x1b[0m" ++
            "\x1b[?1h\x1b[?2004h\x1b[?1004h\x1b[?1002h\x1b[?1006h\x1b[?25l\x1b[4h\x1b=\x1b[5 q" ++
            "\x1b[2;1H\x1b7\x1b[1;2H\x1b]2;t\x07\x1b(0").toUTF8
    cwd := "/c", fields := [("k", "v")] }

def goldenBytes : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 0, 0, 0, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1,
    1, 66, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 3,
    10, 1, 5, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0,
    2, 47, 99, 1, 1, 107, 1, 118]

example : (golden.vt.modes.cursorBlink && (saveBytes golden).toList == goldenBytes) = true := by
  native_decide

example : ((loadBytes ⟨goldenBytes.toArray⟩).map saveBytes == some (saveBytes golden)) = true := by
  native_decide

def goldenWaits : Ckpt Vt.Vt :=
  { vt := (Vt.init 2 1).feedBytes "ab\x1b7\x1b[?7l\rab".toUTF8, cwd := "", fields := [] }

def goldenWaitsBytes : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 0, 0, 0, 2, 1, 1, 2, 1, 97, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 98, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 98, 0, 0]

example :
    (goldenWaits.vt.cursor.pending && !goldenWaits.vt.cursor.armed &&
        goldenWaits.vt.saved.cur.pending &&
        goldenWaits.vt.saved.cur.armed &&
        (saveBytes goldenWaits).toList == goldenWaitsBytes &&
        (loadBytes ⟨goldenWaitsBytes.toArray⟩).map saveBytes == some (saveBytes goldenWaits)) =
      true := by
  native_decide

example :
    ([0, 1, 2, 3].all (fun b => (rWait [b]).isSome) && rWait [4] == none && rWait [255] == none &&
        (load (goldenWaitsBytes.set 41 4)).isNone) =
      true := by
  native_decide

def goldenKept : Ckpt Vt.Vt :=
  { vt := (Vt.init 3 2).feedBytes "\x1b[?47h\x1b[1mAB\x1b[2;2H\x1b7\x1b[?47l".toUTF8
    cwd := "/k", fields := [] }

def goldenKeptBytes : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 0, 0, 0, 3, 2, 2, 1, 3, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 32, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 2, 3, 1, 65,
    0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 66, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 32, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 3, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 2, 47, 107, 0]

example :
    ((keptOf goldenKept.vt).isSome && (saveBytes goldenKept).toList == goldenKeptBytes &&
        ((loadBytes ⟨goldenKeptBytes.toArray⟩).map fun c =>
            c.vt.altKept == goldenKept.vt.altKept && c.vt.altSaved == goldenKept.vt.altSaved) ==
          some true) =
      true := by
  native_decide

def goldenEnds : Ckpt Vt.Vt :=
  { vt := (Vt.init 3 3).feedBytes "abcd\r\n12中".toUTF8, cwd := "/e", fields := [] }

def goldenEndsBytes : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 1, 0, 0, 3, 3, 3, 2, 1, 100, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 32, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 49, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 50, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 173, 156, 1, 0, 2, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,
    2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 1, 3, 1,
    97, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 98, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 99, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 173, 156, 1, 3,
    0, 2, 0, 0, 0, 1, 1, 2, 47, 101, 0]

example :
    (endsOf goldenEnds.vt == some (#[End.hard, End.padded, End.hard], #[], #[], #[End.soft]) &&
        (saveBytes goldenEnds).toList == goldenEndsBytes &&
        (loadBytes ⟨goldenEndsBytes.toArray⟩).map (fun c => endsOf c.vt) ==
          some (endsOf goldenEnds.vt)) =
      true := by
  native_decide

example :
    (let before := goldenEndsBytes.take 214
     let after := goldenEndsBytes.drop 218
      let ends (bytes : List UInt8) := (loadBytes ⟨bytes.toArray⟩).map fun c => endsOf c.vt
      (goldenEndsBytes.drop 214).take 4 == [3, 0, 2, 0] &&
        ends (before ++ [1, 1] ++ after) == some (some (#[End.soft], #[], #[], #[End.soft])) &&
        ends (before ++ [5, 1, 1, 1, 1, 1] ++ after) ==
          some (some (Array.replicate 5 End.soft, #[], #[], #[End.soft])) &&
        (loadBytes ⟨(goldenEndsBytes.set 216 3).toArray⟩).isNone) =
      true := by
  native_decide

def originGolden : Ckpt Vt.Vt :=
  { vt := (Vt.init 3 2).feedBytes "\x1b[?6h\x1b[?1049h\x1b7\x1b[?6l".toUTF8, cwd := "",
    fields := [] }

def originBytes : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 0, 0, 0, 3, 2, 2, 1, 3, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 32, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 3, 0, 0, 0, 0, 0, 1, 2, 1, 3, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 32, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0]

example :
    (let saved (c : Ckpt Vt.Vt) := (c.vt.saved.origin, c.vt.altGrid.map (·.2.origin))
     saved originGolden == (true, some true) && !originGolden.vt.modes.origin &&
       (saveBytes originGolden).toList == originBytes &&
       (loadBytes ⟨originBytes.toArray⟩).map saved == some (true, some true)) =
      true := by
  native_decide

def tailGolden : Ckpt Vt.Vt :=
  { vt := (Vt.init 3 2).feedBytes "\x1b[8;21mA\x1b(0\x0e\x1b7\x0f\x1b(Bx".toUTF8, cwd := "",
    fields := [] }

def tailBytes : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 0, 0, 0, 3, 2, 2, 3, 1, 65, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 1, 120, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 1, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 32, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 2, 5, 0, 0, 0, 0, 2, 120, 0, 0]

example :
    (let held (c : Ckpt Vt.Vt) :=
       (c.vt.pen.conceal, c.vt.pen.doubleUnderline, c.vt.saved.g0Line, c.vt.saved.g1Line,
         c.vt.saved.shiftOut, c.vt.last)
     held tailGolden == (true, true, true, false, true, some 'x') &&
       !tailGolden.vt.g0Line && !tailGolden.vt.shiftOut &&
       (saveBytes tailGolden).toList == tailBytes &&
       (loadBytes ⟨tailBytes.toArray⟩).map held == some (held tailGolden)) =
      true := by
  native_decide

def rich : Ckpt Vt.Vt :=
  { vt :=
      (Vt.init 130 3).feedBytes
        "\x1b]2;tïtle\x07\x1b[38;5;200;48;2;1;2;3;1;4m中éx\x1b[0m\r\nok\x1b[?1049hALT".toUTF8
    cwd := "/tmp/ü", fields := [("k", "v"), ("ключ", "значение")] }

example :
    (let stash := (rich.vt.altGrid.map (·.1)).getD #[]
     let has (p : Cell → Bool) : Bool := stash.any (·.any p)
     rich.vt.cols ≥ 128 && rich.vt.title.any (fun (c : Char) => c.toNat ≥ 128) &&
       has (fun c => c.base.toNat ≥ 0x4000 && c.width == 2) &&
       has (fun c => !c.marks.isEmpty) &&
       has (fun c => c.pen.fg matches .idx _) &&
       has (fun c => c.pen.bg matches .rgb ..) &&
       has (fun c => c.pen.bold && c.pen.underline) &&
       (loadBytes (saveBytes rich)).map save == some (save rich)) =
      true := by
  native_decide

example :
    (let bytes := saveBytes rich
     (List.range bytes.size).all (fun k => (loadBytes (bytes.extract 0 k)).isNone) &&
       (loadBytes (bytes.push 0)).isNone && (loadBytes (bytes ++ bytes)).isNone) =
      true := by
  native_decide

end Linger.Session.Checkpoint.Tests
