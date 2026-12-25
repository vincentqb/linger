module

-- The codec fixtures compare decoded screens field by field and run compiled under `native_decide`.
import all Terminal.CoreCode.Vt
import all Linger.Session.CoreCode.Checkpoint
import Terminal.CoreCode.Render
meta import Terminal.CoreCode.Render
meta import Linger.Session.CoreCode.Checkpoint

/-! # Checkpoint codec tests

These pin RLE compression and the corrupt-record refusals; round trips are `load_save_live`.
-/

namespace Linger.Session.Checkpoint.Tests

open Terminal
open Terminal.Vt

/-- A run of N identical cells serializes to a small constant, not O(N):
a blank 80-cell row is one run. This is why an empty screen takes
under 2 KiB, where one stored cell by cell takes 22.7. -/
example :
    (let blank : Row := blankRow 80 {}
     (wRow blank).length < 20) =
      true := by
  native_decide

/-- The row budget covers the sum of runs, before they are expanded.
Both the single-run and multi-run cases exceed four cells by only one. -/
example :
    (let single := wRow (blankRow 5 {})
     let mixed := wList (wPair wNat wCell) [(3, Cell.erased {}), (2, { base := 'x' })]
     (rRow single (some 4)).isNone && (rRow mixed (some 4)).isNone) =
      true := by
  native_decide

/-- A count over the known limit is refused before reading the elements.
The five-byte payload is intentionally small. -/
example :
    ((rList rBool (wList wBool [true, false, true, false, true]) (some 4)).isNone) = true := by
  native_decide

/-- Limits are inclusive, and successful bounded reads preserve the suffix. -/
example :
    (let xs := [true, false, true, false]
     let rest : List UInt8 := [0xAA, 0xBB]
     rList rBool (wList wBool xs ++ rest) (some 4) == some (xs, rest)) =
      true := by
  native_decide

/-- Zero-length and adjacent equal runs are valid noncanonical encodings.
The limit counts expanded cells, not the number of encoded groups. -/
example :
    (let a : Cell := { base := 'a' }
     let b : Cell := { base := 'b' }
      let rest : List UInt8 := [0xAA]
      let bytes := wList (wPair wNat wCell) [(0, b), (1, a), (1, a), (2, b)]
      rRow (bytes ++ rest) (some 4) == some (#[a, a, b, b], rest) &&
        rRow (wList (wPair wNat wCell) [(0, a)] ++ rest) (some 0) == some (#[], rest)) =
      true := by
  native_decide

/-- Bounded ring reads enforce the number of rows while retaining their
different historical widths and the exact ring position. -/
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

/-- Alternate screens use both dimensions, accepting equality and rejecting
one extra row or cell before returning an alternate screen. -/
example :
    (let rest : List UInt8 := [0xAA]
     let good : Option (Array Row × Saved) := some (#[blankRow 2 {}, blankRow 2 {}], {})
      let tall : Option (Array Row × Saved) :=
        some (#[blankRow 2 {}, blankRow 2 {}, blankRow 2 {}], {})
      let wide : Option (Array Row × Saved) := some (#[blankRow 3 {}, blankRow 2 {}], {})
      rAlt false (wAlt good ++ rest) (some 2) (some 2) == some (good, rest) &&
        (rAlt false (wAlt tall) (some 2) (some 2)).isNone &&
        (rAlt false (wAlt wide) (some 2) (some 2)).isNone) =
      true := by
  native_decide

/-- A complete checkpoint may hold history wider than its screen, up to the widest screen a
terminal takes, and it loads exactly; a wider row is damage (below). -/
example :
    (let v := { Vt.init 4 2 with sb := { data := #[blankRow 1000 {}], start := 0 } }
     match load (save { vt := v, cwd := "", fields := [] }) with
      | some c => c.vt.sb.data == v.sb.data
      | none => false) =
      true := by
  native_decide

/-- History content and order survive the codec. Comparing only row widths
would accept reversed, blanked, or otherwise corrupted rows. -/
example :
    (let v := (Vt.init 10 2).feedBytes "1\r\n2\r\n3\r\n4\r\n5".toUTF8
     match load (save { vt := v, cwd := "", fields := [] }) with
      | some ck' =>
        ck'.vt.sb.toList == v.sb.toList &&
          ck'.vt.sb.toList.map (fun r => (r.at 0).base) == ['1', '2', '3']
      | none => false) =
      true := by
  native_decide

/-- Poll boundaries can bisect either an escape sequence or a UTF-8 character.
Saving either state retains the visible cells and cursor, but the decoder starts
with a completely empty parser. The source checks make both cases non-vacuous. -/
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

/-- The top-level format is one complete record: even one extra byte, a format
tag, or a second complete checkpoint must be refused. -/
example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "", fields := [] }
     [[0], [0xFF], magic, save c].all (fun rest => (load (save c ++ rest)).isNone)) =
      true := by
  native_decide

/-! ### The format tag

`save` writes `"LNGR"` v13, and `load` reads it, `"LNGR"` v12, v11, v10, v9, v8, v7, v6, v5, v4, v3,
v2 and v1 and nothing else.
The theorems are about the *constants*, so these pin the bytes — which is what catches someone
editing four hex literals to the wrong value, a change no round-trip theorem can see. -/

/-- The bytes themselves, spelled out. -/
example :
    (magic == [0x4C, 0x4E, 0x47, 0x52, 13] && magicV12 == [0x4C, 0x4E, 0x47, 0x52, 12] &&
        magicV11 == [0x4C, 0x4E, 0x47, 0x52, 11] &&
        magicV10 == [0x4C, 0x4E, 0x47, 0x52, 10] &&
        magicV9 == [0x4C, 0x4E, 0x47, 0x52, 9] &&
        magicV8 == [0x4C, 0x4E, 0x47, 0x52, 8] &&
        magicV7 == [0x4C, 0x4E, 0x47, 0x52, 7] &&
        magicV6 == [0x4C, 0x4E, 0x47, 0x52, 6] &&
        magicV5 == [0x4C, 0x4E, 0x47, 0x52, 5] &&
        magicV4 == [0x4C, 0x4E, 0x47, 0x52, 4] &&
        magicV3 == [0x4C, 0x4E, 0x47, 0x52, 3] &&
        magicV2 == [0x4C, 0x4E, 0x47, 0x52, 2] &&
        legacyMagic == [0x4C, 0x4E, 0x47, 0x52, 1]) =
      true := by
  native_decide

/-- Any other tag is refused — including the pre-rename `"LZMX"` (whose reader was
removed in `e1ac562`'s successor; check that commit out if you ever need it), a future
version byte, and rubbish. A checkpoint is a cache, not a contract. -/
example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "", fields := [] }
     let body := (save c).drop 5
     (load ([0x4C, 0x5A, 0x4D, 0x58, 1] ++ body)).isNone      -- "LZMX" v1
       && (load ([0x4C, 0x4E, 0x47, 0x52, 14] ++ body)).isNone  -- "LNGR" v14
       && (load ([0x00, 0x00, 0x00, 0x00, 0] ++ body)).isNone) = true := by
  native_decide

/-- Each tag needs its own layout: a version 13 body under a tag older than 3, and the reverse,
are refused, since version 2 adds a byte after each saved cursor and version 3 one after the
modes; the tags of versions 3 to 11 take version 11's layout, which version 12 puts the history's
three counts in front of and version 13 the time it was asked for in front of those, so that a
version 13 body under tag 11 or 12 is refused too. -/
example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "", fields := [] }
     (save c).take 9 == magic ++ [0, 0, 0, 0]
       && (load (legacyMagic ++ (save c).drop 9)).isNone
       && (load (magicV2 ++ (save c).drop 9)).isNone
       && (load (magicV11 ++ (saveV1 c).drop 5)).isNone
       && (load (magicV11 ++ (saveV2 c).drop 5)).isNone
       && (load (magicV11 ++ (save c).drop 5)).isNone
       && (load (magicV12 ++ (save c).drop 5)).isNone
       && (load (saveV1 c)).isSome && (load (saveV2 c)).isSome
       && saveV3 c == magicV3 ++ (save c).drop 9 && (load (saveV3 c)).isSome
       && saveV4 c == magicV4 ++ (save c).drop 9 && (load (saveV4 c)).isSome
       && saveV5 c == magicV5 ++ (save c).drop 9 && (load (saveV5 c)).isSome
       && saveV6 c == magicV6 ++ (save c).drop 9 && (load (saveV6 c)).isSome
       && saveV7 c == magicV7 ++ (save c).drop 9 && (load (saveV7 c)).isSome
       && saveV8 c == magicV8 ++ (save c).drop 9 && (load (saveV8 c)).isSome
       && saveV9 c == magicV9 ++ (save c).drop 9 && (load (saveV9 c)).isSome
       && saveV10 c == magicV10 ++ (save c).drop 9 && (load (saveV10 c)).isSome
       && saveV11 c == magicV11 ++ (save c).drop 9 && (load (saveV11 c)).isSome
       && saveV12 c == magicV12 ++ (save c).drop 6 && (load (saveV12 c)).isSome) = true := by
  native_decide

/-! ### A record of cells the emulator no longer holds

A writer before the C1 controls were ignored and the width tables were xterm's stored a C1 control
as a character and U+200E, a format character, as one column wide. Its records still load, laid
out at these widths (`Vt.fit`): a line that holds a row these widths do not lay out so is printed
anew, and a cell the emulator can no longer hold prints as a blank of its pen. Its REP character,
when it is one the emulator would not repeat (`Vt.repeatable`), loads as none, as a fresh terminal
holds. -/

/-- The v6 record that writer saved for a 4×1 screen fed `C2 85 E2 80 8E`: U+0085, then a narrow
U+200E, the cursor in column 2 and REP's character U+200E, captured once. A handoff holds its
terminal as such a record (`Linger.Session.Tests.Handoff`). -/
public def legacyCells : List UInt8 :=
  [76, 78, 71, 82, 6, 4, 1, 1, 3, 1, 133, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 142, 64, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 2, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 2, 142, 64, 0, 0]

/-- It loads, through `load` and the byte-array reader, with blanks for both cells, the cursor
where it was and no character for REP, since U+200E takes no cell; the source is non-vacuous: the
record holds U+0085 and U+200E as bases, one column each, and U+200E as REP's character. -/
example :
    (let fitted (c : Ckpt Vt.Vt) : Bool :=
       c.vt.grid == #[blankRow 4 {}] && c.vt.cursor.x == 2 && c.vt.cursor.y == 0 &&
         c.vt.last == none
     legacyCells.take 13 == [76, 78, 71, 82, 6, 4, 1, 1, 3, 1, 133, 1, 0] &&
       (legacyCells.drop 23).take 4 == [1, 142, 64, 0] &&
       legacyCells.drop (legacyCells.length - 5) == [2, 142, 64, 0, 0] &&
       ((load legacyCells).map fitted == some true) &&
       ((loadBytes ⟨legacyCells.toArray⟩).map fitted == some true)) =
      true := by
  native_decide

/-! ### A record of other widths

A record holds each cell at the width the build that wrote it gave its character. A build that
took a character at one column where these widths take two loads its rows laid out at these
(`Vt.fit`), as `fit_relays` states of every state: each line that holds a row these widths do not
lay out so prints anew at the terminal's width, never into fewer rows, and the cursor goes where
its cell goes. -/

/-- Build 535 took U+FA6E, U+FA6F and U+2A6E0 at one column, which these widths take at two. The
checkpoint it wrote of a session holding them (`Frozen.checkpoint535`) loads with each a glyph of
two columns: the rows that hold one, the history's first and the screen's second, each print anew
into two rows, so that the screen's first line goes up into the history, and the cursor stays on
its `u`; a repaint shows the history as it loads (`Render.sbRows`). A door that blanked each cell
of another width loaded the screen's two as blanks. -/
example :
    (match load Frozen.checkpoint535 with
      | some c =>
        let cells := fun (r : Row) => r.toList.map fun x => (x.base, x.width)
        let sp := (' ', 1)
        (List.range c.vt.rows).map (fun y => cells (c.vt.getRow y)) ==
            [[(Char.ofNat 0x2A6E0, 2), (' ', 0), ('c', 1), ('u', 1), ('a', 1), ('t', 1)],
              [('r', 1), sp, sp, sp, sp, sp], [('o', 1), ('\uFA6F', 2), (' ', 0), sp, sp, sp],
              [('c', 1), ('i', 1), ('n', 1), ('c', 1), ('o', 1), sp]] &&
          (Render.sbRows c.vt).toList.map cells ==
            [[('u', 1), ('n', 1), ('o', 1), ('\uFA6E', 2), (' ', 0), ('d', 1)],
              [('o', 1), sp, sp, sp, sp, sp], [('s', 1), sp, sp, sp, sp, sp],
              [('t', 1), ('r', 1), ('e', 1), ('s', 1), sp, sp]] &&
          (c.vt.cursor.x, c.vt.cursor.y, c.vt.cursor.pending) == (3, 0, false)
      | none => false) =
      true := by
  native_decide

/-- The rows of the session build 535 saved (`Frozen.checkpoint535`), its history and then its
screen, as the codec's own readers read them past the header, before the door: a record of format
8 holds no ends, so each row ends hard. -/
def rows535 : Option (List (Row × End) × List (Row × End)) := do
  let l := Frozen.checkpoint535.drop 5
  let (cols, l) ← rNat l
  let (rows, l) ← rNat l
  let (grid, l) ← rList (fun bytes => rRow bytes (some cols)) l (some rows)
  let (_, l) ← rCursor true l
  let (_, l) ← rPen l
  let (_, l) ← rModes true l
  let (_, l) ← rNat l
  let (_, l) ← rNat l
  let (_, l) ← rList rBool l (some cols)
  let (sb, _) ← rRing l (some sbCap)
  some (sb.toList.map (·, End.hard), grid.map (·, End.hard))

/-- What the door loads of the checkpoint build 535 wrote (`Frozen.checkpoint535`) is what these
widths lay its rows out as at two columns at least (`Ref.relay`): the screen shows the newest of
the rows its history and its screen print into, line by line, each with how it ends
(`Ref.mainShown`), and the history keeps the rest (`Ref.mainKept`). -/
example :
    (match load Frozen.checkpoint535, rows535 with
      | some c, some (H, S) =>
        (List.range c.vt.rows).map (fun y => (c.vt.getRow y, c.vt.rowEnd y)) ==
            Ref.mainShown 2 H S &&
          ended c.vt.scrollback c.vt.historyEnds == Ref.mainKept sbCap 2 H S
      | _, _ => false) =
      true := by
  native_decide

/-! ### The corrupt record

`rVt` hands its twenty-four decoded values to
`Vt.ofDecoded`, which returns `none` unless they describe a `Good` screen, so a hostile
file cannot put `cols := 0` — or a cursor off the screen, or an inverted scroll region —
into the emulator. `Linger/Session/Proofs/Checkpoint.lean`'s `load_good` states it for *any* byte
string and `load_save_none_of_cols_zero` for the canonical junk value; these pin the two
things the theorems do not show.

The first two are the honest shape of the attack: a **real** checkpoint with **one byte
flipped**, not a forged `Vt` serialised. The terminal starts at index 9, after the `"LNGR"`
tag, the byte of an undated record and the history's three counts, with LEB128 `cols` then `rows`,
both single-byte at these dimensions —
which the fixtures assert rather than assume, so a format change fails here loudly
instead of silently patching some other field. -/

/-- The control. Without it, every refusal below is equally consistent with `load`
having become unconditionally `none`. -/
example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "/tmp", fields := [("k", "v")] }
     (load (save c)).isSome) =
      true := by
  native_decide

/-- One byte flipped so the record claims **zero columns** — a screen no
`init`/`resize`/`feed` path can produce, and the state a decoder that did not validate
`Good` would build without complaint. Refused. -/
example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "/tmp", fields := [("k", "v")] }
     let bytes := save c
     bytes[9]? == some 4                       -- the byte being patched IS `cols`
       && (load (bytes.set 9 0)).isNone) =
      true := by
  native_decide

/-- The same at **zero rows**. -/
example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "/tmp", fields := [("k", "v")] }
     let bytes := save c
     bytes[10]? == some 2                      -- and this one IS `rows`
       && (load (bytes.set 10 0)).isNone) =
      true := by
  native_decide

/-- Past the **ceiling**, not the floor: `clampDim` bounds a live session to 1000
columns, so 1001 is a state the emulator cannot reach and the shim's `(unsigned short)`
cast is the reason it matters. Forged here rather than byte-patched because 1001 is two
LEB128 bytes. -/
example :
    (let v := { Vt.init 4 2 with cols := 1001 }
     (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

/-- Not only the dimensions: a cursor **outside** the screen is refused too, which is
`Good.curX`/`curY` and the clause a naive "clamp the dimensions" fix would have missed
entirely. -/
example :
    (let v := { Vt.init 4 2 with cursor := { x := 9, y := 0 } }
     (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

/-- The same of the slot DECSC saved for the kept alternate screen, whose cursor a later `?47h`
shows: outside the screen, it is refused, and so is any slot kept while the alternate screen is
shown, where the stash holds the main screen's and `saved` the shown one's. -/
example :
    ([{ Vt.init 4 2 with altSaved := { cur := { x := 9, y := 0 } } },
            { Vt.init 4 2 with
              altGrid := some (Array.replicate 2 (blankRow 4 {}), {}), altKept := #[],
              altSaved := { cur := { x := 1 } } }].all
        fun (v : Vt) => (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

/-- And an **inverted scroll region** (`Good.topLe`), the third independent clause. -/
example :
    (let v :=
        { Vt.init 4 2 with
          top := 1, bot := 0 }
     (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

/-! ### The corrupt record, part two: the shape of the screen

`Vt.decodedOk` decides `Good`'s content and is **never passed the grid**, so with it alone
none of the clauses below would be checked, and a `Good ∧ ¬Renderable` state would be one
flipped byte of a real checkpoint away, refuting `resume_grid`'s conclusion at it.
`Vt.decodedRenderable` is the second stage of the door;
`Linger/Session/Proofs/Checkpoint.lean`'s `load_renderable`/`load_tabsOk` state its guarantee for *any*
byte string, `packages/terminal/Terminal/Proofs/Vt/Renderable.lean`'s
`ofDecoded_rows_mismatch` states that a grid of another length loads laid out at the record's row
count, and these pin what the theorems do not: the byte offsets, and that the sub-clauses the fit
leaves to check, a row's width, the tab ruler and a screen kept beside the alternate one shown,
are independently reachable. The door lays the record out before it checks it (`Vt.fit`), so a
cell the reader admits but no emulator holds loads as the one it would hold, a grid of another
length as one of the record's row count, and a line of other widths as these widths print it,
instead of being refused.

The control above still applies to all of them — a real checkpoint loads, so `isNone`
passing is not `load` having become unconditionally `none`. -/

/-- **The one-byte attack.** The `rows` byte of a real 4×2 checkpoint, 2 → 3. Every clause
`decodedOk` checks still holds (`bot = 1 < 3`, cursor at the origin), and the grid's own length is
a separate `rNat` further along the record. The door lays the grid out at the record's row count
(`Vt.fit`), so the record loads as a screen of three rows, the third blank, whose replay is the
screen it loads as, where a door that checked only `decodedOk` would return two rows under a count
of three, whose replay is not the screen it came from. -/
example :
    (let c : Ckpt Vt.Vt := { vt := Vt.init 4 2, cwd := "/tmp", fields := [("k", "v")] }
     let bytes := save c
     bytes[10]? == some 2                      -- the byte being patched IS `rows`
       && (load (bytes.set 10 3)).map (fun c => (c.vt.rows, c.vt.grid, c.vt.altKept)) ==
         some (3, Array.replicate 3 (blankRow 4 {}), Array.replicate 3 (blankRow 4 {}))) =
      true := by
  native_decide

/-- …and the same in the other direction, where the row count is *lower* than the grid's
length: the decoder reads at most `rows` rows of a grid (`rList`), so a record with rows to spare
is refused before the door, which would lay out only the first `rows` of them. -/
example :
    (let v :=
        { Vt.init 4 3 with
          rows := 2, bot := 1 }
     (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

/-- A row of the **wrong width** — the second sub-clause, and the one `rows` and `cols`
cannot catch between them, since `wRow` writes each row's length itself. -/
example :
    (let short : Row := blankRow 3 {}
     let v := { Vt.init 4 2 with grid := #[short, blankRow 4 {}] }
     (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

/-- A **cell** no emulator holds: base `'\x0A'`, a control. `rCell` reads `base` as any valid
`Char`, so the door fits the grid before it checks it (`Vt.fit`): the cell loads as a blank of its
pen, which a replay paints as it is, where the raw cell would be written as U+FFFD
(`Render.safeChar`) and the replayed screen would differ from the loaded one. -/
example :
    (let bad : Row := (blankRow 4 {}).set! 0 { base := '\x0A', marks := [], width := 1, pen := {} }
     let v := { Vt.init 4 2 with grid := #[bad, blankRow 4 {}] }
     (load (save { vt := v, cwd := "", fields := [] })).map (·.vt.grid) ==
       some #[blankRow 4 {}, blankRow 4 {}]) =
      true := by
  native_decide

/-- A **half wide pair**: a width-2 base whose right neighbour is an ordinary blank. Half a
glyph is not expressible by `Render.rowAnsi` — the base re-wraps on replay and everything
after it lands a column off — which is why the live emulator repairs pairs after every write.
The door lays the row out anew (`Vt.fit`): its glyphs, a blank and `中`, print into a row of these
widths, `中` with its shadow. -/
example :
    (let bad : Row := (blankRow 4 {}).set! 1 { base := '中', marks := [], width := 2, pen := {} }
     let v := { Vt.init 4 2 with grid := #[bad, blankRow 4 {}] }
     (load (save { vt := v, cwd := "", fields := [] })).map (·.vt.grid) ==
       some #[((blankRow 4 {}).set! 1 { base := '中', width := 2 }).set! 2 { width := 0 },
         blankRow 4 {}]) =
      true := by
  native_decide

/-- The **stashed alt screen**, whose grid only `decodedRenderable` checks — `decodedOk`
looks at the stashed cursor and stops there. A session in the alt screen carries the main
screen in `altGrid`, and `Render.screens_paint_alt` paints it, so a stash of one row on a
two-row terminal loads laid out at two rows, as the grid shown does. -/
example :
    (let v :=
        { Vt.init 4 2 with
          altGrid := some (#[blankRow 4 {}], { cur := { x := 0, y := 0 } }), altKept := #[] }
     (load (save { vt := v, cwd := "", fields := [] })).map (·.vt.altGrid.map (·.1)) ==
        some (some (Array.replicate 2 (blankRow 4 {})))) =
      true := by
  native_decide

/-- The **tab ruler**, the fourth sub-clause: `wVt` writes `tabs` as its own list, so a file
can name a ruler of any length. `Render.restore_tabs_any` needs it to be the width of the
screen (`Resume.resume_tabs_of_load` is what that buys), and `Renderable` does not carry it. -/
example :
    (let v := { Vt.init 4 2 with tabs := #[false, false] }
     (load (save { vt := v, cwd := "", fields := [] })).isNone) =
      true := by
  native_decide

/-- The **kept alternate screen**, the fifth and sixth sub-clauses: while the main screen is shown,
the alternate one a terminal keeps is a screen of its size, and while the alternate screen is
shown none is kept, the shown one being it. A kept screen of one row on a two-row terminal loads
laid out at two rows (`Vt.fit`); one kept beside the alternate screen shown is refused. -/
example :
    (let loaded := fun (v : Vt) => load (save { vt := v, cwd := "", fields := [] })
     (loaded { Vt.init 4 2 with altKept := #[blankRow 4 {}] }).map (·.vt.altKept) ==
          some (Array.replicate 2 (blankRow 4 {})) &&
        (loaded
            { Vt.init 4 2 with altGrid := some (Array.replicate 2 (blankRow 4 {}), {}) }).isNone) =
      true := by
  native_decide

/-- Their neighbours load, so that the refusal above is its sub-clause's: a kept screen of two
rows, one of them written, and the alternate screen shown with none kept. -/
example :
    ([{ Vt.init 4 2 with altKept := #[(blankRow 4 {}).set! 0 { base := 'k' }, blankRow 4 {}] },
            { Vt.init 4 2 with
              altGrid := some (Array.replicate 2 (blankRow 4 {}), {}), altKept := #[] }].all
        fun (v : Vt) => (load (save { vt := v, cwd := "", fields := [] })).isSome) =
      true := by
  native_decide

/-- **The ring's rows are not held to the screen's width**, and this fixture is that decision made
visible rather than a hole left implied. `Vt.resize` reinstalls the grid and the ruler at the
new width and leaves the scrollback rows at their old one, so a live session that has been
resized holds ring rows wider than `cols` — a legitimate checkpoint the door must accept.
The consequence is that `Render.restore_sb_exact`'s `hrok` stays unreachable from disk.

Fed 5 lines into a 10×2 screen and then resized to 6 wide: the ring rows are 10 wide, the
screen is 6, and the checkpoint loads. -/
example :
    (let v := ((Vt.init 10 2).feedBytes "1\r\n2\r\n3\r\n4\r\n5".toUTF8).resize 6 2
     match load (save { vt := v, cwd := "", fields := [] }) with
      | some ck' => ck'.vt.sb.toList.any (fun r => r.size != 6) && ck'.vt.colCount == 6
      | none => false) =
      true := by
  native_decide

/-- …but no ring row is wider than any terminal: the history keeps a row at the width it was
pushed, and no terminal is wider than `clampDim`'s 1000 columns, so a record holding a history row
of 1001 cells is damage, which the decoder refuses before it expands the row's runs (`rRingB`), as
it must a row whose runs claim more cells than memory holds. Its neighbour, a history row of 1000
cells, loads. -/
example :
    (let withRow := fun (n : Nat) =>
        ({ vt := { Vt.init 4 2 with sb := { data := #[Array.replicate n {}], start := 0 } },
            cwd := "", fields := [] } : Ckpt Vt.Vt)
     (load (save (withRow 1001))).isNone && (loadBytes (saveBytes (withRow 1001))).isNone &&
       (load (save (withRow 1000))).isSome && (loadBytes (saveBytes (withRow 1000))).isSome) =
      true := by
  native_decide

/-! ### Cells no linger writes

The reader holds each cell it reads to the cell rule (`cellWithin`), which every cell of a terminal
a session holds keeps (`within_of_liveReachable`): at most eight marks, none of them a control, and
a width of 0, 1 or 2. It refuses a record holding any other cell, on a screen or in the history, as
it reaches that cell, before it holds the record's terminal, and the store keeps no terminal that
holds one (`within`). A cell the rule admits that no emulator holds, of a control as its base or
half of a wide pair, loads as the door lays its row out (`Vt.fit`). -/

/-- The record of a 4×2 screen whose history holds one row, `row`. -/
def withHistory (row : Row) : Ckpt Vt.Vt :=
  { vt := { Vt.init 4 2 with sb := { data := #[row], start := 0 } }, cwd := "", fields := [] }

/-- The record whose history row holds `c` at its second column, among blanks. -/
def withHistoryCell (c : Cell) : Ckpt Vt.Vt := withHistory ((blankRow 4 {}).set! 1 c)

/-- Whether the reader refuses a record, from a list of bytes and from an array, and the store
keeps none of its terminal. -/
def refused (c : Ckpt Vt.Vt) : Bool :=
  (load (save c)).isNone && (loadBytes (saveBytes c)).isNone && !within c.vt

/-- The history a record loads with, from a list of bytes and from an array. -/
def loadedHistory (c : Ckpt Vt.Vt) : Option (List Row) × Option (List Row) :=
  ((load (save c)).map (·.vt.sb.toList), (loadBytes (saveBytes c)).map (·.vt.sb.toList))

/-- A history cell with a **C0 control among its marks** is refused. -/
example : refused (withHistoryCell { base := 'e', marks := ['\x01'] }) = true := by native_decide

/-- A history cell with a **C1 control among its marks** is refused. -/
example : refused (withHistoryCell { base := 'e', marks := ['\u0085'] }) = true := by native_decide

/-- A history cell of **nine marks** is refused, before the reader reads a mark (`rList`). -/
example : refused (withHistoryCell { base := 'e', marks := List.replicate 9 '\u0301' }) = true := by
  native_decide

/-- A history cell **three columns wide** is refused. -/
example : refused (withHistoryCell { base := 'e', width := 3 }) = true := by native_decide

/-- A screen cell three columns wide is refused as a history one is, though the door would lay it
out as a blank: the store keeps no terminal that holds one, and keeps its fit. -/
example :
    (let v : Vt := { Vt.init 1 1 with grid := #[#[{ width := 3 }]] }
     refused { vt := v, cwd := "", fields := [] } && within v.fit &&
       (load (save { vt := v.fit, cwd := "", fields := [] })).isSome) =
      true := by
  native_decide

/-- Their neighbours load, so that each refusal is its clause's: eight marks, a printable mark, and
a glyph two columns wide with its shadow. -/
example :
    ([withHistoryCell { base := 'e', marks := List.replicate 8 '\u0301' },
            withHistoryCell { base := 'e', marks := ['\u0301'] },
            withHistory
              (((blankRow 4 {}).set! 1 { base := '中', width := 2 }).set! 2 { width := 0 })].all
        fun c => (load (save c)).isSome && (loadBytes (saveBytes c)).isSome && within c.vt) =
      true := by
  native_decide

/-- A history cell whose **base is a C0 control or DEL**, which the rule admits, loads as the door
lays its row out: a blank of its pen. -/
example :
    (let bold : Pen := { bold := true }
     let blank := (blankRow 4 {}).set! 1 { pen := bold }
     [withHistoryCell { base := '\x01', pen := bold },
           withHistoryCell { base := '\x7F', pen := bold }].all
       fun c => loadedHistory c == (some [blank], some [blank])) =
      true := by
  native_decide

/-- A history row holding **half of a wide pair**, `中` with no shadow, loads as the door lays its
line out at these widths: `a`, `中` with its shadow and `b`, then `c` on a row of its own. -/
example :
    (let row : Row :=
        #[{ base := 'a' }, { base := '中', width := 2 }, { base := 'b' }, { base := 'c' }]
     let laid : List Row :=
       [#[{ base := 'a' }, { base := '中', width := 2 }, { width := 0 }, { base := 'b' }],
         (blankRow 4 {}).set! 0 { base := 'c' }]
     !Ref.laid row && loadedHistory (withHistory row) == (some laid, some laid)) =
      true := by
  native_decide

/-- A history row holding a **C1 control as a base**, wider than the screen, as a resized session
keeps a row, loads at its own width with every other cell at its column: the control a blank of
its pen, and `中` with its shadow at the third and fourth columns. -/
example :
    (let row : Row :=
        #[{ base := 'a' }, { base := '\u0085' }, { base := '中', width := 2 }, { width := 0 },
          { base := 'b' }, { base := 'c' }]
     !Ref.laid row &&
        loadedHistory (withHistory row) == (some [row.set! 1 {}], some [row.set! 1 {}])) =
      true := by
  native_decide

/-! ### The corrupt record, part three: what only the emulator establishes

`Vt.decodedOk` also checks what no bound implies but every live session satisfies and a repaint
needs: a wrap is pending only at the right margin, for the cursor, the saved cursor, the stashed
one and the one DECSC saved for the kept alternate screen, and the region spans two rows unless
the screen has one. Each refused fixture breaks one of them; its accepted neighbour keeps it.
Under origin mode the cursor stands in the scroll region or where a slot keeps it outside, which
the door establishes rather than checks (`Vt.confine`).
-/

/-- Under origin mode, a cursor above the region that no slot keeps there loads on the region's
top row, and one that the DECSC slot keeps there, saved with origin mode above the region, loads
where it stands. -/
example :
    (let above := fun (s : Saved) =>
        let v : Vt :=
          { Vt.init 4 3 with
            modes := { origin := true }, top := 1, bot := 2, saved := s }
        (load (save { vt := v, cwd := "", fields := [] })).map (·.vt.cursor.y)
     above {} == some 1 && above { origin := true } == some 0) =
      true := by
  native_decide

/-- Refused: a wrap pending at column 1 in each of the four cursors, and a region of one row on a
three-row screen. -/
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

/-- Accepted: the cursor inside the region under origin mode, each wrap pending at the last
column, and a region of two rows. -/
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

/-- A record tracking mouse protocol 5, which no sequence sets, is refused, as is one that holds 5
in the slot of X10's mode or of 1000 to 1003; one tracking or holding none, 9, 1000, 1002 or 1003
loads. -/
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

/-- A record whose title holds BEL, ESC, CAN or SUB, as a linger kept one before CAN and SUB
cancelled an OSC, or more than 2042 bytes, loads without those characters and cut between glyphs
to 2042 bytes, so that a title an older linger cut at a character to 2046 bytes loads cut at a
glyph; a title of 2042 bytes loads as it is. -/
example :
    (let title := fun (t : String) =>
        (load (save { vt := { Vt.init 4 2 with title := t }, cwd := "", fields := [] })).map
          (·.vt.title)
     let ascii := fun (n : Nat) => String.ofList (List.replicate n 'a')
      let accented := fun (n : Nat) => String.ofList (List.replicate n '\u00E9')
      title "a\x07b\x1Bc\x18d\x1Ae" == some "abcde" && title (ascii 2047) == some (ascii 2042) &&
        title ("a" ++ accented 1023) == some ("a" ++ accented 1020) &&
        title (ascii 2042) == some (ascii 2042) &&
        title (ascii 2042 ++ "🇫") == some (ascii 2042) &&
        title (ascii 2038 ++ "🇫🇷") == some (ascii 2038) &&
        title (ascii 2038 ++ "❤\uFE0Fé") == some (ascii 2038)) =
      true := by
  native_decide

/-! ### The cursors of a record of other widths

The fit puts each cursor where its cell goes (`Ref.fitPlace`), but leaves one where it stands past
the last column, waiting to wrap away from it, or outside the scroll region under origin mode. The
door then refuses the first two, as it refuses them on a line the fit keeps, and puts the third on
the region's nearest row unless a slot keeps it there (`Vt.confine`). -/

/-- A cursor **past the last column** on a line other widths laid out is refused as it is on a line
the fit keeps: the fit leaves it where it stands (`Ref.fitPlace`), where no print leaves a cursor,
and the door refuses it (`Good.curX`). Its neighbour, the cursor on the row's first column, loads,
so the refusal is the cursor's. -/
example :
    (let odd : Row := (blankRow 4 {}).set! 0 { base := '\uFA6E' }
     let at_ := fun (c : Cursor) =>
       { Vt.init 4 2 with grid := #[odd, blankRow 4 {}], cursor := c }
     !Ref.laid odd &&
       (load (save { vt := at_ { x := 9 }, cwd := "", fields := [] })).isNone &&
       (load (save { vt := at_ {}, cwd := "", fields := [] })).isSome) =
      true := by
  native_decide

/-- A wrap **waiting away from the last column** is refused on a line other widths laid out as on
one the fit keeps (above): for the cursor and for each slot DECSC fills, the saved cursor, the
stashed one and the one saved for the kept alternate screen, the fit leaves such a cursor where it
stands, waiting (`Ref.fitPlace`), and the door refuses it. Their neighbours, each waiting at the
last column, load. -/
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

/-- The record build 535 saved for a 4×3 screen fed `wxyz`, `ab` U+FA6E U+FA6F and `cdef`, a line
each, then DECSTBM 2;3 and DECOM (`CSI ? 6 h`), which put the cursor on the region's first row,
captured once: build 535 took U+FA6E and U+FA6F at one column. -/
def origin535 : List UInt8 :=
  [76, 78, 71, 82, 8, 4, 3, 3, 4, 1, 119, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 120, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 121, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 122, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    4, 1, 97, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 98, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 238, 244,
    3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 239, 244, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 99,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 100, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 101, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 102, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 4, 47, 115, 114, 118, 1, 10, 115, 116, 97, 114, 116, 101, 100, 95, 98, 121,
    3, 99, 108, 105]

/-- It loads: its second line prints anew into two rows at these widths, which takes `wxyz` up into
the history, and its cursor, whose cell goes up with the line onto the screen's first row, above
the region, goes onto the region's first row, the nearest, with the region as the program set it.
The source holds the two at one column, the cursor on the region's first row, and the region and
origin mode set. -/
example :
    (let cells := fun (r : Row) => r.toList.map fun x => (x.base, x.width)
     let sp := (' ', 1)
     (origin535.drop 88).take 6 == [1, 238, 244, 3, 0, 1] &&
       (origin535.drop 103).take 6 == [1, 239, 244, 3, 0, 1] &&
       (origin535.drop 171).take 3 == [0, 1, 0] && (origin535.drop 183).take 2 == [1, 1] &&
       (origin535.drop 194).take 2 == [1, 2] &&
       (match load origin535 with
       | some c =>
         (List.range c.vt.rows).map (fun y => cells (c.vt.getRow y)) ==
             [[('a', 1), ('b', 1), ('\uFA6E', 2), (' ', 0)], [('\uFA6F', 2), (' ', 0), sp, sp],
               [('c', 1), ('d', 1), ('e', 1), ('f', 1)]] &&
           (Render.sbRows c.vt).toList.map cells == [[('w', 1), ('x', 1), ('y', 1), ('z', 1)]] &&
           (c.vt.cursor.x, c.vt.cursor.y, c.vt.cursor.pending) == (0, 1, false) &&
           c.vt.modes.origin && (c.vt.top, c.vt.bot) == (1, 2)
       | none => false)) =
      true := by
  native_decide

/-! ### The LNGR layout

The round-trip theorems hold of any field order, so a writer and reader reordered together
pass them while a checkpoint already on disk decodes to a different state. These pin one
record's bytes. Its three cells give the seven pen flags distinct patterns, so any reordering
of the pen flags changes a byte. Every other field is pinned only at the value it holds here:
swapping two fields that hold the same value, such as two false modes, still passes.

Format version 2 adds one byte to version 1: the origin mode after each saved cursor's pen, in
the DECSC slot and in the stashed main screen. Format version 3 adds one more: the cursor's shape
after the modes, and format versions 4 and 5 keep that layout under their own tags. Format
versions 6 to 9 extend it, and each writes a terminal that holds none of its additions as the
version before it did, but the tag. Format version 10 keeps version 9's layout, its cells laid out
at its own widths, format version 11 keeps version 10's, its cursors' bytes saying whether each
holds and whether it waits, format version 12 puts the history's three counts in front of it, and
format version 13 puts in front of those when its daemon asked for the record. The version 1 to 12
bytes below are what those writers wrote, so they pin that `saveV1` to `saveV12`, which
`load_saveV1_live` to `load_saveV11_live` and `load_saveV12` are about, are those formats. -/

/-- A record with indexed and RGB colours, nondefault modes, a blinking bar cursor, both cursors,
a title, a line drawing set, a cwd and a label. -/
def golden : Ckpt Vt.Vt :=
  { vt :=
      (Vt.init 3 2).feedBytes
        ("\x1b[0;1;3;5;9;38;5;3;48;2;1;2;3mA\x1b[0;2;3;7;9mB\x1b[0;4;5;7;9mC\x1b[0m" ++
            "\x1b[?1h\x1b[?2004h\x1b[?1004h\x1b[?1002h\x1b[?1006h\x1b[?25l\x1b[4h\x1b=\x1b[5 q" ++
            "\x1b[2;1H\x1b7\x1b[1;2H\x1b]2;t\x07\x1b(0").toUTF8
    cwd := "/c", fields := [("k", "v")] }

/-- The record with a steady cursor: what its version 3 to 6 records load to, since none of those
formats saved whether the cursor blinks, which DECSCUSR 5 sets. -/
def goldenSix : Ckpt Vt.Vt := { golden with vt.modes.cursorBlink := false }

/-- The record with the terminal's own cursor shape, steady: what its version 1 and 2 records
load to, since neither format saved a shape. -/
def goldenOwnShape : Ckpt Vt.Vt := { goldenSix with vt.modes.cursorShape := 0 }

/-- Its bytes in format version 13: the byte 0 of a record no daemon dated, the history's counts,
none, then, after the mouse protocol, 1002, the byte of SGR's encoding with bit 1 set and the byte
after it, of the encoding and the cursor's blinking, and the shape 5 after the modes; its alternate
screen is the blank one a terminal starts with, so the bell's byte leaves bit 3 clear and no kept
screen follows, and every row ends hard, so it leaves bit 4 clear and no ends follow. Change them
only together with the version byte in `magic`. -/
def goldenBytes : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 0, 0, 0, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1,
    1, 66, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 3,
    10, 1, 5, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0,
    2, 47, 99, 1, 1, 107, 1, 118]

/-- The writer produces exactly those bytes, of a cursor that blinks. -/
example : (golden.vt.modes.cursorBlink && (saveBytes golden).toList == goldenBytes) = true := by
  native_decide

/-- The reader decodes those bytes to the record, with its parser quiesced. -/
example : ((loadBytes ⟨goldenBytes.toArray⟩).map saveBytes == some (saveBytes golden)) = true := by
  native_decide

/-- Its bytes in format version 12, as the version 12 writer wrote them. Never change them: they
are the checkpoints version 12 left on disk. -/
def goldenV12Bytes : List UInt8 :=
  [76, 78, 71, 82, 12, 0, 0, 0, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1, 1,
    66, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 3, 10,
    1, 5, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0, 2,
    47, 99, 1, 1, 107, 1, 118]

/-- `saveV12` writes those bytes, and a version 12 checkpoint, which holds no time, loads to the
record, which no daemon dated. -/
example :
    (golden.asked.isNone && saveV12 golden == goldenV12Bytes &&
        (loadBytes ⟨goldenV12Bytes.toArray⟩).map saveBytes == some (saveBytes golden)) =
      true := by
  native_decide

/-- Its bytes in format version 11, as the version 11 writer wrote them. Never change them: they
are the checkpoints version 11 left on disk. -/
def goldenV11Bytes : List UInt8 :=
  [76, 78, 71, 82, 11, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1, 1, 66, 0, 1,
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 3, 10, 1, 5, 0,
    1, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0, 2, 47, 99, 1,
    1, 107, 1, 118]

/-- `saveV11` writes those bytes, and a version 11 checkpoint, which holds no counts, loads to the
record, whose history has none. -/
example :
    (saveV11 golden == goldenV11Bytes &&
        (loadBytes ⟨goldenV11Bytes.toArray⟩).map saveBytes == some (saveBytes golden)) =
      true := by
  native_decide

/-- Its bytes in format version 10, as the version 10 writer wrote them. Never change them: they
are the checkpoints version 10 left on disk. -/
def goldenV10Bytes : List UInt8 :=
  [76, 78, 71, 82, 10, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1, 1, 66, 0, 1,
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 3, 10, 1, 5, 0,
    1, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0, 2, 47, 99, 1,
    1, 107, 1, 118]

/-- `saveV10` writes those bytes, and a version 10 checkpoint, which holds no counts, loads to the
record, whose history has none and none of whose cursors holds at the last column. -/
example :
    (saveV10 golden == goldenV10Bytes &&
        (loadBytes ⟨goldenV10Bytes.toArray⟩).map saveBytes == some (saveBytes golden)) =
      true := by
  native_decide

/-- A record whose cursor holds at the last column without waiting to wrap, as a print with autowrap
off leaves it, and whose cursor DECSC saved holds there waiting to wrap. -/
def goldenWaits : Ckpt Vt.Vt :=
  { vt := (Vt.init 2 1).feedBytes "ab\x1b7\x1b[?7l\rab".toUTF8, cwd := "", fields := [] }

/-- Its bytes in format version 13: undated, the history's counts, none, then the cursor's byte 2, a
hold without a wait, at position 41, and the saved cursor's byte 1, a hold that waits. -/
def goldenWaitsBytes : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 0, 0, 0, 2, 1, 1, 2, 1, 97, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 98, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 98, 0, 0]

/-- The writer produces exactly those bytes, and the reader decodes them to the record. -/
example :
    (goldenWaits.vt.cursor.pending && !goldenWaits.vt.cursor.armed &&
        goldenWaits.vt.saved.cur.pending &&
        goldenWaits.vt.saved.cur.armed &&
        (saveBytes goldenWaits).toList == goldenWaitsBytes &&
        (loadBytes ⟨goldenWaitsBytes.toArray⟩).map saveBytes == some (saveBytes goldenWaits)) =
      true := by
  native_decide

/-- Every format reads a cursor's bytes 0 to 3 alike; it reads a byte above them as a hold that
waits before format 11, as it read every byte but 0 as one, and formats 11 to 13 refuse the
record. -/
example :
    ([0, 1, 2, 3].all (fun b => rWait true [b] == rWait false [b] && (rWait false [b]).isSome) &&
        rWait false [4] == none &&
        rWait true [4] == some ((true, true), []) &&
        rWait true [255] == some ((true, true), []) &&
        (load (goldenWaitsBytes.set 41 4)).isNone &&
        (load (magicV12 ++ (goldenWaitsBytes.set 41 4).drop 6)).isNone &&
        (load (magicV11 ++ (goldenWaitsBytes.set 41 4).drop 9)).isNone &&
        (load (magicV10 ++ (goldenWaitsBytes.set 41 4).drop 9)).map
            (fun c => (c.vt.cursor.pending, c.vt.cursor.armed)) ==
          some (true, true) &&
        (load (magicV10 ++ goldenWaitsBytes.drop 9)).map save == some goldenWaitsBytes) =
      true := by
  native_decide

/-- Its bytes in format version 9, as the version 9 writer wrote them. Never change them: they
are the checkpoints version 9 left on disk. -/
def goldenV9Bytes : List UInt8 :=
  [76, 78, 71, 82, 9, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1, 1, 66, 0, 1,
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 3, 10, 1, 5, 0,
    1, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0, 2, 47, 99, 1,
    1, 107, 1, 118]

/-- `saveV9` writes those bytes, and a version 9 checkpoint, which holds no counts, loads to the
record, whose history has none and which holds no character whose width version 10 changed. -/
example :
    (saveV9 golden == goldenV9Bytes &&
        (loadBytes ⟨goldenV9Bytes.toArray⟩).map saveBytes == some (saveBytes golden)) =
      true := by
  native_decide

/-- Its bytes in format version 8, as the version 8 writer wrote them. Never change them: they
are the checkpoints version 8 left on disk. -/
def goldenV8Bytes : List UInt8 :=
  [76, 78, 71, 82, 8, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1, 1, 66, 0, 1,
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 3, 10, 1, 5, 0,
    1, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0, 2, 47, 99, 1,
    1, 107, 1, 118]

/-- `saveV8` writes those bytes, and a version 8 checkpoint, which holds no ends, loads to the
record, whose rows all end hard. -/
example :
    (saveV8 golden == goldenV8Bytes &&
        (loadBytes ⟨goldenV8Bytes.toArray⟩).map saveBytes == some (saveBytes golden)) =
      true := by
  native_decide

/-- Its bytes in format version 7, as the version 7 writer wrote them. Never change them: they
are the checkpoints version 7 left on disk. -/
def goldenV7Bytes : List UInt8 :=
  [76, 78, 71, 82, 7, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1, 1, 66, 0, 1,
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 3, 10, 1, 5, 0,
    1, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0, 2, 47, 99, 1,
    1, 107, 1, 118]

/-- `saveV7` writes those bytes, and a version 7 checkpoint loads to the record, cursor's blinking
and all, which version 7 saved. -/
example :
    (saveV7 golden == goldenV7Bytes &&
        (loadBytes ⟨goldenV7Bytes.toArray⟩).map saveBytes == some (saveBytes golden)) =
      true := by
  native_decide

/-- A record whose program wrote on the alternate screen in bold, saved the cursor there with
DECSC and showed the main screen again: the alternate screen kept while the main one shows, with
its DECSC slot, which format version 8 added. -/
def goldenKept : Ckpt Vt.Vt :=
  { vt := (Vt.init 3 2).feedBytes "\x1b[?47h\x1b[1mAB\x1b[2;2H\x1b7\x1b[?47l".toUTF8
    cwd := "/k", fields := [] }

/-- Its bytes in format version 13: undated, the history's counts, none, then the bell's byte with
bit 3 set, then the kept screen's rows, `AB` in bold over a blank, and what DECSC saved for it, the
cursor at column 1 of row 1 and the bold pen. Change them only together with the version byte in
`magic`. -/
def goldenKeptBytes : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 0, 0, 0, 3, 2, 2, 1, 3, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 32, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 2, 3, 1, 65,
    0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 66, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 32, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 3, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 2, 47, 107, 0]

/-- The writer produces exactly those bytes of a record that keeps an alternate screen, and the
reader decodes them to the record, its kept screen and that screen's DECSC slot among them. -/
example :
    ((keptOf goldenKept.vt).isSome && (saveBytes goldenKept).toList == goldenKeptBytes &&
        ((loadBytes ⟨goldenKeptBytes.toArray⟩).map fun c =>
            c.vt.altKept == goldenKept.vt.altKept && c.vt.altSaved == goldenKept.vt.altSaved) ==
          some true) =
      true := by
  native_decide

/-- A record whose rows end each of the three ways, which format version 9 added: `abcd` wraps soft
on a screen of 3 columns and 3 rows, `12` then a wide glyph, which the last column cannot hold,
pads, and the wrap pushes the soft row into the history. -/
def goldenEnds : Ckpt Vt.Vt :=
  { vt := (Vt.init 3 3).feedBytes "abcd\r\n12中".toUTF8, cwd := "/e", fields := [] }

/-- Its bytes in format version 13: undated, the history's counts, the one row the wrap pushed, then
the bell's byte with bit 4 set, beside bit 1 for the glyph REP repeats, then how the rows end, a
byte each: the screen's, hard, padded and hard, none of a stashed or a kept screen, and the
history's, soft. Change them only together with the version byte in `magic`. -/
def goldenEndsBytes : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 1, 0, 0, 3, 3, 3, 2, 1, 100, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 32, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 49, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 50, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 173, 156, 1, 0, 2, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,
    2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 1, 3, 1,
    97, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 98, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 99, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 173, 156, 1, 3,
    0, 2, 0, 0, 0, 1, 1, 2, 47, 101, 0]

/-- The writer produces exactly those bytes of a record whose rows end each of the three ways, and
the reader decodes them to the record, how each row ends among it. -/
example :
    (endsOf goldenEnds.vt == some (#[End.hard, End.padded, End.hard], #[], #[], #[End.soft]) &&
        (saveBytes goldenEnds).toList == goldenEndsBytes &&
        (loadBytes ⟨goldenEndsBytes.toArray⟩).map (fun c => endsOf c.vt) ==
          some (endsOf goldenEnds.vt)) =
      true := by
  native_decide

/-- How the rows end is taken as written: a list of ends shorter or longer than the screen loads as
it is, and a byte past 2, which names no end, is refused. -/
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

/-- Its bytes in format version 6, as the version 6 writer wrote them. Never change them: they
are the checkpoints version 6 left on disk. -/
def goldenV6Bytes : List UInt8 :=
  [76, 78, 71, 82, 6, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1, 1, 66, 0, 1,
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 1, 1, 5, 0, 1,
    3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0, 2, 47, 99, 1, 1,
    107, 1, 118]

/-- `saveV6` writes those bytes, and a version 6 checkpoint loads to the record with a steady
cursor. -/
example :
    (saveV6 goldenSix == goldenV6Bytes &&
        (loadBytes ⟨goldenV6Bytes.toArray⟩).map saveBytes == some (saveBytes goldenSix)) =
      true := by
  native_decide

/-- Its bytes in format version 5, as the version 5 writer wrote them. Never change them: they
are the checkpoints version 5 left on disk. -/
def goldenV5Bytes : List UInt8 :=
  [76, 78, 71, 82, 5, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1, 1, 66, 0, 1,
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 1, 1, 5, 0, 1,
    3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0, 2, 47, 99, 1, 1,
    107, 1, 118]

/-- `saveV5` writes those bytes, and a version 5 checkpoint loads to the record with a steady
cursor. -/
example :
    (saveV5 goldenSix == goldenV5Bytes &&
        (loadBytes ⟨goldenV5Bytes.toArray⟩).map saveBytes == some (saveBytes goldenSix)) =
      true := by
  native_decide

/-- Its bytes in format version 4, as the version 4 writer wrote them. Never change them: they
are the checkpoints version 4 left on disk. -/
def goldenV4Bytes : List UInt8 :=
  [76, 78, 71, 82, 4, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1, 1, 66, 0, 1,
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 1, 1, 5, 0, 1,
    3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0, 2, 47, 99, 1, 1,
    107, 1, 118]

/-- `saveV4` writes those bytes, and a version 4 checkpoint loads to the record with a steady
cursor. -/
example :
    (saveV4 goldenSix == goldenV4Bytes &&
        (loadBytes ⟨goldenV4Bytes.toArray⟩).map saveBytes == some (saveBytes goldenSix)) =
      true := by
  native_decide

/-- A record's starter, `started_by`, reads only from a version 5 or 6 record: in an earlier one it
is a label a person set while labels were generic, which reads as no field, beside the others. -/
example :
    (let labelled : Ckpt Vt.Vt := { golden with fields := [("started_by", "x"), ("k", "v")] }
     let read (bytes : List UInt8) := (loadBytes ⟨bytes.toArray⟩).map (·.fields)
     read (save labelled) == some labelled.fields &&
       read (saveV5 labelled) == some labelled.fields &&
       [saveV1 labelled, saveV2 labelled, saveV3 labelled, saveV4 labelled].all
         (read · == some [("k", "v")])) =
      true := by
  native_decide

/-- Its bytes in format version 3, as the version 3 writer wrote them. Never change them: they
are the checkpoints version 3 left on disk. -/
def goldenV3Bytes : List UInt8 :=
  [76, 78, 71, 82, 3, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1, 1, 66, 0, 1,
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 1, 1, 5, 0, 1,
    3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0, 2, 47, 99, 1, 1,
    107, 1, 118]

/-- `saveV3` writes those bytes, and a version 3 checkpoint loads to the record with a steady
cursor, whose labels no import made. -/
example :
    (saveV3 goldenSix == goldenV3Bytes &&
        (loadBytes ⟨goldenV3Bytes.toArray⟩).map saveBytes == some (saveBytes goldenSix)) =
      true := by
  native_decide

/-- A record an import made before a row had a description, in each earlier format: its labels read
with the description the import gives them, the window's name, after the import's labels. A record
of today's format without one reads without one, as does an earlier record with one, an empty one
included, and an earlier record of a session no import made or of a window with no name. -/
example :
    (let tmux := [("tmux.session", "s"), ("tmux.window", "1"), ("tmux.window-title", "w")]
     let read (bytes : List UInt8) := (loadBytes ⟨bytes.toArray⟩).map (·.fields)
      let old : Ckpt Vt.Vt := { golden with fields := tmux }
      let mine : Ckpt Vt.Vt := { golden with fields := tmux ++ [("description", "")] }
      let blank : Ckpt Vt.Vt := { golden with fields := [("tmux.window-title", "")] }
      [saveV1 old, saveV2 old, saveV3 old].all (read · == some (tmux ++ [("description", "w")])) &&
        read (save old) == some tmux &&
        read (saveV3 mine) == some mine.fields &&
        read (saveV3 golden) == some golden.fields &&
        read (saveV3 blank) == some blank.fields) =
      true := by
  native_decide

/-- Its bytes in format version 2, as the version 2 writer wrote them. Never change them: they
are the checkpoints version 2 left on disk. -/
def goldenV2Bytes : List UInt8 :=
  [76, 78, 71, 82, 2, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1, 1, 66, 0, 1,
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 1, 1, 0, 1, 3,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0, 2, 47, 99, 1, 1,
    107, 1, 118]

/-- `saveV2` writes those bytes, and a version 2 checkpoint loads: to the record with the
terminal's own cursor shape, steady. -/
example :
    (golden.vt.modes.cursorShape == 5 && saveV2 goldenSix == goldenV2Bytes &&
        (loadBytes ⟨goldenV2Bytes.toArray⟩).map saveBytes == some (saveBytes goldenOwnShape)) =
      true := by
  native_decide

/-- Its bytes in format version 1, as the version 1 writer wrote them. Never change them: they
are the checkpoints version 1 left on disk. -/
def goldenV1Bytes : List UInt8 :=
  [76, 78, 71, 82, 1, 3, 2, 2, 3, 1, 65, 0, 1, 1, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 0, 1, 1, 66, 0, 1,
    0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 67, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 32, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 234, 7, 1, 1, 0, 1, 3,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 116, 1, 0, 0, 0, 2, 47, 99, 1, 1, 107,
    1, 118]

/-- `saveV1` writes those bytes, and a version 1 checkpoint loads: to the record with the
terminal's own cursor shape, steady, whose saved cursor was taken with origin mode off. -/
example :
    (saveV1 goldenSix == goldenV1Bytes &&
        (loadBytes ⟨goldenV1Bytes.toArray⟩).map saveBytes == some (saveBytes goldenOwnShape)) =
      true := by
  native_decide

/-- The stashed main screen's DECSC slot, which DECSET 1049 saved, and the alternate screen's own,
which DECSC saved there, both under origin mode, which is off again on the alternate screen. -/
def originGolden : Ckpt Vt.Vt :=
  { vt := (Vt.init 3 2).feedBytes "\x1b[?6h\x1b[?1049h\x1b7\x1b[?6l".toUTF8, cwd := "",
    fields := [] }

/-- Its bytes. -/
def originBytes : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 0, 0, 0, 3, 2, 2, 1, 3, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 32, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 3, 0, 0, 0, 0, 0, 1, 2, 1, 3, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 32, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0]

/-- The writer produces those bytes, which carry both origin modes on, the reader keeps them,
and the record in format version 1 loads with both off, as `load_saveV1_live` states. -/
example :
    (let saved (c : Ckpt Vt.Vt) := (c.vt.saved.origin, c.vt.altGrid.map (·.2.origin))
     saved originGolden == (true, some true) && !originGolden.vt.modes.origin &&
       (saveBytes originGolden).toList == originBytes &&
       (loadBytes ⟨originBytes.toArray⟩).map saved == some (true, some true) &&
       (loadBytes ⟨(saveV1 originGolden).toArray⟩).map saved == some (false, some false)) =
      true := by
  native_decide

/-- What format version 6 added: concealed and doubly underlined text, drawn in two cells and kept
by the pen, a DECSC slot saved with G0 line drawing and Shift Out, both undone since, and `x`,
the character REP repeats. -/
def tailGolden : Ckpt Vt.Vt :=
  { vt := (Vt.init 3 2).feedBytes "\x1b[8;21mA\x1b(0\x0e\x1b7\x0f\x1b(Bx".toUTF8, cwd := "",
    fields := [] }

/-- Its bytes: each flag version 5 wrote as a byte of 0 or 1 with bit 1 set, and after it what it
says follows, `2, 3` after each pen's struck-through text, `2, 5` after the slot's origin mode
and `2, 120` after the bell. -/
def tailBytes : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 0, 0, 0, 3, 2, 2, 3, 1, 65, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 1, 120, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 1, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 32, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 2, 5, 0, 0, 0, 0, 2, 120, 0, 0]

/-- The writer produces those bytes and the reader keeps what they hold, and the record in format
version 1 loads with the slot's character sets ASCII, G0 shifted in, as `load_saveV1_live`
states. -/
example :
    (let held (c : Ckpt Vt.Vt) :=
       (c.vt.pen.conceal, c.vt.pen.doubleUnderline, c.vt.saved.g0Line, c.vt.saved.g1Line,
         c.vt.saved.shiftOut, c.vt.last)
     held tailGolden == (true, true, true, false, true, some 'x') &&
       !tailGolden.vt.g0Line && !tailGolden.vt.shiftOut &&
       (saveBytes tailGolden).toList == tailBytes &&
       (loadBytes ⟨tailBytes.toArray⟩).map held == some (held tailGolden) &&
       (loadBytes ⟨(saveV1 tailGolden).toArray⟩).map held ==
         some (true, true, false, false, false, some 'x')) =
      true := by
  native_decide

/-! ### The byte-array reader

`loadBytes_eq` proves that `loadBytes` returns what `load` returns on the array's bytes. These
run the byte-array reader on one record with a two-byte width, two- and three-byte codepoints,
a combining mark, indexed and RGB colours, bold and underline, a stashed main screen, a title
and labels. No theorem states that a torn write is refused, so every truncation of the record
is checked. -/

/-- A 130-column screen with a wide glyph, a combining mark, an indexed foreground and an RGB
background in bold and underline, stashed by switching to the alternate screen, under a
non-ASCII title. -/
def rich : Ckpt Vt.Vt :=
  { vt :=
      (Vt.init 130 3).feedBytes
        "\x1b]2;tïtle\x07\x1b[38;5;200;48;2;1;2;3;1;4m中éx\x1b[0m\r\nok\x1b[?1049hALT".toUTF8
    cwd := "/tmp/ü", fields := [("k", "v"), ("ключ", "значение")] }

/-- The control: the emulator produced each screen part named above, and the byte-array writer
and reader round-trip the record. `save` writes every decoded field. -/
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

/-- Every truncation, a trailing byte and a second record are refused. -/
example :
    (let bytes := saveBytes rich
     (List.range bytes.size).all (fun k => (loadBytes (bytes.extract 0 k)).isNone) &&
       (loadBytes (bytes.push 0)).isNone && (loadBytes (bytes ++ bytes)).isNone) =
      true := by
  native_decide

end Linger.Session.Checkpoint.Tests
