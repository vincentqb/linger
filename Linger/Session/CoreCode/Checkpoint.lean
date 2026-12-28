module

public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Vt
public import Linger.Session.CoreCode.Record
-- A **permanent** friend import, and the one in the tree that needs its reason
-- written down. `rVt` forges no `Vt`: it goes through `Vt.ofDecoded`, which validates.
-- Two things the import buys, and the difference between them is the
-- whole design decision:
--
-- * **`wVt`'s 19 field reads.** The seal blocks reads as well as writes. The
--   alternative was 15 new public accessors on `Vt` (13 fields have none; `cursorPos`
--   drops `pending` and `inAlt` drops the stashed screen, so neither serves the
--   codec) — 15 permanent public defs, 15 new claims for the coverage check, and
--   read-hiding surrendered on 15 of 22 fields to buy nothing the
--   no-forge property needs. A `Vt` written *out* cannot create a bad one.
-- * **`Vt.ofDecoded`, which is `private`.** That is what makes this line the cheaper
--   trade rather than the lazier one: dropping the import would force the smart
--   constructor to be *public*, i.e. a second public door admitting any `Good` state,
--   unreachable ones included, for every module forever. The friend import confines
--   that power to this file, which is reviewed and grep-gated.
--
-- So: reads and one checked constructor, permanently. What must never come back is a
-- `Vt` structure literal here — `scripts/gates.sh` asserts this file calls `Vt.ofDecoded`
-- and that no `Vt` field is assigned anywhere in it. Do not copy the pattern to another
-- module: `Render`, `Mediation` and `Replay` are friends because they *are* the terminal
-- toolkit, and this one is a friend because it is the emulator's only serialiser.
import all Terminal.CoreCode.Vt

/-! # Linger.Session.Checkpoint — the reboot-resume codec

Serializes the resumable part of a session — screen, scrollback,
cursor, pen, modes, title, record fields, and working directory — to bytes
and back. The parser state is reset on load.

The checkpoint round trip, which recovery rests on (`formats_round_trip`, `Challenge.lean`
part 4):
* The default `read* ∘ write*` round-trips **unconditionally** but the cell's, which reads
  back the cells the rule admits (`rt_cell`) — every length is encoded as an
  arbitrary-precision little-endian `Nat`, so there is no "fits in u32" side condition
  anywhere.
* Readers are total by type: `R α = List UInt8 → Option (α × rest)`.
  Invalid encodings and shapes yield `none`; accepted records satisfy
  the decoder's invariants. Totality does not bound allocation or
  decoding time for arbitrary length and run-count fields. `rVt` bounds screen
  expansion using validated dimensions. History rows are held to 1000 cells, as no
  screen is wider, and not to the current screen's width: a resize legitimately
  preserves rows wider than it.

Format: `magic "LNGR" ++ version 13 ++ payload`. Bump the version on
any layout change, and on any change in what a record's fields mean; old daemons refuse newer
files (load = none), and a command then starts nothing over the file and keeps it
(`Linger.App.Recovery.decide`), so a session is never lost to a format. A checkpoint is the
terminal it saves: every field the emulator keeps round-trips but the partial parser state, so a
field the emulator gains is one the format gains, under a new version. Version 3 added the
cursor's shape after the modes, and version 2 the origin mode saved with the DECSC slot and with
the stashed main screen; version 2 records still load with the terminal's own shape
(`load_saveV2_live`), and version 1 records with the origin modes off too (`load_saveV1_live`).

Version 4 keeps version 3's layout and changes what the labels mean: a version 4 record holds
the labels as the session last had them, so a description it lacks is one nobody gave or one
its user cleared. A record of an earlier version reads as it meant when it was written
(`readFields`): one a tmux import made before a row had a description holds the import's labels
and none, and it reads with the description today's import gives those labels
(`importDescription`). A daemon that resumes it saves the current version, so a later clear
lasts.

The labels a record holds are the fields of the session's record since generic labels were
removed: its description and the `tmux.` fields a tmux import records of its pane. A record an
older linger wrote may hold labels of any key, which load as they were written, and a resume
restores only the record's own fields of them (`State.boot`, `recordField`).

Version 5 keeps version 4's layout and changes what the labels mean once more: the record's own
fields gain `started_by`, the name the session's starter gave (`Start.started`), which only a
version 5 record holds as that. A label `started_by` in an earlier record is one a person set while
labels were generic, which never named a starter, so it reads as no field (`readFields`,
`formats_round_trip`). A daemon that resumes such a record saves the current version, without it.

Version 6 keeps version 5's layout, as a conservative extension of it, and adds what the terminal
gained: the pen's concealed and doubly underlined text, the character sets each saved cursor
saved, and the character REP repeats. Each follows a flag version 5 wrote as a byte of 0 or 1, in
whose bit 1 version 6 says that it follows: struck-through text's for the pen (`wPenTail`), the
saved origin mode's for a saved cursor (`wOriginTail`) and the bell's for the character
(`wBellTail`). A record of a terminal that holds none of them is version 5's byte for byte but the
tag, and every version 5 record reads as version 6 reads it, with none of them
(`formats_round_trip`).

Version 7 keeps version 6's layout, as a conservative extension of it, and adds what the terminal
gained: the mouse reports' encoding, whichever of private modes 1005, 1006, 1015 and 1016 selected
it, the cursor's blinking, reverse video, the meta key's eighth bit and an open synchronized update,
and what XTSAVE saved of the modes for XTRESTORE. The encoding and the four modes follow the flag
version 6 wrote for SGR's encoding as a byte of 0 or 1, in whose bit 1 version 7 says that they
follow (`wEncodingTail`), and what XTSAVE saved follows the bell's byte, in whose bit 2 version 7
says that it follows (`wBellTail`). A record of a terminal that holds none of them is version 6's
byte for byte but the tag, and every version 6 record reads as version 7 reads it, with none of
them (`formats_round_trip`).

Version 8 keeps version 7's layout, as a conservative extension of it, and adds what the terminal
gained: the alternate screen it keeps while the main one is shown, which private mode 47 shows
again, and what DECSC saved for it. They follow what XTSAVE saved, when the bell's byte says in its
bit 3 that they follow (`wBellTail`, `wKept`), which it says of a terminal only when they are not
what a record without them loads with (`keptDefault`, `keptOf`): while the main screen is shown, a
blank screen of the terminal's size that saved nothing, as a terminal that never showed its
alternate screen keeps, and while the alternate one is shown, none. A record of a terminal that
holds none of them is version 7's byte for byte but the tag, and every version 7 record reads as
version 8 reads it, with the alternate screen blank and nothing saved for it
(`formats_round_trip`).

Version 9 keeps version 8's layout, as a conservative extension of it, and adds what the terminal
gained: how its rows end, the shown screen's, the stashed main screen's, the kept alternate
screen's and the history's in storage order. They follow the kept alternate screen, when the bell's
byte says in its bit 4 that they follow (`wBellTail`, `wEnds`), which it says of a terminal only
when it holds an end (`endsOf`): a record without them loads with none, every row ending hard
(`Vt.rowEnd`, `Ring.endsArr`). The ends are taken as written, in arrays of any length. A record
of a terminal that holds none of them is version 8's byte for byte but the tag, and every version 8
record reads as version 9 reads it, every row ending hard (`formats_round_trip`).

Version 10 keeps version 9's layout and lays cells out at this version's widths (`Ref.glyphWidth`,
`Ref.keptMarks`): a record of version 9 loads as version 10's of its terminal, laid out anew by the
door (`Vt.fit`, `formats_round_trip`).

Version 11 keeps version 10's layout and writes the byte after each cursor's position, the shown
cursor's and each saved one's, as `waitByte` does: 0 for a cursor that neither holds at the last
column nor waits to wrap, 1 for one that holds and waits, as every earlier version's 1 meant, 2 for
one that holds without waiting, as a print leaves it under autowrap off, and 3 for one that waits
without holding, which linger never writes and the door drops (`Vt.fit`). Every version reads the
byte so (`waitOf`); a record of version 11 or 12 holding any other byte there is refused, and an
earlier one reads it as a hold that waits, as `rBool` read every byte but 0 (`formats_round_trip`).

Version 12 puts the three counts of the terminal's history in front of version 11's layout: the
rows pushed onto it (`Vt.pushes`), the rows a grow took back from it (`Vt.takes`) and its erasures
whole (`Vt.erases`), each a `wNat` (`wCounts`). A terminal with no counts saves as the tag, then
the bytes 0, 0 and 0, then version 11's payload, and each older version reads as that layout of a
terminal with no counts (`rCounts`, `formats_round_trip`): every record of an older version that
loads holds a terminal with no counts.

Version 13 puts when the daemon asked for the checkpoint in front of version 12's layout: the
time, in seconds since the epoch, after a tag of 1, or a tag of 0 for a checkpoint no daemon dated
(`wAsked`), as a session's snapshot is. A time is held in exactly the bytes `wNat` writes of it
(`rAsked`), ten at most below `2 ^ 64`, so that a listing reads it from a record's first
`askedSpan` bytes alone (`askedOf`). An undated checkpoint saves as the tag, then the byte 0, then
version 12's payload, and every record of an older version reads as undated (`rAskedOf`,
`formats_round_trip`).
-/

namespace Linger.Session.Checkpoint

open Terminal
open Terminal.Vt

/-- Readers: consume a prefix, return the value and the rest.

`abbrev`, not `def`: a type-level definition has to be visible across a `module`
boundary or the compiler cannot agree on the compiled representation of anything
typed by it ("locally inferred compilation type differs…"). A `def` with
`@[expose]` would say the same thing in two more lines — an alias has no
implementation to hide, so reducible-and-exposed is simply what it is. -/
public abbrev R (α : Type) : Type := List UInt8 → Option (α × List UInt8)

/-! ## Primitive writers/readers -/

/-- Arbitrary-precision Nat, LEB128: 7 bits per byte, high bit =
"more follows". Total in both directions and round-trips with no
side conditions — no "fits in u32" caveat anywhere in the format. -/
public def wNat (n : Nat) : List UInt8 :=
  if h : n < 128 then [UInt8.ofNat n] else UInt8.ofNat (128 + n % 128) :: wNat (n / 128)
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- Inverse of `wNat` (`rt_nat`): reads bytes up to the first one below 128, and fails
if the input ends before it. -/
public def rNat : R Nat := fun l =>
  match l with
  | [] => none
  | b :: rest =>
    if b < 128 then some (b.toNat, rest)
    else
      match rNat rest with
      | none => none
      | some (hi, rest') => some ((b.toNat - 128) + 128 * hi, rest')

/-- One byte: 1 for true, 0 for false. -/
public def wBool (b : Bool) : List UInt8 := [if b then 1 else 0]

/-- Inverse of `wBool` (`rt_bool`): one byte, where any nonzero value reads as true. -/
public def rBool : R Bool := fun l =>
  match l with
  | [] => none
  | b :: rest => some (b != 0, rest)

/-- A character as its codepoint, through `wNat`. -/
public def wChar (c : Char) : List UInt8 := wNat c.toNat

/-- Inverse of `wChar` (`rt_char`); a number that is not a Unicode scalar value fails. -/
public def rChar : R Char := fun l => do
  let (n, rest) ← rNat l
  if h : n.isValidChar then
    some (Char.ofNatAux n h, rest)
  else
    none

/-- A list as its length, then each element through `w`. -/
public def wList {α : Type} (w : α → List UInt8) (l : List α) : List UInt8 :=
  wNat l.length ++ l.flatMap w

/-- Read exactly the given number of elements with `r`, in order (`rt_listAux`). -/
public def rListAux {α : Type} (r : R α) : Nat → R (List α)
  | 0 => fun l => some ([], l)
  | k + 1 => fun l => do
    let (x, rest) ← r l
    let (xs, rest') ← rListAux r k rest
    some (x :: xs, rest')

/-- Check an optional element-count limit before invoking the element reader.
The unbounded default keeps the format's general list roundtrip. -/
public def rList {α : Type} (r : R α) (l : List UInt8) (maxCount : Option Nat := none) :
    Option (List α × List UInt8) := do
  let (n, rest) ← rNat l
  if maxCount.all (fun limit => n ≤ limit) then
    rListAux r n rest
  else
    none

/-- A string as its character count, then each character through `wChar`. -/
public def wStr (s : String) : List UInt8 := wList wChar s.toList

/-- Inverse of `wStr` (`rt_str`). The character count is not bounded. -/
public def rStr : R String := fun l => do
  let (cs, rest) ← rList rChar l
  some (String.ofList cs, rest)

/-- The first component's bytes, then the second's. -/
public def wPair {α β : Type} (wa : α → List UInt8) (wb : β → List UInt8) (p : α × β) :
    List UInt8 := wa p.1 ++ wb p.2

/-- Inverse of `wPair` when each component reader inverts its writer (`rt_pair`). -/
public def rPair {α β : Type} (ra : R α) (rb : R β) : R (α × β) := fun l => do
  let (a, rest) ← ra l
  let (b, rest') ← rb rest
  some ((a, b), rest')

/-- Tag 0 for `none`; tag 1, then the value. -/
public def wOpt {α : Type} (w : α → List UInt8) : Option α → List UInt8
  | none => [0]
  | some a => 1 :: w a

/-- Inverse of `wOpt` (`rt_opt`); any other tag byte fails. -/
public def rOpt {α : Type} (r : R α) : R (Option α) := fun l =>
  match l with
  | [] => none
  | 0 :: rest => some (none, rest)
  | 1 :: rest => do
    let (a, rest') ← r rest
    some (some a, rest')
  | _ => none

/-! ## Domain writers/readers -/

/-- Tag 0 for the default colour, tag 1 and the palette index, or tag 2 and the red,
green and blue bytes. -/
def wColor : Color → List UInt8
  | .default => [0]
  | .idx i => [1, i]
  | .rgb r g b => [2, r, g, b]

/-- Inverse of `wColor` (`rt_color`); an unknown tag or a missing byte fails. -/
def rColor : R Color := fun l =>
  match l with
  | 0 :: rest => some (.default, rest)
  | 1 :: i :: rest => some (.idx i, rest)
  | 2 :: r :: g :: b :: rest => some (.rgb r g b, rest)
  | _ => none

/-- The flag `strike` in bit 0 of a byte, with, when `conceal` or `double` holds, bit 1 set and a
byte after it of `conceal` in its bit 0 and `double` in its bit 1: one byte of 0 or 1, as
`wBool` writes `strike`, when neither holds. -/
def wPenTail (strike conceal double : Bool) : List UInt8 :=
  if conceal || double then
    [(if strike then 1 else 0) + 2, (if conceal then 1 else 0) + (if double then 2 else 0)]
  else wBool strike

/-- Inverse of `wPenTail` (`rt_penTail`): bit 0 of a byte, and, when its bit 1 is set, bits 0
and 1 of the byte after it. -/
def rPenTail : R (Bool × Bool × Bool) := fun l =>
  match l with
  | [] => none
  | b :: rest =>
    if b &&& 2 != 0 then
      match rest with
      | [] => none
      | e :: rest => some ((b &&& 1 != 0, e &&& 1 != 0, e &&& 2 != 0), rest)
    else some ((b &&& 1 != 0, false, false), rest)

/-- Foreground, background, then the attribute flags in field order, the last, struck-through
text's, with concealed and doubly underlined text's after it when either holds (`wPenTail`). -/
def wPen (p : Pen) : List UInt8 :=
  wColor p.fg ++ wColor p.bg ++ wBool p.bold ++ wBool p.dim ++ wBool p.italic ++
    wBool p.underline ++
    wBool p.blink ++
    wBool p.reverse ++
    wPenTail p.strike p.conceal p.doubleUnderline

/-- Inverse of `wPen` (`rt_pen`). -/
def rPen : R Pen := fun l => do
  let (fg, l) ← rColor l
  let (bg, l) ← rColor l
  let (bold, l) ← rBool l
  let (dim, l) ← rBool l
  let (italic, l) ← rBool l
  let (underline, l) ← rBool l
  let (blink, l) ← rBool l
  let (reverse, l) ← rBool l
  let ((strike, conceal, doubleUnderline), l) ← rPenTail l
  some
      ({ fg, bg, bold, dim, italic, underline, blink, reverse, strike, conceal, doubleUnderline },
        l)

/-- Base character, combining marks, width, then pen. -/
def wCell (c : Cell) : List UInt8 :=
  wChar c.base ++ wList wChar c.marks ++ wNat c.width ++ wPen c.pen

/-- **The cell rule**: at most eight marks, none of them a control (C0, DEL or C1), and a width of
0, 1 or 2, as every cell of a terminal a session holds keeps. The readers refuse any other cell as
they read it (`rCell`, `rCellB`), and the store keeps no terminal that holds one (`within`). -/
public def cellWithin (c : Cell) : Bool :=
  decide (c.marks.length ≤ 8) && c.marks.all (fun m => decide (Render.Printable m)) &&
    decide (c.width ≤ 2)

/-- Inverse of `wCell` (`rt_cell`) on the cells the rule admits (`cellWithin`), which refuses any
other as it reads it: the mark count before any mark is read, and the rest once the cell is. -/
def rCell : R Cell := fun l => do
  let (base, l) ← rChar l
  let (marks, l) ← rList rChar l (some 8)
  let (width, l) ← rNat l
  let (pen, l) ← rPen l
  let c : Cell := { base, marks, width, pen }
  if cellWithin c then
    some (c, l)
  else
    none

/-! ## Run-length encoding

A terminal row is mostly runs of identical cells — trailing blanks, or
stretches of same-styled text — so storing it cell-by-cell is ~30×
larger than it needs to be. `wRLE` collapses maximal equal runs to
`(count, cell)` pairs. Exact fidelity (no re-render approximation), and
the round-trip proof composes like any other combinator: see
`rt_rle`, which rests on `expand_runs`. -/

/-- Maximal runs of `DecidableEq`-equal elements, in order. -/
def runs {α : Type} [DecidableEq α] : List α → List (Nat × α)
  | [] => []
  | a :: t =>
    match runs t with
    | (n, b) :: rest => if a = b then (n + 1, b) :: rest else (1, a) :: (n, b) :: rest
    | [] => [(1, a)]

/-- Inverse of `runs`: expand each `(count, elem)` back to a flat list. -/
def expand {α : Type} : List (Nat × α) → List α
  | [] => []
  | (n, a) :: rest => List.replicate n a ++ expand rest

/-- A list as the number of its maximal runs (`runs`), then each run as a count and one
element. -/
def wRLE {α : Type} [DecidableEq α] (w : α → List UInt8) (l : List α) : List UInt8 :=
  wList (wPair wNat w) (runs l)

/-- Sum the encoded counts before expanding any run. Bounding each run separately
would still allow several small runs to exceed the row's width. Zero-length and
non-maximal runs remain accepted when their total fits. -/
def rRLE {α : Type} (r : R α) (bytes : List UInt8) (maxLength : Option Nat := none) :
    Option (List α × List UInt8) := do
  let (groups, rest) ← rList (rPair rNat r) bytes
  if maxLength.all (fun limit => (groups.map Prod.fst).sum ≤ limit) then
    some (expand groups, rest)
  else
    none

/-- A row's cells, run-length encoded. -/
def wRow (r : Row) : List UInt8 := wRLE wCell r.toList

/-- Inverse of `wRow` (`rt_row`). With `maxLength`, a row of more cells fails before any run
is expanded. -/
def rRow (l : List UInt8) (maxLength : Option Nat := none) : Option (Row × List UInt8) := do
  let (cs, l) ← rRLE rCell l maxLength
  some (cs.toArray, l)

/-- The byte a checkpoint writes of a cursor's hold and wait: 0 for a cursor that neither holds at
the last column nor waits to wrap, 1 for one that holds and waits, 2 for one that holds without
waiting and 3 for one that waits without holding. -/
def waitByte (c : Cursor) : UInt8 :=
  if c.pending then if c.armed then 1 else 2 else if c.armed then 3 else 0

/-- The hold and the wait a cursor's byte says (`waitByte`), alike in every format for bytes 0 to
3: a format before 11 (`old`) reads any other byte as a hold that waits, as `rBool` read every byte
but 0, and formats 11 and 12 refuse it. -/
def waitOf (old : Bool) (b : UInt8) : Option (Bool × Bool) :=
  if b = 0 then some (false, false)
  else
    if b = 1 then some (true, true)
    else
      if b = 2 then some (true, false)
      else if b = 3 then some (false, true) else if old then some (true, true) else none

/-- One byte of a cursor's hold and wait, as a format before 11 (`old`) or a later one reads it
(`waitOf`). -/
def rWait (old : Bool) : R (Bool × Bool) := fun l =>
  match l with
  | [] => none
  | b :: rest => (waitOf old b).map (·, rest)

/-- Column, row, then the cursor's hold and wait (`waitByte`). -/
def wCursor (c : Cursor) : List UInt8 := wNat c.x ++ wNat c.y ++ [waitByte c]

/-- Inverse of `wCursor` (`rt_cursor`), of a format before 11 (`old`) or of a later one
(`rWait`). The position is not checked here; `Vt.ofDecoded` bounds it by the screen. -/
def rCursor (old : Bool) : R Cursor := fun l => do
  let (x, l) ← rNat l
  let (y, l) ← rNat l
  let ((pending, armed), l) ← rWait old l
  some ({ x, y, pending, armed }, l)

/-- The byte a checkpoint writes of the mouse reports' encoding: 0 for none, then 1 to 4 for
UTF-8's, SGR's, urxvt's and SGR's in pixels. -/
def encodingByte : Encoding → UInt8
  | .none => 0
  | .utf8 => 1
  | .sgr => 2
  | .urxvt => 3
  | .pixels => 4

/-- Inverse of `encodingByte` (`encodingOf_encodingByte`): a byte past 4 names no encoding. -/
def encodingOf (b : UInt8) : Option Encoding :=
  if b = 0 then some .none
  else
    if b = 1 then some .utf8
    else
      if b = 2 then some .sgr
      else if b = 3 then some .urxvt else if b = 4 then some .pixels else none

/-- The flag format version 6 wrote for SGR's encoding, in bit 0 of a byte, with, when the
encoding is another or the cursor blinks, the screen is reversed, the meta key sets the eighth bit
or a synchronized update is open, bit 1 set and a byte after it of the encoding (`encodingByte`) in
its bits 0 to 2, the blinking in bit 3, reverse video in bit 4, the meta key's bit in bit 5 and the
update in bit 6: one byte of 0 or 1, as version 6 wrote its flag, when none of them holds. -/
def wEncodingTail (e : Encoding) (blink reversed eighth synced : Bool) : List UInt8 :=
  if (e == .none || e == .sgr) && !(blink || reversed || eighth || synced) then wBool (e == .sgr)
  else
    [(if e == .sgr then 1 else 0) + 2,
      encodingByte e + (if blink then 8 else 0) + (if reversed then 16 else 0) +
        (if eighth then 32 else 0) +
        (if synced then 64 else 0)]

/-- Inverse of `wEncodingTail` (`rt_encodingTail`): bit 0 of a byte, SGR's encoding or none, and,
when its bit 1 is set, the encoding in bits 0 to 2 of the byte after it, which fails past the last,
and the four modes in its bits 3 to 6. -/
def rEncodingTail : R (Encoding × Bool × Bool × Bool × Bool) := fun l =>
  match l with
  | [] => none
  | b :: rest =>
    if b &&& 2 != 0 then
      match rest with
      | [] => none
      | x :: rest => do
        let e ← encodingOf (x &&& 7)
        some ((e, x &&& 8 != 0, x &&& 16 != 0, x &&& 32 != 0, x &&& 64 != 0), rest)
    else some ((if b &&& 1 != 0 then .sgr else .none, false, false, false, false), rest)

/-- Every mode in field order: a flag each, the mouse mode number through `wNat`, the encoding with
the cursor's blinking, reverse video, the meta key's bit clear and a synchronized update after it
when one is not as format version 6 wrote it (`wEncodingTail`), and, with `shape`, as format
version 3 writes them, the cursor's shape through `wNat`. -/
def wModes (m : Modes) (shape : Bool := true) : List UInt8 :=
  wBool m.wrap ++ wBool m.origin ++ wBool m.insert ++ wBool m.cursorVisible ++ wBool m.appCursor ++
    wBool m.appKeypad ++
    wBool m.bracketedPaste ++
    wNat m.mouse ++
    wEncodingTail m.mouseEncoding m.cursorBlink m.reverseVideo false m.synchronized ++
    wBool m.focusEvents ++
    if shape then wNat m.cursorShape.val else []

/-- Inverse of `wModes` (`rt_modes`), and without `shape`, as format versions 1 and 2 wrote the
modes, with the terminal's own cursor shape (`rt_modesV2`). A shape past 6 fails. -/
def rModes (shape : Bool) : R Modes := fun l => do
  let (wrap, l) ← rBool l
  let (origin, l) ← rBool l
  let (insert, l) ← rBool l
  let (cursorVisible, l) ← rBool l
  let (appCursor, l) ← rBool l
  let (appKeypad, l) ← rBool l
  let (bracketedPaste, l) ← rBool l
  let (mouse, l) ← rNat l
  let ((mouseEncoding, cursorBlink, reverseVideo, _, synchronized), l) ← rEncodingTail l
  let (focusEvents, l) ← rBool l
  if shape then
    let (n, l) ← rNat l
    if h : n < 7 then
      some
          ({ wrap, origin, insert, cursorVisible, appCursor, appKeypad, bracketedPaste, mouse,
             mouseEncoding, focusEvents, cursorShape := ⟨n, h⟩, cursorBlink, reverseVideo,
             synchronized },
            l)
    else
      none
  else
    some
        ({ wrap, origin, insert, cursorVisible, appCursor, appKeypad, bracketedPaste, mouse,
           mouseEncoding, focusEvents, cursorBlink, reverseVideo, synchronized },
          l)

/-- The saved cursor, then the saved pen: what format version 1 wrote of a saved cursor. -/
def wSavedV1 (s : Saved) : List UInt8 := wCursor s.cur ++ wPen s.pen

/-- The flag `origin` in bit 0 of a byte, with, when a saved character set is DEC Special
Graphics or Shift Out was saved, bit 1 set and a byte after it of G0's in its bit 0, G1's in its
bit 1 and the shift's in its bit 2: one byte of 0 or 1, as `wBool` writes `origin`, when none
holds. -/
def wOriginTail (origin g0 g1 so : Bool) : List UInt8 :=
  if g0 || g1 || so then
    [(if origin then 1 else 0) + 2,
      (if g0 then 1 else 0) + (if g1 then 2 else 0) + (if so then 4 else 0)]
  else wBool origin

/-- Inverse of `wOriginTail` (`rt_originTail`): bit 0 of a byte, and, when its bit 1 is set,
bits 0 to 2 of the byte after it. -/
def rOriginTail : R (Bool × Bool × Bool × Bool) := fun l =>
  match l with
  | [] => none
  | b :: rest =>
    if b &&& 2 != 0 then
      match rest with
      | [] => none
      | e :: rest => some ((b &&& 1 != 0, e &&& 1 != 0, e &&& 2 != 0, e &&& 4 != 0), rest)
    else some ((b &&& 1 != 0, false, false, false), rest)

/-- The saved cursor, the saved pen, then the saved origin mode, with the saved character sets
after it when one is not ASCII or Shift Out was saved (`wOriginTail`). -/
def wSaved (s : Saved) : List UInt8 :=
  wSavedV1 s ++ wOriginTail s.origin s.g0Line s.g1Line s.shiftOut

/-- Inverse of `wSaved` (`rt_saved`), of a format before 11 (`old`) or of a later one (`rCursor`),
and with `legacy` of `wSavedV1`, origin mode off and the character sets ASCII, G0 shifted in
(`rt_savedV1`). -/
def rSaved (old legacy : Bool) : R Saved := fun l => do
  let (cur, l) ← rCursor old l
  let (pen, l) ← rPen l
  if legacy then
    some ({ cur, pen }, l)
  else
    let ((origin, g0Line, g1Line, shiftOut), l) ← rOriginTail l
    some ({ cur, pen, origin, g0Line, g1Line, shiftOut }, l)

/-- The ring's start index, then its rows in storage order rather than oldest first. -/
def wRing (r : Ring) : List UInt8 :=
  -- verbatim geometry (data + start) so the round-trip is exact
  wNat r.start ++ wList wRow r.data.toList

/-- Inverse of `wRing` (`rt_ring`). With `maxRows`, a larger row count fails before any row
is read, and with `maxLength`, a row of more cells before that row is expanded. -/
def rRing (l : List UInt8) (maxRows : Option Nat := none) (maxLength : Option Nat := none) :
    Option (Ring × List UInt8) := do
  let (start, l) ← rNat l
  let (rows, l) ← rList (fun bytes => rRow bytes maxLength) l maxRows
  some ({ data := rows.toArray, start }, l)

/-- The stashed main screen, if any, behind a `wOpt` tag: its rows, then its saved cursor, pen,
origin mode and character sets; with `legacy`, as format version 1 wrote it, with neither the
origin mode nor the character sets. -/
def wAlt (alt : Option (Array Row × Saved)) (legacy : Bool := false) : List UInt8 :=
  wOpt (fun (g, s) => wList wRow g.toList ++ if legacy then wSavedV1 s else wSaved s) alt

/-- Inverse of `wAlt` (`rt_alt`), of a format before 11 (`old`) or of a later one (`rSaved`).
`maxRows` bounds the stash's row count before any row is read, and `maxCols` each row's cells
before that row is expanded. -/
def rAlt (old : Bool) (l : List UInt8) (maxCols : Option Nat := none) (maxRows : Option Nat := none)
    (legacy : Bool := false) : Option (Option (Array Row × Saved) × List UInt8) :=
  rOpt
    (fun l => do
      let (rows, l) ← rList (fun bytes => rRow bytes maxCols) l maxRows
      let (s, l) ← rSaved old legacy l
      some ((rows.toArray, s), l))
    l

/-- The mouse reports' encoding, as its byte (`encodingByte`). -/
def wEncoding (e : Encoding) : List UInt8 := [encodingByte e]

/-- Inverse of `wEncoding` (`rt_encoding`): one byte, which fails when it names no encoding. -/
def rEncoding : R Encoding := fun l =>
  match l with
  | [] => none
  | b :: rest => (encodingOf b).map (·, rest)

/-- What XTSAVE saved of the modes: each flag's slot in the order `Slots` declares them, with a
clear flag after the focus reports' where format version 7 wrote the meta key's, then the mouse
protocols X10's mode and 1000 to 1003 saved, through `wNat`, then the encoding (`encodingByte`). -/
def wSlots (s : Slots) : List UInt8 :=
  wBool s.appCursor ++ wBool s.reverseVideo ++ wBool s.origin ++ wBool s.wrap ++
    wBool s.cursorBlink ++
    wBool s.cursorVisible ++
    wBool s.appKeypad ++
    wBool s.focusEvents ++
    wBool false ++
    wBool s.bracketedPaste ++
    wNat s.x10 ++
    wNat s.mouse ++
    wEncoding s.mouseEncoding

/-- Inverse of `wSlots` (`rt_slots`); a byte that names no encoding fails. -/
def rSlots : R Slots := fun l => do
  let (appCursor, l) ← rBool l
  let (reverseVideo, l) ← rBool l
  let (origin, l) ← rBool l
  let (wrap, l) ← rBool l
  let (cursorBlink, l) ← rBool l
  let (cursorVisible, l) ← rBool l
  let (appKeypad, l) ← rBool l
  let (focusEvents, l) ← rBool l
  let (_, l) ← rBool l
  let (bracketedPaste, l) ← rBool l
  let (x10, l) ← rNat l
  let (mouse, l) ← rNat l
  let (mouseEncoding, l) ← rEncoding l
  some
      ({ appCursor, reverseVideo, origin, wrap, cursorBlink, cursorVisible, appKeypad,
         focusEvents, bracketedPaste, x10, mouse, mouseEncoding },
        l)

/-- The flag `bell` in bit 0 of a byte, with, when the terminal holds a character for REP to
repeat, bit 1 set and the character after it, and, when XTSAVE saved any mode, bit 2 set and what
it saved after that (`wSlots`), with bit 3 set when the kept alternate screen follows (`kept`,
`wKept`) and bit 4 set when how the rows end follows it (`ends`, `wEnds`): one byte of 0 or 1, as
`wBool` writes `bell`, when it holds none of them. -/
def wBellTail (bell : Bool) (last : Option Char) (slots : Slots) (kept ends : Bool) : List UInt8 :=
  [(if bell then 1 else 0) + (if last.isSome then 2 else 0) + (if slots == {} then 0 else 4) +
        (if kept then 8 else 0) +
        (if ends then 16 else 0)] ++
    (match last with
    | some c => wChar c
    | none => []) ++
    if slots == {} then [] else wSlots slots

/-- Inverse of `wBellTail` (`rt_bellTail`): bit 0 of a byte, then, when its bit 1 is set, the
character after it, and, when its bit 2 is set, what XTSAVE saved after that, and bits 3 and 4. -/
def rBellTail : R (Bool × Option Char × Slots × Bool × Bool) := fun l =>
  match l with
  | [] => none
  | b :: rest => do
    let (last, rest) ←
      if b &&& 2 != 0 then
        (rChar rest).map fun (c, rest) => (some c, rest)
      else
        some (none, rest)
    let (slots, rest) ←
      if b &&& 4 != 0 then
        rSlots rest
      else
        some ({}, rest)
    some ((b &&& 1 != 0, last, slots, b &&& 8 != 0, b &&& 16 != 0), rest)

/-- The alternate screen kept while the main one is shown, and what DECSC saved for it, that a
record holding neither loads with: with the main screen shown (`alt` none), a blank screen of
`cols` × `rows` that saved nothing, as a terminal that never showed its alternate screen keeps
(`Vt.init`), and with the alternate one shown, none, as the terminal keeps none while it is
shown. -/
def keptDefault (cols rows : Nat) (alt : Option (Array Row × Saved)) : Array Row × Saved :=
  if alt.isSome then (#[], {}) else (Array.replicate rows (blankRow cols {}), {})

/-- The alternate screen a terminal keeps and what DECSC saved for it, which format version 8
added, when they are not what a record holding neither loads with (`keptDefault`). -/
def keptOf (v : Vt) : Option (Array Row × Saved) :=
  if (v.altKept, v.altSaved) = keptDefault v.cols v.rows v.altGrid then none
  else some (v.altKept, v.altSaved)

/-- The kept alternate screen, when a record holds it (`keptOf`): its rows, then what DECSC saved
for it, its cursor, pen, origin mode and character sets. -/
def wKept : Option (Array Row × Saved) → List UInt8
  | none => []
  | some (g, s) => wList wRow g.toList ++ wSaved s

/-- Inverse of `wKept` (`rt_kept`), of a format before 11 (`old`) or of a later one (`rSaved`) and
of a record whose bell's byte says that the kept screen follows (`follows`). `maxRows` bounds its
row count before any row is read, and `maxCols` each row's cells before that row is expanded. -/
def rKept (old follows : Bool) (l : List UInt8) (maxCols : Option Nat := none)
    (maxRows : Option Nat := none) : Option (Option (Array Row × Saved) × List UInt8) :=
  if follows then do
    let (rows, l) ← rList (fun bytes => rRow bytes maxCols) l maxRows
    let (s, l) ← rSaved old false l
    some (some (rows.toArray, s), l)
  else some (none, l)

/-- The byte a checkpoint writes of how a row ends: 0 for `End.hard`, 1 for `End.soft` and 2 for
`End.padded`. -/
def endByte : End → UInt8
  | .hard => 0
  | .soft => 1
  | .padded => 2

/-- Inverse of `endByte` (`endNamed_endByte`): a byte past 2 names no end. -/
def endNamed (b : UInt8) : Option End :=
  if b = 0 then some .hard else if b = 1 then some .soft else if b = 2 then some .padded else none

/-- How a row ends, as its byte (`endByte`). -/
def wEnd (e : End) : List UInt8 := [endByte e]

/-- Inverse of `wEnd` (`rt_end`): one byte, which fails when it names no end. -/
def rEnd : R End := fun l =>
  match l with
  | [] => none
  | b :: rest => (endNamed b).map (·, rest)

/-- How the rows of a terminal end, which format version 9 added: the shown screen's, the stashed
main screen's and the kept alternate screen's, by row, and the history's, in storage order
(`Ring.ends`), when it holds any end, and none when it holds none, as a record without them
loads. -/
def endsOf (v : Vt) : Option (Array End × Array End × Array End × Array End) :=
  if (v.ends, v.stashEnds, v.keptEnds, v.sb.ends) = (#[], #[], #[], #[]) then none
  else some (v.ends, v.stashEnds, v.keptEnds, v.sb.ends)

/-- How the rows end, when a record holds it (`endsOf`): the shown screen's, the stashed main
screen's, the kept alternate screen's and the history's, each a list of ends (`wEnd`). -/
def wEnds : Option (Array End × Array End × Array End × Array End) → List UInt8
  | none => []
  | some (shown, stashed, kept, history) =>
    wList wEnd shown.toList ++ wList wEnd stashed.toList ++ wList wEnd kept.toList ++
      wList wEnd history.toList

/-- Inverse of `wEnds` (`rt_ends`), of a record whose bell's byte says that they follow
(`follows`). Each end is a byte of the record, so a list holds no more of them than the record
holds bytes, and no count needs a bound. The ends are taken as written, in lists of any length. -/
def rEnds (follows : Bool) (l : List UInt8) :
    Option (Option (Array End × Array End × Array End × Array End) × List UInt8) :=
  if follows then do
    let (shown, l) ← rList rEnd l
    let (stashed, l) ← rList rEnd l
    let (kept, l) ← rList rEnd l
    let (history, l) ← rList rEnd l
    some (some (shown.toArray, stashed.toArray, kept.toArray, history.toArray), l)
  else some (none, l)

/-- The history's counts, which format version 12 writes in front of the terminal: the rows pushed
onto it (`Vt.pushes`), the rows a grow took back from it (`Vt.takes`) and its erasures whole
(`Vt.erases`), each a `wNat`. -/
def wCounts (v : Vt) : List UInt8 := wNat v.pushes ++ wNat v.takes ++ wNat v.erases

/-- The history's counts a record of format `version` holds (`rt_counts`): version 12's three
(`wCounts`), and before version 12, which wrote none, no counts. -/
def rCounts (version : Nat) : R (Nat × Nat × Nat) := fun l =>
  if version < 12 then some ((0, 0, 0), l)
  else do
    let (pushed, l) ← rNat l
    let (taken, l) ← rNat l
    let (erased, l) ← rNat l
    some ((pushed, taken, erased), l)

/-- When the daemon asked for a checkpoint, which format version 13 writes in front of the
history's counts: a tag of 0 for none, or a tag of 1 and the time, in seconds since the epoch,
through `wNat` (`wOpt`). -/
def wAsked (asked : Option Nat) : List UInt8 := wOpt wNat asked

/-- Inverse of `wAsked` (`rt_asked`): `rOpt rNat`, but a time held in more bytes than `wNat` writes
it in fails, so that the bytes that hold a time are those its writer gives it, ten at most below
`2 ^ 64`. -/
def rAsked : R (Option Nat) := fun l =>
  match rOpt rNat l with
  | some (some n, rest) =>
    if (wNat n).length + rest.length + 1 = l.length then some (some n, rest) else none
  | r => r

/-- When the daemon asked for a checkpoint of format `version` (`rt_asked`): version 13's time
(`rAsked`), and before version 13, which wrote none, none. -/
def rAskedOf (version : Nat) : R (Option Nat) := fun l =>
  if version < 13 then some (none, l) else rAsked l

/-- The parser state is deliberately not persisted. A poll boundary can bisect
an escape sequence or a UTF-8 character; loading discards that partial parser
state while retaining the screen and modes. This is a format choice, separate
from the runtime's atomic file replacement. With `version` 1 or 2 it writes what those format
versions wrote: neither saved the cursor's shape, and version 1 saved no origin mode with a
saved cursor. -/
def wVt (v : Vt) (version : Nat := 4) : List UInt8 :=
  wNat v.cols ++ wNat v.rows ++ wList wRow v.grid.toList ++ wCursor v.cursor ++ wPen v.pen ++
    wModes v.modes (2 < version) ++
    wNat v.top ++
    wNat v.bot ++
    wList wBool v.tabs.toList ++
    wRing v.sb ++
    wAlt v.altGrid (version == 1) ++
    (if version == 1 then wSavedV1 v.saved else wSaved v.saved) ++
    wStr v.title ++
    wBool v.g0Line ++
    wBool v.g1Line ++
    wBool v.shiftOut ++
    wBellTail v.bell v.last v.slots (keptOf v).isSome (endsOf v).isSome ++
    wKept (keptOf v) ++
    wEnds (endsOf v)

/-- Whether screen `g` fits dimensions `cols` × `rows`: no more rows than `rows`, and none of more
than `cols` cells. -/
def screenWithin (cols rows : Nat) (g : Array Row) : Bool :=
  g.toList.all (fun row => row.size ≤ cols) && g.size ≤ rows

/-- Whether a record's fields are within the resource bounds the reader holds them to before it
reads what they count (`rVt`): the screen shown, the alternate one and the kept one each within the
dimensions (`screenWithin`), the tab ruler no wider than the screen, and the history at most
`sbCap` rows, none of them of more than 1000 cells, as no screen is wider. -/
def fieldsWithin (cols rows : Nat) (grid : Array Row) (tabs : Array Bool) (sb : Ring)
    (alt kept : Option (Array Row × Saved)) : Bool :=
  screenWithin cols rows grid && decide (tabs.size ≤ cols) &&
    (sb.data.toList.all (fun row => row.size ≤ 1000) && decide (sb.size ≤ sbCap)) &&
    alt.all (fun screen => screenWithin cols rows screen.1) &&
    kept.all (fun screen => screenWithin cols rows screen.1)

/-- Whether every cell of every row of `g` keeps the cell rule (`cellWithin`). -/
def rowsWithin (g : Array Row) : Bool := g.toList.all fun row => row.toList.all cellWithin

/-- Whether every cell of every row a record holds keeps the cell rule (`rowsWithin`): the screen
shown's, the history's, the alternate screen's and the kept one's, each checked as the reader reads
it (`rCell`). -/
def cellsWithin (grid : Array Row) (sb : Ring) (alt kept : Option (Array Row × Saved)) : Bool :=
  rowsWithin grid && rowsWithin sb.data && alt.all (fun screen => rowsWithin screen.1) &&
    kept.all (fun screen => rowsWithin screen.1)

/-- **The terminals whose checkpoints linger keeps**: its store's resource bounds, dimensions a
terminal takes (`clampDim`) and its fields within them (`fieldsWithin`), and the cell rule kept by
every cell it holds (`cellsWithin`). The reader refuses the record of any other terminal, checking
each count before it reads what it counts, each row's cells before it expands them and each cell as
it reads it (`rVt`), and the store keeps every terminal a session holds
(`within_of_liveReachable`). -/
public def within (v : Vt) : Bool :=
  (v.cols == clampDim v.cols && v.rows == clampDim v.rows) &&
    fieldsWithin v.cols v.rows v.grid v.tabs v.sb v.altGrid (some (v.altKept, v.altSaved)) &&
    cellsWithin v.grid v.sb v.altGrid (some (v.altKept, v.altSaved))

/-- **The decoder, which forges nothing.** `rNat` accepts whatever the file says, so a `Vt`
built field by field out of decoded bytes would let a corrupt or hostile on-disk record
hand the emulator `cols := 0` — a state no `Vt.init`/`resize`/`feed` path can produce.
The decoded fields go through `Vt.ofDecoded` instead.

Dimensions must already be in the live range before reading any rows. The three screen
grids use those dimensions to bound row counts and the sum of encoded cell runs
before expansion; the tab ruler and history row count are bounded too, and each history row's
cells by 1000, the widest a screen is (`clampDim`), rather than by the current columns, since a
resize keeps a row at the width it was pushed at, and each cell is read under the cell rule
(`rCell`). These are the bounds of `within`: the record of a terminal outside them reads as
nothing (`rt_vt_outside`). The final `Vt.ofDecoded`
(`packages/terminal/Terminal/CoreCode/Vt.lean`) lays the screens and the history out and checks
their exact shapes. How the rows end is taken as written (`rEnds`), and a record that holds none
of it loads with every row ending hard.

`Vt.ofDecoded` is `private`, reached through this module's friend import — which is
therefore **permanent, and for reads plus that one checked door**. What must not come
back is the structure literal; `scripts/gates.sh` greps for it in both directions (the
positive check that this function calls `ofDecoded`, and the negative one that no
`Vt` field is assigned anywhere in this file). Same species of oracle as `SHIM_CAP`:
evadeable by deliberately writing something new, not by reverting a fix.

With `version` 1 or 2 it reads those format versions: neither saved the cursor's shape, which
loads as the terminal's own, and version 1 saved no origin mode with a saved cursor. Before version
11 it reads a cursor's byte above 3 as a hold that waits (`waitOf`). The history's counts
(`pushed`, `taken`, `erased`) are the ones the record holds in front of the terminal (`rCounts`),
and load as written. -/
def rVt (version : Nat) (pushed taken erased : Nat) : R Vt := fun l => do
  let (cols, l) ← rNat l
  let (rows, l) ← rNat l
  if cols != clampDim cols || rows != clampDim rows then
    none
  else
    do
      let (grid, l) ← rList (fun bytes => rRow bytes (some cols)) l (some rows)
      let (cursor, l) ← rCursor (version < 11) l
      let (pen, l) ← rPen l
      let (modes, l) ← rModes (2 < version) l
      let (top, l) ← rNat l
      let (bot, l) ← rNat l
      let (tabs, l) ← rList rBool l (some cols)
      let (sb, l) ← rRing l (some sbCap) (some 1000)
      let (altGrid, l) ← rAlt (version < 11) l (some cols) (some rows) (version == 1)
      let (saved, l) ← rSaved (version < 11) (version == 1) l
      let (title, l) ← rStr l
      let (g0Line, l) ← rBool l
      let (g1Line, l) ← rBool l
      let (shiftOut, l) ← rBool l
      let ((bell, last, slots, follows, endsFollow), l) ← rBellTail l
      let (kept, l) ← rKept (version < 11) follows l (some cols) (some rows)
      let (endings, l) ← rEnds endsFollow l
      let k := kept.getD (keptDefault cols rows altGrid)
      let e := endings.getD (#[], #[], #[], #[])
      let v ←
        Vt.ofDecoded cols rows grid.toArray cursor pen modes top bot tabs.toArray
            { sb with ends := e.2.2.2 } altGrid saved title g0Line g1Line shiftOut bell last slots
            k.1 k.2 e.1 e.2.1 e.2.2.1 pushed taken erased
      some (v, l)

/-! ## The checkpoint record -/

/-- On-disk magic: `"LNGR"` and the format version. What `save` writes. -/
public def magic : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 13] -- "LNGR" v13

/-- Format version 12's tag, which `load` still reads and `save` never writes. -/
def magicV12 : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 12] -- "LNGR" v12

/-- Format version 11's tag, which `load` still reads and `save` never writes. -/
def magicV11 : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 11] -- "LNGR" v11

/-- Format version 10's tag, which `load` still reads and `save` never writes. -/
def magicV10 : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 10] -- "LNGR" v10

/-- Format version 9's tag, which `load` still reads and `save` never writes. -/
def magicV9 : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 9] -- "LNGR" v9

/-- Format version 8's tag, which `load` still reads and `save` never writes. -/
def magicV8 : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 8] -- "LNGR" v8

/-- Format version 7's tag, which `load` still reads and `save` never writes. -/
def magicV7 : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 7] -- "LNGR" v7

/-- Format version 6's tag, which `load` still reads and `save` never writes. -/
def magicV6 : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 6] -- "LNGR" v6

/-- Format version 5's tag, which `load` still reads and `save` never writes. -/
def magicV5 : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 5] -- "LNGR" v5

/-- Format version 4's tag, which `load` still reads and `save` never writes. -/
def magicV4 : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 4] -- "LNGR" v4

/-- Format version 3's tag, which `load` still reads and `save` never writes. -/
def magicV3 : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 3] -- "LNGR" v3

/-- Format version 2's tag, which `load` still reads and `save` never writes. -/
def magicV2 : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 2] -- "LNGR" v2

/-- Format version 1's tag, which `load` still reads and `save` never writes. -/
def legacyMagic : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, 1] -- "LNGR" v1

/-- The checkpoint record: `magic`, then when the daemon asked for it (`wAsked`), the history's
counts (`wCounts`), the terminal, the working directory and the fields. Loading the record of a live
state returns it with its parser quiesced (`load_save_live`). -/
def save (c : Ckpt Vt.Vt) : List UInt8 :=
  magic ++ wAsked c.asked ++ wCounts c.vt ++ wVt c.vt ++ wStr c.cwd ++
    wList (wPair wStr wStr) c.fields

/-- The record format version 12 wrote: version 13's layout without the time in front, under its
own tag, which an undated checkpoint writes as version 13 does past it. Never written; it states
what an old checkpoint is (`load_saveV12`). -/
def saveV12 (c : Ckpt Vt.Vt) : List UInt8 :=
  magicV12 ++ wCounts c.vt ++ wVt c.vt ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields

/-- The record format version 11 wrote: version 12's layout without the history's counts in
front, under its own tag, which a terminal with no counts writes as version 12 does past them.
Never written; it states what an old checkpoint is (`load_saveV11_live`). -/
def saveV11 (c : Ckpt Vt.Vt) : List UInt8 :=
  magicV11 ++ wVt c.vt ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields

/-- The record format version 10 wrote: version 11's layout under its own tag, which a terminal
each of whose cursors waits exactly when it holds writes as version 10 did. Never written; it
states what an old checkpoint is (`load_saveV10_live`). -/
def saveV10 (c : Ckpt Vt.Vt) : List UInt8 :=
  magicV10 ++ wVt c.vt ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields

/-- The record format version 9 wrote: version 10's layout under its own tag, of cells laid out at
version 9's widths, which the door lays out anew. Never written; it states what an old checkpoint
is (`load_saveV9_live`). -/
def saveV9 (c : Ckpt Vt.Vt) : List UInt8 :=
  magicV9 ++ wVt c.vt ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields

/-- The record format version 8 wrote: version 9's layout under its own tag, which a terminal
that holds none of version 9's additions writes as version 8 did. Never written; it states what
an old checkpoint is (`load_saveV8_live`). -/
def saveV8 (c : Ckpt Vt.Vt) : List UInt8 :=
  magicV8 ++ wVt c.vt ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields

/-- The record format version 7 wrote: version 9's layout under its own tag, which a terminal
that holds none of version 8's and 9's additions writes as version 7 did. Never written; it states
what an old checkpoint is (`load_saveV7_live`). -/
def saveV7 (c : Ckpt Vt.Vt) : List UInt8 :=
  magicV7 ++ wVt c.vt ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields

/-- The record format version 6 wrote: version 9's layout under its own tag, which a terminal
that holds none of the additions of versions 7 to 9 writes as version 6 did. Never written; it
states what an old checkpoint is (`load_saveV6_live`). -/
def saveV6 (c : Ckpt Vt.Vt) : List UInt8 :=
  magicV6 ++ wVt c.vt ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields

/-- The record format version 5 wrote: version 9's layout under its own tag, which a terminal
that holds none of the additions of versions 6 to 9 writes as version 5 did. Never written; it
states what an old checkpoint is (`load_saveV5_live`). -/
def saveV5 (c : Ckpt Vt.Vt) : List UInt8 :=
  magicV5 ++ wVt c.vt ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields

/-- The record format version 4 wrote: version 9's layout under its own tag. Never written; it
states what an old checkpoint is (`load_saveV4_live`). -/
def saveV4 (c : Ckpt Vt.Vt) : List UInt8 :=
  magicV4 ++ wVt c.vt ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields

/-- The record format version 3 wrote: version 9's layout under its own tag. Never written; it
states what an old checkpoint is (`load_saveV3_live`), and a suite writes one as an older linger
did. -/
public def saveV3 (c : Ckpt Vt.Vt) : List UInt8 :=
  magicV3 ++ wVt c.vt 3 ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields

/-- The record format version 2 wrote: no cursor shape. Never written; it states what an old
checkpoint is (`load_saveV2_live`). -/
def saveV2 (c : Ckpt Vt.Vt) : List UInt8 :=
  magicV2 ++ wVt c.vt 2 ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields

/-- The record format version 1 wrote: no cursor shape, and no origin mode with the DECSC slot or
the stashed screen. Never written; it states what an old checkpoint is (`load_saveV1_live`). -/
def saveV1 (c : Ckpt Vt.Vt) : List UInt8 :=
  legacyMagic ++ wVt c.vt 1 ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields

/-- Strip the format tag, and say which format version it is: 13, 12, 11, 10, 9, 8, 7, 6, 5, 4,
3, 2 or 1. A **named stage** rather than the check inlined in `load`: with the decision inline,
`load_save`'s round-trip proof carries it through the whole parser chain and times out at two
million heartbeats, where naming it gives the round trip one rewrite (`stripMagic_magic`) and needs
no raise at all. Measured both ways — the AGENTS.md rule to design code for provability, on the
smallest possible thing. -/
def stripMagic (l : List UInt8) : Option (Nat × List UInt8) :=
  match magic.isPrefixOf? l with
  | some rest => some (13, rest)
  | none =>
    match magicV12.isPrefixOf? l with
    | some rest => some (12, rest)
    | none =>
      match magicV11.isPrefixOf? l with
      | some rest => some (11, rest)
      | none =>
        match magicV10.isPrefixOf? l with
        | some rest => some (10, rest)
        | none =>
          match magicV9.isPrefixOf? l with
          | some rest => some (9, rest)
          | none =>
            match magicV8.isPrefixOf? l with
            | some rest => some (8, rest)
            | none =>
              match magicV7.isPrefixOf? l with
              | some rest => some (7, rest)
              | none =>
                match magicV6.isPrefixOf? l with
                | some rest => some (6, rest)
                | none =>
                  match magicV5.isPrefixOf? l with
                  | some rest => some (5, rest)
                  | none =>
                    match magicV4.isPrefixOf? l with
                    | some rest => some (4, rest)
                    | none =>
                      match magicV3.isPrefixOf? l with
                      | some rest => some (3, rest)
                      | none =>
                        match magicV2.isPrefixOf? l with
                        | some rest => some (2, rest)
                        | none => (legacyMagic.isPrefixOf? l).map (1, ·)

/-- The fields a record of format `version` holds, as they meant when it was written. Versions 5
to 13 record them as the session last had them, its starter among them. A record before version 5
holds no starter: a label `started_by` there is one a person set while labels were generic, and it
reads as no field. A record before version 4 that has no description reads with the description that
the tmux import gives its labels, none for a session no import made: an import before a row had
a description gave none, and no earlier format tells a cleared description from one never given.
-/
def readFields (version : Nat) (labels : List (String × String)) : List (String × String) :=
  if version < 5 then
    let kept := labels.filter (·.1 != "started_by")
    if version < 4 && (kept.lookup "description").isNone then kept ++ importDescription kept
    else kept
  else labels

/-- Total: any byte list either parses fully or is `none`. Trailing
garbage is rejected (a torn write is not a checkpoint). -/
def load (l : List UInt8) : Option (Ckpt Vt.Vt) := do
  let (version, rest) ← stripMagic l
  let (asked, rest) ← rAskedOf version rest
  let (counts, rest) ← rCounts version rest
  let (vt, rest) ← rVt version counts.1 counts.2.1 counts.2.2 rest
  let (cwd, rest) ← rStr rest
  let (labels, rest) ← rList (rPair rStr rStr) rest
  if rest.isEmpty then
    some { vt, cwd, fields := readFields version labels, asked }
  else
    none

/-- When the daemon asked for the checkpoint the bytes begin (`Store.asked`), read from its first
bytes alone: format 13's tag, then its time (`rAsked`); none for bytes that begin with no tag of
format 13, the one format that holds the time, or whose time does not read. -/
public def askedOf (l : List UInt8) : Option Nat :=
  match magic.isPrefixOf? l with
  | some rest => (rAsked rest).bind (·.1)
  | none => none

/-! ## Writing into a byte array

`save` is the specification: the round-trip proofs read its list one byte at a time.
Evaluated, that list costs a heap cell per byte, and a full 200-column history peaks near a
gigabyte. `saveBytes` writes the same record into one `ByteArray`. Each accumulator writer
mirrors the list writer of the same shape (`natB` is `wNat`; `rowB` is `wRow` over the same
`runs`), so no screen row becomes a list of bytes; the short fields between the screens keep
their list writers. `saveBytes_eq` proves the bytes equal `save`'s, so the format and its
theorems are unchanged. -/

/-- `wNat` into an accumulator (`natB_appends`). -/
public def natB (acc : ByteArray) (n : Nat) : ByteArray :=
  if h : n < 128 then acc.push (UInt8.ofNat n)
  else natB (acc.push (UInt8.ofNat (128 + n % 128))) (n / 128)
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- `wBool` into an accumulator (`boolB_appends`). -/
public def boolB (acc : ByteArray) (b : Bool) : ByteArray := acc.push (if b then 1 else 0)

/-- `wChar` into an accumulator (`charB_appends`). -/
def charB (acc : ByteArray) (c : Char) : ByteArray := natB acc c.toNat

/-- `wList` into an accumulator. `listB` and `rleB` are specialized at each element writer:
on a full 200-column history that took `saveBytes` from 282 to 237 ms. -/
@[specialize]
def listB {α : Type} (f : ByteArray → α → ByteArray) (acc : ByteArray) (l : List α) :
    ByteArray := l.foldl f (natB acc l.length)

/-- `wColor` into an accumulator (`colorB_appends`). -/
def colorB (acc : ByteArray) : Color → ByteArray
  | .default => acc.push 0
  | .idx i => (acc.push 1).push i
  | .rgb r g b => (((acc.push 2).push r).push g).push b

/-- `wPenTail` into an accumulator (`penTailB_appends`). -/
def penTailB (acc : ByteArray) (strike conceal double : Bool) : ByteArray :=
  if conceal || double then
    (acc.push ((if strike then 1 else 0) + 2)).push
      ((if conceal then 1 else 0) + (if double then 2 else 0))
  else boolB acc strike

/-- `wPen` into an accumulator (`penB_appends`). -/
def penB (acc : ByteArray) (p : Pen) : ByteArray :=
  let acc := colorB (colorB acc p.fg) p.bg
  let acc := boolB (boolB (boolB (boolB acc p.bold) p.dim) p.italic) p.underline
  penTailB (boolB (boolB acc p.blink) p.reverse) p.strike p.conceal p.doubleUnderline

/-- `wCell` into an accumulator (`cellB_appends`). -/
def cellB (acc : ByteArray) (c : Cell) : ByteArray :=
  penB (natB (listB charB (charB acc c.base) c.marks) c.width) c.pen

/-- `wRLE` into an accumulator (`rleB_appends`). -/
@[specialize]
def rleB {α : Type} [DecidableEq α] (f : ByteArray → α → ByteArray) (acc : ByteArray) (l : List α) :
    ByteArray := listB (fun acc (n, a) => f (natB acc n) a) acc (runs l)

/-- `wRow` into an accumulator (`rowB_appends`). -/
def rowB (acc : ByteArray) (r : Row) : ByteArray := rleB cellB acc r.toList

/-- `save`, written into a byte array (`saveBytes_eq`). Every screen row, including the stashed
main screen's and the kept alternate screen's, goes through `rowB`. -/
public def saveBytes (c : Ckpt Vt.Vt) : ByteArray :=
  let v := c.vt
  let acc := (magic ++ wAsked c.asked ++ wCounts v ++ wNat v.cols ++ wNat v.rows).toByteArray
  let acc := listB rowB acc v.grid.toList
  let acc :=
    acc ++
      (wCursor v.cursor ++ wPen v.pen ++ wModes v.modes ++ wNat v.top ++ wNat v.bot ++
          wList wBool v.tabs.toList ++
          wNat v.sb.start).toByteArray
  let acc := listB rowB acc v.sb.data.toList
  let acc :=
    match v.altGrid with
    | none => acc.push 0
    | some (screen, s) => listB rowB (acc.push 1) screen.toList ++ (wSaved s).toByteArray
  let acc :=
    acc ++
      (wSaved v.saved ++ wStr v.title ++ wBool v.g0Line ++ wBool v.g1Line ++ wBool v.shiftOut ++
          wBellTail v.bell v.last v.slots (keptOf v).isSome (endsOf v).isSome).toByteArray
  let acc :=
    match keptOf v with
    | none => acc
    | some (screen, s) => listB rowB acc screen.toList ++ (wSaved s).toByteArray
  acc ++ (wEnds (endsOf v) ++ wStr c.cwd ++ wList (wPair wStr wStr) c.fields).toByteArray

/-! ## Reading from a byte array

`load` is the specification and reads a list. Evaluated, converting a file's bytes to that
list costs a heap cell per byte, about 18 million for a full 200-column history. `loadBytes`
reads the same record in place: each reader below mirrors the list reader of the same shape,
consuming bytes from a position and returning the value with the next position. The count,
run and dimension limits are checked at the same points as the list readers check them,
before any element is decoded or any run expanded. `loadBytes_eq` proves that `loadBytes`
returns what `load` returns on the array's bytes, so every theorem about `load` holds of it. -/

/-- Readers over a byte array: decode from a position, returning the value and the position
after it. -/
public abbrev RB (α : Type) : Type := ByteArray → Nat → Option (α × Nat)

/-- `rNat` at a position, for an encoding of any length. -/
public def rNatLongB (b : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  if h : i < b.size then
    if b[i] < 128 then some (b[i].toNat, i + 1)
    else
      match rNatLongB b (i + 1) with
      | none => none
      | some (hi, j) => some ((b[i].toNat - 128) + 128 * hi, j)
  else none
termination_by b.size - i

/-- `rNatLongB` unrolled once and inlined at every call. Most counts, codepoints and widths
are one byte, so they decode at the call site; only a longer encoding calls `rNatLongB`. -/
@[inline]
public def rNatB (b : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  if h : i < b.size then
    if b[i] < 128 then some (b[i].toNat, i + 1)
    else
      match rNatLongB b (i + 1) with
      | none => none
      | some (hi, j) => some ((b[i].toNat - 128) + 128 * hi, j)
  else none

/-- `rBool` at a position. -/
@[inline]
public def rBoolB : RB Bool := fun b i => if h : i < b.size then some (b[i] != 0, i + 1) else none

/-- `rChar` at a position. -/
@[inline]
def rCharB : RB Char := fun b i => do
  let (n, i) ← rNatB b i
  if h : n.isValidChar then
    some (Char.ofNatAux n h, i)
  else
    none

/-- `rListAux` at a position. -/
@[specialize]
def rListAuxB {α : Type} (r : RB α) : Nat → RB (List α)
  | 0 => fun _ i => some ([], i)
  | k + 1 => fun b i => do
    let (x, i) ← r b i
    let (xs, i) ← rListAuxB r k b i
    some (x :: xs, i)

/-- `rList` at a position, checking the same optional count limit before reading any element. -/
@[specialize]
def rListB {α : Type} (r : RB α) (b : ByteArray) (i : Nat) (maxCount : Option Nat := none) :
    Option (List α × Nat) := do
  let (n, j) ← rNatB b i
  if maxCount.all (fun limit => n ≤ limit) then
    rListAuxB r n b j
  else
    none

/-- `rStr` at a position. -/
def rStrB : RB String := fun b i => do
  let (cs, i) ← rListB rCharB b i
  some (String.ofList cs, i)

/-- `rPair` at a position. -/
@[specialize]
def rPairB {α β : Type} (ra : RB α) (rb : RB β) : RB (α × β) := fun b i => do
  let (a, i) ← ra b i
  let (c, i) ← rb b i
  some ((a, c), i)

/-- `rOpt` at a position. -/
@[specialize]
def rOptB {α : Type} (r : RB α) : RB (Option α) := fun b i =>
  if h : i < b.size then
    if b[i] = 0 then some (none, i + 1)
    else
      if b[i] = 1 then do
        let (a, j) ← r b (i + 1)
        some (some a, j)
      else none
  else none

/-- `rColor` at a position. -/
@[inline]
def rColorB : RB Color := fun b i =>
  if h : i < b.size then
    if b[i] = 0 then some (.default, i + 1)
    else
      if b[i] = 1 then if h1 : i + 1 < b.size then some (.idx b[i + 1], i + 2) else none
      else
        if b[i] = 2 then
          if h3 : i + 3 < b.size then some (.rgb b[i + 1] b[i + 2] b[i + 3], i + 4) else none
        else none
  else none

/-- `rPenTail` at a position. -/
@[inline]
def rPenTailB : RB (Bool × Bool × Bool) := fun b i =>
  if h : i < b.size then
    if b[i] &&& 2 != 0 then
      if h1 : i + 1 < b.size then
        some ((b[i] &&& 1 != 0, b[i + 1] &&& 1 != 0, b[i + 1] &&& 2 != 0), i + 2)
      else none
    else some ((b[i] &&& 1 != 0, false, false), i + 1)
  else none

/-- `p`, the program's own default pen where it is that one (`ownPen_eq`). Every cell a program
prints refers to its terminal's pen, and one read here would be counted by each character printed:
at the price of a count that threads share, once a save took the session to the disk's writer. -/
@[inline]
def ownPen (p : Pen) : Pen := if p = {} then {} else p

/-- `rPen` at a position. -/
def rPenB : RB Pen := fun b i => do
  let (fg, i) ← rColorB b i
  let (bg, i) ← rColorB b i
  let (bold, i) ← rBoolB b i
  let (dim, i) ← rBoolB b i
  let (italic, i) ← rBoolB b i
  let (underline, i) ← rBoolB b i
  let (blink, i) ← rBoolB b i
  let (reverse, i) ← rBoolB b i
  let ((strike, conceal, doubleUnderline), i) ← rPenTailB b i
  some
      (ownPen
          { fg, bg, bold, dim, italic, underline, blink, reverse, strike, conceal,
            doubleUnderline },
        i)

/-- `rCell` at a position, which refuses what `rCell` refuses as it reads it (`cellWithin`). -/
def rCellB : RB Cell := fun b i => do
  let (base, i) ← rCharB b i
  let (marks, i) ← rListB rCharB b i (some 8)
  let (width, i) ← rNatB b i
  let (pen, i) ← rPenB b i
  let c : Cell := { base, marks, width, pen }
  if cellWithin c then
    some (c, i)
  else
    none

/-- `acc` with the given number of copies of `a` pushed onto it. -/
def pushRun {α : Type} (acc : Array α) (a : α) : Nat → Array α
  | 0 => acc
  | n + 1 => pushRun (acc.push a) a n

/-- `expand`, pushed onto an array. -/
def expandB {α : Type} (acc : Array α) : List (Nat × α) → Array α
  | [] => acc
  | (n, a) :: rest => expandB (pushRun acc a n) rest

/-- `rRLE` at a position, summing the run counts before expanding any run. The runs expand
straight into an array sized to their total: the row `rRow` builds from `rRLE`'s list, without
building the list. -/
@[specialize]
def rRLEB {α : Type} (r : RB α) (b : ByteArray) (i : Nat) (maxLength : Option Nat := none) :
    Option (Array α × Nat) := do
  let (groups, j) ← rListB (rPairB rNatB r) b i
  let total := groups.foldl (fun n g => n + g.1) 0
  if maxLength.all (fun limit => total ≤ limit) then
    some (expandB (Array.emptyWithCapacity total) groups, j)
  else
    none

/-- `rRow` at a position. -/
def rRowB (b : ByteArray) (i : Nat) (maxLength : Option Nat := none) : Option (Row × Nat) :=
  rRLEB rCellB b i maxLength

/-- `rWait` at a position. -/
def rWaitB (old : Bool) : RB (Bool × Bool) := fun b i =>
  if h : i < b.size then (waitOf old b[i]).map (·, i + 1) else none

/-- `rCursor` at a position. -/
def rCursorB (old : Bool) : RB Cursor := fun b i => do
  let (x, i) ← rNatB b i
  let (y, i) ← rNatB b i
  let ((pending, armed), i) ← rWaitB old b i
  some ({ x, y, pending, armed }, i)

/-- `rEncodingTail` at a position. -/
def rEncodingTailB : RB (Encoding × Bool × Bool × Bool × Bool) := fun b i =>
  if h : i < b.size then
    if b[i] &&& 2 != 0 then
      if h1 : i + 1 < b.size then do
        let e ← encodingOf (b[i + 1] &&& 7)
        some
            ((e, b[i + 1] &&& 8 != 0, b[i + 1] &&& 16 != 0, b[i + 1] &&& 32 != 0,
                b[i + 1] &&& 64 != 0),
              i + 2)
      else none
    else some ((if b[i] &&& 1 != 0 then .sgr else .none, false, false, false, false), i + 1)
  else none

/-- `rModes` at a position. -/
def rModesB (shape : Bool) : RB Modes := fun b i => do
  let (wrap, i) ← rBoolB b i
  let (origin, i) ← rBoolB b i
  let (insert, i) ← rBoolB b i
  let (cursorVisible, i) ← rBoolB b i
  let (appCursor, i) ← rBoolB b i
  let (appKeypad, i) ← rBoolB b i
  let (bracketedPaste, i) ← rBoolB b i
  let (mouse, i) ← rNatB b i
  let ((mouseEncoding, cursorBlink, reverseVideo, _, synchronized), i) ← rEncodingTailB b i
  let (focusEvents, i) ← rBoolB b i
  if shape then
    let (n, i) ← rNatB b i
    if h : n < 7 then
      some
          ({ wrap, origin, insert, cursorVisible, appCursor, appKeypad, bracketedPaste, mouse,
             mouseEncoding, focusEvents, cursorShape := ⟨n, h⟩, cursorBlink, reverseVideo,
             synchronized },
            i)
    else
      none
  else
    some
        ({ wrap, origin, insert, cursorVisible, appCursor, appKeypad, bracketedPaste, mouse,
           mouseEncoding, focusEvents, cursorBlink, reverseVideo, synchronized },
          i)

/-- `rOriginTail` at a position. -/
def rOriginTailB : RB (Bool × Bool × Bool × Bool) := fun b i =>
  if h : i < b.size then
    if b[i] &&& 2 != 0 then
      if h1 : i + 1 < b.size then
        some
          ((b[i] &&& 1 != 0, b[i + 1] &&& 1 != 0, b[i + 1] &&& 2 != 0, b[i + 1] &&& 4 != 0), i + 2)
      else none
    else some ((b[i] &&& 1 != 0, false, false, false), i + 1)
  else none

/-- `rSaved` at a position. -/
def rSavedB (old legacy : Bool) : RB Saved := fun b i => do
  let (cur, i) ← rCursorB old b i
  let (pen, i) ← rPenB b i
  if legacy then
    some ({ cur, pen }, i)
  else
    let ((origin, g0Line, g1Line, shiftOut), i) ← rOriginTailB b i
    some ({ cur, pen, origin, g0Line, g1Line, shiftOut }, i)

/-- `rRing` at a position. -/
def rRingB (b : ByteArray) (i : Nat) (maxRows : Option Nat := none)
    (maxLength : Option Nat := none) : Option (Ring × Nat) := do
  let (start, j) ← rNatB b i
  let (rows, j) ← rListB (fun bytes j => rRowB bytes j maxLength) b j maxRows
  some ({ data := rows.toArray, start }, j)

/-- `rAlt` at a position. -/
def rAltB (old : Bool) (b : ByteArray) (i : Nat) (maxCols : Option Nat := none)
    (maxRows : Option Nat := none) (legacy : Bool := false) :
    Option (Option (Array Row × Saved) × Nat) :=
  rOptB
    (fun bytes j => do
      let (rows, j) ← rListB (fun bytes j => rRowB bytes j maxCols) bytes j maxRows
      let (s, j) ← rSavedB old legacy bytes j
      some ((rows.toArray, s), j))
    b i

/-- `rEncoding` at a position. -/
def rEncodingB : RB Encoding := fun b i =>
  if h : i < b.size then (encodingOf b[i]).map (·, i + 1) else none

/-- `rSlots` at a position. -/
def rSlotsB : RB Slots := fun b i => do
  let (appCursor, i) ← rBoolB b i
  let (reverseVideo, i) ← rBoolB b i
  let (origin, i) ← rBoolB b i
  let (wrap, i) ← rBoolB b i
  let (cursorBlink, i) ← rBoolB b i
  let (cursorVisible, i) ← rBoolB b i
  let (appKeypad, i) ← rBoolB b i
  let (focusEvents, i) ← rBoolB b i
  let (_, i) ← rBoolB b i
  let (bracketedPaste, i) ← rBoolB b i
  let (x10, i) ← rNatB b i
  let (mouse, i) ← rNatB b i
  let (mouseEncoding, i) ← rEncodingB b i
  some
      ({ appCursor, reverseVideo, origin, wrap, cursorBlink, cursorVisible, appKeypad,
         focusEvents, bracketedPaste, x10, mouse, mouseEncoding },
        i)

/-- `rBellTail` at a position. -/
def rBellTailB : RB (Bool × Option Char × Slots × Bool × Bool) := fun b i =>
  if h : i < b.size then do
    let (last, j) ←
      if b[i] &&& 2 != 0 then
        (rCharB b (i + 1)).map fun (c, j) => (some c, j)
      else
        some (none, i + 1)
    let (slots, j) ←
      if b[i] &&& 4 != 0 then
        rSlotsB b j
      else
        some ({}, j)
    some ((b[i] &&& 1 != 0, last, slots, b[i] &&& 8 != 0, b[i] &&& 16 != 0), j)
  else none

/-- `rKept` at a position. -/
def rKeptB (old follows : Bool) (b : ByteArray) (i : Nat) (maxCols : Option Nat := none)
    (maxRows : Option Nat := none) : Option (Option (Array Row × Saved) × Nat) :=
  if follows then do
    let (rows, j) ← rListB (fun bytes j => rRowB bytes j maxCols) b i maxRows
    let (s, j) ← rSavedB old false b j
    some (some (rows.toArray, s), j)
  else some (none, i)

/-- `rEnd` at a position. -/
def rEndB : RB End := fun b i => if h : i < b.size then (endNamed b[i]).map (·, i + 1) else none

/-- `rEnds` at a position. -/
def rEndsB (follows : Bool) (b : ByteArray) (i : Nat) :
    Option (Option (Array End × Array End × Array End × Array End) × Nat) :=
  if follows then do
    let (shown, j) ← rListB rEndB b i
    let (stashed, j) ← rListB rEndB b j
    let (kept, j) ← rListB rEndB b j
    let (history, j) ← rListB rEndB b j
    some (some (shown.toArray, stashed.toArray, kept.toArray, history.toArray), j)
  else some (none, i)

/-- `rCounts` at a position. -/
def rCountsB (version : Nat) : RB (Nat × Nat × Nat) := fun b i =>
  if version < 12 then some ((0, 0, 0), i)
  else do
    let (pushed, i) ← rNatB b i
    let (taken, i) ← rNatB b i
    let (erased, i) ← rNatB b i
    some ((pushed, taken, erased), i)

/-- `rAsked` at a position. -/
def rAskedB : RB (Option Nat) := fun b i =>
  match rOptB rNatB b i with
  | some (some n, j) =>
    if (wNat n).length + (b.size - j) + 1 = b.size - i then some (some n, j) else none
  | r => r

/-- `rAskedOf` at a position. -/
def rAskedOfB (version : Nat) : RB (Option Nat) := fun b i =>
  if version < 13 then some (none, i) else rAskedB b i

/-- `rVt` at a position: the same dimension check before reading any row, the same bounds on
the three screens, the tab ruler and the history, and the same checked constructor. -/
def rVtB (version : Nat) (pushed taken erased : Nat) : RB Vt := fun b i => do
  let (cols, i) ← rNatB b i
  let (rows, i) ← rNatB b i
  if cols != clampDim cols || rows != clampDim rows then
    none
  else
    do
      let (grid, i) ← rListB (fun bytes j => rRowB bytes j (some cols)) b i (some rows)
      let (cursor, i) ← rCursorB (version < 11) b i
      let (pen, i) ← rPenB b i
      let (modes, i) ← rModesB (2 < version) b i
      let (top, i) ← rNatB b i
      let (bot, i) ← rNatB b i
      let (tabs, i) ← rListB rBoolB b i (some cols)
      let (sb, i) ← rRingB b i (some sbCap) (some 1000)
      let (altGrid, i) ← rAltB (version < 11) b i (some cols) (some rows) (version == 1)
      let (saved, i) ← rSavedB (version < 11) (version == 1) b i
      let (title, i) ← rStrB b i
      let (g0Line, i) ← rBoolB b i
      let (g1Line, i) ← rBoolB b i
      let (shiftOut, i) ← rBoolB b i
      let ((bell, last, slots, follows, endsFollow), i) ← rBellTailB b i
      let (kept, i) ← rKeptB (version < 11) follows b i (some cols) (some rows)
      let (endings, i) ← rEndsB endsFollow b i
      let k := kept.getD (keptDefault cols rows altGrid)
      let e := endings.getD (#[], #[], #[], #[])
      let v ←
        Vt.ofDecoded cols rows grid.toArray cursor pen modes top bot tabs.toArray
            { sb with ends := e.2.2.2 } altGrid saved title g0Line g1Line shiftOut bell last slots
            k.1 k.2 e.1 e.2.1 e.2.2.1 pushed taken erased
      some (v, i)

/-- `List.isPrefixOf?` at a position: when the array's bytes from the given position start
with the given list, the position just past it. -/
def prefixB : List UInt8 → ByteArray → Nat → Option Nat
  | [], _, i => some i
  | x :: p, b, i => if h : i < b.size then if x == b[i] then prefixB p b (i + 1) else none else none

/-- `stripMagic` on a byte array: the position after the tag, and which format version it is. -/
def stripMagicB (b : ByteArray) : Option (Nat × Nat) :=
  match prefixB magic b 0 with
  | some i => some (13, i)
  | none =>
    match prefixB magicV12 b 0 with
    | some i => some (12, i)
    | none =>
      match prefixB magicV11 b 0 with
      | some i => some (11, i)
      | none =>
        match prefixB magicV10 b 0 with
        | some i => some (10, i)
        | none =>
          match prefixB magicV9 b 0 with
          | some i => some (9, i)
          | none =>
            match prefixB magicV8 b 0 with
            | some i => some (8, i)
            | none =>
              match prefixB magicV7 b 0 with
              | some i => some (7, i)
              | none =>
                match prefixB magicV6 b 0 with
                | some i => some (6, i)
                | none =>
                  match prefixB magicV5 b 0 with
                  | some i => some (5, i)
                  | none =>
                    match prefixB magicV4 b 0 with
                    | some i => some (4, i)
                    | none =>
                      match prefixB magicV3 b 0 with
                      | some i => some (3, i)
                      | none =>
                        match prefixB magicV2 b 0 with
                        | some i => some (2, i)
                        | none => (prefixB legacyMagic b 0).map (1, ·)

/-- `load` on a byte array (`loadBytes_eq`): the same tag check, the same reader chain, and
the same refusal of unread trailing bytes. -/
public def loadBytes (b : ByteArray) : Option (Ckpt Vt.Vt) := do
  let (version, i) ← stripMagicB b
  let (asked, i) ← rAskedOfB version b i
  let (counts, i) ← rCountsB version b i
  let (vt, i) ← rVtB version counts.1 counts.2.1 counts.2.2 b i
  let (cwd, i) ← rStrB b i
  let (labels, i) ← rListB (rPairB rStrB rStrB) b i
  if b.size ≤ i then
    some { vt, cwd, fields := readFields version labels, asked }
  else
    none

end Linger.Session.Checkpoint

namespace Linger.Session

/-- The field that says when the daemon of a saved session asked for its checkpoint, of the first
bytes of that checkpoint, of which it reads the first `askedSpan` alone (`Checkpoint.askedOf`):
`lastsave`, the second since the epoch, as a live session's record says it (`Saves.fields`), and no
field where they say no time. -/
public def Record.lastsave (head : List UInt8) : List (String × String) :=
  (Checkpoint.askedOf (head.take Checkpoint.askedSpan)).toList.map fun t => ("lastsave", toString t)

/-- The row a listing shows a saved session with, no daemon answering for it, and the fields it
adds, of what a read of its end record found and of the first bytes of its checkpoint (`head`):
ended, with the status a shell reports and how its program ended (`outcomeFields`), where the
record says that its program exited by itself; resumable, with how its program ended, where a
signal linger did not send ended it or linger did not see how it ended (`Outcome.interrupts`), as
an attach then resumes it; resumable, with the signal that stopped its daemon (`endingFields`),
where a signal to its daemon saved it; resumable and no field, where there is no record, its bytes
are no record, or it says the program had not ended or that a kill discarded what it kept; and
unknown and no field where the read failed, which tells nothing of what is there. A resumable
row then says when its daemon asked for its checkpoint, where the checkpoint's first bytes say so
(`Record.lastsave`). -/
public def Record.savedRow :
    Os.Found (List UInt8) → List UInt8 → Linger.Display.Listing.Row × List (String × String)
  | .failed _, _ => (.broken, [])
  | .missing, head => (.stale, Record.lastsave head)
  | .found bytes, head =>
    match Record.decode bytes with
    | some (.ended outcome) =>
      if outcome.interrupts then (.stale, outcomeFields outcome ++ Record.lastsave head)
      else (.ended outcome.status.toNat, outcomeFields outcome)
    | some (.saved signal) => (.stale, endingFields (.saved signal) ++ Record.lastsave head)
    | _ => (.stale, Record.lastsave head)

/-- **linger's store**, what it keeps of a session on disk: a checkpoint saved by
`Checkpoint.saveBytes` and loaded by `Checkpoint.loadBytes`, of a terminal within the bounds of
`Checkpoint.within`, and a name's end record written by `Record.encode`, which every reader
decodes as `Record.decode` does, read for what its daemon saw by `Record.published`, told of a
daemon's answer by `Record.told` and listed as `Record.savedRow` says. -/
@[expose]
public def store : Checkpoint.Store Terminal.Vt.Vt where
  save := Checkpoint.saveBytes
  load := Checkpoint.loadBytes
  within := Checkpoint.within
  writeRecord := Record.encode
  published := Record.published
  told := Record.told
  savedRow := Record.savedRow
  asked := Checkpoint.askedOf

end Linger.Session
