module

public import Terminal.CoreSpec
public import Terminal.CoreSpec.Classes
public import Terminal.CoreSpec.Controls

public section

/-! # The VT toolkit's wrong parts

The wrong emulators, resizes, fits, readings of a terminal's size and cursor, bound on its history,
rendering, row painter, handbacks, titles, repaint steps and mediators the kills put in place of the
toolkit's, over `Terminal.CoreSpec`, what clients are shown of each token
(`Terminal.CoreSpec.Classes`) and what a terminal holds of unfinished output and how it joins marks
(`Terminal.CoreSpec.Controls`). `Challenge.lean` imports this module for its kills. Bodies are
exposed: each definition here is its own specification. -/

namespace Terminal.Vt

namespace Ref

/-- A wrong emulator that does not skip strings: it drops every ESC, so a string's data prints. -/
@[expose]
def unescaped {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (bytes.filter (· != 0x1B))

/-- How a wrong emulator lets a sequence it should keep or skip change what a terminal holds, each
against one of the things that `vt_keeps` says such a sequence leaves as it was. -/
inductive Unkept where
  /-- A sixel image moves the cursor to the next line, as a terminal that draws the image at the
  cursor moves it below the image. -/
  | sixelMoves
  /-- A hyperlink underlines the text after it, as a terminal that marks a link may. -/
  | linkUnderlines
  /-- An APC string's C0 controls run, as if the string's data were output. -/
  | dataRuns
  /-- A hyperlink, OSC 8, is read as a title, OSC 2. -/
  | linkTitles
  /-- The backslash that ends a string's ST is unseen, so its ESC stays pending. -/
  | endUnseen

/-- A wrong emulator: `feed`, with the sequences of the pick `u` handled as `Unkept` says. The
headline that kept and skipped sequences leave a terminal as they found it rejects each pick at a
fresh terminal of four columns and two rows, at a sequence of the kind the pick mishandles. -/
@[expose]
def unkept {V : Type} (u : Unkept) (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  match u with
  | .sixelMoves =>
    if bytes.take 3 = [0x1B, 0x50, 0x71] then feed (feed v bytes) [0x0A] else feed v bytes
  | .linkUnderlines =>
    if bytes.take 4 = [0x1B, 0x5D, 0x38, 0x3B] then
      feed (feed v bytes) (Seq.bytes (.sgr [.underline]))
    else feed v bytes
  | .dataRuns =>
    if bytes.take 2 = [0x1B, 0x5F] then
      feed (feed v bytes) ((bytes.drop 2).filter fun b => b < 0x20 && b != 0x1B)
    else feed v bytes
  | .linkTitles =>
    feed v (if bytes.take 3 = [0x1B, 0x5D, 0x38] then [0x1B, 0x5D, 0x32] ++ bytes.drop 3 else bytes)
  | .endUnseen =>
    feed v (if bytes.drop (bytes.length - 2) = [0x1B, 0x5C] then bytes.dropLast else bytes)

/-! ### Wrong emulators the reference refutes -/

/-- An emulator whose EL 0 erases the whole line. -/
@[expose]
def elWhole {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (if bytes = Seq.bytes (.el 0) then Seq.bytes (.el 2) else bytes)

/-- An emulator that reads CUP's row and column from 0: `CSI 1 ; 1 H` goes to the second row
and column. -/
@[expose]
def cupFromZero {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (if bytes = Seq.bytes (.cup 1 1) then Seq.bytes (.cup 2 2) else bytes)

/-- An emulator that ignores a DECSTBM whose bottom is one past the screen, as linger did before it
read such a bottom as the screen's last row, as Ghostty 1.4.0, kitty 0.51.1, VTE 0.84.3, tmux 3.8a
and xterm 414 do: there the region becomes the rows from the top named to the last, and the cursor
goes home. -/
@[expose]
def stbmBeyondIgnored {V : Type} (feed : V → List UInt8 → V) (rowCount : V → Nat) (v : V)
    (bytes : List UInt8) : V :=
  feed v (if bytes = Seq.bytes (.decstbm 1 (rowCount v + 1)) then [] else bytes)

/-- An emulator without the deferred wrap: a print into the last column wraps at once. -/
@[expose]
def eagerWrap {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat)
    (cursorPos : V → Nat × Nat) (v : V) (bytes : List UInt8) : V :=
  if bytes.length = 1 ∧ (cursorPos v).1 + 1 = colCount v then feed (feed v bytes) [0x0D, 0x0A]
  else feed v bytes

/-- Whether a terminal of three columns or more holds a wrap pending: a space after autowrap is set
then moves the cursor left, to the second column of the next row. -/
@[expose]
def wrapPending {V : Type} (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat) (v : V) : Bool :=
  decide ((cursorPos (feed v (Seq.bytes (.set .wrap true) ++ [0x20]))).1 < (cursorPos v).1)

/-- An emulator whose BS with a wrap pending only drops the wrap, leaving the cursor in the last
column, as kitty 0.51.1 and tmux 3.8a do, where DEC STD 070, Ghostty 1.4.0, VTE 0.84.3 and xterm
414 move it back a column: on three columns or more, CHA to the cursor's own column does that
(`wrapPending`). -/
@[expose]
def bsHolds {V : Type} (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes .bs ∧ wrapPending feed cursorPos v = true then
    feed v (Seq.bytes (.cha ((cursorPos v).1 + 1)))
  else feed v bytes

/-- An emulator whose HT drops a pending wrap, so that the next print overwrites the last column, as
DEC STD 070's D.6 has it, where DEC's VT100, VT420 and VT510, Ghostty 1.4.0, VTE 0.84.3, tmux 3.8a
and xterm 414 keep the wrap and the next print wraps: CHA to the column HT reached drops it. -/
@[expose]
def tabUnwraps {V : Type} (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes .ht then
    feed (feed v bytes) (Seq.bytes (.cha ((cursorPos (feed v bytes)).1 + 1)))
  else feed v bytes

/-- An emulator that keeps a wrap pending through `seq`, as kitty 0.51.1 and tmux 3.8a do through
an erase, an insertion or a deletion of characters, and VTE 0.84.3 through EL 0, where DEC STD 070,
Ghostty 1.4.0 and xterm 414 drop it: with the default pen, on three columns or more
(`wrapPending`), a space after `seq` in the last column, which draws the blank `seq` left there,
arms the wrap again under autowrap, and DEL leaves REP nothing, as `seq` does. -/
@[expose]
def wrapKept {V : Type} (seq : Seq) (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat)
    (getPen : V → Pen) (v : V) (bytes : List UInt8) : V :=
  if bytes = Seq.bytes seq ∧ wrapPending feed cursorPos v = true ∧ getPen v = {} then
    feed v (bytes ++ [0x20, 0x7F])
  else feed v bytes

/-- An emulator that drops a pending wrap at `seq`, as DEC STD 070's D.6 lists the reset of
autowrap and SUB: CHA to the cursor's own column before `seq` drops it. -/
@[expose]
def wrapDropped {V : Type} (seq : Seq) (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat)
    (v : V) (bytes : List UInt8) : V :=
  if bytes = Seq.bytes seq then feed v (Seq.bytes (.cha ((cursorPos v).1 + 1)) ++ bytes)
  else feed v bytes

/-- An emulator that drops the hold and the wrap when autowrap is set (`CSI ? 7 h`) in the last
column with autowrap off, through a CUF first, which moves nowhere there, so that a wrap armed under
autowrap that the reset of autowrap kept wraps nothing. -/
@[expose]
def unarmed {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat) (cursorPos : V → Nat × Nat)
    (getModes : V → Modes) (v : V) (bytes : List UInt8) : V :=
  if
      bytes = Seq.bytes (.set .wrap true) ∧
        (cursorPos v).1 + 1 = colCount v ∧ (getModes v).wrap = false then
    feed v (Seq.bytes (.cuf 1) ++ bytes)
  else feed v bytes

/-- An emulator whose print into the last column with autowrap off leaves the cursor unheld, as
tmux 3.8a's does, and which is otherwise the right one: after a chunk that is one print, of a
character one column wide that REP then repeats, from the last column with autowrap off, it moves
back a column and prints the chunk again, which leaves the cursor in the last column unheld, and
only where the column before the last already holds what the print drew in the last, so that the
reprint changes no cell. -/
@[expose]
def unarmedPrint {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat)
    (getRow : V → Nat → Row) (cursorPos : V → Nat × Nat) (getModes : V → Modes)
    (repeats : V → Option Char) (v : V) (bytes : List UInt8) : V :=
  if
      (repeats (feed v bytes)).any (fun c => bytes == Seq.bytes (.print c) && width c == 1) = true ∧
        (getModes v).wrap = false ∧
        (cursorPos v).1 + 1 = colCount v ∧
        2 ≤ colCount v ∧
        (getRow (feed v bytes) (cursorPos v).2).getD (colCount v - 2) default =
          (getRow (feed v bytes) (cursorPos v).2).getD (colCount v - 1) default then
    feed (feed v bytes) (Seq.bytes .bs ++ bytes)
  else feed v bytes

/-- An emulator whose print into the last column with autowrap off arms the wrap, as Ghostty 1.4.0,
kitty 0.51.1, VTE 0.84.3 and xterm 414 arm it, and which is otherwise the right one: after a chunk
that is one print, of a character one column wide that REP then repeats, from the last column with
autowrap off, it drops the hold and the wrap (CUF), sets autowrap, prints the chunk again, which
arms the wrap, resets autowrap and prints the chunk once more, which keeps the wrap and leaves REP
the character. -/
@[expose]
def armsUnwrapped {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat)
    (cursorPos : V → Nat × Nat) (getModes : V → Modes) (repeats : V → Option Char) (v : V)
    (bytes : List UInt8) : V :=
  if
      (repeats (feed v bytes)).any (fun c => bytes == Seq.bytes (.print c) && width c == 1) = true ∧
        (getModes v).wrap = false ∧ (cursorPos v).1 + 1 = colCount v then
    feed (feed v bytes)
      (Seq.bytes (.cuf 1) ++ Seq.bytes (.set .wrap true) ++ bytes ++ Seq.bytes (.set .wrap false) ++
        bytes)
  else feed v bytes

/-- An emulator whose SGR 0 keeps bold. -/
@[expose]
def resetKeepsBold {V : Type} (feed : V → List UInt8 → V) (getPen : V → Pen) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes (.sgr [.reset]) ∧ (getPen v).bold = true then
    feed v (Seq.bytes (.sgr [.reset, .bold]))
  else feed v bytes

/-- An emulator whose IL keeps the cursor's column. -/
@[expose]
def ilKeepsColumn {V : Type} (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes (.il 1) then feed (feed v bytes) (Seq.bytes (.cha ((cursorPos v).1 + 1)))
  else feed v bytes

/-- An emulator whose ED 3, Erase Saved Lines (`eraseSaved`), does nothing, keeping the history it
should erase. -/
@[expose]
def ed3Ignored {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  if bytes = eraseSaved then v else feed v bytes

/-- An emulator whose ED 3 also erases the screen, as ED 2 does, before it erases the history. -/
@[expose]
def ed3Blanks {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  if bytes = eraseSaved then feed v (Seq.bytes (.ed 2) ++ bytes) else feed v bytes

/-- `f`, then TBC 3 (`CSI 3 g`), which clears every tab stop. -/
@[expose]
def tabless {V : Type} (feed : V → List UInt8 → V) (f : V → V) (v : V) : V :=
  feed (f v) (csi [3] 0x67)

/-- An emulator whose ED 3, when output starts with it, also clears every tab stop (`tabless`),
which no screen shows until a tab moves the cursor. -/
@[expose]
def ed3Tabless {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  if bytes.take eraseSaved.length = eraseSaved then
    feed (tabless feed (feed · eraseSaved) v) (bytes.drop eraseSaved.length)
  else feed v bytes

/-- `f`, then DECSC (`ESC 7`), which saves the cursor where it stands, as a checkpoint that saved
the cursor it should only keep would; no screen shows it until DECRC restores the cursor. -/
@[expose]
def resaves {V : Type} (feed : V → List UInt8 → V) (f : V → V) (v : V) : V :=
  feed (f v) (Seq.bytes .decsc)

/-- An emulator that reads output without its private-marker bytes, `<` to `?`, as the emulator
once read most marked control sequences: `CSI ? 1 ; 1 ; 0 S`, xterm's XTSMGRAPHICS, as SU. -/
@[expose]
def markerless {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (bytes.filter fun b => b < 0x3C || 0x3F < b)

/-- An emulator that reads the output `seq` as `alt`. -/
@[expose]
def readsAs {V : Type} (seq alt : List UInt8) (feed : V → List UInt8 → V) (v : V)
    (bytes : List UInt8) : V := if bytes = seq then feed v alt else feed v bytes

/-- The model's sequences that, from the modes RIS leaves, make XTSAVE's slots `sl` and leave
those modes: each mode set as its slot holds it, saved, then set as RIS leaves it. -/
@[expose]
def resave (sl : Slots) : List Seq :=
  [.set .keys sl.appCursor, .save [1], .set .keys false, .set .reverse sl.reverseVideo, .save [5],
      .set .reverse false, .set .origin sl.origin, .save [6], .set .origin false,
      .set .wrap sl.wrap, .save [7], .set .wrap true, .set .blink sl.cursorBlink, .save [12],
      .set .blink false, .set .cursor sl.cursorVisible, .save [25], .set .cursor true,
      .keypad sl.appKeypad, .save [66], .keypad false, .set .focus sl.focusEvents, .save [1004],
      .set .focus false, .set .paste sl.bracketedPaste, .save [2004], .set .paste false] ++
    ((if sl.x10 = 0 then [] else [.set (.mouse sl.x10) true]) ++ [.save [9]] ++ mouseOff) ++
    ((if sl.mouse = 0 then [] else [.set (.mouse sl.mouse) true]) ++ [.save [1000]] ++ mouseOff) ++
    (encodingTo sl.mouseEncoding ++ [.save [1006]] ++ encodingOff)

/-- An emulator whose RIS keeps what XTSAVE saved: it saves each slot again after it. -/
@[expose]
def slotsKept {V : Type} (feed : V → List UInt8 → V) (getSlots : V → Slots) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes .ris then feed v (bytes ++ (resave (getSlots v)).flatMap Seq.bytes)
  else feed v bytes

/-- An emulator that reads the output `seq` as `alt` while it holds a character for REP to repeat,
and reads every other output as `feed` does. -/
@[expose]
def whileHeld {V : Type} (seq alt : List UInt8) (feed : V → List UInt8 → V)
    (repeats : V → Option Char) (v : V) (bytes : List UInt8) : V :=
  if (repeats v).isSome ∧ bytes = seq then feed v alt else feed v bytes

/-- An emulator whose DECSTR, the soft reset (`CSI ! p`), keeps faint text, as xterm's does where
DEC STD 070 resets the whole pen. -/
@[expose]
def decstrKeepsFaint {V : Type} (feed : V → List UInt8 → V) (getPen : V → Pen) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes .decstr ∧ (getPen v).dim = true then
    feed v (Seq.bytes .decstr ++ Seq.bytes (.sgr [.faint]))
  else feed v bytes

/-- The output that designates the character sets `k` holds, G0's and then G1's, and shifts to the
one `k` selects. -/
@[expose]
def charsets (k : Sticky) : List UInt8 :=
  Seq.bytes (.designate false k.g0) ++ Seq.bytes (.designate true k.g1) ++ Seq.bytes (.shift k.so)

/-- An emulator whose `seq` keeps the character sets as they stood before it, where it should
restore the ones saved with the cursor or with the main screen: after `seq` it designates and
shifts back to them (`charsets`). -/
@[expose]
def keepsCharsets {V : Type} (seq : List UInt8) (feed : V → List UInt8 → V) (stick : V → Sticky)
    (v : V) (bytes : List UInt8) : V :=
  if bytes = seq then feed v (seq ++ charsets (stick v)) else feed v bytes

/-- An emulator whose `seq`, when the origin mode (DECOM) it leaves is on, keeps the cursor it
restores in the scroll region: CUP then moves the cursor to its row counted from the region's top,
in its column, which origin mode confines to the region. -/
@[expose]
def confined {V : Type} (seq : List UInt8) (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat)
    (getModes : V → Modes) (stick : V → Sticky) (v : V) (bytes : List UInt8) : V :=
  if bytes = seq ∧ (getModes (feed v seq)).origin = true then
    feed (feed v seq)
      (Seq.bytes
        (.cup ((cursorPos (feed v seq)).2 - (stick (feed v seq)).top + 1)
          ((cursorPos (feed v seq)).1 + 1)))
  else feed v bytes

/-- An emulator whose 1049 does nothing when it would not switch screens, as kitty 0.51.1 reads
it, where XTerm Control Sequences saves the cursor and clears the alternate screen at every set,
and restores the cursor at every reset. -/
@[expose]
def altIdle {V : Type} (feed : V → List UInt8 → V) (stick : V → Sticky) (v : V)
    (bytes : List UInt8) : V :=
  if
      (bytes = Seq.bytes (.set .alt true) ∧ (stick v).alt = true) ∨
        (bytes = Seq.bytes (.set .alt false) ∧ (stick v).alt = false) then
    v
  else feed v bytes

/-- An emulator whose DECRC on the alternate screen restores where the cursor saved for the main
screen stands, as one saved cursor for both screens does, where each screen has its own: after
DECRC it moves the cursor where 1049's reset would put it (CUP). -/
@[expose]
def slotShared {V : Type} (feed : V → List UInt8 → V) (stick : V → Sticky)
    (cursorPos : V → Nat × Nat) (v : V) (bytes : List UInt8) : V :=
  if bytes = Seq.bytes .decrc ∧ (stick v).alt = true then
    feed (feed v bytes)
      (Seq.bytes
        (.cup ((cursorPos (feed v (Seq.bytes (.set .alt false)))).2 + 1)
          ((cursorPos (feed v (Seq.bytes (.set .alt false)))).1 + 1)))
  else feed v bytes

/-- An emulator whose 47 homes the cursor and clears the alternate screen as it shows it, where
XTerm Control Sequences shows the alternate screen as it was left and moves no cursor: after 47 it
writes CUP and ED 2. -/
@[expose]
def alt47Fresh {V : Type} (feed : V → List UInt8 → V) (stick : V → Sticky) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes (.set .altScreen true) ∧ (stick v).alt = false then
    feed (feed v bytes) (Seq.bytes (.cup 1 1) ++ Seq.bytes (.ed 2))
  else feed v bytes

/-- `f`, then DEL, which drops the character a terminal holds for REP, as a quiesce that forgot it
would; no screen shows it until REP repeats nothing. -/
@[expose]
def repeatless {V : Type} (feed : V → List UInt8 → V) (f : V → V) (v : V) : V := feed (f v) [0x7F]

/-- RIS (`ESC c`), the full reset, as a fit that read a record it should keep as a fresh terminal
would: the screen blanks and the cursor goes home. -/
@[expose]
def resets {V : Type} (feed : V → List UInt8 → V) (v : V) : V := feed v (Seq.bytes .ris)

/-- An emulator whose REP repeats no character from 0x80, as one that kept only ASCII for it
would: after such a character, REP (`CSI 1 b`) is read as DEL. -/
@[expose]
def asciiRep {V : Type} (feed : V → List UInt8 → V) (repeats : V → Option Char) (v : V)
    (bytes : List UInt8) : V :=
  if bytes = Seq.bytes (.rep 1) ∧ (repeats v).any (fun c => decide (0x80 ≤ c.toNat)) = true then
    feed v [0x7F]
  else feed v bytes

/-- An emulator that keeps the newest `oscKept` bytes of an OSC's payload, where the terminal keeps
the first, as one that dropped the oldest to make room would: an OSC longer than that is read as
its last `oscKept` bytes. -/
@[expose]
def oscNewest {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  if bytes.take 2 = [0x1B, 0x5D] ∧ oscKept + 2 < bytes.length then
    feed v ([0x1B, 0x5D] ++ newest oscKept (bytes.drop 2))
  else feed v bytes

/-- The history's ends, every one hard, as a terminal that keeps no wraps would read them: a row
whose line a wrap left running on into the screen's row 0 is read as ending with itself. -/
@[expose]
def hardHistory {V : Type} (scrollback : V → List Row) (v : V) : List End :=
  (scrollback v).map fun _ => .hard

/-- The history without its newest row, as a terminal that dropped the row a scroll pushed off the
top of the screen would read it. -/
@[expose]
def droppedNewest {V : Type} (scrollback : V → List Row) (v : V) : List Row :=
  (scrollback v).dropLast

/-- The history's ends with the newest read soft while the screen's row 0 holds only blanks of the
default pen, as an emulator that took such a row for one the newest's line runs on into would read
them. -/
@[expose]
def newestSoft {V : Type} (getRow : V → Nat → Row) (historyEnds : V → List End) (v : V) :
    List End :=
  if (getRow v 0).all (fun c => decide (c = {})) then
    (historyEnds v).dropLast ++ ((historyEnds v).getLast?.map fun _ => End.soft).toList
  else historyEnds v

/-- A fit that keeps a record as it is, as one that knew no widths but its own would, so that a
row of other widths keeps their layout. -/
@[expose]
def unfitted {V : Type} (v : V) : V := v

/-- A wrong field update, which leaves the terminal as it was, so that the field it sets does not
read as set. -/
@[expose]
def unset {V α : Type} (v : V) (_ : α) : V := v

/-- A wrong field update: `set` after `f`, so that what `f` changes reads otherwise. -/
@[expose]
def setAfter {V α : Type} (f : V → V) (set : V → α → V) (v : V) (a : α) : V := set (f v) a

/-- A wrong fit: `fit`, then CUF 1 (`CSI 1 C`) when its cursor stands at the last column, between
sequences and with no character to repeat, as a fit that forgot the wrap the cursor waits for
would: the cursor stays and no longer waits. -/
@[expose]
def unpends {V : Type} (feed : V → List UInt8 → V) (fit : V → V) (colCount : V → Nat)
    (cursorPos : V → Nat × Nat) (repeats : V → Option Char) (atBoundary : V → Bool) (v : V) : V :=
  if atBoundary v && (repeats v).isNone && (cursorPos (fit v)).1 + 1 == colCount (fit v) then
    feed (fit v) (Seq.bytes (.cuf 1))
  else fit v

/-- A wrong fit: where `fit` puts a cursor that waits to wrap (`cursorWaits`) where it no longer
waits, `fit` of `v` with the wait forgotten first (CUF 1), between sequences and with no character
to repeat, as a fit that kept the cursor on the glyph it waits after would: on that glyph, waiting
for nothing. -/
@[expose]
def keepsPending {V : Type} (feed : V → List UInt8 → V) (fit : V → V) (cursorWaits : V → Bool)
    (repeats : V → Option Char) (atBoundary : V → Bool) (v : V) : V :=
  if atBoundary v && (repeats v).isNone && cursorWaits v && !cursorWaits (fit v) then
    fit (feed v (Seq.bytes (.cuf 1)))
  else fit v

/-- A wrong fit: `fit`, then TBC 3 (`CSI 3 g`), which clears every tab stop, between sequences and
with no character to repeat, as a fit that lost the tab stops would; no screen shows it until a tab
moves the cursor. -/
@[expose]
def untabs {V : Type} (feed : V → List UInt8 → V) (fit : V → V) (repeats : V → Option Char)
    (atBoundary : V → Bool) (v : V) : V :=
  if atBoundary v && (repeats v).isNone then feed (fit v) (csi [3] 0x67) else fit v

/-- A wrong fit: `fit` at twice the width, then the resize back, as a fit that laid the rows out
at another width would. -/
@[expose]
def cramped {V : Type} (resize : V → Nat → Nat → V) (fit : V → V) (colCount rowCount : V → Nat)
    (v : V) : V := resize (fit (resize v (2 * colCount v) (rowCount v))) (colCount v) (rowCount v)

/-- A wrong fit: `fit`, but with the alternate screen shown, which it keeps as it is, as a fit that
laid out only the main screen would. -/
@[expose]
def altKept {V : Type} (fit : V → V) (stick : V → Sticky) (v : V) : V :=
  if (stick v).alt then v else fit v

/-- A wrong reading of the wait or the hold: none, as a window that never told it would read. -/
@[expose]
def neverWaits {V : Type} (_ : V) : Bool := false

/-- A wrong reading of the wait or the hold: always, as a window that told one wherever the cursor
stood would read. -/
@[expose]
def alwaysWaits {V : Type} (_ : V) : Bool := true

/-- A wrong reading of the cursor kept for the main screen while the alternate one is shown: none,
as a terminal that kept none would read. -/
@[expose]
def neverStashed {V : Type} (_ : V) : Option Saved := none

/-- The history's ends with the newest read soft while its row is not as wide as the screen, as a
resize to another width that kept a soft newest end would leave them. -/
@[expose]
def newestKept {V : Type} (colCount : V → Nat) (scrollback : V → List Row)
    (historyEnds : V → List End) (v : V) : List End :=
  if ((scrollback v).getLast?.map (·.size)) = some (colCount v) then historyEnds v
  else (historyEnds v).dropLast ++ ((historyEnds v).getLast?.map fun _ => End.soft).toList

/-- The history's ends, every one hard while the newest row is not as wide as the screen, as a
resize to another width that hardened every end of the history would leave them. -/
@[expose]
def hardenedAtWidth {V : Type} (colCount : V → Nat) (scrollback : V → List Row)
    (historyEnds : V → List End) (v : V) : List End :=
  if ((scrollback v).getLast?.map (·.size)) = some (colCount v) then historyEnds v
  else (historyEnds v).map fun _ => End.hard

/-- The history's ends as an emulator that records each end `a` as `b` would leave them. -/
@[expose]
def endsAs {V : Type} (a b : End) (historyEnds : V → List End) (v : V) : List End :=
  (historyEnds v).map fun e => if e = a then b else e

/-- An emulator that ends hard each row it would end soft, such as the row above a scroll, IL or DL,
and the row above one an edit takes its leading glyph of two columns from. -/
@[expose]
def softHard {V : Type} (rowEnd : V → Nat → End) (v : V) (y : Nat) : End :=
  if rowEnd v y = .soft then .hard else rowEnd v y

/-- An emulator whose history ends hard each row it would end soft, its newest row among them. -/
@[expose]
def historySoftHard {V : Type} (historyEnds : V → List End) (v : V) : List End :=
  (historyEnds v).map fun e => if e = .soft then .hard else e

/-! ### Wrong scans of a terminal's parser -/

/-- A scan that reads OSC's `ESC ]` as a string's `ESC P`, so that no OSC sets a title. -/
@[expose]
def oscless {P : Type} (feed : P → List UInt8 → P) (p : P) (bytes : List UInt8) : P :=
  feed p (bytes.map fun b => if b == 0x5D then 0x50 else b)

/-- A scan that drops every byte from 0x80, so that it holds no part of a character. -/
@[expose]
def undecoded {P : Type} (feed : P → List UInt8 → P) (p : P) (bytes : List UInt8) : P :=
  feed p (bytes.filter (· < 0x80))

/-- A scan that drops CAN and SUB, so that neither cancels a sequence. -/
@[expose]
def uncancelled {P : Type} (feed : P → List UInt8 → P) (p : P) (bytes : List UInt8) : P :=
  feed p (bytes.filter fun b => b != 0x18 && b != 0x1A)

/-- A scan that drops the C1 bytes, 80 to 9F. -/
@[expose]
def c1Dropped {P : Type} (feed : P → List UInt8 → P) (p : P) (bytes : List UInt8) : P :=
  feed p (bytes.filter fun b => b < 0x80 || 0xA0 ≤ b)

/-- A scan whose RIS (`ESC c`) also clears the title: it reads a read that is RIS as RIS and an
OSC 2 without text. -/
@[expose]
def risUntitles {P : Type} (feed : P → List UInt8 → P) (p : P) (bytes : List UInt8) : P :=
  readsAs (Seq.bytes .ris) (Seq.bytes .ris ++ [0x1B, 0x5D, 0x32, 0x07]) feed p bytes

/-- A scan that reads each read from `start`, whatever the reads before it left. -/
@[expose]
def fresh {P : Type} (start : P) (feed : P → List UInt8 → P) (_ : P) (bytes : List UInt8) : P :=
  feed start bytes

end Ref

/-! ### Wrong parts of a live terminal's history and shape -/

/-- A wrong resize: `resize`, then `CSI 3 J`, the request to erase the history, so that a resize
loses the rows of history it should keep. The headline about what a resize keeps rejects it
at a terminal of one row after a line feed, whose row of history it erases. -/
@[expose]
def resizeErases {V : Type} (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V) (v : V)
    (cols rows : Nat) : V := feed (resize v cols rows) (Render.Write.csi false [3] [] 0x4A).bytes

/-- A wrong resize that keeps a synchronized update open: `resize`, then `CSI ? 2026 h` when an
update was open (`getModes`), as a resize that kept every mode would. The headline that a resize
ends an update rejects it at a terminal of one cell after `CSI ? 2026 h`, widened to two columns,
which still answers `Render.syncAsk` with the mode set, `CSI ? 2026 ; 1 $ y`. -/
@[expose]
def resizeHolds {V : Type} (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (getModes : V → Modes) (v : V) (cols rows : Nat) : V :=
  if (getModes v).synchronized then feed (resize v cols rows) Render.syncBegin
  else resize v cols rows

/-- A wrong resize that keeps the bottom rows: the cursor moved to the bottom row, `resize`, and
the cursor moved back to its row, which `CUP` clamps to the screen, so that a shrink moves the
cursor's row into history and leaves the cursor on a row it was not on. The headline about what a
resize keeps rejects it at a terminal of one column and two rows that printed `A` on its top row,
shrunk to one row, whose history gains the row with the cursor. -/
@[expose]
def bottomKept {V : Type} (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (rowCount : V → Nat) (cursorPos : V → Nat × Nat) (v : V) (cols rows : Nat) : V :=
  feed (resize (feed v (Ref.Seq.bytes (.cup (rowCount v) ((cursorPos v).1 + 1)))) cols rows)
    (Ref.Seq.bytes (.cup ((cursorPos v).2 + 1) ((cursorPos v).1 + 1)))

/-- A wrong resize that pads a grow with blank rows and takes no row back from history: `resize`,
then `SU` by the rows it took back and the cursor moved back to its row. The headline about what a
resize keeps rejects it at a terminal of one cell after `A` and a line feed, grown to two rows,
whose cursor stays on the top row, above the row of history a grow takes back. -/
@[expose]
def padded {V : Type} (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V) (rowCount : V → Nat)
    (cursorPos : V → Nat × Nat) (scrollback : V → List Row) (v : V) (cols rows : Nat) : V :=
  if min (clampDim rows - rowCount v) (scrollback v).length = 0 then resize v cols rows
  else
    feed
      (feed (resize v cols rows)
        (Ref.csi [min (clampDim rows - rowCount v) (scrollback v).length] 0x53))
      (Ref.Seq.bytes (.cup ((cursorPos v).2 + 1) ((cursorPos v).1 + 1)))

/-- A wrong resize that drops a pending wrap: `resize`, then the cursor moved back to its column on
its new row, so that after a character printed into the last column a grow leaves the cursor on
that column, where the next character overwrites it. The headline about what a resize keeps
rejects it at a terminal of two columns and one row after `A` printed into its last column, grown
to three columns, whose cursor stays on the `A`. -/
@[expose]
def wrapDropped {V : Type} (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (cursorPos : V → Nat × Nat) (v : V) (cols rows : Nat) : V :=
  feed (resize v cols rows)
    (Ref.Seq.bytes (.cup ((cursorPos (resize v cols rows)).2 + 1) ((cursorPos v).1 + 1)))

/-- A wrong resize that resets the parser: `resize`, then `quiesce`, which forgets the sequence or
character the terminal holds. -/
@[expose]
def resetsParser {V : Type} (resize : V → Nat → Nat → V) (quiesce : V → V) (v : V)
    (cols rows : Nat) : V := quiesce (resize v cols rows)

/-- A wrong count of a terminal's columns or rows: `count`, one more, as if the screen had a
column or a row past its edge. The headline about a live terminal's shape rejects it in place of
the columns at a fresh terminal of 1000 columns, the most a terminal has, and in place of the rows
at one of 1000 rows. -/
@[expose]
def onePast {V : Type} (count : V → Nat) (v : V) : Nat := count v + 1

/-- Which of the cursor's coordinates a wrong reading of the cursor counts from 1. -/
inductive Axis where
  /-- The cursor's column. -/
  | column
  /-- The cursor's row. -/
  | row

/-- A wrong reading of the cursor: `cursorPos`, with the coordinate `axis` picks counted from 1, as
CUP's parameters count it, rather than from 0. The headline about a live terminal's shape rejects
each pick at a fresh terminal of one cell, whose cursor it reads past the screen's edge. -/
@[expose]
def fromOne {V : Type} (axis : Axis) (cursorPos : V → Nat × Nat) (v : V) : Nat × Nat :=
  match axis with
  | .column => ((cursorPos v).1 + 1, (cursorPos v).2)
  | .row => ((cursorPos v).1, (cursorPos v).2 + 1)

/-- A wrong bound on a history: no row, as if a terminal kept none. The headline about a live
terminal's shape rejects it at a terminal of one row after a line feed, which keeps the row the
screen lost. -/
@[expose]
def historyless : Nat := 0

end Terminal.Vt

namespace Terminal.Render

/-- A wrong rendering: ESC, whatever the terminal holds. The headlines that the screen's and the
history's text are plain text are shown to reject it. -/
@[expose]
def escape {V : Type} (_ : V) : Bytes := [0x1B]

/-- A wrong handback: the one linger wrote before it ended a hyperlink and reset reverse video,
the cursor's blinking, X10's mouse reports and highlight tracking, the mouse encodings but SGR's,
a synchronized update, the margins, the colours and the tab stops, whatever the terminal's width,
so that a program's setting of any of these outlasts it. -/
@[expose]
def earlier (_ : Nat) : Bytes :=
  ([.esc [] 0x5C, .csi true [1049] [] 0x6C, .csi false [4] [] 0x6C, .csi true [25] [] 0x68,
          .csi false [0] [0x20] 0x71, .csi true [2004] [] 0x6C, .csi true [1000] [] 0x6C,
          .csi true [1002] [] 0x6C, .csi true [1003] [] 0x6C, .csi true [1006] [] 0x6C,
          .csi true [1004] [] 0x6C, .csi true [1] [] 0x6C, .esc [] 0x3E, .csi true [6] [] 0x6C,
          .csi true [7] [] 0x68, .csi false [] [] 0x72, .esc [0x28] 0x42, .esc [0x29] 0x42,
          .control 0x0F, .csi false [999, 1] [] 0x48, .csi false [0] [] 0x6D, .title []] :
        List Write).flatMap
    Write.bytes

/-- A wrong handback: `handback`'s for each width, then DECSTR (`CSI ! p`), a soft reset it does
not state, whose resets vary by terminal. -/
@[expose]
def softReset (handback : Nat → Bytes) (width : Nat) : Bytes :=
  handback width ++ (Write.csi false [] [0x21] 0x70).bytes

/-- Which of the handback's or the repaint's lead's resets a wrong one leaves out or moves. -/
inductive Reset where
  /-- Bracketed paste off (`?2004l`). -/
  | paste
  /-- The main screen (`?1049l`). -/
  | mainScreen
  /-- The default pen (`SGR 0`). -/
  | pen
  /-- The empty title. -/
  | title
  /-- ST (`ESC \`), the end of a string a program left open. -/
  | stringEnd
  /-- The left and right margins off (`?69l`). -/
  | margins
  /-- The end of a hyperlink (`OSC 8 ; ; ST`). -/
  | link
  /-- The terminal's own palette (`OSC 104`). -/
  | palette
  /-- The terminal's own default foreground (`OSC 110`). -/
  | foreground
  /-- The terminal's own default background (`OSC 111`). -/
  | background
  /-- The terminal's own cursor colour (`OSC 112`). -/
  | cursorColour
  /-- The cursor steady (`?12l`). -/
  | steady
  /-- The cursor in the terminal's own shape, as Ghostty, kitty, VTE and tmux read it (`0 SP q`). -/
  | shape
  /-- The cursor in the terminal's own shape, as xterm reads it (`7 SP q`), which Ghostty, VTE and
  tmux ignore and kitty reads as 0. -/
  | ownShape
  /-- A tab stop every eight columns (DECST8C, `CSI ? 5 W`). -/
  | stops
  /-- The alternate screen (`?1049h`), which the handback visits to reset its tab stops. -/
  | alternateScreen
  /-- xterm's modifyOtherKeys back to the resource the person set (`CSI > 4 m`). -/
  | keysReset
  /-- Every entry of kitty's keyboard flags on the screen shown popped (`CSI < 99 u`). -/
  | keysPop

/-- The write that makes the reset `r`. -/
@[expose]
def Reset.write : Reset → Write
  | .paste => .csi true [2004] [] 0x6C
  | .mainScreen => .csi true [1049] [] 0x6C
  | .pen => .csi false [0] [] 0x6D
  | .title => .title []
  | .stringEnd => .esc [] 0x5C
  | .margins => .csi true [69] [] 0x6C
  | .link => .unlink
  | .palette => .colourReset 104
  | .foreground => .colourReset 110
  | .background => .colourReset 111
  | .cursorColour => .colourReset 112
  | .steady => .csi true [12] [] 0x6C
  | .shape => .csi false [0] [0x20] 0x71
  | .ownShape => .csi false [7] [0x20] 0x71
  | .stops => .csi true [5] [] 0x57
  | .alternateScreen => .csi true [1049] [] 0x68
  | .keysReset => Keys.reset
  | .keysPop => Keys.pop

/-- The writes `ws` without the write of the reset `r` (`Reset.write`). -/
@[expose]
def Reset.without (r : Reset) (ws : List Write) : List Write :=
  ws.filter fun w => w.bytes != r.write.bytes

/-- The writes `ws` without the first write of the reset `r`, the later ones kept. -/
@[expose]
def Reset.withoutFirst (r : Reset) (ws : List Write) : List Write :=
  ws.eraseP fun w => w.bytes == r.write.bytes

/-- The writes `ws` without the last write of the reset `r`, the earlier ones kept. -/
@[expose]
def Reset.withoutLast (r : Reset) (ws : List Write) : List Write :=
  (ws.reverse.eraseP fun w => w.bytes == r.write.bytes).reverse

/-- The writes `ws` with the write of the reset `a` taken from where it stands and written right
before each write of the reset `b`. -/
@[expose]
def Reset.before (a b : Reset) (ws : List Write) : List Write :=
  ws.flatMap fun w =>
    if w.bytes = a.write.bytes then [] else if w.bytes = b.write.bytes then [a.write, w] else [w]

/-- A wrong handback: the handback's writes for each width without the write of the reset `r`, so
that what that write resets outlasts the handback. The headline that the handback leaves the
terminal at its defaults rejects each pick at a terminal of two rows on which a program set what
the pick leaves: bracketed paste on, the alternate screen, a bold pen, a title and a steady bar for
a cursor; the headline that the handback writes the writes it states rejects the margins' reset,
each colour's and the visit to the alternate screen; and the headline that the handback leaves the
keys legacy on both screens rejects modifyOtherKeys's reset. -/
@[expose]
def leaveWithout (r : Reset) (width : Nat) : Bytes :=
  (r.without (handback width)).flatMap Write.bytes

/-- A wrong handback: the handback's writes for each width with the write of the reset `a` right
before that of `b`: the end of a hyperlink before `?1049l`, after which tmux 3.8 gives back at
`?1049l` the hyperlink it saved at `?1049h`, or the terminal's own shape before `?12l`, which tmux,
VTE and kitty then hold steady. The headline that the handback writes the writes it states rejects
both. -/
@[expose]
def leaveMoved (a b : Reset) (width : Nat) : Bytes :=
  (Reset.before a b (handback width)).flatMap Write.bytes

/-- A wrong handback: the handback's writes for each width without its first DECST8C, the one on
the alternate screen it visits, so that kitty, which keeps each screen's tab stops apart and
resets only the shown screen's, keeps the stops a program set on its alternate screen. The
headline that the handback writes the writes it states rejects it. -/
@[expose]
def stopsLate (width : Nat) : Bytes :=
  (Reset.stops.withoutFirst (handback width)).flatMap Write.bytes

/-- A wrong handback: the handback's writes for each width without its first `CSI < 99 u`, the one
on the alternate screen it visits, so that kitty, which keeps each screen's keyboard flags apart and
pops only the shown screen's, keeps the flags a program pushed on its alternate screen. The
headline that the handback leaves the keys legacy on both screens rejects it. -/
@[expose]
def altFlagsKept (width : Nat) : Bytes :=
  (Reset.keysPop.withoutFirst (handback width)).flatMap Write.bytes

/-- A wrong handback: the handback's writes for each width without its last `CSI < 99 u`, the one
on the main screen, so that kitty keeps the flags a program pushed there. The headline that the
handback leaves the keys legacy on both screens rejects it. -/
@[expose]
def mainFlagsKept (width : Nat) : Bytes :=
  (Reset.keysPop.withoutLast (handback width)).flatMap Write.bytes

/-- A wrong handback: the one for a terminal whose width linger has not read, DECST8C alone for its
tab stops, whatever the terminal's width, so that a terminal that ignores DECST8C, as tmux 3.8 and
linger's terminal do, keeps the stops a program set. The headline that the handback leaves the
terminal at its defaults rejects it at a terminal of ten columns with stops at its fourth and ninth
columns. -/
@[expose]
def widthless (_ : Nat) : Bytes := (handback 0).flatMap Write.bytes

/-- A wrong lead for a repaint: `Render.lead` without the write of the reset `r`. -/
@[expose]
def leadWithout (r : Reset) : List Write := r.without lead

/-- A wrong lead for a repaint: `Render.lead` with the write of the reset `a` right before that of
`b`. -/
@[expose]
def leadMoved (a b : Reset) : List Write := Reset.before a b lead

/-- The bytes `chunk`, with the lead of a repaint (`Render.lead`) they begin with, if they do,
written as the writes `wrong`. -/
@[expose]
def relead (wrong : List Write) (chunk : Bytes) : Bytes :=
  if (lead.flatMap Write.bytes).isPrefixOf chunk then
    wrong.flatMap Write.bytes ++ chunk.drop (lead.flatMap Write.bytes).length
  else chunk

/-- The switch to the alternate screen that a repaint of a session there writes, then the pop of
kitty's keyboard flags on that screen. -/
@[expose]
def switchPop : Bytes := (Write.csi true [1049] [] 0x68).bytes ++ Keys.pop.bytes

/-- The bytes `bytes`, `skip` of them dropped first, with each switch to the alternate screen that
the pop of its keyboard flags follows (`switchPop`) written without the pop. -/
@[expose]
def unpoppedFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => unpoppedFrom skip rest
  | 0, b :: rest =>
    if switchPop.isPrefixOf (b :: rest) then
      (Write.csi true [1049] [] 0x68).bytes ++ unpoppedFrom (switchPop.length - 1) rest
    else b :: unpoppedFrom 0 rest

/-- The bytes `bytes` with each switch to the alternate screen written without the pop of kitty's
keyboard flags that follows it (`switchPop`). -/
@[expose]
def unpopped (bytes : Bytes) : Bytes := unpoppedFrom 0 bytes

/-- The clean slate a repaint writes after its prologue: CUP to the last row and column, ED 1,
Erase in Display above the cursor, and CUP home. -/
@[expose]
def slate : Bytes := Vt.Ref.csi [9999, 9999] 0x48 ++ Vt.Ref.csi [1] 0x4A ++ Vt.Ref.csi [] 0x48

/-- The bytes `bytes`, `skip` of them dropped first, with each clean slate (`slate`) written as
ED 2, Erase in Display of the whole display (`CSI 2 J`). -/
@[expose]
def wholeFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => wholeFrom skip rest
  | 0, b :: rest =>
    if slate.isPrefixOf (b :: rest) then Vt.Ref.csi [2] 0x4A ++ wholeFrom (slate.length - 1) rest
    else b :: wholeFrom 0 rest

/-- The bytes `bytes` with each clean slate written as ED 2 (`wholeFrom`), as a repaint that
cleared the client's screen with ED 2 sent them. -/
@[expose]
def wholeErased (bytes : Bytes) : Bytes := wholeFrom 0 bytes

/-- The end of a repaint's history: the CRLF that scrolls its last row off the screen, then the
reset of insert mode (`CSI 4 l`) that follows it. -/
@[expose]
def historyEnd : Bytes := [0x0D, 0x0A] ++ Vt.Ref.csi [4] 0x6C

/-- The bytes `bytes` with ED 2, Erase in Display of the whole display (`CSI 2 J`), after the CRLF
of each end of a repaint's history (`historyEnd`); `cr` is whether the byte before was a CR. -/
@[expose]
def clearedFrom : Bool → Bytes → Bytes
  | _, [] => []
  | cr, b :: rest =>
    if cr = true ∧ b = 0x0A ∧ (Vt.Ref.csi [4] 0x6C).isPrefixOf rest = true then
      b :: (Vt.Ref.csi [2] 0x4A ++ clearedFrom false rest)
    else b :: clearedFrom (b == 0x0D) rest

/-- The bytes `bytes` with ED 2 after each end of a repaint's history (`clearedFrom`), as a repaint
that cleared the client's screen after its history would send them. -/
@[expose]
def historyCleared (bytes : Bytes) : Bytes := clearedFrom false bytes

/-- ED 3, Erase in Display of the history (`CSI 3 J`), which a repaint of a session with history
writes before its history's rows. -/
@[expose]
def historyErase : Bytes := Vt.Ref.csi [3] 0x4A

/-- The bytes `bytes`, `skip` of them dropped first, with each ED 3 (`historyErase`) written on the
alternate screen: after `CSI ? 1049 h` and before `CSI ? 1049 l`. -/
@[expose]
def altFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => altFrom skip rest
  | 0, b :: rest =>
    if historyErase.isPrefixOf (b :: rest) then
      (Write.csi true [1049] [] 0x68).bytes ++ historyErase ++
        (Write.csi true [1049] [] 0x6C).bytes ++
        altFrom (historyErase.length - 1) rest
    else b :: altFrom 0 rest

/-- The bytes `bytes` with each ED 3 written on the alternate screen (`altFrom`), as a repaint that
erased the client's history with its alternate screen shown would send them. -/
@[expose]
def altErased (bytes : Bytes) : Bytes := altFrom 0 bytes

/-- The bytes `bytes`, `skip` of them dropped first, with each ED 3 (`historyErase`) written
twice. -/
@[expose]
def twiceFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => twiceFrom skip rest
  | 0, b :: rest =>
    if historyErase.isPrefixOf (b :: rest) then
      historyErase ++ historyErase ++ twiceFrom (historyErase.length - 1) rest
    else b :: twiceFrom 0 rest

/-- The bytes `bytes` with each ED 3 written twice (`twiceFrom`), as a repaint that erased the
client's history twice would send them. -/
@[expose]
def erasedTwice (bytes : Bytes) : Bytes := twiceFrom 0 bytes

/-- The bytes `bytes`, `skip` of them dropped first, without each ED 3 (`historyErase`). -/
@[expose]
def unerasedFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => unerasedFrom skip rest
  | 0, b :: rest =>
    if historyErase.isPrefixOf (b :: rest) then unerasedFrom (historyErase.length - 1) rest
    else b :: unerasedFrom 0 rest

/-- The bytes `bytes` without each ED 3 (`unerasedFrom`), as a repaint that wrote its history over
the client's without erasing it would send them. -/
@[expose]
def unerased (bytes : Bytes) : Bytes := unerasedFrom 0 bytes

/-- The bytes `bytes` up to the first end of a repaint's history (`historyEnd`), with the CRLF
that end begins with: what a repaint writes of its history after its ED 3, the rows and the CRLFs
that scroll them off the screen. -/
@[expose]
def historyBody : Bytes → Bytes
  | [] => []
  | b :: rest => if historyEnd.isPrefixOf (b :: rest) then [0x0D, 0x0A] else b :: historyBody rest

/-- The bytes `bytes`, `skip` of them dropped first, with the history after each ED 3
(`historyBody`) written twice. -/
@[expose]
def doubledFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => doubledFrom skip rest
  | 0, b :: rest =>
    if historyErase.isPrefixOf (b :: rest) then
      historyErase ++ historyBody (rest.drop (historyErase.length - 1)) ++
        doubledFrom (historyErase.length - 1) rest
    else b :: doubledFrom 0 rest

/-- The bytes `bytes` with the history after each ED 3 written twice (`doubledFrom`), as a repaint
that sent its history's rows twice after one ED 3 would send them. -/
@[expose]
def historyDoubled (bytes : Bytes) : Bytes := doubledFrom 0 bytes

/-- The bytes `bytes`, `skip` of them dropped first, with each ED 3 (`historyErase`) and the
history after it (`historyBody`) written once before themselves. -/
@[expose]
def rewrittenFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => rewrittenFrom skip rest
  | 0, b :: rest =>
    if historyErase.isPrefixOf (b :: rest) then
      historyErase ++ historyBody (rest.drop (historyErase.length - 1)) ++ historyErase ++
        rewrittenFrom (historyErase.length - 1) rest
    else b :: rewrittenFrom 0 rest

/-- The bytes `bytes` with each ED 3 and the history after it written twice (`rewrittenFrom`), as a
repaint that sent its ED 3 and its history a second time would send them. -/
@[expose]
def historyRewritten (bytes : Bytes) : Bytes := rewrittenFrom 0 bytes

/-- The bytes `bytes`, `skip` of them dropped first, with a line feed written before each ED 3
(`historyErase`). -/
@[expose]
def scrolledFrom : Nat → Bytes → Bytes
  | _, [] => []
  | skip + 1, _ :: rest => scrolledFrom skip rest
  | 0, b :: rest =>
    if historyErase.isPrefixOf (b :: rest) then
      [0x0A] ++ historyErase ++ scrolledFrom (historyErase.length - 1) rest
    else b :: scrolledFrom 0 rest

/-- The bytes `bytes` with a line feed before each ED 3 (`scrolledFrom`), as a repaint that
scrolled the client's screen before it erased the client's history would send them. -/
@[expose]
def scrolledFirst (bytes : Bytes) : Bytes := scrolledFrom 0 bytes

/-- A wrong handback: the handback, which begins with ST, wherever what the client was shown left
its terminal, so that a string the session's program had begun ends there and applies: the title
of an OSC 2 cut short shows until the handback's own empty title. -/
@[expose]
def stFirst : Bool → Nat → Bytes := fun _ width => (handback width).flatMap Write.bytes

/-- A wrong handback: the handback with ED 2, Erase in Display of the whole display (`CSI 2 J`),
before it and after the CAN that ends what the client was inside, as a handback that cleared the
client's screen would write it. The headline that the handback keeps the client's history rejects
it on a client that moves its screen into its history at ED 2, as VTE does (`Vt.vteKeeps`). -/
@[expose]
def leaveCleared : Bool → Nat → Bytes := fun atBoundary width =>
  (if atBoundary then [] else [0x18]) ++ Vt.Ref.csi [2] 0x4A ++ (handback width).flatMap Write.bytes

/-- `CHA`, cursor character absolute, to column `n`, counted from 1, as the characters it decodes
to. -/
@[expose]
def cha (n : Nat) : List Char := (Vt.Ref.csi [n] 0x47).map fun b => Char.ofNat b.toNat

/-- The characters `chars` with each wide glyph's marks between two CHAs, as linger's row painter
once wrote them: a run of marks that follows a wide glyph read in text at column `wide` of its
row, counted from 0, comes after `CHA` to the glyph's second column and before `CHA` to the column
after the glyph. `r` is where the terminal's reading stands (`Reading`), `col` the column the next
character takes, which a carriage return sets back to 0, and `inMarks` whether a mark of the glyph
was read. -/
@[expose]
def chaMarks : Reading → Nat → Option Nat → Bool → List Char → List Char
  | _, _, some x, true, [] => cha (x + 3)
  | _, _, _, _, [] => []
  | .text j, col, wide, inMarks, c :: cs =>
    if Vt.Ref.width c = 0 ∧ Printable c then
      match wide with
      | some x =>
        (if inMarks then [c] else cha (x + 2) ++ [c]) ++ chaMarks (.text j) col wide true cs
      | none => c :: chaMarks (.text j) col none false cs
    else
      (match wide with
        | some x => if inMarks then cha (x + 3) else []
        | none => []) ++
        c ::
          chaMarks (((Reading.text j).read c).getD (.text false))
            (if c.toNat = 0x0D then 0 else col + if Printable c then Vt.Ref.width c else 0)
            (if Printable c ∧ Vt.Ref.width c = 2 then some col else none) false cs
  | r, col, _, _, c :: cs => c :: chaMarks ((r.read c).getD (.text false)) col none false cs

/-- `bytes` with each wide glyph's marks between two CHAs (`chaMarks`), read and written back as
UTF-8. -/
@[expose]
def chaRespell (bytes : Bytes) : Bytes :=
  (chaMarks (.text false) 0 none false (Vt.Ref.decode bytes)).flatMap String.utf8EncodeChar

/-- A wrong row painter: `paint`'s bytes, each wide glyph's marks between two CHAs (`chaRespell`),
as linger's row painter once wrote them, and `paint`'s pen. tmux 3.8 joins no mark written so: it
shows か for が and splits 한 into its jamo. The headlines that a row's paint and a repaint join
every mark to its glyph are shown to reject it. -/
@[expose]
def chaPair (paint : Vt.Row → Vt.Pen → Bytes × Vt.Pen) (row : Vt.Row) (pen : Vt.Pen) :
    Bytes × Vt.Pen := (chaRespell (paint row pen).1, (paint row pen).2)

end Terminal.Render

namespace Terminal.Title

/-- A wrong title: ESC passes, so that `ESC \` ends the title and what follows is a sequence of its
own. -/
@[expose]
def passesEscape (title : String) : Render.Bytes :=
  (Render.Write.title
      ((title.toList.take cap).map fun c => if c = '\x1b' then c else Render.scrub c)).bytes

/-- A wrong title: BEL passes, so that it ends the title and what follows shows as text. -/
@[expose]
def passesBell (title : String) : Render.Bytes :=
  (Render.Write.title
      ((title.toList.take cap).map fun c => if c = '\x07' then c else Render.scrub c)).bytes

/-- A wrong title: the C1 controls pass, which a terminal may execute, so that U+009C, ST, ends the
title and U+009B, CSI, or U+009D, OSC, begins a sequence of its own. -/
@[expose]
def passesC1 (title : String) : Render.Bytes :=
  (Render.Write.title
      ((title.toList.take cap).map fun c =>
        if 0x80 ≤ c.toNat ∧ c.toNat < 0xA0 then c else Render.scrub c)).bytes

/-- A wrong title: its first `cap` characters, each scrubbed, cut at a character rather than
between glyphs, as linger wrote a title through step 563, so that the first half of a flag or a
character without its VS16 may end it. -/
@[expose]
def splits (title : String) : Render.Bytes :=
  (Render.Write.title ((title.toList.take cap).map Render.scrub)).bytes

/-- A wrong title update: the title whatever the output before it, so that it may land inside a
sequence the terminal has begun. -/
@[expose]
def eager {V : Type} (_ : V) (title : String) : Render.Bytes :=
  (Render.Write.title (shown title)).bytes

end Terminal.Title

namespace Terminal.Replay

/-- A wrong step: a byte, whatever the budget, and the same plan again. The headline that each
step of a repaint fits its budget is shown to reject it. -/
@[expose]
def overrun {P : Type} (_ : Nat) (p : P) : Option (Render.Bytes × P) := some ([0], p)

/-- A wrong step: `next`, but the last chunk of a repaint ends with `extra` too when the budget
holds both, as a repaint that wrote `extra` after its update would. With `extra` an XTSAVE
(`Vt.Ref.Seq.save`), it is a repaint that saves the modes it restores in its receiver, so that a
later XTRESTORE there restores what the terminal showed as the repaint came, not what the receiver
saved: the headline that a repaint leaves what its receiver saved as it was is shown to reject
it. -/
@[expose]
def trailed {P : Type} (extra : Render.Bytes) (next : Nat → P → Option (Render.Bytes × P))
    (budget : Nat) (p : P) : Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (next budget r.2).isNone = true ∧ r.1.length + extra.length ≤ budget then r.1 ++ extra
      else r.1,
      r.2)

/-- A wrong start: the plan `start` makes, past its first step of `Render.syncBegin`'s width, which
for a plan that sends the opening bracket first is the repaint without it. The headline that a
repaint is one synchronized update is shown to reject it. -/
@[expose]
def unbracketed {V P : Type} (start : V → P) (next : Nat → P → Option (Render.Bytes × P)) (v : V) :
    P := match next Render.syncBegin.length (start v) with
  | some (_, q) => q
  | none => start v

/-- A wrong step: `next`, each chunk with each wide glyph's marks between two CHAs
(`Render.chaRespell`) when the chunk so written fits the budget, as a repaint whose rows
`Render.chaPair` paints would send them. The headline that a repaint joins every mark to its glyph
is shown to reject it. -/
@[expose]
def chaPaired {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.chaRespell r.1).length ≤ budget then Render.chaRespell r.1 else r.1, r.2)

/-- A wrong step: `next`, with a chunk that begins with the lead of a repaint (`Render.lead`)
written with the writes `wrong` in its place (`Render.relead`), when the chunk so written fits the
budget. The headline that a repaint leads with `Render.lead` is shown to reject a lead without each
of its writes (`Render.leadWithout`) and one with the end of a hyperlink before `?1049l`
(`Render.leadMoved`), and the headline that a repaint leaves the keys legacy on the screen the
session shows a lead without modifyOtherKeys's reset or without the pop of kitty's keyboard
flags. -/
@[expose]
def releading {P : Type} (wrong : List Render.Write) (next : Nat → P → Option (Render.Bytes × P))
    (budget : Nat) (p : P) : Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.relead wrong r.1).length ≤ budget then Render.relead wrong r.1 else r.1, r.2)

/-- A wrong step: `next`, with each switch to the alternate screen in a chunk written without the
pop of kitty's keyboard flags that follows it (`Render.unpopped`), when the chunk so written fits
the budget, so that a repaint of a session on its alternate screen keeps the flags a program
pushed there. The headline that a repaint leaves the keys legacy on the screen the session shows
rejects it. -/
@[expose]
def unpopping {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.unpopped r.1).length ≤ budget then Render.unpopped r.1 else r.1, r.2)

/-- A wrong step: `next`, with each clean slate in a chunk written as ED 2 (`Render.wholeErased`),
when the chunk so written fits the budget, as a repaint that cleared the client's screen with ED 2
would send it. The headline that a repaint of a session with no history keeps the client's
history rejects it on a client that moves its screen into its history at ED 2, as VTE does
(`Vt.vteKeeps`). -/
@[expose]
def erasingWhole {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.wholeErased r.1).length ≤ budget then Render.wholeErased r.1 else r.1, r.2)

/-- A wrong step: `next`, with ED 2 after the history in a chunk (`Render.historyCleared`), when
the chunk so written fits the budget, as a repaint that cleared the client's screen after its
history would send it. linger's terminal moves nothing into its history at ED 2, so its history
ends as without it; the headline that a repaint of a session with history leaves the client
exactly that history rejects it on a client that moves its screen into its history at ED 2, as VTE
does (`Vt.vteKeeps`). -/
@[expose]
def clearingHistory {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.historyCleared r.1).length ≤ budget then Render.historyCleared r.1 else r.1, r.2)

/-- A wrong step: `next`, with each ED 3 in a chunk written on the alternate screen
(`Render.altErased`), when the chunk so written fits the budget. linger's terminal erases its
history at ED 3 on either screen, so its history ends as without the visit; the headline that a
repaint of a session with history leaves the client exactly that history rejects it, as it erases
the history with the alternate screen shown, where Ghostty and kitty erase none. -/
@[expose]
def erasingOnAlt {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.altErased r.1).length ≤ budget then Render.altErased r.1 else r.1, r.2)

/-- A wrong step: `next`, with each ED 3 in a chunk written twice (`Render.erasedTwice`), when the
chunk so written fits the budget. The second ED 3 finds the history the first left empty, so
linger's terminal ends with the history it would without it; the headline that a repaint of a
session with history erases the client's history once rejects it. -/
@[expose]
def erasingTwice {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.erasedTwice r.1).length ≤ budget then Render.erasedTwice r.1 else r.1, r.2)

/-- A wrong step: `next`, with each chunk without its ED 3 (`Render.unerased`), when the chunk so
written fits the budget. A client with no history of its own ends with the session's; the headline
that a repaint of a session with history erases the client's history once rejects it. -/
@[expose]
def unerasing {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.unerased r.1).length ≤ budget then Render.unerased r.1 else r.1, r.2)

/-- A wrong step: `next`, with the history after each ED 3 in a chunk written twice
(`Render.historyDoubled`), when the chunk so written fits the budget. At the history's cap the
second copy pushes the first out, so a client ends with the session's history; the headline that
a repaint of a session with history pushes each of its rows once rejects it. -/
@[expose]
def doublingHistory {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.historyDoubled r.1).length ≤ budget then Render.historyDoubled r.1 else r.1, r.2)

/-- A wrong step: `next`, with each ED 3 in a chunk and the history after it written twice
(`Render.historyRewritten`), when the chunk so written fits the budget. The second ED 3 erases the
first copy, so a client ends with the session's history; the headline that a repaint of a session
with history erases the client's history once and pushes each of its rows once rejects it. -/
@[expose]
def rewritingHistory {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat)
    (p : P) : Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.historyRewritten r.1).length ≤ budget then Render.historyRewritten r.1 else r.1,
      r.2)

/-- A wrong step: `next`, with a line feed before each ED 3 in a chunk (`Render.scrolledFirst`),
when the chunk so written fits the budget. With the cursor on the screen's bottom row the line feed
pushes a row into the client's history, which the ED 3 then erases, so a client ends with the
session's history and one push too many; the headline that a repaint of a session with history
pushes each of its rows once rejects it. -/
@[expose]
def scrollingFirst {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) (p : P) :
    Option (Render.Bytes × P) :=
  (next budget p).map fun r =>
    (if (Render.scrolledFirst r.1).length ≤ budget then Render.scrolledFirst r.1 else r.1, r.2)

end Terminal.Replay

namespace Terminal.Stream

/-- A wrong emulator that takes OSC 1, the icon name, for the title. -/
@[expose]
def iconAsTitle {V : Type} (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) : V :=
  feed v (if bytes.take 3 = [0x1B, 0x5D, 0x31] then [0x1B, 0x5D, 0x32] ++ bytes.drop 3 else bytes)

/-- A wrong mediator that hears a BEL ending a string as a bell. -/
@[expose]
def endingRings {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with asks := (feed v s bytes).asks || bytes.contains 0x07 }

/-- A wrong mediator that hears ConEmu's progress report, OSC `9;4`, as a notification. -/
@[expose]
def progressAsks {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    asks := (feed v s bytes).asks || bytes.take 5 == [0x1B, 0x5D, 0x39, 0x3B, 0x34] }

/-- A wrong mediator that leaves its terminal unfed: it hears output as `feed` does, but its terminal
stays as it was. -/
@[expose]
def unfed {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with vt := v }

/-- A wrong mediator that drops a notification's text: it hears that a notification asks for
someone, as `feed` does, but keeps none of what it says. -/
@[expose]
def noticeless {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with notice := none }

/-- A wrong mediator that releases nothing: its clients see no output. -/
@[expose]
def silent {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := [] }

/-- A wrong mediator that answers nothing: a program that asks its terminal hears no reply. -/
@[expose]
def mute {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with replies := [] }

/-- A wrong mediator that drops the shell's marks. -/
@[expose]
def unmarked {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with marks := [] }

/-- A wrong mediator that drops the clipboard writes its program asked for. -/
@[expose]
def clipless {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with clips := [] }

/-- A wrong mediator that tells nothing of a clipboard write too long to hold, as if its program
never asked for it. -/
@[expose]
def unheldUntold {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with clips := (feed v s bytes).clips.filter (·.isSome) }

/-- A wrong mediator that forgets, at the end of each chunk, a request the chunk leaves
unfinished: its scanner stays where it was. -/
@[expose]
def unscanned {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with scan := s }

/-- A wrong mediator that never tells that output added rows to the history. -/
@[expose]
def lineless {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with lines := false }

/-- A wrong mediator that tells that output added rows to the history exactly when the history
grew longer, which misses the rows a full history takes as it drops its oldest. -/
@[expose]
def counted {V : Type} (scrollback : V → List Vt.Row)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    lines := decide ((scrollback v).length < (scrollback (feed v s bytes).vt).length) }

/-- A wrong mediator that hears a change of the window title as a declaration of work, as a
spinner a program draws in its title would be read. -/
@[expose]
def titleProgress {V : Type} (title : V → String)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    progress :=
      if title (feed v s bytes).vt = title v then (feed v s bytes).progress
      else some (some .indeterminate) }

/-- A wrong mediator that releases output ending in REP as it came, so that a client repeats the
character its own terminal holds, which need not be the one the emulator repeats. -/
@[expose]
def unrepeated {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible := if bytes.getLast? = some 0x62 then bytes else (feed v s bytes).visible }

/-- A wrong mediator that shows clients the output `seq` as `out`, and any other as `feed` shows
it: a REP as its character, written as many times as the terminal repeats it, or as its character
then a REP of one fewer, however many rows the terminal's REP takes. -/
@[expose]
def showsAs {V : Type} (seq out : Render.Bytes)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := if bytes = seq then out else (feed v s bytes).visible }

/-- A wrong mediator that reads the output `seq` as `alt`. -/
@[expose]
def readsAs {V : Type} (seq alt : Render.Bytes)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  if bytes = seq then feed v s alt else feed v s bytes

/-- A wrong mediator that answers the output `ask` with `reply`, and any other as `feed` answers
it. -/
@[expose]
def answersAs {V : Type} (ask reply : Render.Bytes)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with replies := if bytes = ask then reply else (feed v s bytes).replies }

/-- A wrong mediator that releases output that begins with `pre` and ends with `final` as it came:
DECRQM (`CSI ? Ps $ p`) that the terminal answers, XTRESTORE (`CSI ? Pm r`), which would restore
in a client what it saved itself, or an encoding's reset, which a client may read as a reset of
the one it has, among them. -/
@[expose]
def asWritten {V : Type} (pre : Render.Bytes) (final : UInt8)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible :=
      if bytes.take pre.length = pre ∧ bytes.getLast? = some final then bytes
      else (feed v s bytes).visible }

/-- A wrong mediator that releases CAN alone where it cancels: clients never see the bytes it
held. -/
@[expose]
def cancelsAlone {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := if bytes = [0x18] then [0x18] else (feed v s bytes).visible }

/-- A wrong mediator that passes SUB on as it came, which a client may draw otherwise than as the
`␦` the terminal draws for it. -/
@[expose]
def subPassed {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := if bytes = [0x1A] then [0x1A] else (feed v s bytes).visible }

/-- A wrong mediator that releases no CAN: where an escape abandons a string, a client in the
string stays in it, which the terminal left. -/
@[expose]
def escapeUncancelled {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V)
    (v : V) (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := (feed v s bytes).visible.filter (· != 0x18) }

/-- A wrong mediator that shows clients a CAN where an escape abandons an OSC it held whole
(`Mediation.Scan.oscHeld`), of which they were shown nothing: their terminal, in ground, meets a
CAN with nothing to cancel. -/
@[expose]
def heldCancelled {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  match s with
  | .oscHeld _ _ _ true => { feed v s bytes with visible := 0x18 :: (feed v s bytes).visible }
  | _ => feed v s bytes

/-- A wrong mediator that shows clients a CAN where an escape abandons a string it withholds and
showed them nothing of (`Mediation.Scan.strDrop`, `Mediation.Scan.oscDrop`, not `cancels`): their
terminal, in ground, meets a CAN with nothing to cancel. -/
@[expose]
def withheldCancelled {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V)
    (v : V) (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  match s with
  | .strDrop _ true false _ | .oscDrop true false =>
    { feed v s bytes with visible := 0x18 :: (feed v s bytes).visible }
  | _ => feed v s bytes

/-- A wrong mediator that shows clients an OSC longer than `Mediation.oscCap` as it comes, as an
older linger streamed one: a client then holds part of it, and its terminal stays inside it should
the rest never come. -/
@[expose]
def streamsLong {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible :=
      if bytes.take 2 = [0x1B, 0x5D] ∧ Mediation.oscCap < bytes.length then bytes
      else (feed v s bytes).visible }

/-- A wrong mediator that releases output holding a byte from A0 to FE as it came, which within a
sequence a client that does not fold it (`Vt.fold`) reads otherwise than the terminal does. -/
@[expose]
def unfolded {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible :=
      if bytes.any (fun b => 0xA0 ≤ b && b < 0xFF) then bytes else (feed v s bytes).visible }

/-- A wrong mediator that releases all output as it came, so that a client acts on a sequence
the terminal ignores, or reads one otherwise than the terminal does. -/
@[expose]
def transparent {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := bytes }

/-- A wrong mediator that shows clients nothing of a control sequence longer than the scanner holds
of one, `Mediation.csiCap` bytes with its `ESC [` but not its final byte, as a scanner that drops
the rest of such a sequence does: a client misses what the terminal reads in it. -/
@[expose]
def capped {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible :=
      if bytes.take 2 = [0x1B, 0x5B] ∧ Mediation.csiCap + 1 < bytes.length then []
      else (feed v s bytes).visible }

/-- A wrong mediator that shows clients a control sequence longer than the scanner holds of one,
`Mediation.csiCap` bytes with its `ESC [` but not its final byte, as the terminal reads it, written
short (`Csi.spelling`), whatever that reading is: padding then gets past it a sequence the
terminal withholds, a setting of xterm's key modifiers (`CSI > 4 ; 2 m`) among them. -/
@[expose]
def respelled {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible :=
      if bytes.take 2 = [0x1B, 0x5B] ∧ Mediation.csiCap + 1 < bytes.length then
        [0x1B, 0x5B] ++ (Csi.read (bytes.drop 2).dropLast).spelling ++ bytes.getLast?.toList
      else (feed v s bytes).visible }

/-- A wrong mediator that releases nothing of output that begins with `pre`, so that a client
misses what a sequence it should be shown sets. -/
@[expose]
def withholds {V : Type} (pre : Render.Bytes)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    visible := if bytes.take pre.length = pre then [] else (feed v s bytes).visible }

/-- A wrong mediator that releases output that is `seq` as it came, so that a client reads a
sequence linger withholds. -/
@[expose]
def releases {V : Type} (seq : Render.Bytes)
    (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V) (s : Mediation.Scan)
    (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with visible := if bytes = seq then bytes else (feed v s bytes).visible }

/-- A wrong mediator whose scanner holds an OSC of more than `Mediation.oscCap` bytes in the state
that holds one within it (`Mediation.Scan.osc`), as a scanner that held every byte of a sequence
until its end, whatever its length, would: what a session keeps of the output then grows with it. -/
@[expose]
def hoarding {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    scan :=
      if bytes.take 2 = [0x1B, 0x5D] ∧ Mediation.oscCap < bytes.length then .osc bytes.reverse false
      else (feed v s bytes).scan }

/-- A wrong mediator whose scanner, where it holds a C1 byte, holds it within another, as a scanner
that held a C1 byte after a C1 byte, where it drops the sequence, would: its state then nests as
deep as C1 bytes come. -/
@[expose]
def nested {V : Type} (feed : V → Mediation.Scan → Render.Bytes → Mediation.Result V) (v : V)
    (s : Mediation.Scan) (bytes : Render.Bytes) : Mediation.Result V :=
  { feed v s bytes with
    scan :=
      match (feed v s bytes).scan with
      | .c1 inner => .c1 (.c1 inner)
      | t => t }

end Terminal.Stream
