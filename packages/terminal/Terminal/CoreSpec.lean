module

public import Terminal.CoreSpec.Width

public section

/-! # What terminal headlines are stated in

The values a terminal shows (colours, pens, cells, rows, modes and the screen settings a
repaint keeps), the bytes it is fed and the brackets of a synchronized update, the sequences
linger itself writes to the terminal it runs on, its titles and its handback, the rows a history
keeps and the output that may ask to erase it, output that acts on nothing yet, the marks a shell
sends around its prompt and its commands, and predicates over the emulator's operations, which
they take as parameters;
the wrong parts the kills put in place of the toolkit's are in `Terminal.CoreSpec.Wrong`.
Bodies are exposed: each definition here is its own specification.

`Live` is the least set of states containing a fresh emulator and closed under what a live
session does to one: feed pty bytes, resize on attach, forget partial parser state (what a
checkpoint save and load does) and come off disk through the decoder's door. Headline theorems
about repainting and checkpoints assume it of the terminals involved. Every state a program
can hold satisfies it: a fresh screen and the decoder are the only doors, and the session
transformers the only ways forward (`packages/terminal/Terminal/CoreCode/Vt.lean` lists them). It does not say a
scrollback row is the screen's width: a resize leaves the scrollback at its old width.

`Shows` and `Restores` say what a repaint leaves its receiver holding, through the emulator's
accessors and its feed, so no definition here names how the emulator stores a state. `Shows`
compares the screens two terminals show. `Restores` says what any receiver holds, what one as
tall as the terminal holds, and what a live receiver of a live terminal's size holds: the screen,
and, between control sequences, that no later output tells the two apart, which reaches what
the emulator reads and no accessor shows, such as a tab stop or the cursor DECSC saved.

`Replay.Emits` is the output of streaming a repaint plan one bounded step at a time. -/

namespace Terminal.Vt

/-- A cell colour: the terminal default, a 256-colour palette index, or 24-bit RGB. -/
inductive Color where
  /-- The receiving terminal's own default. -/
  | default
  /-- An entry of the 256-colour palette. -/
  | idx (i : UInt8)
  /-- A 24-bit colour, by red, green and blue. -/
  | rgb (r g b : UInt8)
  deriving Repr, DecidableEq, Inhabited

/-- The SGR state written into new cells: colours and text attributes. -/
structure Pen where
  /-- Foreground colour. -/
  fg : Color := .default
  /-- Background colour, which erased cells keep. -/
  bg : Color := .default
  /-- Bold (SGR 1). -/
  bold : Bool := false
  /-- Faint (SGR 2). -/
  dim : Bool := false
  /-- Italic (SGR 3). -/
  italic : Bool := false
  /-- Underlined (SGR 4). -/
  underline : Bool := false
  /-- Blinking (SGR 5 or 6). -/
  blink : Bool := false
  /-- Reverse video (SGR 7). -/
  reverse : Bool := false
  /-- Struck through (SGR 9). -/
  strike : Bool := false
  /-- Concealed (SGR 8). -/
  conceal : Bool := false
  /-- Doubly underlined (SGR 21, or `4:2`). -/
  doubleUnderline : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- One grid cell. The decoder does not check scrollback rows, so a cell loaded into
scrollback can hold values the emulator never writes. -/
structure Cell where
  /-- The character drawn; a blank in a shadow cell. -/
  base : Char := ' '
  /-- Combining characters drawn with `base`, usually none; printing attaches at most eight. -/
  marks : List Char := []
  /-- Display columns: 1, or 2 for the leading cell of a wide character and 0 for the shadow
  cell to its right. -/
  width : Nat := 1
  /-- The colours and attributes the cell is drawn with. -/
  pen : Pen := {}
  deriving Repr, DecidableEq, Inhabited

/-- One screen row of cells. -/
abbrev Row := Array Cell

/-- Modes we track: the settings a program makes on its terminal, the cursor's shape among
them. Stored-but-uninterpreted ones exist so a restore can replay them (`Render.modesAnsi`). -/
structure Modes where
  /-- Autowrap at the right margin (DECAWM, private mode 7). -/
  wrap : Bool := true
  /-- Origin mode (DECOM, private mode 6): cursor rows are relative to the scroll region. -/
  origin : Bool := false
  /-- Insert mode (IRM, mode 4): printing shifts the rest of the row right. -/
  insert : Bool := false
  /-- Cursor visibility (DECTCEM, private mode 25). -/
  cursorVisible : Bool := true
  /-- Application cursor keys (DECCKM, private mode 1). -/
  appCursor : Bool := false
  /-- Application keypad, set by `ESC =` and cleared by `ESC >`. -/
  appKeypad : Bool := false
  /-- Bracketed paste (private mode 2004). -/
  bracketedPaste : Bool := false
  /-- Mouse tracking: 0 when off, else the last enabled of private modes 1000, 1002 and
  1003. A loaded checkpoint can hold any number here. -/
  mouse : Nat := 0
  /-- SGR mouse encoding (private mode 1006). -/
  mouseSgr : Bool := false
  /-- Focus reporting (private mode 1004). -/
  focusEvents : Bool := false
  /-- The cursor's shape, as DECSCUSR (`CSI Ps SP q`) sets it: 0 for the terminal's own
  default, then a blinking or steady block (1, 2), underline (3, 4) or bar (5, 6). -/
  cursorShape : Fin 7 := 0
  deriving Repr, DecidableEq, Inhabited

/-- Clamp a requested dimension to [1, 1000]. -/
@[expose]
def clampDim (n : Nat) : Nat := min (max n 1) 1000

/-- The newest `n` entries of a list kept oldest first, as a history that keeps `n` rows holds
them. -/
@[expose]
def newest {α : Type} (n : Nat) (l : List α) : List α := l.drop (l.length - n)

/-- The byte a terminal reads within a sequence: one from A0 to FE as the byte 0x80 below it, as
xterm's decoder folds it outside ground and ECMA-48 §9 gives it that byte's meaning, and any other
as itself. -/
@[expose]
def fold (b : UInt8) : UInt8 := if 0xA0 ≤ b ∧ b < 0xFF then b - 0x80 else b

/-- Where a scan of output for a request to erase history stands: outside one, after a `[` and
bytes a terminal reads below `@` (0x40), as DEL or from 0x80, having seen one it reads as `3`
among them or not, or after an ESC, a sequence's or a string's, and bytes it reads as controls,
DEL or from 0x80, which a terminal waits through for the escape sequence's final byte. A terminal
reads a byte within a sequence folded (`fold`). -/
inductive EraseScan where
  /-- No `[` and no ESC begins a possible request. -/
  | outside
  /-- After a `[` and bytes read below `@`, as DEL or from 0x80, among which one read as `3`
  when `three` holds. -/
  | inside (three : Bool)
  /-- After an ESC and bytes read as controls, DEL or from 0x80. -/
  | escape
  deriving DecidableEq

/-- The scan after one more byte: an ESC begins a possible escape sequence, CAN and SUB cancel
any, and a byte read as `[` (`fold`) begins a possible control sequence; after a `[`, any byte but
one read below `@`, as DEL or from 0x80 ends it, and after an ESC, any byte but one read as a
control, DEL or from 0x80. -/
@[expose]
def EraseScan.next (scan : EraseScan) (b : UInt8) : EraseScan :=
  if b = 0x1B then .escape
  else
    if b = 0x18 ∨ b = 0x1A then .outside
    else
      if fold b = 0x5B then .inside false
      else
        match scan with
        | .inside three =>
          if fold b < 0x40 ∨ fold b = 0x7F ∨ 0x80 ≤ fold b then .inside (three || fold b == 0x33)
          else .outside
        | .escape => if fold b < 0x20 ∨ fold b = 0x7F ∨ 0x80 ≤ fold b then .escape else .outside
        | .outside => .outside

/-- Whether output, scanned from `scan`, may ask to erase history: a byte read as `J` (`fold`)
comes after a `[` and bytes read below `@`, as DEL or from 0x80, among which one read as `3`, or
one read as `c` after an ESC and bytes read as controls, DEL or from 0x80. -/
@[expose]
def EraseScan.finds (scan : EraseScan) : List UInt8 → Bool
  | [] => false
  | b :: bs =>
    decide (scan = .inside true ∧ fold b = 0x4A) || decide (scan = .escape ∧ fold b = 0x63) ||
      (scan.next b).finds bs

/-- Whether output may ask a terminal to erase its history: it holds a `[`, then bytes a terminal
reads below `@` (0x40), as DEL or from 0x80 (`fold`), among which one it reads as `3`, then one it
reads as `J`, the shape of the erase request `CSI 3 J`, or an ESC, a sequence's or a string's,
then bytes read as controls, DEL or from 0x80, then one read as `c`, the shape of RIS (`ESC c`),
which resets the terminal and its history with it, with no CAN or SUB between. -/
@[expose]
def mayErase (bytes : List UInt8) : Bool := EraseScan.outside.finds bytes

/-- Where a scan of output for a REP (`CSI Ps b`) that comes before anything else ends stands: in
ground, after an ESC, a sequence's or a string's, after an ESC and an intermediate byte, inside a
control sequence, which `acts` while it has had neither a private marker nor an intermediate byte,
after `seps` separators, or inside a string. -/
inductive RepScan where
  /-- Between sequences, after nothing or bytes from 0x80. -/
  | ground
  /-- After an ESC. -/
  | esc
  /-- After an ESC and an intermediate byte, `0x20` to `0x2F`. -/
  | inter
  /-- Inside a control sequence. -/
  | csi (acts : Bool) (seps : Nat)
  /-- Inside a string, an OSC payload or a DCS, SOS, PM or APC string. -/
  | str
  deriving DecidableEq

/-- What a scan reads after a C1 byte within a sequence, as a terminal reads it: the sequence goes
on at a byte from 21 to 7F, as `inside` reads it, and any other drops it, read in ground, as
`outside` reads it; at the end of the output, nothing. -/
@[expose]
def RepScan.held (bs : List UInt8) (inside outside : Bool) : Bool :=
  match bs with
  | b :: _ => if 0x21 ≤ b ∧ b ≤ 0x7F then inside else outside
  | [] => false

/-- Whether output, scanned from `scan`, opens with a REP that acts: a byte read as `b` (`fold`)
ends a control sequence that has neither a private marker nor an intermediate byte and fewer than
16 separators, so that it has at most 16 parameters, before any other byte below 0x80 in ground
but ESC, CAN or SUB in a sequence or a string, FF in a sequence, and any byte read as the final
byte of an escape sequence or a control sequence, each of which a terminal reads as a character, a
control, the end of a sequence or a string, or its cancel. An ESC in a string, which may begin an
escape sequence, goes on as one does; a C1 byte in a sequence is held for the byte after it
(`RepScan.held`). Bytes from 0x80 in ground never end the scan, since it does not decode the
characters they encode. -/
@[expose]
def RepScan.finds : RepScan → List UInt8 → Bool
  | _, [] => false
  | .ground, b :: bs =>
    if b = 0x1B then RepScan.esc.finds bs else if b < 0x80 then false else RepScan.ground.finds bs
  | .esc, b :: bs =>
    if b = 0x18 ∨ b = 0x1A ∨ b = 0xFF then false
    else
      if 0x80 ≤ b ∧ b < 0xA0 then RepScan.held bs (RepScan.esc.finds bs) (RepScan.ground.finds bs)
      else
        if fold b = 0x5B then (RepScan.csi true 0).finds bs
        else
          if fold b = 0x5D ∨ fold b = 0x50 ∨ fold b = 0x58 ∨ fold b = 0x5E ∨ fold b = 0x5F then
            RepScan.str.finds bs
          else
            if 0x20 ≤ fold b ∧ fold b ≤ 0x2F then RepScan.inter.finds bs
            else if 0x30 ≤ fold b ∧ fold b ≤ 0x7E then false else RepScan.esc.finds bs
  | .inter, b :: bs =>
    if b = 0x18 ∨ b = 0x1A ∨ b = 0xFF then false
    else
      if 0x80 ≤ b ∧ b < 0xA0 then RepScan.held bs (RepScan.inter.finds bs) (RepScan.ground.finds bs)
      else
        if 0x30 ≤ fold b ∧ fold b ≤ 0x7E then false
        else if b = 0x1B then RepScan.esc.finds bs else RepScan.inter.finds bs
  | .csi acts seps, b :: bs =>
    if b = 0x18 ∨ b = 0x1A ∨ b = 0xFF then false
    else
      if 0x80 ≤ b ∧ b < 0xA0 then
        RepScan.held bs ((RepScan.csi acts seps).finds bs) (RepScan.ground.finds bs)
      else
        if fold b = 0x62 then acts && decide (seps < 16)
        else
          if 0x40 ≤ fold b ∧ fold b ≤ 0x7E then false
          else
            if 0x30 ≤ fold b ∧ fold b ≤ 0x39 then (RepScan.csi acts seps).finds bs
            else
              if fold b = 0x3A ∨ fold b = 0x3B then (RepScan.csi acts (seps + 1)).finds bs
              else
                if 0x3C ≤ fold b ∧ fold b ≤ 0x3F ∨ 0x20 ≤ fold b ∧ fold b ≤ 0x2F then
                  (RepScan.csi false seps).finds bs
                else if b = 0x1B then RepScan.esc.finds bs else (RepScan.csi acts seps).finds bs
  | .str, b :: bs =>
    if b = 0x18 ∨ b = 0x1A then false
    else if b = 0x1B then RepScan.esc.finds bs else RepScan.str.finds bs

/-- Whether output may open with a REP (`CSI Ps b`), which repeats the character a terminal holds
from before it (`RepScan.finds`): output that does not opens with a character, a control, the end
of a sequence or a string, or a cancel, after which a terminal holds the same character to repeat
whatever it held before. -/
@[expose]
def repLed (bytes : List UInt8) : Bool := RepScan.ground.finds bytes

/-- Output that opens a sequence or a character and acts on nothing yet, as DEC's parser
(vt100.net), xterm and UTF-8 read it: ESC alone or with intermediate bytes, `0x20` to `0x2F`;
`ESC [` with parameter, private-marker and intermediate bytes, `0x20` to `0x3F`; `ESC ]` with a
payload holding no BEL, ESC, CAN or SUB, or `ESC P`, `ESC X`, `ESC ^` or `ESC _` with data holding
no ESC, CAN or SUB, nor a BEL, which rings there, but in SOS (`ESC X`), whose BEL is data, either
of the two possibly followed by the ESC that begins its ST; or the first bytes of a character's
UTF-8 encoding, at least one and not all. -/
@[expose]
def Unfinished (pre : List UInt8) : Prop :=
  (∃ inter, pre = 0x1B :: inter ∧ ∀ b ∈ inter, 0x20 ≤ b ∧ b ≤ 0x2F) ∨
    (∃ body, pre = 0x1B :: 0x5B :: body ∧ ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) ∨
    (∃ payload st,
      pre = 0x1B :: 0x5D :: (payload ++ st) ∧
        (∀ b ∈ payload, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧ (st = [] ∨ st = [0x1B])) ∨
    (∃ intro data st,
      pre = 0x1B :: intro :: (data ++ st) ∧
        (intro = 0x50 ∨ intro = 0x58 ∨ intro = 0x5E ∨ intro = 0x5F) ∧
        (∀ b ∈ data, b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A ∧ (intro = 0x58 ∨ b ≠ 0x07)) ∧
        (st = [] ∨ st = [0x1B])) ∨
    ∃ (c : Char) (n : Nat),
      0 < n ∧ n < (String.utf8EncodeChar c).length ∧ pre = (String.utf8EncodeChar c).take n

/-- A control sequence the emulator does not implement, by its private marker, its parameters and
its final byte, `@` to `~`: one with a private marker, `<` to `?`, but `?` with DECSET and DECRST
(`h`, `l`) and with DECSED and DECSEL (`J`, `K`), such as xterm's XTSMGRAPHICS
(`CSI ? 1 ; 1 ; 0 S`), XTSAVE (`CSI ? Pm s`), XTRMTITLE (`CSI > Pm T`) and XTQFMTKEYS
(`CSI > Pp g`), whose final bytes are those of SU, DECSC, SD and TBC; or one with none, the final
byte `T` and more than one parameter, xterm's XTHIMOUSE, whose final byte is SD's. -/
@[expose]
def Unimplemented (marker : Option UInt8) (params : List Nat) (final : UInt8) : Prop :=
  0x40 ≤ final ∧
    final ≤ 0x7E ∧
    ((∃ k,
        marker = some k ∧
          0x3C ≤ k ∧
          k ≤ 0x3F ∧ ¬(k = 0x3F ∧ (final = 0x68 ∨ final = 0x6C ∨ final = 0x4A ∨ final = 0x4B))) ∨
      marker = none ∧ final = 0x54 ∧ 2 ≤ params.length)

/-- A control sequence's parameter and private-marker bytes, `0` to `?`, with a private marker,
`<` to `?`, after the first of them, which DEC's parser (vt100.net) and xterm's read as a sequence
to ignore: `1 ?` in `CSI 1 ? h`, or `> 1 ?` in `CSI > 1 ? h`. -/
@[expose]
def LateMarked (body : List UInt8) : Prop :=
  (∀ b ∈ body, 0x30 ≤ b ∧ b ≤ 0x3F) ∧
    ∃ head k tail, body = head ++ k :: tail ∧ head ≠ [] ∧ 0x3C ≤ k ∧ k ≤ 0x3F

/-- The receiver fields a repaint establishes and then must not disturb: the screen height,
the scroll region, the character sets, the shift state and the screen selection. -/
structure Sticky where
  /-- Screen height. -/
  rows : Nat
  /-- Top row of the scroll region, 0-based. -/
  top : Nat
  /-- Bottom row of the scroll region, 0-based and inclusive. -/
  bot : Nat
  /-- G0 is DEC line drawing. -/
  g0 : Bool
  /-- G1 is DEC line drawing. -/
  g1 : Bool
  /-- Shift Out selected G1. -/
  so : Bool
  /-- The alternate screen is current. -/
  alt : Bool

/-- The states a live session can hold, given the emulator's operations: a fresh screen of a
requested size, feeding bytes, resizing, forgetting partial parser state, and the states the
decoder's door admits. -/
inductive Live {S : Type} (init : Nat → Nat → S) (feed : S → List UInt8 → S)
    (resize : S → Nat → Nat → S) (quiesce : S → S) (decodable : S → Prop) : S → Prop where
  /-- A fresh screen. -/
  | init (cols rows : Nat) : Live init feed resize quiesce decodable (init cols rows)
  /-- Pty output fed to a state a session holds. -/
  |
  feed {v : S} (h : Live init feed resize quiesce decodable v) (bytes : List UInt8) :
    Live init feed resize quiesce decodable (feed v bytes)
  /-- A resize of a state a session holds. -/
  |
  resize {v : S} (h : Live init feed resize quiesce decodable v) (cols rows : Nat) :
    Live init feed resize quiesce decodable (resize v cols rows)
  /-- A state a session holds, with its partial parser state forgotten. -/
  |
  quiesce {v : S} (h : Live init feed resize quiesce decodable v) :
    Live init feed resize quiesce decodable (quiesce v)
  /-- **The resume rung.** A state the decoder's door accepts is one a live session can hold:
  not because the record on disk was trustworthy, but because the door refuses every record
  that does not describe such a state. The premise is the door's own acceptance, never a
  bound on the state's fields. -/
  | ofDecoded {v : S} (h : decodable v) : Live init feed resize quiesce decodable v

/-- `u` shows the screen `v` shows, as the emulator's accessors read it: the screen's size, each
of its rows, the cursor and the `Sticky` fields. -/
@[expose]
def Shows {S : Type} (colCount rowCount : S → Nat) (getRow : S → Nat → Row)
    (cursorPos : S → Nat × Nat) (stick : S → Sticky) (v u : S) : Prop :=
  colCount u = colCount v ∧
    rowCount u = rowCount v ∧
    (∀ y < rowCount v, getRow u y = getRow v y) ∧ cursorPos u = cursorPos v ∧ stick u = stick v

/-- `u`, what a receiver `w` holds once it has parsed a repaint of the terminal `v`, restores `v`
as far as `w` can show it. Whatever `w` is, `u` has `v`'s pen and every mode of `v`'s but the
mouse mode, the cursor's shape among them, has the mouse mode too when that is off or one a
program enables (1000, 1002 or 1003), and sits between control sequences and characters. When
`w` is as tall as `v` and `v`'s scroll region is one DECSTBM sets, two rows or more on a screen
under 65535 rows, `u` has `v`'s `Sticky` fields. When `v` and `w` are `live` and of one size, `u`
shows the screen `v` shows (`Shows`), and, when `v` sits between control sequences and characters
too, no output fed to both tells the two apart by the screens they show, their pens, their modes
but the mouse mode or whether they sit between them, once a DEL has dropped the character `v`
holds for REP: a repaint ends with a control sequence, which leaves its receiver none. A terminal
inside a sequence or a character holds a partial one its receiver does not. The history and the
window title are not compared, nor the mouse mode once output follows. -/
@[expose]
def Restores {S : Type} (live : S → Prop) (feed : S → List UInt8 → S) (colCount rowCount : S → Nat)
    (getRow : S → Nat → Row) (cursorPos : S → Nat × Nat) (getPen : S → Pen) (getModes : S → Modes)
    (stick : S → Sticky) (atBoundary : S → Bool) (v w u : S) : Prop :=
  getPen u = getPen v ∧
    ({ getModes u with mouse := 0 } : Modes) = { getModes v with mouse := 0 } ∧
    ((getModes v).mouse = 0 ∨
        (getModes v).mouse = 1000 ∨ (getModes v).mouse = 1002 ∨ (getModes v).mouse = 1003 →
      (getModes u).mouse = (getModes v).mouse) ∧
    atBoundary u = true ∧
    ((stick w).rows = (stick v).rows →
      (stick v).top < (stick v).bot →
      (stick v).bot < (stick v).rows → (stick v).rows < 65535 → stick u = stick v) ∧
    (live v →
      live w →
      colCount w = colCount v →
      rowCount w = rowCount v →
      Shows colCount rowCount getRow cursorPos stick v u ∧
        (atBoundary v = true →
          ∀ later : List UInt8,
            Shows colCount rowCount getRow cursorPos stick (feed v (0x7F :: later)) (feed u later) ∧
              getPen (feed u later) = getPen (feed v (0x7F :: later)) ∧
              ({ getModes (feed u later) with mouse := 0 } : Modes) =
                { getModes (feed v (0x7F :: later)) with mouse := 0 } ∧
              atBoundary (feed u later) = atBoundary (feed v (0x7F :: later))))

/-! ## A reference model of the core sequences

What each sequence of a small standard set does to an abstract screen, written from the
standards rather than from the emulator. A sequence means first what the terminfo entry linger
advertises to its programs, `xterm-256color`, says or implies of it, then what the standard that
defines it says, and, where that standard is silent, what xterm 414 does. The standards are
ECMA-48 (5th edition, 1991) for the controls and control functions, REP among them, DEC STD 070
and the VT510 manual for the margins, DECSC, the character sets and DECSTR, xterm's `ctlseqs`
(Thomas Dickey) for the private modes, the OSC titles and HP's memory lock, and kitty's underline
styles for SGR's `4:` forms. A screen is its cells, as a function of column and row, the
cursor and its deferred wrap, the pen, the modes, the scroll region, the tab stops, what DECSC
saved, the main screen the alternate one stashes, the title, whether the bell rang, the character
REP repeats and the character sets.

The deferred wrap is DEC's: a print in the last column leaves the cursor there with a wrap
pending, which the next print resolves by wrapping first, under autowrap (DECAWM). Every cursor
movement drops it, as does a backspace, which then stays in the last column, and an erase or an
insertion or deletion of characters, which moves no cursor, keeps it, as tmux does.

Where linger departs from xterm it says so: entering the alternate screen (1049) homes the cursor
and makes the whole screen the scroll region, as leaving it does, where xterm keeps both, and
clears it with the default pen; REP repeats its character at most a screenful of times, where
xterm repeats it as often as it is asked; DECSTR resets the whole pen and saves a homed cursor
with no wrap pending, as DEC STD 070 says, where xterm keeps faint, struck-through and doubly
underlined text and the pending wrap; SGR's `4:` forms set an underline, which xterm ignores; DEC
Special Graphics draws `_` as a space, where xterm leaves the cell empty; synchronized output
(2026) changes no state a screen holds. Insert mode and wide characters are outside the model. -/

namespace Ref

/-- What DECSC (`ESC 7`) saves, as the VT510 says: the cursor's position and its deferred wrap,
the pen, origin mode and the character sets, G0, G1 and the shift state. -/
structure Saved where
  /-- The saved column, from 0. -/
  x : Nat := 0
  /-- The saved row, from 0. -/
  y : Nat := 0
  /-- The saved deferred wrap. -/
  pending : Bool := false
  /-- The saved pen. -/
  pen : Pen := {}
  /-- The saved origin mode. -/
  origin : Bool := false
  /-- The saved G0 is DEC Special Graphics. -/
  g0 : Bool := false
  /-- The saved G1 is DEC Special Graphics. -/
  g1 : Bool := false
  /-- The saved shift state: Shift Out selected G1. -/
  so : Bool := false
  deriving DecidableEq

/-- Cells by column and row, from 0. -/
abbrev Grid := Nat → Nat → Cell

/-- An abstract terminal screen. -/
structure Screen where
  /-- Width. -/
  cols : Nat
  /-- Height. -/
  rows : Nat
  /-- The cell at each column and row. -/
  cell : Grid
  /-- The cursor's column, from 0. -/
  x : Nat
  /-- The cursor's row, from 0. -/
  y : Nat
  /-- A print in the last column left a wrap pending. -/
  pending : Bool
  /-- The pen new text is drawn with. -/
  pen : Pen
  /-- The modes. -/
  modes : Modes
  /-- The scroll region's top row, from 0. -/
  top : Nat
  /-- The scroll region's bottom row, from 0, inclusive. -/
  bot : Nat
  /-- The tab stops, by column. -/
  tabs : Nat → Bool
  /-- What DECSC saved. -/
  saved : Saved
  /-- The main screen and the cursor 1049 stashed, while the alternate screen is shown. -/
  main : Option (Grid × Saved)
  /-- The window title. -/
  title : String
  /-- The bell rang. -/
  bell : Bool
  /-- The character REP repeats: the one printed last, until a control or a sequence ends. -/
  last : Option Char := none
  /-- G0 is DEC Special Graphics. -/
  g0 : Bool := false
  /-- G1 is DEC Special Graphics. -/
  g1 : Bool := false
  /-- Shift Out selected G1, Shift In G0. -/
  so : Bool := false

/-- What DEC Special Graphics (`ESC ( 0`) draws for a character, as xterm draws it: for `_` a
space, for `` ` `` to `~` the diamond, the checkerboard, the pictures of HT, FF, CR and LF, the
degree and plus-minus signs, the pictures of NL and VT, the corners, crossing and lines of a box,
the scan lines, ≤, ≥, π, ≠, £ and the centred dot, and for any other character itself. -/
@[expose]
def decGraphic (c : Char) : Char :=
  match c with
  | '_' => ' '
  | '`' => '◆'
  | 'a' => '▒'
  | 'b' => '␉'
  | 'c' => '␌'
  | 'd' => '␍'
  | 'e' => '␊'
  | 'f' => '°'
  | 'g' => '±'
  | 'h' => '␤'
  | 'i' => '␋'
  | 'j' => '┘'
  | 'k' => '┐'
  | 'l' => '┌'
  | 'm' => '└'
  | 'n' => '┼'
  | 'o' => '⎺'
  | 'p' => '⎻'
  | 'q' => '─'
  | 'r' => '⎼'
  | 's' => '⎽'
  | 't' => '├'
  | 'u' => '┤'
  | 'v' => '┴'
  | 'w' => '┬'
  | 'x' => '│'
  | 'y' => '≤'
  | 'z' => '≥'
  | '{' => 'π'
  | '|' => '≠'
  | '}' => '£'
  | '~' => '·'
  | _ => c

/-- An erased cell: blank, in the background of the pen that erased it, as xterm erases with
its background colour erase. -/
@[expose]
def blank (p : Pen) : Cell := { pen := { bg := p.bg } }

/-- A count parameter: 0, which is also what an omitted one reads as, means 1 (ECMA-48 5.4.2). -/
@[expose]
def count (n : Nat) : Nat := if n = 0 then 1 else n

/-- The first tab stop at or after column `i`, or the last column when there is none (ECMA-48
8.3.60). -/
@[expose]
def nextStop (tabs : Nat → Bool) (cols i : Nat) : Nat :=
  ((List.range' i (cols - i)).find? tabs).getD (cols - 1)

namespace Screen

/-- The screen with `c` at column `x` and row `y`. -/
@[expose]
def put (s : Screen) (x y : Nat) (c : Cell) : Screen :=
  { s with cell := fun x' y' => if x' = x ∧ y' = y then c else s.cell x' y' }

/-- What DECSC saves of the screen. -/
@[expose]
def cursor (s : Screen) : Saved :=
  { x := s.x, y := s.y, pending := s.pending, pen := s.pen, origin := s.modes.origin, g0 := s.g0,
    g1 := s.g1, so := s.so }

/-- Scroll the region up a row: its top row leaves, and its bottom row comes in blank. -/
@[expose]
def scrollUp (s : Screen) : Screen :=
  { s with
    cell := fun x y =>
      if s.top ≤ y ∧ y < s.bot then s.cell x (y + 1)
      else if y = s.bot then blank s.pen else s.cell x y }

/-- Scroll the region down a row: its bottom row leaves, and its top row comes in blank. -/
@[expose]
def scrollDown (s : Screen) : Screen :=
  { s with
    cell := fun x y =>
      if s.top < y ∧ y ≤ s.bot then s.cell x (y - 1)
      else if y = s.top then blank s.pen else s.cell x y }

/-- CR: to the first column (ECMA-48 8.3.15). -/
@[expose]
def cr (s : Screen) :
    Screen := { s with
    x := 0, pending := false }

/-- LF and IND: down a row, scrolling the region up at its bottom margin, and staying put on the
last row below it (ECMA-48 8.3.74, the VT510's IND). -/
@[expose]
def lineFeed (s : Screen) : Screen :=
  if s.y = s.bot then { s.scrollUp with pending := false }
  else
    if s.y + 1 < s.rows then
      { s with
        y := s.y + 1, pending := false }
    else { s with pending := false }

/-- RI: up a row, scrolling the region down at its top margin (ECMA-48 8.3.104). -/
@[expose]
def reverseIndex (s : Screen) : Screen :=
  if s.y = s.top then { s.scrollDown with pending := false }
  else
    { s with
      y := s.y - 1, pending := false }

/-- A printable character: a pending wrap wraps first under autowrap, the character takes the
cursor's cell with the pen, drawn from the character set in use, G1 after Shift Out and else G0,
as DEC Special Graphics draws it when that is the set (`decGraphic`), it becomes the character REP
repeats, and the cursor advances, holding at the last column with a wrap pending under autowrap
(DECAWM). -/
@[expose]
def print (s : Screen) (c : Char) : Screen :=
  let drawn := if (s.so && s.g1) || (!s.so && s.g0) then decGraphic c else c
  let s := if s.pending ∧ s.modes.wrap then s.cr.lineFeed else { s with pending := false }
  let s : Screen := { s.put s.x s.y { base := drawn, pen := s.pen } with last := some c }
  if s.cols ≤ s.x + 1 then
    { s with
      x := s.cols - 1, pending := s.modes.wrap }
  else { s with x := s.x + 1 }

/-- A format character, which takes no column: an invisible mark on the cell before the cursor, or
the cursor's own with a wrap pending, as a combining mark attaches, unless that cell holds eight
marks, the most a cell keeps; the cursor stays. -/
@[expose]
def attach (s : Screen) (c : Char) : Screen :=
  let x := if s.pending then s.x else s.x - 1
  if 8 ≤ (s.cell x s.y).marks.length then s
  else s.put x s.y { s.cell x s.y with marks := (s.cell x s.y).marks ++ [c] }

/-- BS: back a column (ECMA-48 8.3.5); with a wrap pending, the wrap is dropped and the cursor
stays in the last column, as tmux does. -/
@[expose]
def backspace (s : Screen) : Screen :=
  if s.pending then { s with pending := false } else { s with x := s.x - 1 }

/-- HT: to the next tab stop, or the last column (ECMA-48 8.3.60). -/
@[expose]
def tab (s : Screen) : Screen :=
  { s with
    x := min (nextStop s.tabs s.cols (s.x + 1)) (s.cols - 1), pending := false }

/-- The row a CUP or VPA parameter names: from the region's top under origin mode, and confined
to it (DECOM), else from the screen's top. -/
@[expose]
def rowAt (s : Screen) (row : Nat) : Nat :=
  if s.modes.origin then min (s.top + (count row - 1)) s.bot else min (count row - 1) (s.rows - 1)

/-- Home: the top left, the region's under origin mode. -/
@[expose]
def home (s : Screen) :
    Screen := { s with
    x := 0, y := s.rowAt 1, pending := false }

/-- Erase the cells `erases` picks, in the pen's background. -/
@[expose]
def erase (s : Screen) (erases : Nat → Nat → Bool) : Screen :=
  { s with cell := fun x y => if erases x y then blank s.pen else s.cell x y }

/-- Switch to the alternate screen, unless it is shown: save the cursor as DECSC does, stash
the main screen with it, and show a cleared screen, homed, with the whole screen as the region. -/
@[expose]
def enterAlt (s : Screen) : Screen :=
  match s.main with
  | some _ => s
  | none =>
    { s with
      main := some (s.cell, s.cursor), saved := s.cursor, cell := fun _ _ => {}, x := 0, y := 0,
      pending := false, top := 0, bot := s.rows - 1 }

/-- Switch back to the main screen, if the alternate one is shown, restoring the cursor it stashed
as DECRC does, with the whole screen as the region. -/
@[expose]
def leaveAlt (s : Screen) : Screen :=
  match s.main with
  | none => s
  | some (g, c) =>
    { s with
      main := none, cell := g, x := c.x, y := c.y, pending := c.pending, pen := c.pen,
      modes := { s.modes with origin := c.origin }, top := 0, bot := s.rows - 1, g0 := c.g0,
      g1 := c.g1, so := c.so }

/-- DECRC: restore what DECSC saved, the cursor's row confined to the region under the saved
origin mode (DECOM). -/
@[expose]
def restore (s : Screen) : Screen :=
  { s with
    x := s.saved.x, y := if s.saved.origin then min (max s.saved.y s.top) s.bot else s.saved.y,
    pending := s.saved.pending, pen := s.saved.pen,
    modes := { s.modes with origin := s.saved.origin }, g0 := s.saved.g0, g1 := s.saved.g1,
    so := s.saved.so }

end Screen

/-- An SGR attribute (ECMA-48 8.3.117, and xterm's 256-colour and direct-colour forms). -/
inductive Sgr where
  /-- 0: every attribute off, both colours the default. -/
  | reset
  /-- 1: bold. -/
  | bold
  /-- 2: faint. -/
  | faint
  /-- 3: italic. -/
  | italic
  /-- 4: underlined. -/
  | underline
  /-- 7: inverse. -/
  | inverse
  /-- 8: concealed. -/
  | conceal
  /-- 21: doubly underlined, as ECMA-48 says, a single underline kept as it was. -/
  | doubleUnderline
  /-- 24: neither underlined nor doubly underlined. -/
  | notUnderlined
  /-- 28: no longer concealed. -/
  | reveal
  /-- 30 to 37: one of the eight colours as the foreground. -/
  | fg8 (i : Fin 8)
  /-- 40 to 47: one of the eight colours as the background. -/
  | bg8 (i : Fin 8)
  /-- 38;5;i: a palette colour as the foreground. -/
  | fg256 (i : UInt8)
  /-- 48;5;i: a palette colour as the background. -/
  | bg256 (i : UInt8)
  /-- 38;2;r;g;b: a direct colour as the foreground. -/
  | fgRgb (r g b : UInt8)
  /-- 48;2;r;g;b: a direct colour as the background. -/
  | bgRgb (r g b : UInt8)
  /-- 39: the default foreground. -/
  | fgDefault
  /-- 49: the default background. -/
  | bgDefault

/-- The parameters that write an attribute. -/
@[expose]
def Sgr.params : Sgr → List Nat
  | .reset => [0]
  | .bold => [1]
  | .faint => [2]
  | .italic => [3]
  | .underline => [4]
  | .inverse => [7]
  | .conceal => [8]
  | .doubleUnderline => [21]
  | .notUnderlined => [24]
  | .reveal => [28]
  | .fg8 i => [30 + i.val]
  | .bg8 i => [40 + i.val]
  | .fg256 i => [38, 5, i.toNat]
  | .bg256 i => [48, 5, i.toNat]
  | .fgRgb r g b => [38, 2, r.toNat, g.toNat, b.toNat]
  | .bgRgb r g b => [48, 2, r.toNat, g.toNat, b.toNat]
  | .fgDefault => [39]
  | .bgDefault => [49]

/-- What an attribute does to the pen. -/
@[expose]
def Sgr.apply (p : Pen) : Sgr → Pen
  | .reset => {}
  | .bold => { p with bold := true }
  | .faint => { p with dim := true }
  | .italic => { p with italic := true }
  | .underline => { p with underline := true }
  | .inverse => { p with reverse := true }
  | .conceal => { p with conceal := true }
  | .doubleUnderline => { p with doubleUnderline := true }
  | .notUnderlined =>
    { p with
      underline := false, doubleUnderline := false }
  | .reveal => { p with conceal := false }
  | .fg8 i => { p with fg := .idx (UInt8.ofNat i.val) }
  | .bg8 i => { p with bg := .idx (UInt8.ofNat i.val) }
  | .fg256 i => { p with fg := .idx i }
  | .bg256 i => { p with bg := .idx i }
  | .fgRgb r g b => { p with fg := .rgb r g b }
  | .bgRgb r g b => { p with bg := .rgb r g b }
  | .fgDefault => { p with fg := .default }
  | .bgDefault => { p with bg := .default }

/-- The private modes of the model (xterm's DECSET and DECRST numbers). -/
inductive Mode where
  /-- 25: the cursor is shown (DECTCEM). -/
  | cursor
  /-- 7: autowrap (DECAWM). -/
  | wrap
  /-- 1049: the alternate screen, with the cursor saved as DECSC does. -/
  | alt
  /-- 2004: bracketed paste. -/
  | paste
  /-- 2026: synchronized output. -/
  | sync

/-- A mode's number. -/
@[expose]
def Mode.number : Mode → Nat
  | .cursor => 25
  | .wrap => 7
  | .alt => 1049
  | .paste => 2004
  | .sync => 2026

/-- A number in decimal ASCII digits. -/
@[expose]
def dec (n : Nat) : List UInt8 :=
  if n < 10 then [UInt8.ofNat (0x30 + n)] else dec (n / 10) ++ [UInt8.ofNat (0x30 + n % 10)]
termination_by n
decreasing_by omega

/-- Parameters, `;`-separated. -/
@[expose]
def params : List Nat → List UInt8
  | [] => []
  | [n] => dec n
  | n :: ns => dec n ++ [0x3B] ++ params ns

/-- `CSI` with parameters and a final byte. -/
@[expose]
def csi (ps : List Nat) (final : UInt8) : List UInt8 := [0x1B, 0x5B] ++ params ps ++ [final]

/-- xterm's Erase Saved Lines, ED 3 (`CSI 3 J`): the request to erase the history, which leaves
the screen, the cursor and the pen as they were. -/
@[expose]
def eraseSaved : List UInt8 := csi [3] 0x4A

/-- A sequence of the set. -/
inductive Seq where
  /-- A printable character of one column (`Render.Printable`, `width`), written as UTF-8. -/
  | print (c : Char)
  /-- CR. -/
  | cr
  /-- LF. -/
  | lf
  /-- BS. -/
  | bs
  /-- HT. -/
  | ht
  /-- BEL. -/
  | bel
  /-- CUU: up `n` rows. -/
  | cuu (n : Nat)
  /-- CUD: down `n` rows. -/
  | cud (n : Nat)
  /-- CUF: right `n` columns. -/
  | cuf (n : Nat)
  /-- CUB: left `n` columns. -/
  | cub (n : Nat)
  /-- CUP: to a row and a column, from 1. -/
  | cup (row col : Nat)
  /-- CHA: to a column, from 1. -/
  | cha (col : Nat)
  /-- VPA: to a row, from 1. -/
  | vpa (row : Nat)
  /-- ED: erase below (0), above (1) or all (2) of the screen. -/
  | ed (mode : Fin 3)
  /-- EL: erase right of (0), left of (1) or all (2) of the line. -/
  | el (mode : Fin 3)
  /-- IL: insert `n` lines. -/
  | il (n : Nat)
  /-- DL: delete `n` lines. -/
  | dl (n : Nat)
  /-- ICH: insert `n` blank characters. -/
  | ich (n : Nat)
  /-- DCH: delete `n` characters. -/
  | dch (n : Nat)
  /-- ECH: erase `n` characters. -/
  | ech (n : Nat)
  /-- SGR: set attributes, in order; none resets. -/
  | sgr (attrs : List Sgr)
  /-- DECSTBM: the scroll region, from 1, its bottom 0 for the last row. -/
  | decstbm (top bot : Nat)
  /-- IND (`ESC D`). -/
  | ind
  /-- RI (`ESC M`). -/
  | ri
  /-- DECSC (`ESC 7`). -/
  | decsc
  /-- DECRC (`ESC 8`). -/
  | decrc
  /-- DECSET (`CSI ? n h`) when `on`, else DECRST (`CSI ? n l`). -/
  | set (mode : Mode) (on : Bool)
  /-- OSC 0 when `both`, which also names the icon, else OSC 2: the window title, ended by BEL. -/
  | title (both : Bool) (text : String)
  /-- REP (`CSI n b`): the preceding character, `n` times (ECMA-48 8.3.103). Which character
  that is, where ECMA-48 leaves it undefined, is xterm's: the last one printed, unless a control
  or a sequence has ended since. -/
  | rep (n : Nat)
  /-- DECSTR (`CSI ! p`), the soft reset (DEC STD 070). -/
  | decstr
  /-- RIS (`ESC c`), the full reset (ECMA-48 8.3.105). -/
  | ris
  /-- SCS: G1 when `g1`, else G0, becomes DEC Special Graphics (`ESC ( 0`, `ESC ) 0`) when
  `graphics`, else ASCII (`ESC ( B`, `ESC ) B`). -/
  | designate (g1 graphics : Bool)
  /-- SO (`0x0E`) when `out`, which selects G1, else SI (`0x0F`), which selects G0. -/
  | shift (out : Bool)
  /-- SCOSC (`CSI s`), with parameters `ps`. -/
  | scosc (ps : List Nat)
  /-- SCORC (`CSI u`), with parameters `ps`. -/
  | scorc (ps : List Nat)
  /-- HP's memory lock (`ESC l`). -/
  | memLock
  /-- HP's memory unlock (`ESC m`). -/
  | memUnlock
  /-- An underline style (`CSI 4 : k m`), kitty's sub-parameter of SGR 4. -/
  | underlineStyle (k : Nat)
  /-- SUB (`0x1A`), the substitute ECMA-48 puts for a character in error, which xterm draws as `␦`
  (U+2426). -/
  | sub
  /-- A format character (`Format`), such as ZWJ or U+200E, written as UTF-8. -/
  | format (c : Char)

/-- The bytes of a sequence. -/
@[expose]
def Seq.bytes : Seq → List UInt8
  | .print c => String.utf8EncodeChar c
  | .cr => [0x0D]
  | .lf => [0x0A]
  | .bs => [0x08]
  | .ht => [0x09]
  | .bel => [0x07]
  | .cuu n => csi [n] 0x41
  | .cud n => csi [n] 0x42
  | .cuf n => csi [n] 0x43
  | .cub n => csi [n] 0x44
  | .cup row col => csi [row, col] 0x48
  | .cha col => csi [col] 0x47
  | .vpa row => csi [row] 0x64
  | .ed m => csi [m.val] 0x4A
  | .el m => csi [m.val] 0x4B
  | .il n => csi [n] 0x4C
  | .dl n => csi [n] 0x4D
  | .ich n => csi [n] 0x40
  | .dch n => csi [n] 0x50
  | .ech n => csi [n] 0x58
  | .sgr attrs => csi (attrs.flatMap Sgr.params) 0x6D
  | .decstbm t b => csi [t, b] 0x72
  | .ind => [0x1B, 0x44]
  | .ri => [0x1B, 0x4D]
  | .decsc => [0x1B, 0x37]
  | .decrc => [0x1B, 0x38]
  | .set m on => [0x1B, 0x5B, 0x3F] ++ dec m.number ++ [if on then 0x68 else 0x6C]
  | .title both text =>
    [0x1B, 0x5D, if both then 0x30 else 0x32, 0x3B] ++ text.toUTF8.data.toList ++ [0x07]
  | .rep n => csi [n] 0x62
  | .decstr => [0x1B, 0x5B, 0x21, 0x70]
  | .ris => [0x1B, 0x63]
  | .designate g1 graphics => [0x1B, if g1 then 0x29 else 0x28, if graphics then 0x30 else 0x42]
  | .shift out => [if out then 0x0E else 0x0F]
  | .scosc ps => csi ps 0x73
  | .scorc ps => csi ps 0x75
  | .memLock => [0x1B, 0x6C]
  | .memUnlock => [0x1B, 0x6D]
  | .underlineStyle k => [0x1B, 0x5B, 0x34, 0x3A] ++ dec k ++ [0x6D]
  | .sub => [0x1A]
  | .format c => String.utf8EncodeChar c

/-- A sequence of the set as a program writes it: a printable character takes one column, a
parameter is at most 65535, the largest xterm reads, an SGR, SCOSC or SCORC has at most 16
parameters, a title holds no BEL, ESC, CAN or SUB and fits the 2048 bytes an OSC payload keeps,
`0;` or `2;` included, and a format character is one. -/
@[expose]
def Seq.Ok : Seq → Prop
  | .print c => Render.Printable c ∧ width c = 1
  | .cuu n | .cud n | .cuf n | .cub n | .cha n | .vpa n | .il n | .dl n | .ich n | .dch n | .ech n |
    .rep n | .underlineStyle n => n ≤ 65535
  | .scosc ps | .scorc ps => ps.length ≤ 16 ∧ ∀ n ∈ ps, n ≤ 65535
  | .cup a b | .decstbm a b => a ≤ 65535 ∧ b ≤ 65535
  | .sgr attrs => (attrs.flatMap Sgr.params).length ≤ 16
  | .title _ text =>
    (∀ b ∈ text.toUTF8.data.toList, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧
      text.toUTF8.data.size + 2 ≤ 2048
  | .format c => Format c
  | _ => True

/-- What a sequence does to a screen but to the character REP repeats, which `Seq.apply` sets.

REP prints the character its screen holds for it, `n` times, at most a screenful, the bound where
linger stops and xterm does not, and nothing when it holds none. DECSTR resets what DEC STD 070
lists: the cursor shown, insert, origin and the keypad's and cursor keys' application modes off,
the cursor's shape the terminal's own, the whole screen the scroll region, the pen SGR 0's, the
character sets ASCII in G0 and G1 with G0 selected, and the saved cursor DEC's home position, with
no wrap pending; it keeps autowrap on, as `xterm-256color` implies, whose reset strings send
DECSTR with no `CSI ? 7 h` and which declares automatic margins (`am`). It moves no cursor. RIS
resets the terminal to its initial state: a blank screen, homed, every mode, the pen and the tab
stops as a fresh one has them, on the main screen; it keeps the title and whether the bell rang,
as xterm does where ECMA-48 is silent. SCOSC and SCORC save and restore the cursor as DECSC and
DECRC do, and only with no parameter, as xterm reads them. HP's memory lock makes the cursor's
row the scroll region's top, when it is above the bottom, and memory unlock the screen's top;
neither moves the cursor, as xterm does. The underline styles: 0 none, 2 double, and 1 and the
curly, dotted and dashed 3 to 5 single, as linger draws no curly underline; any other leaves the
pen as it was. SUB prints `␦`, as xterm draws it, and a format character attaches to the cell
before the cursor (`Screen.attach`). -/
@[expose]
def Seq.act (s : Screen) : Seq → Screen
  | .print c => s.print c
  | .cr => s.cr
  | .lf | .ind => s.lineFeed
  | .bs => s.backspace
  | .ht => s.tab
  | .bel => { s with bell := true }
  | .cuu n =>
    { s with
      y := max (s.y - count n) (if s.top ≤ s.y then s.top else 0), pending := false }
  | .cud n =>
    { s with
      y := min (s.y + count n) (if s.y ≤ s.bot then s.bot else s.rows - 1), pending := false }
  | .cuf n =>
    { s with
      x := min (s.x + count n) (s.cols - 1), pending := false }
  | .cub n =>
    { s with
      x := s.x - count n, pending := false }
  | .cup row col =>
    { s with
      x := min (count col - 1) (s.cols - 1), y := s.rowAt row, pending := false }
  | .cha col =>
    { s with
      x := min (count col - 1) (s.cols - 1), pending := false }
  | .vpa row =>
    { s with
      y := s.rowAt row, pending := false }
  | .ed m =>
    s.erase fun x y =>
      (m.val = 0 && (y == s.y && decide (s.x ≤ x) || decide (s.y < y))) ||
        (m.val = 1 && (y == s.y && decide (x ≤ s.x) || decide (y < s.y))) ||
        m.val = 2
  | .el m =>
    s.erase fun x y =>
      y == s.y && ((m.val = 0 && decide (s.x ≤ x)) || (m.val = 1 && decide (x ≤ s.x)) || m.val = 2)
  | .il n =>
    if s.y < s.top ∨ s.bot < s.y then s
    else
      { s with
        cell := fun x y =>
          if s.y ≤ y ∧ y ≤ s.bot then
            if y < s.y + count n then blank s.pen else s.cell x (y - count n)
          else s.cell x y,
        x := 0, pending := false }
  | .dl n =>
    if s.y < s.top ∨ s.bot < s.y then s
    else
      { s with
        cell := fun x y =>
          if s.y ≤ y ∧ y ≤ s.bot then
            if y + count n ≤ s.bot then s.cell x (y + count n) else blank s.pen
          else s.cell x y,
        x := 0, pending := false }
  | .ich n =>
    { s with
      cell := fun x y =>
        if y = s.y ∧ s.x ≤ x then if s.x + count n ≤ x then s.cell (x - count n) y else blank s.pen
        else s.cell x y }
  | .dch n =>
    { s with
      cell := fun x y =>
        if y = s.y ∧ s.x ≤ x then
          if x + count n < s.cols then s.cell (x + count n) y else blank s.pen
        else s.cell x y }
  | .ech n => s.erase fun x y => y == s.y && decide (s.x ≤ x) && decide (x < s.x + count n)
  | .sgr attrs =>
    { s with pen := (if attrs.isEmpty then [Sgr.reset] else attrs).foldl Sgr.apply s.pen }
  | .decstbm t b =>
    if
        count t - 1 < (if b = 0 then s.rows else b) - 1 ∧
          (if b = 0 then s.rows else b) - 1 < s.rows then
      { s with
          top := count t - 1, bot := (if b = 0 then s.rows else b) - 1 }.home
    else s
  | .decsc => { s with saved := s.cursor }
  | .decrc => s.restore
  | .ri => s.reverseIndex
  | .set .cursor on => { s with modes := { s.modes with cursorVisible := on } }
  | .set .wrap on => { s with modes := { s.modes with wrap := on } }
  | .set .paste on => { s with modes := { s.modes with bracketedPaste := on } }
  | .set .sync _ => s
  | .set .alt on => if on then s.enterAlt else s.leaveAlt
  | .title _ text => { s with title := text }
  | .rep n =>
    match s.last with
    | some c => Nat.repeat (fun t => t.print c) (min (count n) (s.cols * s.rows)) s
    | none => s
  | .decstr =>
    { s with
      pen := {},
      modes :=
        { s.modes with
          wrap := true, origin := false, insert := false, cursorVisible := true, appCursor := false,
          appKeypad := false, cursorShape := 0 },
      top := 0, bot := s.rows - 1, saved := {}, g0 := false, g1 := false, so := false }
  | .ris =>
    { cols := s.cols, rows := s.rows, cell := fun _ _ => {}, x := 0, y := 0, pending := false,
      pen := {}, modes := {}, top := 0, bot := s.rows - 1, tabs := fun i => i % 8 == 0 && i != 0,
      saved := {}, main := none, title := s.title, bell := s.bell }
  | .designate g1 graphics => if g1 then { s with g1 := graphics } else { s with g0 := graphics }
  | .shift out => { s with so := out }
  | .scosc ps => if ps = [] then { s with saved := s.cursor } else s
  | .scorc ps => if ps = [] then s.restore else s
  | .memLock => if s.y < s.bot then { s with top := s.y } else s
  | .memUnlock => { s with top := 0 }
  | .underlineStyle k =>
    { s with
      pen :=
        if k = 0 then
          { s.pen with
            underline := false, doubleUnderline := false }
        else
          if k = 2 then
            { s.pen with
              underline := false, doubleUnderline := true }
          else
            if k ≤ 5 then
              { s.pen with
                underline := true, doubleUnderline := false }
            else s.pen }
  | .sub => s.print '\u2426'
  | .format c => s.attach c

/-- What a sequence does to a screen: a character becomes the one REP repeats, and any other
sequence leaves none, as xterm forgets it once a control or a sequence ends. -/
@[expose]
def Seq.apply (s : Screen) : Seq → Screen
  | .print c => s.print c
  | q => { Seq.act s q with last := none }

/-- `s` is what a terminal shows through its accessors: its size, each cell on the screen, the
cursor, the pen, the modes, the scroll region, which screen is shown, the title, the character
REP repeats and the character sets. -/
@[expose]
def Reads {V : Type} (colCount rowCount : V → Nat) (getRow : V → Nat → Row)
    (cursorPos : V → Nat × Nat) (getPen : V → Pen) (getModes : V → Modes) (stick : V → Sticky)
    (windowTitle : V → String) (repeats : V → Option Char) (v : V) (s : Screen) : Prop :=
  s.cols = colCount v ∧
    s.rows = rowCount v ∧
    (∀ y < s.rows, ∀ x < s.cols, s.cell x y = (getRow v y).getD x default) ∧
    s.x = (cursorPos v).1 ∧
    s.y = (cursorPos v).2 ∧
    s.pen = getPen v ∧
    s.modes = getModes v ∧
    s.top = (stick v).top ∧
    s.bot = (stick v).bot ∧
    s.main.isSome = (stick v).alt ∧
    s.title = windowTitle v ∧
    s.last = repeats v ∧ s.g0 = (stick v).g0 ∧ s.g1 = (stick v).g1 ∧ s.so = (stick v).so

/-- Two screens agree on everything a screen holds, each grid on the screen's cells. -/
@[expose]
def Same (a b : Screen) : Prop :=
  a.cols = b.cols ∧
    a.rows = b.rows ∧
    (∀ y < a.rows, ∀ x < a.cols, a.cell x y = b.cell x y) ∧
    a.x = b.x ∧
    a.y = b.y ∧
    a.pending = b.pending ∧
    a.pen = b.pen ∧
    a.modes = b.modes ∧
    a.top = b.top ∧
    a.bot = b.bot ∧
    (∀ x < a.cols, a.tabs x = b.tabs x) ∧
    a.saved = b.saved ∧
    (∀ g c,
      a.main = some (g, c) →
        ∃ g', b.main = some (g', c) ∧ ∀ y < a.rows, ∀ x < a.cols, g x y = g' x y) ∧
    (a.main = none → b.main = none) ∧
    a.title = b.title ∧ a.bell = b.bell ∧ a.last = b.last ∧ a.g0 = b.g0 ∧ a.g1 = b.g1 ∧ a.so = b.so

/-- A terminal and a sequence the model covers, through the terminal's accessors: every cell on
its screen is one column wide, insert mode is off and, when the sequence is a REP, which alone of
the set reads the character REP repeats, that character, if any, is printable and one column
wide. -/
@[expose]
def Plain {V : Type} (colCount rowCount : V → Nat) (getRow : V → Nat → Row) (getModes : V → Modes)
    (repeats : V → Option Char) (v : V) (s : Seq) : Prop :=
  (∀ y < rowCount v, ∀ x < colCount v, ((getRow v y).getD x default).width = 1) ∧
    (getModes v).insert = false ∧
    ((∀ c, repeats v = some c → Render.Printable c ∧ width c = 1) ∨ ∀ n, s ≠ .rep n)

/-! ### What linger keeps without drawing, and what it skips -/

/-- A sequence outside the model that linger keeps or skips: DECSCUSR (`CSI Ps SP q`) sets the
cursor's shape, which a repaint replays, and changes nothing a screen shows; a sixel image (`DCS
q … ST`), an APC string such as a kitty graphics command (`APC … ST`) and an OSC 8 hyperlink
(`OSC 8 ; params ; uri BEL`) are skipped as strings, so they change nothing a terminal shows. -/
inductive Kept where
  /-- DECSCUSR with shape `k`. -/
  | shape (k : Fin 7)
  /-- A sixel image's data. -/
  | sixel (data : List UInt8)
  /-- An APC string's data. -/
  | apc (data : List UInt8)
  /-- A hyperlink's parameters and URI. -/
  | hyperlink (params uri : List UInt8)

/-- The bytes of a kept or skipped sequence. -/
@[expose]
def Kept.bytes : Kept → List UInt8
  | .shape k => [0x1B, 0x5B] ++ dec k.val ++ [0x20, 0x71]
  | .sixel d => [0x1B, 0x50, 0x71] ++ d ++ [0x1B, 0x5C]
  | .apc d => [0x1B, 0x5F] ++ d ++ [0x1B, 0x5C]
  | .hyperlink p u => [0x1B, 0x5D, 0x38, 0x3B] ++ p ++ [0x3B] ++ u ++ [0x07]

/-- A string's data holds no ESC, CAN or SUB, so the string ends where its terminator is, and no
BEL, which rings in a DCS or APC string and ends a hyperlink. -/
@[expose]
def Kept.Ok : Kept → Prop
  | .shape _ => True
  | .sixel d | .apc d => ∀ b ∈ d, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A
  | .hyperlink p u => ∀ b ∈ p ++ u, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A

/-- The modes after a kept sequence: DECSCUSR sets the cursor's shape, and the others none. -/
@[expose]
def Kept.modes (m : Modes) : Kept → Modes
  | .shape k => { m with cursorShape := k }
  | _ => m

end Ref

end Terminal.Vt

namespace Terminal.Render

/-- Bytes sent to or read from a terminal. -/
abbrev Bytes := List UInt8

/-- `CSI ? 2026 h`, which opens a synchronized update: a terminal that knows DEC private mode 2026
holds what follows until the update closes, and shows it at once. -/
@[expose]
def syncBegin : Bytes := [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x32, 0x36, 0x68]

/-- `CSI ? 2026 l`, which closes a synchronized update: the terminal shows what it held. -/
@[expose]
def syncEnd : Bytes := [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x32, 0x36, 0x6C]

/-- The line a capture shows of a row: each cell's character and then its combining marks, every
one scrubbed (`scrub`), a wide character's shadow cell skipped, and the blanks at the row's end
dropped. -/
@[expose]
def rowLine (row : Vt.Row) : List Char :=
  ((row.toList.flatMap fun c =>
          if c.width == 0 then [] else scrub c.base :: c.marks.map scrub).reverse.dropWhile
      (· == ' ')).reverse

/-- A sequence linger itself writes to the terminal it runs on, in one of ECMA-48's forms. -/
inductive Write where
  /-- OSC 2, ended by BEL: the window title `text`. -/
  | title (text : List Char)
  /-- A control sequence: CSI, `?` when private, the parameters, the intermediate bytes and the
  final byte. -/
  | csi (priv : Bool) (params : List Nat) (inter : List UInt8) (final : UInt8)
  /-- An escape sequence: ESC, the intermediate bytes and the final byte. -/
  | esc (inter : List UInt8) (final : UInt8)
  /-- A control function of one byte. -/
  | control (byte : UInt8)

/-- The bytes of a write: a title's text in UTF-8, the parameters in decimal, separated by `;`. -/
@[expose]
def Write.bytes : Write → Bytes
  | .title text => [0x1B, 0x5D, 0x32, 0x3B] ++ text.flatMap String.utf8EncodeChar ++ [0x07]
  | .csi priv params inter final =>
    [0x1B, 0x5B] ++ (if priv then [0x3F] else []) ++ Vt.Ref.params params ++ inter ++ [final]
  | .esc inter final => 0x1B :: inter ++ [final]
  | .control byte => [byte]

/-- What linger writes to hand the terminal back as a client detaches, and nothing more: the reset
of each setting a program may have left that would hamper the shell after it. In order: ST
(`ESC \`), which ends a string the program left open; the main screen (`?1049l`); replace mode
(`4l`); the cursor shown (`?25h`) and in the terminal's own shape (`0 SP q`); bracketed paste off
(`?2004l`); mouse reports off (`?1000l`, `?1002l`, `?1003l` and their encoding, `?1006l`) and
focus reports off (`?1004l`); normal cursor keys (`?1l`) and keypad (`ESC >`); origin mode off
(`?6l`) and autowrap on (`?7h`); the whole screen to scroll (`CSI r`); ASCII in G0 and G1
(`ESC ( B`, `ESC ) B`), with G0 shifted in (SI); the cursor at the bottom left
(`CSI 999 ; 1 H`); the default pen (`SGR 0`); and the empty title. -/
@[expose]
def handback : List Write :=
  [.esc [] 0x5C, .csi true [1049] [] 0x6C, .csi false [4] [] 0x6C, .csi true [25] [] 0x68,
    .csi false [0] [0x20] 0x71, .csi true [2004] [] 0x6C, .csi true [1000] [] 0x6C,
    .csi true [1002] [] 0x6C, .csi true [1003] [] 0x6C, .csi true [1006] [] 0x6C,
    .csi true [1004] [] 0x6C, .csi true [1] [] 0x6C, .esc [] 0x3E, .csi true [6] [] 0x6C,
    .csi true [7] [] 0x68, .csi false [] [] 0x72, .esc [0x28] 0x42, .esc [0x29] 0x42, .control 0x0F,
    .csi false [999, 1] [] 0x48, .csi false [0] [] 0x6D, .title []]

end Terminal.Render

namespace Terminal.Title

/-- The most characters of a title linger writes. -/
@[expose]
def cap : Nat := 500

/-- The window title linger writes for `title`: its first `cap` characters, each scrubbed, so that
none ends the title or begins a sequence of its own. -/
@[expose]
def shown (title : String) : List Char := (title.toList.take cap).map Render.scrub

end Terminal.Title

namespace Terminal.Replay

/-- `out` is what streaming `plan` emits when each step of `next` may take `budget` bytes: the
chunks `next` returns until it reports the end, in order, each at most `budget` bytes long. -/
inductive Emits {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) :
    P → Render.Bytes → Prop where
  /-- The plan has nothing left to emit. -/
  | done {p : P} (h : next budget p = none) : Emits next budget p []
  /-- One step's chunk, then the rest of the stream. -/
  |
  step {p q : P} {chunk rest : Render.Bytes} (h : next budget p = some (chunk, q))
    (bounded : chunk.length ≤ budget) (more : Emits next budget q rest) :
    Emits next budget p (chunk ++ rest)

end Terminal.Replay

namespace Terminal.Mediation

open Terminal.Render

/-- The escape byte. -/
abbrev ESC : UInt8 := 0x1B

/-- Maximum retained bytes for one possible owned CSI request. -/
@[expose]
def csiCap : Nat := 128

/-- Maximum retained bytes for one possible owned OSC request. -/
@[expose]
def oscCap : Nat := 256

/-- Maximum retained bytes for one possible owned DCS request. -/
@[expose]
def dcsCap : Nat := 2048

/-- The state of the scanner between the pty and the presentation clients. Candidate buffers
are reversed, making byte-at-a-time accumulation O(1). Passthrough states retain no payload, but
the ESC that may begin a string's ST. DCS only enters its buffered state after `+q` or `$q`;
sixel (`DCS q`) therefore streams immediately. -/
inductive Scan where
  /-- Outside any sequence: every byte but ESC is released at once. -/
  | ground
  /-- After ESC, which is held until the next byte. -/
  | esc
  /-- After ESC and intermediate bytes, released to clients, until the final byte. -/
  | inter
  /-- A CSI sequence that may be owned, held within `csiCap` bytes. -/
  | csi (rev : Bytes)
  /-- An unowned CSI sequence, released byte by byte until its final byte. -/
  | csiPass
  /-- An OSC sequence that may be owned, held within `oscCap` bytes; `escSeen` marks a
  trailing ESC. -/
  | osc (rev : Bytes) (escSeen : Bool)
  /-- An unowned OSC sequence, released byte by byte until BEL or ST; `escSeen` marks an ESC
  held, which may begin ST. -/
  | oscPass (escSeen : Bool)
  /-- After `ESC P`, waiting for the `+` or `$` that may begin an owned request. -/
  | dcsIntro
  /-- After `ESC P` and `kind`, waiting for `q`. -/
  | dcsKind (kind : UInt8)
  /-- An XTGETTCAP or DECRQSS request held within `dcsCap` bytes; `escSeen` marks an ESC
  held outside the payload, which may begin ST. -/
  | dcs (kind : UInt8) (payloadRev : Bytes) (escSeen : Bool)
  /-- An unowned DCS, SOS, PM or APC string, released byte by byte until ST but for a BEL: `sos`
  marks SOS, whose BEL is data and reaches no client, and `rang` a BEL of another string, which
  clients are owed once the string ends; `escSeen` marks an ESC held, which may begin ST. -/
  | strPass (sos : Bool) (escSeen : Bool) (rang : Bool)
  /-- After a C1 byte within the sequence `inner`, which no client is shown, held for the byte
  after it. -/
  | c1 (inner : Scan)
  deriving Repr, DecidableEq, Inhabited

/-- The bytes the scanner holds that no client has seen yet, in the order they came: an ESC, a
candidate request, the start of a DCS, or the ESC that may begin a string's ST. -/
@[expose]
def Scan.held : Scan → Bytes
  | .esc => [ESC]
  | .csi rev => rev.reverse
  | .osc rev _ => rev.reverse
  | .oscPass escSeen => if escSeen then [ESC] else []
  | .dcsIntro => [ESC, 0x50]
  | .dcsKind kind => [ESC, 0x50, kind]
  | .dcs kind payloadRev escSeen =>
    [ESC, 0x50, kind, 0x71] ++ payloadRev.reverse ++ (if escSeen then [ESC] else [])
  | .strPass _ escSeen _ => if escSeen then [ESC] else []
  | .c1 inner => inner.held
  | .ground | .inter | .csiPass => []

/-- The bell the scanner owes clients: a BEL within a passed DCS, PM or APC string, which rang the
terminal and reaches clients once the string ends. -/
@[expose]
def Scan.owed : Scan → Bytes
  | .strPass _ _ rang => if rang then [0x07] else []
  | .c1 inner => inner.owed
  | _ => []

/-- The scanner retains at most its caps: the memory bound a session state keeps. -/
@[expose]
def Scan.Bounded : Scan → Prop
  | .csi rev => rev.length ≤ csiCap
  | .osc rev _ => rev.length ≤ oscCap
  | .dcs kind payloadRev escSeen =>
    ([ESC, 0x50, kind, 0x71] ++ payloadRev.reverse ++ (if escSeen then [ESC] else [])).length ≤
      dcsCap
  | .c1 inner => inner.Bounded
  | _ => True

/-- The command line a shell gives with a `C` mark, as the mediator read it: the bytes it
decoded, and whether they are all of it. A mark longer than `oscCap`, which the scanner releases
before it ends, or a value that stops decoding, gives the bytes read before that, not whole. -/
structure Cmdline where
  /-- The bytes of the command line, decoded, in order: empty when the mark gives none. -/
  bytes : Bytes := []
  /-- Whether `bytes` is the whole command line. -/
  whole : Bool := true
  deriving Repr, DecidableEq

/-- A semantic prompt mark, OSC 133, as a shell sends one around its prompt and each command it
runs, `ESC ] 133 ; <letter>`, possibly followed by `;` parameters, and ended by BEL or ST. -/
inductive Mark where
  /-- `A`: a prompt starts. -/
  | prompt
  /-- `B`: the prompt ends and the command's input starts. -/
  | input
  /-- `C`: the command runs and its output follows, with the command line its `cmdline_url=` or
  `cmdline=` parameter gives. -/
  | runs (cmdline : Cmdline)
  /-- `D`: the command finished, with the exit status its first parameter gives, when that is a
  decimal number. -/
  | finished (status : Option Nat)
  deriving Repr, DecidableEq

/-! ## What a mark says

A mark's parameters, read as a shell writes them: a `C` mark's command line, `cmdline_url=` and
the line as UTF-8 %-escaped text, or `cmdline=` and the line quoted as `printf %q` quotes it, and
a `D` mark's exit status, a decimal number. A value that stops decoding gives the bytes read
before it, not whole, so a command line tells less than the shell said, never something else. -/

/-- How a parameter's value ends: at the `;` that begins the next parameter, with the payload,
or where it stops decoding. -/
inductive Stop where
  /-- At the `;` that begins the next parameter: the value is whole. -/
  | semicolon
  /-- With the payload: the value is whole when the payload is. -/
  | payloadEnd
  /-- Where it stops decoding: what was read before is not the whole value. -/
  | broken

/-- A hexadecimal digit's value. -/
@[expose]
def hexDigit (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b - 0x30).toNat
  else
    if 0x41 ≤ b && b ≤ 0x46 then some (b - 0x37).toNat
    else if 0x61 ≤ b && b ≤ 0x66 then some (b - 0x57).toNat else none

/-- What follows `cmdline_url=` in a `C` mark, up to the `;` that ends it, with each `%` and two
hexadecimal digits decoded to the byte they stand for. A `%` without them stops it. -/
@[expose]
def urlValue : Bytes → Bytes × Stop
  | [] => ([], .payloadEnd)
  | 0x3B :: _ => ([], .semicolon)
  | 0x25 :: high :: low :: rest =>
    match hexDigit high, hexDigit low with
    | some h, some l => ((UInt8.ofNat (16 * h + l)) :: (urlValue rest).1, (urlValue rest).2)
    | _, _ => ([], .broken)
  | 0x25 :: _ => ([], .broken)
  | b :: rest => (b :: (urlValue rest).1, (urlValue rest).2)

/-- Where a `printf %q` word is read: outside quotes, within single quotes, or within ANSI-C
quotes, `$'…'`. -/
inductive Quoting where
  /-- Outside quotes. -/
  | bare
  /-- Within single quotes, which quote every byte up to the next `'`. -/
  | single
  /-- Within `$'…'`, whose backslash escapes stand for bytes. -/
  | ansi

/-- The byte an ANSI-C escape stands for, from the letter after its backslash. -/
@[expose]
def ansiLetter : UInt8 → Option UInt8
  | 0x61 => some 0x07
  | 0x62 => some 0x08
  | 0x65 => some 0x1B
  | 0x45 => some 0x1B
  | 0x66 => some 0x0C
  | 0x6E => some 0x0A
  | 0x72 => some 0x0D
  | 0x74 => some 0x09
  | 0x76 => some 0x0B
  | 0x5C => some 0x5C
  | 0x27 => some 0x27
  | 0x22 => some 0x22
  | 0x3F => some 0x3F
  | _ => none

/-- Whether a byte is an octal digit. -/
@[expose]
def octal (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x37

/-- Whether a byte outside quotes would end a shell word, quote or expand it, or is a control
character: what `printf %q` never writes unquoted. -/
@[expose]
def unquotable (b : UInt8) : Bool :=
  b < 0x20 || b == 0x7F || [0x20, 0x22, 0x24, 0x26, 0x28, 0x29, 0x3C, 0x3E, 0x60, 0x7C].contains b

/-- What follows `cmdline=` in a `C` mark, read, from where its quoting starts, as the one shell
word `printf %q` writes, in bash's style and in zsh's, up to the unquoted `;` that ends it: a
backslash quotes the byte after it, single quotes quote what they hold, and `$'…'` holds escapes,
a letter or three octal digits, each standing for one byte. A byte `%q` never writes unquoted
(`unquotable`), another escape or a quote that does not end stops it. -/
@[expose]
def wordValue : Quoting → Bytes → Bytes × Stop
  | .bare, [] => ([], .payloadEnd)
  | .bare, 0x3B :: _ => ([], .semicolon)
  | .bare, 0x5C :: b :: rest => (b :: (wordValue .bare rest).1, (wordValue .bare rest).2)
  | .bare, 0x24 :: 0x27 :: rest => wordValue .ansi rest
  | .bare, 0x27 :: rest => wordValue .single rest
  | .bare, b :: rest =>
    if b == 0x5C || unquotable b then ([], .broken)
    else (b :: (wordValue .bare rest).1, (wordValue .bare rest).2)
  | .single, [] => ([], .broken)
  | .single, 0x27 :: rest => wordValue .bare rest
  | .single, b :: rest => (b :: (wordValue .single rest).1, (wordValue .single rest).2)
  | .ansi, [] => ([], .broken)
  | .ansi, 0x27 :: rest => wordValue .bare rest
  | .ansi, 0x5C :: e :: rest =>
    match ansiLetter e with
    | some b => (b :: (wordValue .ansi rest).1, (wordValue .ansi rest).2)
    | none =>
      match rest with
      | d :: o :: tail =>
        if octal e && octal d && octal o then
          (UInt8.ofNat (64 * (e - 0x30).toNat + 8 * (d - 0x30).toNat + (o - 0x30).toNat) ::
              (wordValue .ansi tail).1,
            (wordValue .ansi tail).2)
        else ([], .broken)
      | _ => ([], .broken)
  | .ansi, [0x5C] => ([], .broken)
  | .ansi, b :: rest => (b :: (wordValue .ansi rest).1, (wordValue .ansi rest).2)

/-- A parameter's value as a command line: its bytes, whole when the value ended at a `;`, or
with a payload that is `whole`. -/
@[expose]
def cmdlineOfValue (whole : Bool) (value : Bytes × Stop) : Cmdline :=
  { bytes := value.1,
    whole :=
      match value.2 with
      | .semicolon => true
      | .payloadEnd => whole
      | .broken => false }

/-- `cmdline_url=`, the parameter that gives a command line as UTF-8 %-escaped text. -/
@[expose]
def urlParam : Bytes := [0x63, 0x6D, 0x64, 0x6C, 0x69, 0x6E, 0x65, 0x5F, 0x75, 0x72, 0x6C, 0x3D]

/-- `cmdline=`, the parameter that gives a command line quoted as `printf %q` quotes it. -/
@[expose]
def quotedParam : Bytes := [0x63, 0x6D, 0x64, 0x6C, 0x69, 0x6E, 0x65, 0x3D]

/-- The command line a `C` mark's parameters give, each after a `;`: the first `cmdline_url=`
parameter's value, %-decoded (`urlValue`), or `cmdline=` parameter's, unquoted (`wordValue`);
empty and whole when no parameter gives one. `whole` says whether the payload ended before the
scanner's cap. -/
@[expose]
def cmdlineOf (whole : Bool) : Bytes → Cmdline
  | [] => {}
  | 0x3B :: rest =>
    if urlParam.isPrefixOf rest then cmdlineOfValue whole (urlValue (rest.drop urlParam.length))
    else
      if quotedParam.isPrefixOf rest then
        cmdlineOfValue whole (wordValue .bare (rest.drop quotedParam.length))
      else cmdlineOf whole rest
  | _ :: rest => cmdlineOf whole rest

/-- Whether a byte is an ASCII digit. -/
@[expose]
def digit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- A number's value from its decimal digits, most significant first. -/
@[expose]
def decimal (digits : Bytes) : Nat := digits.foldl (fun n d => 10 * n + (d - 0x30).toNat) 0

/-- The exit status a `D` mark's parameters give: the first, when it is a decimal number. -/
@[expose]
def statusOf : Bytes → Option Nat
  | 0x3B :: rest =>
    let field := rest.takeWhile (· != 0x3B)
    if !field.isEmpty && field.all digit then some (decimal field) else none
  | _ => none

/-- The mark an OSC payload is: `133;`, a mark's letter, `A`, `B`, `C` or `D`, then nothing or `;`
and its parameters, which a `C` reads its command line from (`cmdlineOf`) and a `D` its exit
status (`statusOf`). `whole` says whether the payload ended before the scanner's cap. -/
@[expose]
def markOf (payload : Bytes) (whole : Bool) : Option Mark :=
  match payload with
  | 0x31 :: 0x33 :: 0x33 :: 0x3B :: letter :: params =>
    if params.head?.all (· == 0x3B) then
      if letter == 0x41 then some .prompt
      else
        if letter == 0x42 then some .input
        else
          if letter == 0x43 then some (.runs (cmdlineOf whole params))
          else if letter == 0x44 then some (.finished (statusOf params)) else none
    else none
  | _ => none

end Terminal.Mediation

namespace Terminal.Mediation

/-- Whether an OSC 9 text is a ConEmu sub-command instead of a notification: digits, then `;`, as
`4;1;50` reports progress. -/
@[expose]
def subcommand (text : List UInt8) : Bool :=
  !(text.takeWhile fun b => 0x30 ≤ b && b ≤ 0x39).isEmpty &&
    (text.dropWhile fun b => 0x30 ≤ b && b ≤ 0x39).head? == some 0x3B

/-- The text of the desktop notification an OSC payload posts, if it posts one: what follows
`9;`, as iTerm2 and Ghostty post it, unless that is a ConEmu sub-command, or what follows
`777;notify;`, its title and its body, joined by `: ` when it has both. -/
@[expose]
def noticeOf : List UInt8 → Option (List UInt8)
  | 0x39 :: 0x3B :: text => if subcommand text then none else some text
  | 0x37 :: 0x37 :: 0x37 :: 0x3B :: 0x6E :: 0x6F :: 0x74 :: 0x69 :: 0x66 :: 0x79 :: 0x3B :: rest =>
    let title := rest.takeWhile (· != 0x3B)
    let body := (rest.dropWhile (· != 0x3B)).drop 1
    some
      (if title.isEmpty then body
      else if body.isEmpty then title else title ++ [0x3A, 0x20] ++ body)
  | _ => none

/-- A state a program declares with ConEmu's progress report, OSC `9;4`, as Windows Terminal and
Ghostty read it too: the states of the Windows taskbar's progress indicator, which ConEmu's
report sets. -/
inductive Progress where
  /-- State 1: progress under way, with a percentage. -/
  | normal
  /-- State 2: an error stopped the progress; the indicator turns red. -/
  | error
  /-- State 3: under way, by an amount the program does not tell. -/
  | indeterminate
  /-- State 4: the progress is stopped, and may resume; the indicator turns yellow. -/
  | paused
  deriving Repr, DecidableEq, Inhabited

/-- Whether a progress state says the work goes on: normal and indeterminate progress do, as
the taskbar shows them moving; an error and a pause say the progress stopped, as the taskbar
shows them halted in red or yellow. -/
@[expose]
def Progress.underway : Progress → Bool
  | .normal | .indeterminate => true
  | .error | .paused => false

/-- The progress report an OSC payload is, if it is one: ConEmu's `9;4;`, then the state, one
digit from `0` to `4`, then nothing or `;` and the percentage. State 0 removes the progress
(`some none`); 1 to 4 set it; any other payload reports nothing. -/
@[expose]
def progressOf : List UInt8 → Option (Option Progress)
  | 0x39 :: 0x3B :: 0x34 :: 0x3B :: state :: rest =>
    if rest.head?.all (· == 0x3B) then
      if state == 0x30 then some none
      else
        if state == 0x31 then some (some .normal)
        else
          if state == 0x32 then some (some .error)
          else
            if state == 0x33 then some (some .indeterminate)
            else if state == 0x34 then some (some .paused) else none
    else none
  | _ => none

/-- After feeding a chunk to the mediator: the terminal, the scanner, the bytes released to
presentation clients, the replies to owned requests, and what the chunk told of its program. -/
structure Result (V : Type) where
  /-- The terminal after every byte of the chunk. -/
  vt : V
  /-- The scanner after the chunk, possibly holding an incomplete request. -/
  scan : Scan
  /-- Bytes released to presentation clients, in order. -/
  visible : Render.Bytes
  /-- Replies to owned requests, in order. -/
  replies : Render.Bytes
  /-- Whether the chunk rang the bell or posted a notification. -/
  asks : Bool := false
  /-- The text of the chunk's last notification, if it posted one. -/
  notice : Option Render.Bytes := none
  /-- The shell's marks the chunk completed, in order. -/
  marks : List Mark := []
  /-- The last progress report the chunk completed, if any: the state it sets, `none` when it
  removes the progress. -/
  progress : Option (Option Progress) := none
  /-- Whether the chunk added rows to the terminal's history. -/
  lines : Bool := false

/-- What two chunks fed one after the other give, `first` then `second`, fed where `first` left
the terminal and the scanner: where `second` leaves them, the bytes released to clients, the
replies and the marks of both, in order, that the chunks asked for someone when either did, the
later notification and progress report, or the earlier when the later chunk has none, and that
they added rows to the history when either did. -/
@[expose]
def Result.append {V : Type} (first second : Result V) : Result V where
  vt := second.vt
  scan := second.scan
  visible := first.visible ++ second.visible
  replies := first.replies ++ second.replies
  asks := first.asks || second.asks
  notice := second.notice.or first.notice
  marks := first.marks ++ second.marks
  progress := second.progress.or first.progress
  lines := first.lines || second.lines

end Terminal.Mediation

namespace Terminal.Stream

/-- A whole unit of terminal output, as ECMA-48 divides a stream and DEC's parser (vt100.net)
reads it: a printable ASCII character, a C0 control other than ESC, a control sequence (`CSI`,
with or without a private marker, `<`, `=`, `>` or `?`), an operating system command (`OSC`)
ended by BEL or by ST, a DCS, SOS, PM or APC string ended by ST, an escape sequence with a final
byte, or a control or escape sequence written with a byte raised to 8 bits. -/
inductive Token where
  /-- A printable ASCII character. -/
  | text (c : Char)
  /-- A C0 control other than ESC. -/
  | control (b : UInt8)
  /-- `CSI`, the private marker when there is one, parameters and a final byte. -/
  | csi (marker : Option UInt8) (params : List Nat) (final : UInt8)
  /-- `OSC` and a payload, ended by ST when `st`, else by BEL. -/
  | osc (payload : List UInt8) (st : Bool)
  /-- `ESC` and `P`, `X`, `^` or `_`, the data, and ST. -/
  | str (intro : UInt8) (data : List UInt8)
  /-- `ESC` and a final byte. -/
  | esc (final : UInt8)
  /-- The sequence `t` written with its byte at `i`, after its ESC, raised by 0x80, as a program
  writing 8 bits may write it: within a sequence a byte from A0 to FE reads as the byte 0x80 below
  it (`Vt.fold`), as xterm reads it and ECMA-48 §9 has it. -/
  | raised (t : Token) (i : Nat)

/-- The bytes of a token. -/
@[expose]
def Token.bytes : Token → List UInt8
  | .text c => [UInt8.ofNat c.toNat]
  | .control b => [b]
  | .csi m ps f => [0x1B, 0x5B] ++ m.toList ++ Vt.Ref.params ps ++ [f]
  | .osc p st => [0x1B, 0x5D] ++ p ++ (if st then [0x1B, 0x5C] else [0x07])
  | .str i d => [0x1B, i] ++ d ++ [0x1B, 0x5C]
  | .esc f => [0x1B, f]
  | .raised t i => t.bytes.modify i (· + 0x80)

/-- A token a program may write with a byte raised (`Token.raised`): a control sequence but REP,
or an escape sequence. -/
@[expose]
def Token.Raisable : Token → Prop
  | .csi m _ f => ¬(m = none ∧ f = 0x62)
  | .esc _ => True
  | _ => False

/-- A token as a program writes one: a character is printable ASCII, a control is no ESC, a
control sequence has a private marker, if any, from `<` to `?`, at most 16 parameters of at most
65535 and a final byte from `@` to `~`, a string's data holds no BEL, ESC, CAN or SUB and an OSC's
payload neither, and fits the 256 bytes the mediator holds of a possible request, `ESC ]` and an
ending ESC included; an escape sequence's final byte is from `0` to `~` and begins no control
sequence or string; and a raised token raises a byte after the ESC of a token it may raise. -/
@[expose]
def Token.Ok : Token → Prop
  | .text c => 0x20 ≤ c.toNat ∧ c.toNat < 0x7F
  | .control b => b < 0x20 ∧ b ≠ 0x1B
  | .csi m ps f =>
    (∀ b ∈ m, 0x3C ≤ b ∧ b ≤ 0x3F) ∧ ps.length ≤ 16 ∧ (∀ n ∈ ps, n ≤ 65535) ∧ 0x40 ≤ f ∧ f ≤ 0x7E
  | .osc p _ =>
    (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧ p.length + 3 ≤ Mediation.oscCap
  | .str i d =>
    (i = 0x50 ∨ i = 0x58 ∨ i = 0x5E ∨ i = 0x5F) ∧ ∀ b ∈ d, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A
  | .esc f => 0x30 ≤ f ∧ f ≤ 0x7E ∧ f ≠ 0x50 ∧ f ≠ 0x58 ∧ f ≠ 0x5B ∧ f ≠ 0x5D ∧ f ≠ 0x5E ∧ f ≠ 0x5F
  | .raised t i => t.Ok ∧ t.Raisable ∧ 1 ≤ i ∧ i < t.bytes.length

/-- The window title after a token: OSC 0 and OSC 2 (xterm's `ctlseqs`) set it to their text when
it is UTF-8, and `0` or `2` alone to the empty one; nothing else sets it, OSC 1, the icon name,
among them, nor RIS (`ESC c`), which keeps the title, as xterm does where ECMA-48 is silent. -/
@[expose]
def Token.retitle (title : String) : Token → String
  | .osc [0x30] _ | .osc [0x32] _ => ""
  | .osc (0x30 :: 0x3B :: rest) _ | .osc (0x32 :: 0x3B :: rest) _ =>
    (String.fromUTF8? ⟨rest.toArray⟩).getD title
  | _ => title

/-- The text of the notification a token posts: an OSC whose payload posts one (`noticeOf`). -/
@[expose]
def Token.notice : Token → Option (List UInt8)
  | .osc p _ => Mediation.noticeOf p
  | _ => none

/-- Whether a token asks for someone: BEL as a control, which a terminal executes, never a BEL
that ends a string, or a notification. -/
@[expose]
def Token.asks : Token → Bool
  | .control b => b == 0x07
  | t => t.notice.isSome

/-- The progress report a token makes: an OSC whose payload is one (`progressOf`). -/
@[expose]
def Token.progress : Token → Option (Option Mediation.Progress)
  | .osc p _ => Mediation.progressOf p
  | _ => none

/-- The progress a program has declared after a token: the state a report sets, none after one
that removes it, and what it was before any other token. -/
@[expose]
def Token.reprogress (p : Option Mediation.Progress) (t : Token) : Option Mediation.Progress :=
  t.progress.getD p

/-- The last notification a stream posts. -/
@[expose]
def notice (ts : List Token) : Option (List UInt8) := ts.foldl (fun n t => t.notice.or n) none

/-! ## The requests the terminal answers

A program asks its terminal what it is and what it shows, and reads the answer as input: the
mediator answers the requests below from linger's terminal, withholds them from every client, whose
terminal would answer too, and lets every other token through, each as its standard says. -/

/-- What a reply reads of the terminal once the request it answers has been fed: the cursor's
column and row, from 0, whether origin mode is set, the top row of the scroll region, from 0, and
the screen's width and height. -/
structure Seen where
  /-- The cursor's column and row, from 0. -/
  cursor : Nat × Nat
  /-- Whether origin mode (DECOM) is set. -/
  origin : Bool
  /-- The top row of the scroll region, from 0. -/
  top : Nat
  /-- The screen's width, in columns. -/
  cols : Nat
  /-- The screen's height, in rows. -/
  rows : Nat

/-- What a reply reads of a terminal, through the emulator's accessors. -/
@[expose]
def seenOf {V : Type} (colCount rowCount : V → Nat) (cursorPos : V → Nat × Nat)
    (getModes : V → Vt.Modes) (stick : V → Vt.Sticky) (v : V) : Seen :=
  { cursor := cursorPos v, origin := (getModes v).origin, top := (stick v).top, cols := colCount v,
    rows := rowCount v }

/-- The row a cursor position report gives, from 1: under origin mode from the scroll region's
top, a cursor above the region on its first row, and otherwise from the screen's top. -/
@[expose]
def Seen.reportRow (s : Seen) : Nat :=
  if s.origin then if s.cursor.2 < s.top then 1 else s.cursor.2 - s.top + 1 else s.cursor.2 + 1

/-- The control sequences the terminal owns, by their bytes, as `Token.csi` spells them: primary
device attributes, DA1 (`CSI c` and `CSI 0 c`); secondary device attributes, DA2 (`CSI > c` and
`CSI > 0 c`); a device status report, DSR (`CSI 5 n` and `CSI ? 5 n`); a cursor position report,
CPR (`CSI 6 n` and `CSI ? 6 n`); xterm's version query, XTVERSION (`CSI > q` and `CSI > 0 q`);
the text area's size in characters (`CSI 18 t`); and three it answers with nothing: the kitty
keyboard protocol's query (`CSI ? u`) and the title reports (`CSI 20 t` and `CSI 21 t`), which a
client's terminal would answer with what it shows, read by the program as typed. -/
@[expose]
def csiRequests : List (List UInt8) :=
  [[0x1B, 0x5B, 0x63], [0x1B, 0x5B, 0x30, 0x63], [0x1B, 0x5B, 0x3E, 0x63],
    [0x1B, 0x5B, 0x3E, 0x30, 0x63], [0x1B, 0x5B, 0x35, 0x6E], [0x1B, 0x5B, 0x3F, 0x35, 0x6E],
    [0x1B, 0x5B, 0x36, 0x6E], [0x1B, 0x5B, 0x3F, 0x36, 0x6E], [0x1B, 0x5B, 0x3E, 0x71],
    [0x1B, 0x5B, 0x3E, 0x30, 0x71], [0x1B, 0x5B, 0x31, 0x38, 0x74], [0x1B, 0x5B, 0x3F, 0x75],
    [0x1B, 0x5B, 0x32, 0x30, 0x74], [0x1B, 0x5B, 0x32, 0x31, 0x74]]

/-- The reply to a control sequence, by its bytes, from the terminal's version and what it shows
once the sequence has been fed: to DA1 a VT100 with advanced video, `CSI ? 1 ; 2 c`; to DA2 a
terminal of type 0, firmware version 0 and no hardware options, `CSI > 0 ; 0 ; 0 c`; to DSR that
the terminal is ready, `CSI 0 n`, or `CSI ? 0 n` to the private one; to CPR the cursor's row, as
`Seen.reportRow` gives it, and column, from 1, `CSI row ; column R`, with `?` after `CSI` to the
private one; to XTVERSION the terminal's name and version, `DCS > | linger <version> ST`, in
UTF-8; to `CSI 18 t` the text area's height and width, `CSI 8 ; rows ; columns t`; and nothing to
any other. -/
@[expose]
def csiReply (version : String) (s : Seen) (seq : List UInt8) : List UInt8 :=
  if seq = [0x1B, 0x5B, 0x63] ∨ seq = [0x1B, 0x5B, 0x30, 0x63] then
    [0x1B, 0x5B, 0x3F, 0x31, 0x3B, 0x32, 0x63]
  else
    if seq = [0x1B, 0x5B, 0x3E, 0x63] ∨ seq = [0x1B, 0x5B, 0x3E, 0x30, 0x63] then
      [0x1B, 0x5B, 0x3E, 0x30, 0x3B, 0x30, 0x3B, 0x30, 0x63]
    else
      if seq = [0x1B, 0x5B, 0x35, 0x6E] then [0x1B, 0x5B, 0x30, 0x6E]
      else
        if seq = [0x1B, 0x5B, 0x3F, 0x35, 0x6E] then [0x1B, 0x5B, 0x3F, 0x30, 0x6E]
        else
          if seq = [0x1B, 0x5B, 0x36, 0x6E] then
            [0x1B, 0x5B] ++ Vt.Ref.dec s.reportRow ++ [0x3B] ++ Vt.Ref.dec (s.cursor.1 + 1) ++
              [0x52]
          else
            if seq = [0x1B, 0x5B, 0x3F, 0x36, 0x6E] then
              [0x1B, 0x5B, 0x3F] ++ Vt.Ref.dec s.reportRow ++ [0x3B] ++
                Vt.Ref.dec (s.cursor.1 + 1) ++
                [0x52]
            else
              if seq = [0x1B, 0x5B, 0x3E, 0x71] ∨ seq = [0x1B, 0x5B, 0x3E, 0x30, 0x71] then
                [0x1B, 0x50, 0x3E, 0x7C] ++
                  ("linger " ++ version).toList.flatMap String.utf8EncodeChar ++
                  [0x1B, 0x5C]
              else
                if seq = [0x1B, 0x5B, 0x31, 0x38, 0x74] then
                  [0x1B, 0x5B, 0x38, 0x3B] ++ Vt.Ref.dec s.rows ++ [0x3B] ++ Vt.Ref.dec s.cols ++
                    [0x74]
                else []

/-- Whether bytes are a selection, any bytes but `;`, then `; ?`. -/
@[expose]
def selectionAsked : List UInt8 → Bool
  | [] => false
  | b :: rest => if b == 0x3B then rest == [0x3F] else selectionAsked rest

/-- Whether bytes are decimal digits, then `; ?`. -/
@[expose]
def digitsAsked : List UInt8 → Bool
  | [] => false
  | b :: rest => if b == 0x3B then rest == [0x3F] else 0x30 ≤ b && b ≤ 0x39 && digitsAsked rest

/-- Whether bytes are a colour's index, one decimal digit or more, then `; ?`. -/
@[expose]
def indexAsked : List UInt8 → Bool
  | [] => false
  | b :: rest => 0x30 ≤ b && b ≤ 0x39 && digitsAsked rest

/-- Whether an OSC payload is a query the terminal owns, one query per request, as xterm documents
them: a dynamic colour's, `1d ; ?` for `d` from 0 to 9, from the default foreground (OSC 10) to
the highlight's foreground (OSC 19), of which it answers the first three (`oscReply`); or one no
terminal answers to the program, which a client's terminal would answer from what it keeps for
its user, and linger's keeps none of it: a clipboard's, `52 ; <selection> ; ?`, the selection
holding no `;`, or a palette or special colour's, `4 ; <index> ; ?` or `5 ; <index> ; ?`. -/
@[expose]
def oscQuery : List UInt8 → Bool
  | 0x35 :: 0x32 :: 0x3B :: rest => selectionAsked rest
  | 0x34 :: 0x3B :: rest => indexAsked rest
  | 0x35 :: 0x3B :: rest => indexAsked rest
  | [0x31, d, 0x3B, 0x3F] => 0x30 ≤ d && d ≤ 0x39
  | _ => false

/-- `OSC 1 <selector> ; rgb:hhhh/hhhh/hhhh ST`, each `h` the digit `hex`. -/
@[expose]
def colourReply (selector hex : UInt8) : List UInt8 :=
  [0x1B, 0x5D, 0x31, selector, 0x3B, 0x72, 0x67, 0x62, 0x3A] ++ List.replicate 4 hex ++ [0x2F] ++
    List.replicate 4 hex ++
    [0x2F] ++
    List.replicate 4 hex ++
    [0x1B, 0x5C]

/-- The reply to an OSC query, by its payload: to the default foreground, background and cursor
colours' queries, `10 ; ?`, `11 ; ?` and `12 ; ?`, white text on black with a white cursor,
`rgb:ffff/ffff/ffff`, `rgb:0000/0000/0000` and `rgb:ffff/ffff/ffff`, each ended by ST whatever
ended the query; and nothing to any other. -/
@[expose]
def oscReply (payload : List UInt8) : List UInt8 :=
  if payload = [0x31, 0x30, 0x3B, 0x3F] then colourReply 0x30 0x66
  else
    if payload = [0x31, 0x31, 0x3B, 0x3F] then colourReply 0x31 0x30
    else if payload = [0x31, 0x32, 0x3B, 0x3F] then colourReply 0x32 0x66 else []

/-- Whether a byte may stand in an XTGETTCAP reply's echo of the names asked for: a hexadecimal
digit, of a name's hexadecimal spelling, or the `;` between two names. -/
@[expose]
def capByte (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x46) || (0x61 ≤ b && b ≤ 0x66) || b == 0x3B

/-- The reply to a DCS request, by its kind and payload: to XTGETTCAP (`DCS + q`) that no
capability it names is known, `DCS 0 + r`, then the names it asked for, of their hexadecimal
digits and `;` only (`capByte`), so that a reply never holds a byte that ends a line, and ST; and
to DECRQSS (`DCS $ q`) that the setting asked for is not valid, `DCS 0 $ r ST`. -/
@[expose]
def dcsReply (kind : UInt8) (payload : List UInt8) : List UInt8 :=
  if kind = 0x2B then [0x1B, 0x50, 0x30, 0x2B, 0x72] ++ payload.filter capByte ++ [0x1B, 0x5C]
  else [0x1B, 0x50, 0x30, 0x24, 0x72, 0x1B, 0x5C]

/-- Whether the terminal owns a token, answering it itself and withholding it from every client: a
control sequence of `csiRequests`, an OSC query (`oscQuery`), or an XTGETTCAP or DECRQSS
request, `DCS + q` or `DCS $ q` and a payload, that fits what the terminal holds of one,
`Mediation.dcsCap` bytes with its `ESC P`, kind, `q` and the ESC that begins its ST. A longer
request reaches the clients unanswered. A token written with a raised byte is owned as it reads. -/
@[expose]
def Token.owned : Token → Bool
  | .csi m ps f => csiRequests.contains (Token.csi m ps f).bytes
  | .osc p _ => oscQuery p
  | .str 0x50 (k :: 0x71 :: payload) =>
    (k == 0x2B || k == 0x24) && decide (payload.length + 5 ≤ Mediation.dcsCap)
  | .raised t _ => t.owned
  | _ => false

/-- The reply the terminal writes to the program for a token, from the terminal's version and
what it shows once the token has been fed: a control sequence's (`csiReply`), an OSC query's
(`oscReply`) and a DCS request's the terminal owns (`dcsReply`), a raised token's as it reads, and
nothing for any other token. -/
@[expose]
def Token.reply (version : String) (s : Seen) : Token → List UInt8
  | .csi m ps f => csiReply version s (Token.csi m ps f).bytes
  | .osc p _ => oscReply p
  | .str 0x50 (k :: 0x71 :: payload) =>
    if (k == 0x2B || k == 0x24) && decide (payload.length + 5 ≤ Mediation.dcsCap) then
      dcsReply k payload
    else []
  | .raised t _ => t.reply version s
  | _ => []

/-- The replies the terminal of version `version` writes for a stream fed from `v`, in order: each
token's, from what the terminal shows once that token has been fed (`Token.reply`). -/
@[expose]
def replies {V : Type} (feed : V → List UInt8 → V) (colCount rowCount : V → Nat)
    (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes) (stick : V → Vt.Sticky)
    (version : String) : V → List Token → List UInt8
  | _, [] => []
  | v, t :: ts =>
    t.reply version (seenOf colCount rowCount cursorPos getModes stick (feed v t.bytes)) ++
      replies feed colCount rowCount cursorPos getModes stick version (feed v t.bytes) ts

/-- The shell's mark a token completes: an OSC whose payload is one (`Mediation.markOf`), read
whole. -/
@[expose]
def Token.mark : Token → Option Mediation.Mark
  | .osc p _ => Mediation.markOf p true
  | _ => none

/-- What the clients see of a stream fed from `v`, a terminal that holds `last` for REP: each
token as written, but a request the terminal owns, which they never see, REP (`CSI n b`,
unmarked), SUB and a token written with a raised byte. They see a REP as the character the
terminal repeats, then a REP of one fewer, so that each draws what the terminal draws whatever
character it holds itself: that character, at most as many times as the terminal has cells as the
REP comes, and nothing when the terminal holds none. They see SUB as CAN, which cancels nothing
between tokens, and `␦`, which the terminal draws for SUB, so that each draws `␦` whatever it would
draw for SUB itself; and a token written with a raised byte as the terminal reads it, its byte
lowered, whether or not a client folds it. A character token is the one the next REP repeats, and
any other token leaves none. -/
@[expose]
def visible {V : Type} (feed : V → List UInt8 → V) (colCount rowCount : V → Nat) :
    V → Option Char → List Token → List UInt8
  | _, _, [] => []
  | v, _, .text c :: ts =>
    (Token.text c).bytes ++ visible feed colCount rowCount (feed v (Token.text c).bytes) (some c) ts
  | v, last, .csi none ps 0x62 :: ts =>
    (match last with
      | some c =>
        String.utf8EncodeChar (Render.scrub c) ++
          (if 2 ≤ min (Vt.Ref.count (ps.headD 0)) (colCount v * rowCount v) then
            Vt.Ref.csi [min (Vt.Ref.count (ps.headD 0)) (colCount v * rowCount v) - 1] 0x62
          else [])
      | none => []) ++
      visible feed colCount rowCount (feed v (Token.csi none ps 0x62).bytes) none ts
  | v, _, .control 0x1A :: ts =>
    [0x18] ++ String.utf8EncodeChar '\u2426' ++
      visible feed colCount rowCount (feed v (Token.control 0x1A).bytes) none ts
  | v, _, .raised t i :: ts =>
    (if t.owned then [] else t.bytes) ++
      visible feed colCount rowCount (feed v (Token.raised t i).bytes) none ts
  | v, _, t :: ts =>
    (if t.owned then [] else t.bytes) ++ visible feed colCount rowCount (feed v t.bytes) none ts

end Terminal.Stream
