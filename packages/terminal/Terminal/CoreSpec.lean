module

public import Terminal.CoreSpec.Width

public section

/-! # What terminal headlines are stated in

The values a terminal shows (colours, pens, cells, rows, modes and the screen settings a
repaint keeps), the bytes it is fed and the brackets of a synchronized update, the sequences
linger itself writes to the terminal it runs on, its titles, its handback and the input quiet
that returns the keys to the person's own (`Terminal.Keys.quiet`), the rows a history
keeps and the output that may ask to erase it, output that acts on nothing yet, the marks a shell
sends around its prompt and its commands, and predicates over the emulator's operations, which
they take as parameters;
the wrong parts the kills put in place of the toolkit's are in `Terminal.CoreSpec.Wrong`, and the
keys a terminal sends, as the sequences a program writes set them, in `Terminal.CoreSpec.Keys`.
Bodies are exposed: each definition here is its own specification.

`Live` is the least set of states containing a fresh emulator and closed under what a live
session does to one: feed pty bytes, resize on attach, forget partial parser state (what a
checkpoint save and load does) and come off disk through the decoder's door. Headline theorems
about repainting and checkpoints assume it of the terminals involved. Every state a program
can hold satisfies it: a fresh screen and the decoder are the only doors, and the session
transformers the only ways forward (`packages/terminal/Terminal/CoreCode/Vt.lean` lists them). It does not say a
scrollback row is the screen's width: a resize leaves the scrollback at its old width.

`Shows` compares the screens two terminals show, through the emulator's accessors, so no
definition here names how the emulator stores a state. What else a repaint leaves its receiver
holding, `Restores`, reads what clients are shown of later output, and is stated with it in
`Terminal.CoreSpec.Classes`: what any receiver holds, what one as tall as the terminal holds, and
what a live receiver of a live terminal's size holds: the screen, and, between control
sequences, that no later output tells the two apart, which reaches what the emulator reads and no
accessor shows, such as a tab stop or the cursor DECSC saved.

`Relayed` is what the fit at the decoder's door makes of a record other widths laid out: each line
that holds a row these widths do not lay out so is printed anew (`Ref.relay`), and each cursor goes
where its cell goes.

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

/-- One grid cell. The decoder's door lays out every row it loads, the history's too, as the
emulator lays out the rows it writes. -/
structure Cell where
  /-- The character drawn; a blank in a shadow cell. -/
  base : Char := ' '
  /-- Combining characters drawn with `base`, and a flag's second regional indicator, usually
  none; printing attaches at most eight. -/
  marks : List Char := []
  /-- Display columns: 1, or 2 for the leading cell of a wide character and 0 for the shadow
  cell to its right. -/
  width : Nat := 1
  /-- The colours and attributes the cell is drawn with. -/
  pen : Pen := {}
  deriving Repr, DecidableEq, Inhabited

/-- One screen row of cells. -/
abbrev Row := Array Cell

/-- How a row's line ends at its last column: with the row, or running on into the row below, as
a terminal keeps a wrap to join the rows into one line when it copies or reflows them. -/
inductive End where
  /-- The line ends with the row. -/
  | hard
  /-- The line runs through the row's last cell into the first cell of the row below: a print past
  the last column under autowrap left it so. -/
  | soft
  /-- The row's last cell is a pad, not part of the line, which runs on into the row below: a
  character two columns wide that did not fit in the last column wrapped early and left it. -/
  | padded
  deriving Repr, DecidableEq, Inhabited

/-- A mouse report's encoding, as a DEC private mode selects it (xterm's `ctlseqs`): none, X10's
bytes, or UTF-8 (1005), SGR's (1006), urxvt's (1015) or SGR's in pixels (1016). -/
inductive Encoding where
  /-- No mode selects one: X10's bytes. -/
  | none
  /-- 1005: UTF-8. -/
  | utf8
  /-- 1006: SGR's. -/
  | sgr
  /-- 1015: urxvt's. -/
  | urxvt
  /-- 1016: SGR's, in pixels. -/
  | pixels
  deriving Repr, DecidableEq, Inhabited

/-- The DEC private mode that selects an encoding, and 0 for none. -/
@[expose]
def Encoding.mode : Encoding → Nat
  | .none => 0
  | .utf8 => 1005
  | .sgr => 1006
  | .urxvt => 1015
  | .pixels => 1016

/-- The encoding a DEC private mode selects, if it selects one. -/
@[expose]
def Encoding.ofMode : Nat → Option Encoding
  | 1005 => some .utf8
  | 1006 => some .sgr
  | 1015 => some .urxvt
  | 1016 => some .pixels
  | _ => Option.none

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
  /-- Mouse tracking: 0 when off, else the last enabled of private modes 9, 1000, 1002 and
  1003. -/
  mouse : Nat := 0
  /-- The mouse reports' encoding, the last selected (private modes 1005, 1006, 1015, 1016). -/
  mouseEncoding : Encoding := .none
  /-- Focus reporting (private mode 1004). -/
  focusEvents : Bool := false
  /-- The cursor's shape, as DECSCUSR (`CSI Ps SP q`) sets it: 0 for the terminal's own
  default, then a blinking or steady block (1, 2), underline (3, 4) or bar (5, 6). -/
  cursorShape : Fin 7 := 0
  /-- The cursor blinks (private mode 12, and DECSCUSR's odd shapes and 0). It starts steady, as
  xterm 414 starts its cursor and `xterm-256color`'s `Se` (`CSI 2 SP q`) leaves it: a variation
  point, as Ghostty 1.4.0 and kitty 0.51.1 start theirs blinking. -/
  cursorBlink : Bool := false
  /-- Reverse video, the whole screen's (DECSCNM, private mode 5). -/
  reverseVideo : Bool := false
  /-- A synchronized update is open (private mode 2026). -/
  synchronized : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- What XTSAVE (`CSI ? Pm s`) keeps of the modes for XTRESTORE (`CSI ? Pm r`), a slot for each
mode, as xterm's `ctlseqs` saves and restores each one apart, one deep, every one off until a save:
the cursor keys (1), reverse video (5), origin mode (6), autowrap (7), the cursor's blinking (12)
and its visibility (25), the keypad (66), focus reports (1004) and bracketed paste (2004), as
Ghostty 1.4.0, VTE 0.84.3 and xterm 414 save them, where kitty 0.51.1 saves neither 12 nor 66 and
tmux 3.8a has no XTSAVE; the mouse protocol as X10's mode saves it (9) and as 1000 to 1003 save it,
apart, each the protocol on when it was saved; and the encoding (1005, 1006, 1015 and 1016 alike).
The mouse's slots are xterm's: a variation point, as Ghostty and VTE keep a slot for each mode's
number, and kitty one for 1000, 1002 and 1003 and one for 1005, 1006 and 1015. None is kept for the
alternate screens, as kitty keeps none, where Ghostty, VTE and xterm save which is shown. A slot is
off after RIS as before a save, as VTE holds it: a variation point, as Ghostty and kitty hold each
mode's default there. -/
structure Slots where
  /-- DECCKM's slot (1). -/
  appCursor : Bool := false
  /-- DECSCNM's slot (5). -/
  reverseVideo : Bool := false
  /-- DECOM's slot (6). -/
  origin : Bool := false
  /-- DECAWM's slot (7). -/
  wrap : Bool := false
  /-- The blinking cursor's slot (12). -/
  cursorBlink : Bool := false
  /-- DECTCEM's slot (25). -/
  cursorVisible : Bool := false
  /-- The keypad's slot (66). -/
  appKeypad : Bool := false
  /-- Focus reports' slot (1004). -/
  focusEvents : Bool := false
  /-- Bracketed paste's slot (2004). -/
  bracketedPaste : Bool := false
  /-- The mouse protocol X10's mode saved (9). -/
  x10 : Nat := 0
  /-- The mouse protocol 1000 to 1003 saved. -/
  mouse : Nat := 0
  /-- The encoding 1005, 1006, 1015 or 1016 saved. -/
  mouseEncoding : Encoding := .none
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
30 separators, so that it has at most 30 parameters, before any other byte below 0x80 in ground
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
        if fold b = 0x62 then acts && decide (seps < 30)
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
(`h`, `l`), with DECSED and DECSEL (`J`, `K`) and with XTRESTORE and XTSAVE (`r`, `s`), such as
xterm's XTSMGRAPHICS (`CSI ? 1 ; 1 ; 0 S`), XTSHIFTESCAPE (`CSI > Ps s`), XTRMTITLE (`CSI > Pm T`)
and XTQFMTKEYS (`CSI > Pp g`), whose final bytes are those of SU, DECSC, SD and TBC; or one with
none, the final byte `T` and more than one parameter, xterm's XTHIMOUSE, whose final byte is
SD's. -/
@[expose]
def Unimplemented (marker : Option UInt8) (params : List Nat) (final : UInt8) : Prop :=
  0x40 ≤ final ∧
    final ≤ 0x7E ∧
    ((∃ k,
        marker = some k ∧
          0x3C ≤ k ∧
          k ≤ 0x3F ∧
          ¬(k = 0x3F ∧
              (final = 0x68 ∨
                final = 0x6C ∨ final = 0x4A ∨ final = 0x4B ∨ final = 0x72 ∨ final = 0x73))) ∨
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

/-- The states a session's terminal passes through from `v`, given the emulator's operations:
`v` itself, and a state those steps reach fed bytes, resized or with its partial parser state
forgotten. -/
inductive Steps {S : Type} (feed : S → List UInt8 → S) (resize : S → Nat → Nat → S)
    (quiesce : S → S) (v : S) : S → Prop where
  /-- No step. -/
  | refl : Steps feed resize quiesce v v
  /-- Pty output fed to a state the steps reach. -/
  |
  feed {w : S} (h : Steps feed resize quiesce v w) (bytes : List UInt8) :
    Steps feed resize quiesce v (feed w bytes)
  /-- A resize of a state the steps reach. -/
  |
  resize {w : S} (h : Steps feed resize quiesce v w) (cols rows : Nat) :
    Steps feed resize quiesce v (resize w cols rows)
  /-- A state the steps reach, with its partial parser state forgotten. -/
  | quiesce {w : S} (h : Steps feed resize quiesce v w) : Steps feed resize quiesce v (quiesce w)

/-- **A history's counts tell how it changed** from the state `v` to the state `w`, of the history
`scrollback` holds, oldest first, and its counts of rows pushed onto it (`pushes`), of its newest
rows taken back onto the screen (`takes`) and of its erasures whole (`erases`): no count goes down,
the history `w` holds ends the history `v` held less as many of its newest rows as the takes rose,
followed by as many rows as the pushes rose, and a history none of whose counts moved is the
history it was. -/
@[expose]
def Counted {S : Type} (scrollback : S → List Row) (pushes takes erases : S → Nat) (v w : S) :
    Prop :=
  pushes v ≤ pushes w ∧
    takes v ≤ takes w ∧
    erases v ≤ erases w ∧
    (∃ added : List Row,
      added.length = pushes w - pushes v ∧
        scrollback w <:+
          (scrollback v).take ((scrollback v).length - (takes w - takes v)) ++ added) ∧
    (pushes w = pushes v → takes w = takes v → erases w = erases v → scrollback w = scrollback v)

/-- `u` shows the screen `v` shows, as the emulator's accessors read it: the screen's size, each
of its rows, the cursor and the `Sticky` fields. -/
@[expose]
def Shows {S : Type} (colCount rowCount : S → Nat) (getRow : S → Nat → Row)
    (cursorPos : S → Nat × Nat) (stick : S → Sticky) (v u : S) : Prop :=
  colCount u = colCount v ∧
    rowCount u = rowCount v ∧
    (∀ y < rowCount v, getRow u y = getRow v y) ∧ cursorPos u = cursorPos v ∧ stick u = stick v

/-- A cell a resize keeps as it is: one column wide, a printable character of one column, and at
most eight marks, each printable and of no width. -/
@[expose]
def Cell.Plain (c : Cell) : Prop :=
  c.width = 1 ∧
    Render.Printable c.base ∧
    Ref.width c.base = 1 ∧ c.marks.length ≤ 8 ∧ ∀ m ∈ c.marks, Render.Printable m ∧ Ref.width m = 0

/-- Row `u` keeps row `w` as a screen `cols` columns wide shows it: `u` has `cols` cells, each
plain cell of `w` among them is in `u` as it was, and each column past `w`'s end holds a blank
cell. It leaves open what `u` holds where `w` holds a cell that is not plain: a wide character,
which `PairsKept` keeps whole where it fits, or a cell a repaint cannot reproduce, which the
emulator repairs. -/
@[expose]
def RowKept (cols : Nat) (w u : Row) : Prop :=
  u.size = cols ∧
    ∀ x < cols,
      (x < w.size → (w.getD x default).Plain → u.getD x default = w.getD x default) ∧
        (w.size ≤ x → u.getD x default = {})

/-- Row `u` keeps each whole wide character of row `w` within its first `cols` columns: a cell two
columns wide followed by its shadow is in `u` as it was. -/
@[expose]
def PairsKept (cols : Nat) (w u : Row) : Prop :=
  ∀ x,
    x + 1 < cols →
      (w.getD x default).width = 2 →
      (w.getD (x + 1) default).width = 0 →
      u.getD x default = w.getD x default ∧ u.getD (x + 1) default = w.getD (x + 1) default

/-- What a resize from `v` to `u` keeps, as xterm 414's `ScreenResize` and tmux 3.8's
`screen_resize_y` keep it of the main screen: the history, then the rows through the cursor's
row, in order, less only the rows below the cursor that a shrink drops first. With `y` the
cursor's row, `k` the rows above it that leave the top and `p` the history's newest rows that a
grow takes back onto the top, the cursor's row becomes `y + p - k`; each row keeps the history
row or the old row it now shows (`RowKept`), and an old row's whole wide characters
(`PairsKept`); and the history becomes the old one less those `p` rows, followed by the `k` rows,
of which it keeps the newest `cap`. The alternate screen keeps no history, as in tmux: it takes no
rows back and drops the rows that leave it, while the main screen behind it takes back as many of
the history's newest rows as the screen grew, or all it holds, and may move rows into it. -/
@[expose]
def Resized {S : Type} (cap : Nat) (colCount rowCount : S → Nat) (getRow : S → Nat → Row)
    (cursorPos : S → Nat × Nat) (scrollback : S → List Row) (stick : S → Sticky) (v u : S) : Prop :=
  let y := (cursorPos v).2
  let H := scrollback v
  let k := y + 1 - rowCount u
  let p := if (stick v).alt then 0 else min (rowCount u - rowCount v) H.length
  (cursorPos u).2 = y + p - k ∧
    (∀ i < rowCount u,
      RowKept (colCount u)
        (if i < p then H.getD (H.length - p + i) #[]
        else if i - p + k < rowCount v then getRow v (i - p + k) else #[])
        (getRow u i)) ∧
    (∀ i < rowCount u,
      p ≤ i → i - p + k < rowCount v → PairsKept (colCount u) (getRow v (i - p + k)) (getRow u i)) ∧
    ((stick v).alt = false →
      scrollback u = newest cap (H.take (H.length - p) ++ (List.range k).map (getRow v))) ∧
    ((stick v).alt = true →
      ∃ added,
        scrollback u =
          newest cap (H.take (H.length - min (rowCount u - rowCount v) H.length) ++ added))

/-! ## A reference model of the core sequences

What each sequence of a small standard set does to an abstract screen, written from the terminals
and the standards below rather than from the emulator. Linger's own bounds come first: no input does
unbounded work. Within them, a sequence means first what Ghostty, kitty, VTE and tmux agree on, each
that implements it; where they split, what the terminfo entry linger advertises to its programs,
`xterm-256color`, says or implies of it; then what the standard that defines it says; and where none
of these picks, the sequence is a variation point, named with linger's choice and the members on
each side. The standards are ECMA-48 (5th edition, 1991) for the controls and control functions, REP
among them; DEC STD 070 and the VT510 manual for the deferred wrap, the margins, DECSC, origin mode,
the character sets and DECSTR, with the VT100 User Guide's table of DEC Special Graphics; the VT520
manual for the cursor's shapes (DECSCUSR) and for the background an erase leaves (DECECM); xterm's
`ctlseqs` (Thomas Dickey) for the private modes, the mouse's among them, XTSAVE and the OSC titles;
kitty's underline styles for SGR's `4:` forms; and Unicode's UAX #11 and UAX #44 for the columns a
character takes (`width`). The members are Ghostty 1.4.0, kitty 0.51.1, VTE 0.84.3, tmux 3.8a and
xterm 414, which is cited as evidence and decides nothing alone. A screen is its cells, as a
function of column and row, how each row ends, the cursor, its hold and its deferred wrap, the pen,
the modes, the scroll region, the tab stops, what DECSC saved for each screen, the screen not shown,
the title, whether the bell rang, the character REP repeats, the character sets, what XTSAVE saved
of the modes and the history.

The deferred wrap is DEC's (DEC STD 070, D.6): a print in the last column leaves the cursor there,
held on the glyph it laid, and under autowrap (DECAWM) arms a wrap, D.6's Last Column Flag, which
the next print resolves by wrapping first when autowrap is on. With autowrap off, a print in the
last column overwrites it and arms nothing, as D.6 has it, and a mark after it joins the glyph it
laid, as Unicode has a mark follow its base and Ghostty, kitty and VTE join it, where tmux joins the
glyph before. Every cursor movement but a tab drops the hold and the wrap, a backspace moving back
a column from the last as from any other, and so do an erase and an insertion or deletion of
characters or lines, as D.6 resets the flag and Ghostty and xterm drop it, where kitty, tmux and
VTE keep it through some of them and kitty and tmux back up from it only onto the last column
(`Screen.erase`, `Screen.backspace`); a tab keeps both (`Screen.tab`). D.6 also resets the flag at
the reset of autowrap, where the model keeps the wrap, as Ghostty, kitty, VTE and tmux keep it, so
that a print once autowrap is set again wraps first. The members split twice where D.6 decides:
after autowrap is set again, a print over a hold laid with autowrap off overwrites the last column,
as D.6 and tmux have it, where Ghostty, kitty, VTE and xterm, which arm the wrap with autowrap off
too, wrap first; and with autowrap off, a print over an armed wrap overwrites the last column, as
D.6 has a print there overwrite it and Ghostty, kitty and VTE do, where tmux drops the print, and
the wrap stays armed, as all four keep it. SUB prints `␦`, which resolves the wrap as any print
does.

A row ends as its wrap left it (`End`). A wrap ends the row the cursor leaves soft, its line
running on into the row the cursor moves to, or padded, where a glyph of two columns that does not
fit in the last column wraps early and leaves a pad there (`WrapsEarly`). A row ends hard when its
last cell is erased, by an erase that reaches it or by DCH, when SD, RI or IL moves it to the
region's bottom, and when DL brings it up from there. A row keeps how it ends when the row below
leaves or moves away: the row above a region a scroll moves, the row above the cursor's when IL or
DL moves that row, the row a scroll at the region's bottom leaves over the blank one, and the
history's newest row, which the main screen's row 0 continues, when RI, SD, IL or DL moves row 0
away. A padded end keeps its pad only before a glyph of two columns (`padsBefore`) and ends soft
once the row below stops beginning with one. Rows that move together keep how they end, into the
history too; content written into a row's last cell keeps how the row ends, a print over a pad
ending it soft. A wrap on the last row under the region, where the cursor stays, ends no row soft.
No row scrolls off the top of the main screen without entering its history, whatever the bottom
of a region whose top is row 0, as Ghostty, kitty, VTE, tmux and xterm do; DL drops the rows it
deletes. A region below the top pushes nothing, where tmux also pushes its top row: the history
holds only the rows that left the top of the main screen, in order, and a row pushed from
mid-screen, above rows still shown, would come out of order in the history an attach paints.

Where the model departs from a standard, or from a member that reads a sequence otherwise, it says
so: under origin mode, DECRC and leaving the alternate screen (1049) restore a row saved outside the
scroll region, as Ghostty, kitty, VTE and tmux restore it, where the VT510's DECOM entry says the
cursor "cannot move outside of the margins"; RIS blanks the alternate screen and leaves nothing
saved for it, as ECMA-48's initial state has it, where xterm keeps what DECSC saved for it, and the
screen when RIS comes on the main one; REP repeats its character at most a screenful of times, by
linger's bound that no input does unbounded work, wrapping as Ghostty, kitty and xterm wrap it,
where xterm repeats it as often as it is asked and VTE and tmux stop at the line's end, and nothing
after a format character xterm does not ignore, such as U+180E, where xterm repeats the one before
it; DECSTR resets the whole pen and saves a homed cursor with no wrap pending, as DEC STD 070 says,
where xterm keeps faint, struck-through and doubly underlined text and the pending wrap; SGR's `4:`
forms set an underline, as Ghostty, kitty, VTE and tmux read them, where xterm ignores them; DEC
Special Graphics draws `_` as a space, the blank of the VT100's table, as VTE draws it, where xterm
leaves the cell empty, kitty draws a no-break space and Ghostty and tmux draw the `_`; synchronized
output (2026) changes nothing a screen shows but its mode, which VTE and xterm do not keep; XTSAVE
leaves the alternate screens unsaved, as kitty does, where Ghostty, VTE and xterm save which is
shown; SCORC with a parameter ends at its final byte, as ECMA-48 ends a sequence, and restores the
cursor, as DEC STD 070 ignores a parameter a function does not implement (3.5.1.3) and Ghostty, VTE
and tmux read it, where kitty ignores the sequence and xterm reads on past it as the same sequence;
and a control sequence of more than 30 parameters does nothing, where xterm acts on it, its 30th
parameter's digits running on past further separators. Text, wide characters, marks, flags and
insert mode among it, is typed as `Screen.type` types it. The pen keeps no underline colour (SGR
58), so a repaint, as on a reattach, shows a coloured underline in the default colour.

How a row ends departs from three members at an edge of the principle: Ghostty and xterm keep a
row soft after EL 1 from its last column and harden it after ECH short of that column, and Ghostty
hardens every row IL, DL, SD and RI move, and every row SU moves but in a region that starts at the
main screen's top or fills the alternate screen; kitty hardens a row whose last cell a print writes
and loses how a row ends to ICH; xterm keeps a row soft after EL 2; and all three end the last row
under the region soft at a wrap there. -/

namespace Ref

/-- What DECSC (`ESC 7`) saves, as the VT510 says: the cursor's position, its hold and its deferred
wrap, the pen, origin mode and the character sets, G0, G1 and the shift state. A screen whose
cursor DECSC has not saved holds the default, which DECRC restores as the VT510 says it restores
when nothing was saved: the cursor home, origin mode off, every attribute off and ASCII in use, as
xterm 414 and Ghostty 1.4.0 restore it, where kitty 0.51.1 keeps the pen. -/
structure Saved where
  /-- The saved column, from 0. -/
  x : Nat := 0
  /-- The saved row, from 0. -/
  y : Nat := 0
  /-- The saved hold. -/
  pending : Bool := false
  /-- The saved deferred wrap. -/
  armed : Bool := false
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

/-- What DECSC saved, keeping only the cursor's position, its hold, its deferred wrap and the pen,
with origin mode `origin` and ASCII in G0 and G1, G0 shifted in. -/
@[expose]
def Saved.plain (origin : Bool) (s : Saved) : Saved :=
  { x := s.x, y := s.y, pending := s.pending, armed := s.armed, pen := s.pen, origin }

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
  /-- How each row ends, by row, from 0. -/
  ends : Nat → End := fun _ => .hard
  /-- The cursor's column, from 0. -/
  x : Nat
  /-- The cursor's row, from 0. -/
  y : Nat
  /-- A print in the last column left the cursor held on the glyph it laid. -/
  pending : Bool
  /-- The cursor stands past the last column, DEC STD 070's Last Column Flag, so that under autowrap
  the next print starts the next row. -/
  armed : Bool := false
  /-- The pen new text is drawn with. -/
  pen : Pen
  /-- The modes. -/
  modes : Modes
  /-- The scroll region's top row, from 0. -/
  top : Nat
  /-- The scroll region's bottom row, from 0, inclusive. -/
  bot : Nat
  /-- The tab stops, by column: one set for both screens, as a DEC terminal has one, and as xterm
  414, Ghostty 1.4.0 and VTE 0.84.3 share it, where kitty 0.51.1 keeps a set for each screen. -/
  tabs : Nat → Bool
  /-- What DECSC saved for the screen shown. Each screen has its own, as xterm 414, Ghostty 1.4.0,
  kitty 0.51.1 and VTE 0.84.3 each keep one for each screen, so that a program on the alternate
  screen cannot overwrite the cursor 1049 saved for the main one, where tmux 3.8a keeps one for
  both. -/
  saved : Saved
  /-- While the alternate screen is shown, the main screen, how its rows end and what DECSC saved
  for it. -/
  main : Option (Grid × (Nat → End) × Saved)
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
  /-- What XTSAVE saved of the modes. -/
  slots : Slots := {}
  /-- While the main screen is shown, the alternate screen as it was left, blank until it is first
  shown; while the alternate screen is shown, blank. -/
  altCell : Grid := fun _ _ => {}
  /-- How the rows of `altCell` end: while the alternate screen is shown, every one hard. -/
  altEnds : Nat → End := fun _ => .hard
  /-- While the main screen is shown, what DECSC saved for the alternate screen, nothing until DECSC
  saves it there; while the alternate screen is shown, nothing. -/
  altSaved : Saved := {}
  /-- The most rows the history keeps. -/
  cap : Nat
  /-- The history: the rows that left the main screen's top, oldest first, each with how it ends,
  the newest `cap` of them. The newest runs on into the main screen's row 0 when it ends soft or
  padded. -/
  history : List (Row × End) := []

/-- What DEC Special Graphics (`ESC ( 0`) draws for a character, as Table 3-9 of the VT100 User
Guide gives it from 0137 to 0176 and as VTE draws it (`character_replacement`, src/vte.cc): for
`_` a space, the table's blank, for `` ` `` to `~` the diamond, the checkerboard, the pictures of
HT, FF, CR and LF, the degree and plus-minus signs, the pictures of NL and VT, the corners,
crossing and lines of a box, the scan lines, ≤, ≥, π, ≠, £ and the centred dot, and for any other
character itself. -/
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

/-- An erased cell: blank, in the background of the pen that erased it, as `xterm-256color`
declares the background colour erase (`bce`) and the VT520's DECECM gives erased text and text
scrolled on the current background, and as xterm 414 and Ghostty 1.4.0 fill every erase,
insertion, deletion and scroll, autowrap's among them. A variation point: kitty 0.51.1 fills an
erase, ICH and DCH with the whole pen and a scroll, IL and DL with the default, and VTE 0.84.3 and
tmux 3.8a fill the row autowrap scrolls on with the default, so that their clients draw such
blanks otherwise until a repaint. -/
@[expose]
def blank (p : Pen) : Cell := { pen := { bg := p.bg } }

/-- A count parameter: 0, which is also what an omitted one reads as, means 1 (ECMA-48 5.4.2). -/
@[expose]
def count (n : Nat) : Nat := if n = 0 then 1 else n

/-- The bytes that print `c` `k` times: its UTF-8, `k` times over. -/
@[expose]
def prints (c : Char) (k : Nat) : List UInt8 := (List.replicate k (String.utf8EncodeChar c)).flatten

/-- The first tab stop at or after column `i`, or the last column when there is none (ECMA-48
8.3.60). -/
@[expose]
def nextStop (tabs : Nat → Bool) (cols i : Nat) : Nat :=
  ((List.range' i (cols - i)).find? tabs).getD (cols - 1)

/-- An end as a row keeps it once the row below it has changed: soft for a padded end, and else the
end itself. -/
@[expose]
def unpadded : End → End
  | .padded => .soft
  | e => e

/-- The history `h` with its newest row's end as `unpadded` leaves it. -/
@[expose]
def unpadNewest (h : List (Row × End)) : List (Row × End) :=
  h.dropLast ++ h.getLast?.toList.map fun p => (p.1, unpadded p.2)

/-- Whether `row`, ending padded, keeps its pad before `next`, the row it runs into: `row` is two
columns wide at least, its last cell is blank in its pen's background (`blank`), and `next` begins
with a glyph of two columns. -/
@[expose]
def padsBefore (row next : Row) : Bool :=
  decide (2 ≤ row.size) &&
    decide (row.getD (row.size - 1) default = blank (row.getD (row.size - 1) default).pen) &&
    (next.getD 0 default).width == 2

namespace Screen

/-- The screen with `c` at column `x` and row `y`. -/
@[expose]
def put (s : Screen) (x y : Nat) (c : Cell) : Screen :=
  { s with cell := fun x' y' => if x' = x ∧ y' = y then c else s.cell x' y' }

/-- The screen with row `y` ending `e`. -/
@[expose]
def setEnd (s : Screen) (y : Nat) (e : End) : Screen :=
  { s with ends := fun y' => if y' = y then e else s.ends y' }

/-- Row `y`'s cells, as the history keeps a row. -/
@[expose]
def rowOf (s : Screen) (y : Nat) : Row := Array.ofFn (n := s.cols) fun x => s.cell x y

/-- What DECSC saves of the screen. -/
@[expose]
def cursor (s : Screen) : Saved :=
  { x := s.x, y := s.y, pending := s.pending, armed := s.armed, pen := s.pen,
    origin := s.modes.origin, g0 := s.g0, g1 := s.g1, so := s.so }

/-- Scroll the region up a row: its top row leaves, into the history with how it ends when it is
the main screen's row 0, whatever the region's bottom, and its bottom row comes in blank. Rows
that move together keep how they end; the row the scroll leaves over the blank one keeps its end,
a padded end turning soft (`unpadded`), the row above the region keeps its end, padded only before
a glyph of two columns (`padsBefore`), and the blank row ends hard. -/
@[expose]
def scrollUp (s : Screen) : Screen :=
  let cell := fun x y =>
    if s.top ≤ y ∧ y < s.bot then s.cell x (y + 1)
    else if y = s.bot then blank s.pen else s.cell x y
  { s with
    cell,
    ends := fun y =>
      if s.top ≤ y ∧ y < s.bot then
        if y + 1 < s.bot then s.ends (y + 1) else unpadded (s.ends s.bot)
      else
        if y = s.bot then .hard
        else
          if y + 1 = s.top then
            if padsBefore (s.rowOf y) (Array.ofFn (n := s.cols) fun x => cell x s.top) then s.ends y
            else unpadded (s.ends y)
          else s.ends y,
    history :=
      if s.top = 0 ∧ s.main.isNone then newest s.cap (s.history ++ [(s.rowOf 0, s.ends 0)])
      else s.history }

/-- Scroll the region down a row: its bottom row leaves, and its top row comes in blank. Rows that
move together keep how they end; the blank row and the row the scroll moves to the region's
bottom, whose line ran on into the row that left, end hard, and the row above the region keeps its
end, as the history's newest row does when the region's top is the main screen's row 0, a padded
end turning soft (`unpadded`, `unpadNewest`). -/
@[expose]
def scrollDown (s : Screen) : Screen :=
  { s with
    cell := fun x y =>
      if s.top < y ∧ y ≤ s.bot then s.cell x (y - 1)
      else if y = s.top then blank s.pen else s.cell x y,
    ends := fun y =>
      if s.top < y ∧ y < s.bot then s.ends (y - 1)
      else
        if s.top ≤ y ∧ y ≤ s.bot then .hard
        else if y + 1 = s.top then unpadded (s.ends y) else s.ends y,
    history := if s.top = 0 ∧ s.main.isNone then unpadNewest s.history else s.history }

/-- Whether `row`, ending padded above the cursor's row or as the history's newest, keeps its pad
through DL `n`: each row DL brings up to the cursor's row, one at a time, is one of the region's
and begins with a glyph of two columns (`padsBefore`). -/
@[expose]
def keepsDl (s : Screen) (row : Row) (n : Nat) : Bool :=
  decide (s.y + count n ≤ s.bot) &&
    (List.range (count n)).all fun i => padsBefore row (s.rowOf (s.y + i + 1))

/-- CR: to the first column (ECMA-48 8.3.15). -/
@[expose]
def cr (s : Screen) :
    Screen := { s with
    x := 0, pending := false, armed := false }

/-- LF and IND: down a row, scrolling the region up at its bottom margin, and staying put on the
last row below it (ECMA-48 8.3.74, the VT510's IND). -/
@[expose]
def lineFeed (s : Screen) : Screen :=
  if s.y = s.bot then
    { s.scrollUp with
      pending := false, armed := false }
  else
    if s.y + 1 < s.rows then
      { s with
        y := s.y + 1, pending := false, armed := false }
    else
      { s with
        pending := false, armed := false }

/-- RI: up a row, scrolling the region down at its top margin (ECMA-48 8.3.104). -/
@[expose]
def reverseIndex (s : Screen) : Screen :=
  if s.y = s.top then
    { s.scrollDown with
      pending := false, armed := false }
  else
    { s with
      y := s.y - 1, pending := false, armed := false }

/-- A wrap: CR and LF, the row the cursor leaves ending `e`, its line running on into the row the
cursor moves to, where the scroll at the region's bottom moves it, or into the history, where the
scroll of a region of one row pushes it; on the last row under the region, where the cursor stays,
no row ends `e`. -/
@[expose]
def wrapEnding (s : Screen) (e : End) : Screen :=
  if s.y = s.bot then
    if s.top < s.bot then s.cr.lineFeed.setEnd (s.bot - 1) e else (s.setEnd s.y e).cr.lineFeed
  else if s.y + 1 < s.rows then s.cr.lineFeed.setEnd s.y e else s.cr.lineFeed

/-- A printable character: an armed wrap wraps first under autowrap, the row it leaves ending soft
(`wrapEnding`), the character takes the cursor's cell with the pen, drawn from the character set in
use, G1 after Shift Out and else G0, as DEC Special Graphics draws it when that is the set
(`decGraphic`), it becomes the character REP repeats, a row it ends with a pad of now ends soft,
the character in the pad's place, and the cursor advances, holding on the glyph at the last column,
where it arms the wrap under autowrap (DECAWM) and keeps an armed one, as DEC STD 070's D.6 sets its
Last Column Flag only under autowrap. -/
@[expose]
def print (s : Screen) (c : Char) : Screen :=
  let drawn := if (s.so && s.g1) || (!s.so && s.g0) then decGraphic c else c
  let s := if s.armed ∧ s.modes.wrap then s.wrapEnding .soft else { s with pending := false }
  let s : Screen := { s.put s.x s.y { base := drawn, pen := s.pen } with last := some c }
  let s := if s.cols ≤ s.x + 1 ∧ s.ends s.y = .padded then s.setEnd s.y .soft else s
  if s.cols ≤ s.x + 1 then
    { s with
      x := s.cols - 1, pending := true, armed := s.modes.wrap || s.armed }
  else
    { s with
      x := s.x + 1, armed := false }

/-- A format character, which takes no column: an invisible mark on the cell before the cursor, or
the cursor's own while it holds there, as a combining mark attaches, unless that cell holds eight
marks, the most a cell keeps; the cursor stays. -/
@[expose]
def attach (s : Screen) (c : Char) : Screen :=
  let x := if s.pending then s.x else s.x - 1
  if 8 ≤ (s.cell x s.y).marks.length then s
  else s.put x s.y { s.cell x s.y with marks := (s.cell x s.y).marks ++ [c] }

/-- BS: back a column (ECMA-48 8.3.5), from the last column with the cursor held as from any other,
dropping the hold and the wrap, as DEC STD 070 has it, which autowrap does not affect, and DEC's
VT100, VT220, VT420 and VT510 do, as Ghostty 1.4.0, VTE 0.84.3 and xterm 414 do without reverse
wraparound, which `xterm-256color` does not declare (`bw`); in the first column it stays. A
variation point: kitty 0.51.1 and tmux 3.8a, whose pending wrap is a cursor past the last column,
back up only onto the last column, so that their clients draw what follows a column right of
linger's until a move to a column named outright. -/
@[expose]
def backspace (s : Screen) :
    Screen := { s with
    x := s.x - 1, pending := false, armed := false }

/-- HT: to the next tab stop, or the last column (ECMA-48 8.3.60), keeping the hold and the wrap, so
that the next print starts the next row, as Ghostty 1.4.0, kitty 0.51.1, VTE 0.84.3 and tmux 3.8a
make it. The tab itself wraps nothing, as the VT510 has HT not wrap, where kitty wraps at the tab
under autowrap, so that its clients make a move after the tab from the next row. -/
@[expose]
def tab (s : Screen) : Screen := { s with x := min (nextStop s.tabs s.cols (s.x + 1)) (s.cols - 1) }

/-- The row a CUP or VPA parameter names: from the region's top under origin mode, and confined
to it (DECOM), else from the screen's top. -/
@[expose]
def rowAt (s : Screen) (row : Nat) : Nat :=
  if s.modes.origin then min (s.top + (count row - 1)) s.bot else min (count row - 1) (s.rows - 1)

/-- Home: the top left, the region's under origin mode. -/
@[expose]
def home (s : Screen) :
    Screen := { s with
    x := 0, y := s.rowAt 1, pending := false, armed := false }

/-- Erase the cells `erases` picks, in the pen's background, dropping the hold and the wrap, as DEC
STD 070's D.6 resets its flag at ED, EL and ECH and Ghostty 1.4.0 and xterm 414 drop it; a row whose
last cell it erases ends hard. A variation point: kitty 0.51.1 and tmux 3.8a keep the wrap through
every erase, and VTE 0.84.3 through EL 0, which there erases nothing, so that when a match grep
prints ends in the last column, its `ESC[m ESC[K` leaves the character on their clients, where
linger's own screen erases it, as Ghostty and xterm erase it. -/
@[expose]
def erase (s : Screen) (erases : Nat → Nat → Bool) : Screen :=
  { s with
    cell := fun x y => if erases x y then blank s.pen else s.cell x y,
    ends := fun y => if erases (s.cols - 1) y then .hard else s.ends y, pending := false,
    armed := false }

/-- Show the alternate screen, unless it is shown, as mode 47 sets it (XTerm Control Sequences, "Use
Alternate Screen Buffer"): stash the main screen with what DECSC saved for it, and show the
alternate screen as it was left, with what DECSC saved for it. The cursor, its deferred wrap, the
pen, the modes, the scroll region and the character sets stay as they were, since the document
moves none of them, as xterm 414, Ghostty 1.4.0, VTE 0.84.3 and tmux 3.8a keep them, where kitty
0.51.1, which keeps the region, homes the cursor and resets the pen; tmux keeps no alternate screen
between switches and shows it cleared. -/
@[expose]
def toAlt (s : Screen) : Screen :=
  match s.main with
  | some _ => s
  | none =>
    { s with
      main := some (s.cell, s.ends, s.saved), cell := s.altCell, ends := s.altEnds,
      saved := s.altSaved, altCell := fun _ _ => {}, altEnds := fun _ => .hard, altSaved := {} }

/-- Show the main screen, if the alternate one is shown, as mode 47 resets it ("Use Normal Screen
Buffer"): keep the alternate screen as it is, with what DECSC saved for it, and show the main screen
as it was stashed, with what DECSC saved for it; the rest stays, as `toAlt` keeps it. -/
@[expose]
def toMain (s : Screen) : Screen :=
  match s.main with
  | none => s
  | some (g, e, c) =>
    { s with
      main := none, cell := g, ends := e, saved := c, altCell := s.cell, altEnds := s.ends,
      altSaved := s.saved }

/-- Mode 1049 set, as XTerm Control Sequences defines it: save the cursor as DECSC does, for the
screen shown, show the alternate screen (`toAlt`) and clear it, with no wrap pending, whichever
screen was shown, as xterm 414, Ghostty 1.4.0 and VTE 0.84.3 save and clear on the alternate screen
too, where kitty 0.51.1 does neither there. It clears in the pen's background, as every erase is in
it under the background colour erase (bce) of `xterm-256color`, the terminfo entry linger
advertises, and as xterm and VTE clear, where Ghostty clears in the alternate screen's pen as it
was left and kitty in the default pen. -/
@[expose]
def enterAlt (s : Screen) : Screen :=
  { ({ s with saved := s.cursor } : Screen).toAlt with
    cell := fun _ _ => blank s.pen, ends := fun _ => .hard, pending := false, armed := false }

/-- Mode 1047 reset, as XTerm Control Sequences defines it ("Clear the screen first if in the
Alternate Screen Buffer"): clear the alternate screen, if it is shown, as ED 2 clears a screen, in
the pen's background with no wrap pending, as xterm 414, Ghostty 1.4.0 and VTE 0.84.3 clear it,
where kitty 0.51.1 leaves it, then show the main screen (`toMain`). -/
@[expose]
def leaveAltClear (s : Screen) : Screen :=
  (match s.main with
    | some _ =>
      { s with
        cell := fun _ _ => blank s.pen, ends := fun _ => .hard, pending := false, armed := false }
    | none => s).toMain

/-- DECRC: restore what DECSC saved, the cursor where it was saved, outside the scroll region too
under the origin mode (DECOM) it restores. Ghostty 1.4.0 (`restoreCursor`, Terminal.zig 2116-2122),
kitty 0.51.1 (`screen_restore_cursor`, screen.c 2976-2991), VTE 0.84.3 (`Terminal::restore_cursor`,
vte.cc 3228-3233) and tmux 3.8a (`input_restore_state`, input.c 861-872) restore it so, keeping the
row within the screen, where xterm 414 under origin mode confines a row saved below the region to
its bottom (`CursorRestoreFlags`, cursor.c 503-512, and `CursorSet`, 86-91). The hold and the wrap
come back with it, as D.6 restores its Last Column Flag and Ghostty, VTE and xterm restore their
wait (`pending_wrap`, Terminal.zig 2117; a column past the last, vte.cc 3231; `do_wrap`, cursor.c
513), where kitty and tmux, clamping the column to the last (`screen_ensure_bounds`, screen.c 3009;
`screen_write_cursormove`, screen-write.c 1739-1740), restore neither. -/
@[expose]
def restore (s : Screen) : Screen :=
  { s with
    x := s.saved.x, y := s.saved.y, pending := s.saved.pending, armed := s.saved.armed,
    pen := s.saved.pen, modes := { s.modes with origin := s.saved.origin }, g0 := s.saved.g0,
    g1 := s.saved.g1, so := s.saved.so }

/-- Mode 1049 reset, as XTerm Control Sequences defines it: show the main screen (`toMain`) and
restore the cursor as DECRC does, from what DECSC saved for it, whichever screen was shown, as
xterm 414, Ghostty 1.4.0 and VTE 0.84.3 restore it on the main screen too, where kitty 0.51.1 does
nothing there. -/
@[expose]
def leaveAlt (s : Screen) : Screen := s.toMain.restore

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
  /-- 1049: the alternate screen, with the cursor saved as DECSC does and the screen cleared. -/
  | alt
  /-- 47: the alternate screen, as it was left. -/
  | altScreen
  /-- 1047: the alternate screen, as it was left, cleared when the main screen is shown again. -/
  | altScreenClear
  /-- 2004: bracketed paste. -/
  | paste
  /-- 2026: synchronized output. -/
  | sync
  /-- 1: the cursor keys' application mode (DECCKM). -/
  | keys
  /-- 5: reverse video (DECSCNM). -/
  | reverse
  /-- 6: origin mode (DECOM). -/
  | origin
  /-- 12: the cursor blinks. -/
  | blink
  /-- 1004: focus reports. -/
  | focus
  /-- A mouse protocol by its number: X10's (9), the normal tracking (1000), highlight tracking
  (1001), the button-event tracking (1002) or the any-event tracking (1003). -/
  | mouse (n : Nat)
  /-- A mouse encoding's mode (`Encoding.mode`). -/
  | encoding (e : Encoding)

/-- A mode's number. -/
@[expose]
def Mode.number : Mode → Nat
  | .cursor => 25
  | .wrap => 7
  | .alt => 1049
  | .altScreen => 47
  | .altScreenClear => 1047
  | .paste => 2004
  | .sync => 2026
  | .keys => 1
  | .reverse => 5
  | .origin => 6
  | .blink => 12
  | .focus => 1004
  | .mouse n => n
  | .encoding e => e.mode

/-- What XTSAVE keeps of mode `n` of the modes `m` in the slots `sl`, in the slots `Slots` keeps:
the mode's own slot takes its value, the slot of X10's mode or of 1000 to 1003 the mouse protocol
on, the encodings' slot the encoding, and any other mode changes none. -/
@[expose]
def saveSlot (m : Modes) (sl : Slots) : Nat → Slots
  | 1 => { sl with appCursor := m.appCursor }
  | 5 => { sl with reverseVideo := m.reverseVideo }
  | 6 => { sl with origin := m.origin }
  | 7 => { sl with wrap := m.wrap }
  | 9 => { sl with x10 := m.mouse }
  | 12 => { sl with cursorBlink := m.cursorBlink }
  | 25 => { sl with cursorVisible := m.cursorVisible }
  | 66 => { sl with appKeypad := m.appKeypad }
  | 1000 | 1001 | 1002 | 1003 => { sl with mouse := m.mouse }
  | 1004 => { sl with focusEvents := m.focusEvents }
  | 1005 | 1006 | 1015 | 1016 => { sl with mouseEncoding := m.mouseEncoding }
  | 2004 => { sl with bracketedPaste := m.bracketedPaste }
  | _ => sl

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
  /-- SU: scroll the region up `n` lines. -/
  | su (n : Nat)
  /-- SD: scroll the region down `n` lines. -/
  | sd (n : Nat)
  /-- ICH: insert `n` blank characters. -/
  | ich (n : Nat)
  /-- DCH: delete `n` characters. -/
  | dch (n : Nat)
  /-- ECH: erase `n` characters. -/
  | ech (n : Nat)
  /-- SGR: set attributes, in order; none resets. -/
  | sgr (attrs : List Sgr)
  /-- DECSTBM: the scroll region, from 1, its bottom 0 or past the screen for the last row, as the
  VT510 reads a parameter of 0 as its default and Ghostty 1.4.0, kitty 0.51.1, VTE 0.84.3, tmux 3.8a
  and xterm 414 clamp a bottom past the screen; VTE and tmux read a bottom of 0 written out as 1,
  refusing the region. -/
  | decstbm (top bot : Nat)
  /-- IND (`ESC D`). -/
  | ind
  /-- NEL (`ESC E`). -/
  | nel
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
  /-- REP (`CSI n b`): the preceding character, `n` times (ECMA-48 8.3.103): the last one printed,
  as Ghostty 1.4.0, kitty 0.51.1, VTE 0.84.3, tmux 3.8a and xterm 414 repeat it, unless a control
  or a sequence has ended since, after which ECMA-48 leaves REP's effect undefined and the model
  gives it none, as xterm and VTE forget the character, and tmux after all but the sequences it
  does not know, where Ghostty keeps it until RIS and kitty until RIS or DECSTR. -/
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
  /-- An underline style (`CSI 4 : k m`), kitty's sub-parameter of SGR 4. -/
  | underlineStyle (k : Nat)
  /-- SUB (`0x1A`), the substitute ECMA-48 puts for a character in error, which DEC's VT220 and
  VT520 show as a reversed question mark and VTE 0.84.3 and xterm 414 draw as `␦` (U+2426). -/
  | sub
  /-- A format character (`Format`), such as ZWJ or U+200E, written as UTF-8. -/
  | format (c : Char)
  /-- The keypad's application mode when `on`, DECKPAM (`ESC =`), else its numeric mode, DECKPNM
  (`ESC >`). -/
  | keypad (on : Bool)
  /-- DECSCUSR (`CSI k SP q`): the cursor's shape `k`. -/
  | shape (k : Fin 7)
  /-- XTSAVE (`CSI ? ns s`): save the modes `ns`. -/
  | save (ns : List Nat)

/-- The bytes of a sequence. DECSTBM whose parameters are both 0, each the default, is written with
none, `CSI r`, which every terminal reads as the whole screen, where VTE 0.84.3 and tmux 3.8a read
an explicit bottom of 0 as 1 and refuse the region. -/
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
  | .su n => csi [n] 0x53
  | .sd n => csi [n] 0x54
  | .ich n => csi [n] 0x40
  | .dch n => csi [n] 0x50
  | .ech n => csi [n] 0x58
  | .sgr attrs => csi (attrs.flatMap Sgr.params) 0x6D
  | .decstbm t b => if t = 0 ∧ b = 0 then csi [] 0x72 else csi [t, b] 0x72
  | .ind => [0x1B, 0x44]
  | .nel => [0x1B, 0x45]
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
  | .underlineStyle k => [0x1B, 0x5B, 0x34, 0x3A] ++ dec k ++ [0x6D]
  | .sub => [0x1A]
  | .format c => String.utf8EncodeChar c
  | .keypad on => [0x1B, if on then 0x3D else 0x3E]
  | .shape k => [0x1B, 0x5B] ++ dec k.val ++ [0x20, 0x71]
  | .save ns => [0x1B, 0x5B, 0x3F] ++ params ns ++ [0x73]

/-- The most bytes of UTF-8 a title a run sets holds: the 2048 an OSC payload keeps, less the two
of `0;` or `2;` and the four of the character after them, which tells whether a glyph ends there
(`titleCut`). -/
@[expose]
def titleCap : Nat := 2042

/-- A sequence of the set as a program writes it: a printable character takes one column, a
parameter is at most 65535, the most a 16-bit `ws_col` counts and where Ghostty 1.4.0, VTE 0.84.3
and xterm 414 saturate one, as DEC's terminals saturate theirs at 9999, an SGR, SCOSC, SCORC or
XTSAVE has at most 30 parameters, a title holds no BEL, ESC, CAN or SUB and fits the bytes a title
a run sets holds (`titleCap`), a format character is one, a mouse mode is a protocol, highlight
tracking (1001) only reset, which linger does not track, and an encoding's mode selects one. -/
@[expose]
def Seq.Ok : Seq → Prop
  | .print c => Render.Printable c ∧ width c = 1
  | .cuu n | .cud n | .cuf n | .cub n | .cha n | .vpa n | .il n | .dl n | .su n | .sd n | .ich n |
    .dch n | .ech n | .rep n | .underlineStyle n => n ≤ 65535
  | .scosc ps | .scorc ps | .save ps => ps.length ≤ 30 ∧ ∀ n ∈ ps, n ≤ 65535
  | .set (.mouse n) on => n = 9 ∨ n = 1000 ∨ n = 1002 ∨ n = 1003 ∨ n = 1001 ∧ on = false
  | .set (.encoding e) _ => e ≠ .none
  | .cup a b | .decstbm a b => a ≤ 65535 ∧ b ≤ 65535
  | .sgr attrs => (attrs.flatMap Sgr.params).length ≤ 30
  | .title _ text =>
    (∀ b ∈ text.toUTF8.data.toList, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧
      text.utf8ByteSize ≤ titleCap
  | .format c => Format c
  | _ => True

/-- What a sequence does to a screen but to the character REP repeats, which `Seq.apply` sets.

REP prints the character its screen holds for it, `n` times, at most a screenful, by linger's
bound that no input does unbounded work, where xterm repeats it as often as it is asked, and nothing
when it holds none. DECSTR resets what DEC STD 070 lists: the cursor shown, insert, origin and the
keypad's and cursor keys' application modes off, the whole screen the scroll region, the pen SGR
0's, the character sets ASCII in G0 and G1 with G0 selected, and the cursor saved for the screen
shown DEC's home position, with no wrap pending, as xterm 414 and Ghostty 1.4.0 reset it, where
kitty 0.51.1 resets what both screens saved: a program resets the screen it runs on and leaves the
cursor 1049 saved for the main one; it sets autowrap on, as Ghostty, kitty, VTE and xterm do, where
DEC STD 070 resets it. It also makes the cursor's shape the terminal's own, steady, which neither
DEC STD 070 nor the VT520 lists, as Ghostty, kitty, VTE 0.84.3 and xterm each reset the cursor to
the one it starts with, tmux 3.8a having no DECSTR: a variation point, steady as xterm starts its
cursor, where Ghostty and kitty start theirs blinking. It moves no cursor. RIS resets the terminal
to its initial state, as ECMA-48 says: a blank screen, homed, every mode, the pen and the tab stops
as a fresh one has them, on the main screen, with the alternate screen blank and nothing saved for
either, as Ghostty 1.4.0 and kitty 0.51.1 reset them, where xterm 414 keeps what DECSC saved for the
alternate screen, and that screen when RIS comes on the main one; it empties what XTSAVE saved, as
Ghostty, kitty and VTE do, where xterm keeps it and tmux has none; it keeps the title, as Ghostty,
kitty, tmux and xterm do: a variation point, as VTE empties it; and it keeps whether the bell rang,
where xterm rings it, as its `bellOnReset` resource does by default. The alternate screens: 47 and
1047 show the alternate screen as it was left (`Screen.toAlt`), and their resets the main one,
1047's clearing the alternate screen first (`Screen.leaveAltClear`); 1049 saves the cursor, shows
the alternate screen and clears it (`Screen.enterAlt`), and its reset shows the main screen and
restores the cursor saved for it (`Screen.leaveAlt`). Origin mode, set or reset, homes the cursor,
as DEC STD 070 has it and all five do. A mouse protocol's mode sets the protocol, replacing any
other, and its reset, highlight tracking's (1001) among them, leaves none, as xterm's `ctlseqs`
makes the protocols one set of exclusive modes and Ghostty, kitty, tmux and xterm read them, where
VTE keeps a mode for each protocol and reports in the highest one set; an encoding's mode selects
it, replacing any other, and its reset leaves none when it is the one selected, as `ctlseqs` makes
the encodings another such set, and else keeps it, as VTE, tmux and xterm keep it: a variation
point, as Ghostty and kitty reset whichever is selected. DECSCUSR sets the cursor's shape and makes
it blink for 0 and the odd shapes: 1 to 4 as the VT520 defines them and 5 and 6 as `ctlseqs` does,
which all five read alike, and 0, which the VT520 and xterm make a blinking block, the terminal's
own shape, blinking, as Ghostty, kitty, VTE and tmux show their own: a variation point. XTSAVE
saves each mode it names (`saveSlot`). SCOSC and SCORC save and restore the cursor as DECSC and
DECRC do. SCOSC saves only in the VT510's form, with no parameter: with one, it does nothing, as
Ghostty, kitty and xterm read it without left and right margins, where VTE and tmux save the
cursor. SCORC restores with any parameters, which DEC STD 070 ignores as unimplemented (3.5.1.3),
as Ghostty, VTE and tmux read it, where kitty ignores the sequence with one and xterm reads on past
it as the same sequence. The underline styles: 0 none, 2 double, and 1 and the curly, dotted and
dashed 3 to 5 single, as linger draws no curly underline; any other leaves the pen as it was. SUB
prints `␦`, the reversed question mark DEC's VT220 and VT520 show for it, as VTE and xterm draw it,
where Ghostty, kitty and tmux draw nothing, and a format character attaches to the cell before the
cursor (`Screen.attach`). NEL is CR, then LF. SU and SD scroll the region up and down `n` rows, at
most its height, which leaves it blank, as linger bounds them, where kitty 0.51.1 scrolls as many
as the screen has rows and pushes the blank ones too, keeping the cursor and its deferred wrap, as
xterm keeps them. -/
@[expose]
def Seq.act (s : Screen) : Seq → Screen
  | .print c => s.print c
  | .cr => s.cr
  | .lf | .ind => s.lineFeed
  | .nel => s.cr.lineFeed
  | .bs => s.backspace
  | .ht => s.tab
  | .bel => { s with bell := true }
  | .cuu n =>
    { s with
      y := max (s.y - count n) (if s.top ≤ s.y then s.top else 0), pending := false,
      armed := false }
  | .cud n =>
    { s with
      y := min (s.y + count n) (if s.y ≤ s.bot then s.bot else s.rows - 1), pending := false,
      armed := false }
  | .cuf n =>
    { s with
      x := min (s.x + count n) (s.cols - 1), pending := false, armed := false }
  | .cub n =>
    { s with
      x := s.x - count n, pending := false, armed := false }
  | .cup row col =>
    { s with
      x := min (count col - 1) (s.cols - 1), y := s.rowAt row, pending := false, armed := false }
  | .cha col =>
    { s with
      x := min (count col - 1) (s.cols - 1), pending := false, armed := false }
  | .vpa row =>
    { s with
      y := s.rowAt row, pending := false, armed := false }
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
        ends := fun y =>
          if s.y ≤ y ∧ y ≤ s.bot then
            if s.y + count n ≤ y ∧ y < s.bot then s.ends (y - count n) else .hard
          else if y + 1 = s.y then unpadded (s.ends y) else s.ends y,
        history := if s.y = 0 ∧ s.main.isNone then unpadNewest s.history else s.history, x := 0,
        pending := false, armed := false }
  | .dl n =>
    if s.y < s.top ∨ s.bot < s.y then s
    else
      { s with
        cell := fun x y =>
          if s.y ≤ y ∧ y ≤ s.bot then
            if y + count n ≤ s.bot then s.cell x (y + count n) else blank s.pen
          else s.cell x y,
        ends := fun y =>
          if s.y ≤ y ∧ y ≤ s.bot then if y + count n < s.bot then s.ends (y + count n) else .hard
          else
            if y + 1 = s.y then if s.keepsDl (s.rowOf y) n then s.ends y else unpadded (s.ends y)
            else s.ends y,
        history :=
          if s.y = 0 ∧ s.main.isNone then
            if s.keepsDl ((s.history.getLast?.map Prod.fst).getD #[]) n then s.history
            else unpadNewest s.history
          else s.history,
        x := 0, pending := false, armed := false }
  | .su n => Nat.repeat Screen.scrollUp (min (count n) (s.bot - s.top + 1)) s
  | .sd n => Nat.repeat Screen.scrollDown (min (count n) (s.bot - s.top + 1)) s
  | .ich n =>
    { s with
      cell := fun x y =>
        if y = s.y ∧ s.x ≤ x then if s.x + count n ≤ x then s.cell (x - count n) y else blank s.pen
        else s.cell x y,
      ends := fun y =>
        if y = s.y then
          if s.cols ≤ s.x + count n then .hard else if s.ends y = .padded then .soft else s.ends y
        else s.ends y,
      pending := false, armed := false }
  | .dch n =>
    { s with
      cell := fun x y =>
        if y = s.y ∧ s.x ≤ x then
          if x + count n < s.cols then s.cell (x + count n) y else blank s.pen
        else s.cell x y,
      ends := fun y => if y = s.y then .hard else s.ends y, pending := false, armed := false }
  | .ech n => s.erase fun x y => y == s.y && decide (s.x ≤ x) && decide (x < s.x + count n)
  | .sgr attrs =>
    { s with pen := (if attrs.isEmpty then [Sgr.reset] else attrs).foldl Sgr.apply s.pen }
  | .decstbm t b =>
    if count t - 1 < min (if b = 0 then s.rows else b) s.rows - 1 then
      { s with
          top := count t - 1, bot := min (if b = 0 then s.rows else b) s.rows - 1 }.home
    else s
  | .decsc => { s with saved := s.cursor }
  | .decrc => s.restore
  | .ri => s.reverseIndex
  | .set .cursor on => { s with modes := { s.modes with cursorVisible := on } }
  | .set .wrap on => { s with modes := { s.modes with wrap := on } }
  | .set .paste on => { s with modes := { s.modes with bracketedPaste := on } }
  | .set .sync on => { s with modes := { s.modes with synchronized := on } }
  | .set .alt on => if on then s.enterAlt else s.leaveAlt
  | .set .altScreen on => if on then s.toAlt else s.toMain
  | .set .altScreenClear on => if on then s.toAlt else s.leaveAltClear
  | .set .keys on => { s with modes := { s.modes with appCursor := on } }
  | .set .reverse on => { s with modes := { s.modes with reverseVideo := on } }
  | .set .origin on => { s with modes := { s.modes with origin := on } }.home
  | .set .blink on => { s with modes := { s.modes with cursorBlink := on } }
  | .set .focus on => { s with modes := { s.modes with focusEvents := on } }
  | .set (.mouse n) on => { s with modes := { s.modes with mouse := if on then n else 0 } }
  | .set (.encoding e) on =>
    { s with
      modes :=
        { s.modes with
          mouseEncoding :=
            if on then e else if s.modes.mouseEncoding = e then .none else s.modes.mouseEncoding } }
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
          appKeypad := false, cursorShape := 0, cursorBlink := false },
      top := 0, bot := s.rows - 1, saved := {}, g0 := false, g1 := false, so := false }
  | .ris =>
    { cols := s.cols, rows := s.rows, cell := fun _ _ => {}, x := 0, y := 0, pending := false,
      pen := {}, modes := {}, top := 0, bot := s.rows - 1, tabs := fun i => i % 8 == 0 && i != 0,
      saved := {}, main := none, title := s.title, bell := s.bell, slots := {}, cap := s.cap,
      history := [] }
  | .designate g1 graphics => if g1 then { s with g1 := graphics } else { s with g0 := graphics }
  | .shift out => { s with so := out }
  | .scosc ps => if ps = [] then { s with saved := s.cursor } else s
  | .scorc _ => s.restore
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
  | .keypad on => { s with modes := { s.modes with appKeypad := on } }
  | .shape k =>
    { s with
      modes :=
        { s.modes with
          cursorShape := k, cursorBlink := k.val == 0 || k.val % 2 == 1 } }
  | .save ns => { s with slots := ns.foldl (saveSlot s.modes) s.slots }

/-- What a sequence does to a screen: a character becomes the one REP repeats, and any other
sequence leaves none, since ECMA-48 leaves REP's effect after a control function undefined, as
xterm 414 and VTE 0.84.3 forget the character once a control or a sequence ends (`Seq.rep`). -/
@[expose]
def Seq.apply (s : Screen) : Seq → Screen
  | .print c => s.print c
  | q => { Seq.act s q with last := none }

/-- `s` is what a terminal shows through its accessors: its size, each cell on the screen and how
each row ends, the cursor, the pen, the modes, the scroll region, which screen is shown, the
title, the character REP repeats, the character sets, what XTSAVE saved, the history, each row
with how it ends, which keeps the newest `cap` rows, and what DECSC saved for the screen shown
and, while the alternate screen is shown, for the main one. -/
@[expose]
def Reads {V : Type} (colCount rowCount : V → Nat) (getRow : V → Nat → Row) (rowEnd : V → Nat → End)
    (cursorPos : V → Nat × Nat) (getPen : V → Pen) (getModes : V → Modes) (getSlots : V → Slots)
    (stick : V → Sticky) (windowTitle : V → String) (repeats : V → Option Char)
    (scrollback : V → List Row) (historyEnds : V → List End) (savedCursor : V → Saved)
    (stashedCursor : V → Option Saved) (cap : Nat) (v : V) (s : Screen) : Prop :=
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
    s.last = repeats v ∧
    s.g0 = (stick v).g0 ∧
    s.g1 = (stick v).g1 ∧
    s.so = (stick v).so ∧
    s.slots = getSlots v ∧
    (∀ y < s.rows, s.ends y = rowEnd v y) ∧
    s.history.map Prod.fst = scrollback v ∧
    s.history.map Prod.snd = historyEnds v ∧
    s.cap = cap ∧ s.saved = savedCursor v ∧ s.main.map (·.2.2) = stashedCursor v

/-- `w` reads as `v` does through every accessor of a terminal but its modes and what DECSC saved:
its size, its rows and how they end, the cursor, its hold and its deferred wrap, the pen, what
XTSAVE saved, the history and how its rows end, the fields a repaint keeps (`Sticky`), the title,
the character REP repeats, and whether it is between sequences and characters. -/
@[expose]
def ReadsAlike {V : Type} (colCount rowCount : V → Nat) (getRow : V → Nat → Row)
    (rowEnd : V → Nat → End) (cursorPos : V → Nat × Nat) (cursorHolds cursorWaits : V → Bool)
    (getPen : V → Pen) (getSlots : V → Slots) (scrollback : V → List Row)
    (historyEnds : V → List End) (stick : V → Sticky) (windowTitle : V → String)
    (repeats : V → Option Char) (atBoundary : V → Bool) (v w : V) : Prop :=
  colCount w = colCount v ∧
    rowCount w = rowCount v ∧
    getRow w = getRow v ∧
    rowEnd w = rowEnd v ∧
    cursorPos w = cursorPos v ∧
    cursorHolds w = cursorHolds v ∧
    cursorWaits w = cursorWaits v ∧
    getPen w = getPen v ∧
    getSlots w = getSlots v ∧
    scrollback w = scrollback v ∧
    historyEnds w = historyEnds v ∧
    stick w = stick v ∧
    windowTitle w = windowTitle v ∧ repeats w = repeats v ∧ atBoundary w = atBoundary v

/-- Two screens agree on everything a screen holds, each grid on the screen's cells and rows. -/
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
    (∀ g e c,
      a.main = some (g, e, c) →
        ∃ g' e',
          b.main = some (g', e', c) ∧
            (∀ y < a.rows, ∀ x < a.cols, g x y = g' x y) ∧ ∀ y < a.rows, e y = e' y) ∧
    (a.main = none → b.main = none) ∧
    a.title = b.title ∧
    a.bell = b.bell ∧
    a.last = b.last ∧
    a.g0 = b.g0 ∧
    a.g1 = b.g1 ∧
    a.so = b.so ∧
    a.slots = b.slots ∧
    (∀ y < a.rows, ∀ x < a.cols, a.altCell x y = b.altCell x y) ∧
    a.altSaved = b.altSaved ∧
    (∀ y < a.rows, a.ends y = b.ends y) ∧
    (∀ y < a.rows, a.altEnds y = b.altEnds y) ∧
    a.cap = b.cap ∧ a.history = b.history ∧ a.armed = b.armed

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

/-- The shadow of a glyph `c` of two columns: the cell to its right, of no column, blank in `c`'s
pen. -/
@[expose]
def shadowOf (c : Cell) : Cell := { width := 0, pen := c.pen }

/-- What a glyph `g` of two columns, printed in the last column of row `y` of `v`, leaves in `u`,
through the emulator's accessors: the row it leaves ends padded, its last cell blank in `g`'s pen,
and `g` and its shadow (`shadowOf`) begin the row below. At the region's bottom the region scrolls
up a row first, so the row that ends padded is the one above `y`. -/
@[expose]
def WrapsEarly {V : Type} (colCount : V → Nat) (getRow : V → Nat → Row) (rowEnd : V → Nat → End)
    (stick : V → Sticky) (g : Cell) (y : Nat) (v u : V) : Prop :=
  let left := if y = (stick v).bot then y - 1 else y
  let next := if y = (stick v).bot then y else y + 1
  rowEnd u left = .padded ∧
    (getRow u left).getD (colCount v - 1) default = blank g.pen ∧
    (getRow u next).getD 0 default = g ∧ (getRow u next).getD 1 default = shadowOf g

/-- The end a row that ends `e` keeps before `next`, the row it runs into, as the decoder's door
loads it: hard between rows of two widths, soft for a padded end without its pad before a glyph of
two columns (`Ref.padsBefore`), and else `e`. -/
@[expose]
def loadedEnd (row next : Row) : End → End
  | .soft => if row.size = next.size then .soft else .hard
  | .padded =>
    if row.size = next.size then if Ref.padsBefore row next then .padded else .soft else .hard
  | .hard => .hard

/-- `rows`, each ending as the decoder's door loads it before the row after it (`loadedEnd`), and
the last ending hard. -/
@[expose]
def loadedEnds : List (Row × End) → List (Row × End)
  | [] => []
  | [(row, _)] => [(row, .hard)]
  | (row, e) :: next :: rest => (row, loadedEnd row next.1 e) :: loadedEnds (next :: rest)

/-! ### Text -/

namespace Screen

/-- Whether the cell at column `x` of row `y` is half a glyph of two columns: two columns wide
without a shadow on its right, or a shadow without a glyph of two columns on its left. -/
@[expose]
def half (s : Screen) (x y : Nat) : Bool :=
  (s.cell x y).width == 2 && (decide (s.cols ≤ x + 1) || (s.cell (x + 1) y).width != 0) ||
    (s.cell x y).width == 0 && (x == 0 || (s.cell (x - 1) y).width != 2)

/-- Row `y` with each half of a glyph (`half`) erased in its pen's background (`blank`), and each
other shadow the shadow of the glyph on its left (`shadowOf`). -/
@[expose]
def mend (s : Screen) (y : Nat) : Screen :=
  { s with
    cell := fun x y' =>
      if y' = y ∧ x < s.cols then
        if s.half x y then blank (s.cell x y).pen
        else if (s.cell x y).width = 0 then shadowOf (s.cell (x - 1) y) else s.cell x y
      else s.cell x y' }

/-- The screen with the row above row `y`, or the history's newest above the main screen's row 0,
ending as `unpadded` leaves it unless it keeps its pad before row `y` (`padsBefore`). -/
@[expose]
def unpadAbove (s : Screen) (y : Nat) : Screen :=
  if y = 0 then
    if s.main.isNone && s.history.getLast?.all (fun p => !padsBefore p.1 (s.rowOf 0)) then
      { s with history := unpadNewest s.history }
    else s
  else
    if padsBefore (s.rowOf (y - 1)) (s.rowOf y) then s
    else s.setEnd (y - 1) (unpadded (s.ends (y - 1)))

/-- Insert mode's shift (IRM) by `n` columns: the cursor's row moves right from the cursor, what
passes the last column leaving, and is mended (`mend`). -/
@[expose]
def shift (s : Screen) (n : Nat) : Screen :=
  ({ s with cell := fun x y => if y = s.y ∧ s.x + n ≤ x then s.cell (x - n) y else s.cell x y } :
        Screen).mend
    s.y

/-- An early wrap from the cursor's cell, which becomes a pad blank in `p`'s background (`blank`):
the row is mended, the row above it unpadded (`unpadAbove`), and the wrap ends it padded. -/
@[expose]
def wrapEarly (s : Screen) (p : Pen) : Screen :=
  (((s.put s.x s.y (blank p)).mend s.y).unpadAbove s.y).wrapEnding .padded

/-- The glyph `g` laid at the cursor, with its shadow (`shadowOf`) when it takes two columns, or as
a blank of its pen when they do not fit: the row is mended (`mend`), ends soft for a padded end the
glyph reaches, and the cursor advances by its columns, holding on the glyph at the last column,
where it arms the wrap under autowrap and keeps an armed one, and the row above it is unpadded
(`unpadAbove`). -/
@[expose]
def lay (s : Screen) (g : Cell) : Screen :=
  let s :=
    if g.width = 2 ∧ s.cols ≤ s.x + 1 then s.put s.x s.y { base := ' ', pen := g.pen }
    else if g.width = 2 then (s.put s.x s.y g).put (s.x + 1) s.y (shadowOf g) else s.put s.x s.y g
  let s := s.mend s.y
  let s := if s.cols ≤ s.x + g.width ∧ s.ends s.y = .padded then s.setEnd s.y .soft else s
  let s :=
    if s.cols ≤ s.x + g.width then
      { s with
        x := s.cols - 1, pending := true, armed := s.modes.wrap || s.armed }
    else
      { s with
        x := s.x + g.width, pending := false, armed := false }
  s.unpadAbove s.y

/-- The glyph `g` placed at the cursor: an armed wrap wraps first under autowrap (`wrapEnding`),
one of two columns in the last column wraps early under autowrap on a screen two columns wide or
more (`wrapEarly`), insert mode shifts the row by its columns (`shift`), ending soft a padded end,
and the glyph is laid (`lay`). -/
@[expose]
def place (s : Screen) (g : Cell) : Screen :=
  let s := if s.armed ∧ s.modes.wrap then s.wrapEnding .soft else { s with pending := false }
  let s :=
    if g.width = 2 ∧ 2 ≤ s.cols ∧ s.cols ≤ s.x + 1 ∧ s.modes.wrap then s.wrapEarly g.pen else s
  let s :=
    if s.modes.insert then
      let s := s.shift g.width
      if s.ends s.y = .padded then s.setEnd s.y .soft else s
    else s
  s.lay g

/-- The column of the glyph a mark joins: the cursor's while it holds there, else the one before
it, or the glyph of two columns left of that when it holds a shadow past the first column. -/
@[expose]
def target (s : Screen) : Nat :=
  let x := if s.pending then s.x else s.x - 1
  if (s.cell x s.y).width = 0 ∧ x ≠ 0 then x - 1 else x

/-- The mark `m` joined to the glyph at column `t` of the cursor's row, which is mended (`mend`)
and ends soft for a padded end when `t` is the last column. -/
@[expose]
def join (s : Screen) (t : Nat) (m : Char) : Screen :=
  let s := (s.put t s.y { s.cell t s.y with marks := (s.cell t s.y).marks ++ [m] }).mend s.y
  if s.cols ≤ t + 1 ∧ s.ends s.y = .padded then s.setEnd s.y .soft else s

/-- The glyph `g` of one column at column `t` of the cursor's row laid two columns wide (`lay`):
from its column when a column follows it, after an early wrap in its pen (`wrapEarly`) under
autowrap on a screen two columns wide or more, and else not at all. -/
@[expose]
def widen (s : Screen) (t : Nat) (g : Cell) : Screen :=
  if t + 1 < s.cols then { s with x := t }.lay { g with width := 2 }
  else
    if 2 ≤ s.cols ∧ s.modes.wrap then ({ s with x := t }.wrapEarly g.pen).lay { g with width := 2 }
    else s

/-- A printable character typed, drawn from the character set in use (`decGraphic`): one of no
column, or a regional indicator after one with no marks, joins the glyph `target` names (`join`),
which widens when it makes it two columns (`glyphWidth`, `widen`), unless the glyph holds eight
marks, and any other is placed as a glyph of its columns (`place`). REP then repeats the character
when it is placed, nothing after a format character, and what it repeated after any other. -/
@[expose]
def type (s : Screen) (c : Char) : Screen :=
  let drawn := if (s.so && s.g1) || (!s.so && s.g0) then decGraphic c else c
  let t := s.target
  let g := s.cell t s.y
  if
      width drawn = 0 ∨
        regional drawn = true ∧
          (s.pending = true ∨ s.x ≠ 0) ∧ regional g.base = true ∧ g.marks = [] then
    let s : Screen := { s with last := if Format drawn then none else s.last }
    if 8 ≤ g.marks.length then s
    else
      if g.width = 1 ∧ glyphWidth g.base (g.marks ++ [drawn]) = 2 then
        s.widen t { g with marks := g.marks ++ [drawn] }
      else s.join t drawn
  else { s.place { base := drawn, width := width drawn, pen := s.pen } with last := some c }

end Screen

/-! ### The columns a text takes -/

/-- Where the reference stands as it types a text along a row with room for it: the columns the
text took so far and the glyph before the cursor, which a character that joins a glyph joins
(`Screen.target`). -/
structure Typing where
  /-- The columns the text took so far. -/
  columns : Nat
  /-- The glyph's character. -/
  base : Char
  /-- The characters that joined it, at most eight. -/
  marks : List Char
  /-- Its columns, 1 or 2. -/
  width : Nat
  deriving Repr, DecidableEq

/-- The reference after a blank, before a text: no column taken, after a blank of one column. -/
@[expose]
def Typing.start : Typing := { columns := 0, base := ' ', marks := [], width := 1 }

/-- Whether `c`, typed at `t`, joins the glyph before the cursor rather than taking a glyph of its
own, as `Screen.type` has it: a character of no column (`width`), a mark, or a regional indicator
after one with no marks, which makes a flag (`regional`). -/
@[expose]
def Typing.joins (t : Typing) (c : Char) : Bool :=
  Ref.width c == 0 || regional c && regional t.base && t.marks.isEmpty

/-- `c` typed at `t`, as `Screen.type` types a printable character in the default character set
along a row with room for it: one that joins the glyph before it (`joins`) becomes a mark of that
glyph, unless it holds eight, and widens it to two columns when that makes it two columns wide
(`glyphWidth`), as a VS16 makes a glyph of one column; any other takes a glyph of its own, of its
columns (`width`). -/
@[expose]
def Typing.type (t : Typing) (c : Char) : Typing :=
  if t.joins c then
    if 8 ≤ t.marks.length then t
    else
      if t.width = 1 ∧ glyphWidth t.base (t.marks ++ [c]) = 2 then
        { t with
          columns := t.columns + 1, marks := t.marks ++ [c], width := 2 }
      else { t with marks := t.marks ++ [c] }
  else { columns := t.columns + Ref.width c, base := c, marks := [], width := Ref.width c }

/-- **The columns a text takes**, as the reference types it after a blank along a row with room for
it (`Typing.type`, `Screen.type`), in the default character set: each character its own (`width`),
none for one that joins the glyph before it (`Typing.joins`), a mark or a flag's second regional
indicator, and one for a VS16 that widens a glyph of one column (`glyphWidth`) holding fewer than
eight marks. -/
@[expose]
def columns (text : List Char) : Nat := (text.foldl Typing.type Typing.start).columns

/-- Whether each character of `cs` begins a glyph of its own as the reference types it from `t`
(`Typing.joins`). -/
@[expose]
def Typing.begins : Typing → List Char → List Bool
  | _, [] => []
  | t, c :: cs => (!t.joins c) :: Typing.begins (t.type c) cs

/-- **Whether a text may be cut after its first `n` characters** without parting a glyph from a
character that joins it, as the reference types the text after a blank (`Typing.begins`): at its
start, at its end, and before a character that begins a glyph of its own. -/
@[expose]
def cuts (text : List Char) (n : Nat) : Bool := n == 0 || (Typing.start.begins text).getD n true

/-- **The longest start of a text within a room that ends between glyphs**: the first `n`
characters of `text`, for the greatest `n` at which the text may be cut (`cuts`) whose characters
take at most `room`, each as much as `size` gives it; the whole text when it fits. -/
@[expose]
def glyphsWithin (size : Char → Nat) (room : Nat) (text : List Char) : List Char :=
  text.take
    (((List.range (text.length + 1)).filter fun n =>
          decide (((text.take n).map size).sum ≤ room) && cuts text n).foldl
      max 0)

/-! ### What leaves a padded end without its glyph -/

/-- A sequence that leaves the cells of a row `R` that ends padded as they are while the row after
it, `S`, loses the glyph of two columns that begins it: an edit or erase of `S`'s first two
columns, IL or DL on `S`, ED 2 under a history whose newest row is `R`, or a scroll that parts the
two rows. `S` is the row `next` names, and `R` the row above it, or the history's newest when `S`
is the main screen's first row. -/
inductive Unpad where
  /-- CUP to column `x` of row `y`, then a print of `c`: one column wide in column 0 or 1, or two
  in column 1. -/
  | print (y x : Nat) (c : Char)
  /-- The print of `print` under insert mode (IRM), set before it and reset after. -/
  | insert (y x : Nat) (c : Char)
  /-- CUP to column `x` of row `y`, 0 or 1, then EL `m`. -/
  | el (y x : Nat) (m : Fin 3)
  /-- CUP to column `x` of row `y`, 0 or 1, then ED 0. -/
  | ed (y x : Nat)
  /-- CUP to column `x` of row `y`, 0 or 1, then ECH `n`. -/
  | ech (y x n : Nat)
  /-- CUP to column `x` of row `y`, 0 or 1, then ICH `n`. -/
  | ich (y x n : Nat)
  /-- CUP to column `x` of row `y`, 0 or 1, then DCH `n`. -/
  | dch (y x n : Nat)
  /-- CUP to row `y`, in the region, then IL `n`. -/
  | il (y n : Nat)
  /-- CUP to row `y`, in the region, then DL `n`. -/
  | dl (y n : Nat)
  /-- ED 2, `S` the main screen's first row and `R` the history's newest. -/
  | clear
  /-- SU `n`: `S` is the region's top row, below the screen's first, or, `below`, the row below
  the region, `R` then its bottom row, which the scroll leaves in the region. -/
  | su (below : Bool) (n : Nat)
  /-- CUP to the region's bottom row, then IND, `S` as `su` has it. -/
  | ind (below : Bool)
  /-- CUP to the region's bottom row, then LF, `S` as `su` has it. -/
  | lf (below : Bool)
  /-- CUP to the region's bottom row, then NEL, `S` as `su` has it. -/
  | nel (below : Bool)
  /-- SD `n`, `S` the region's top row. -/
  | sd (n : Nat)
  /-- CUP to the region's top row, then RI, `S` that row. -/
  | ri

/-- The row `S` of `k` on a screen whose region `s` gives: the row an edit, IL or DL names, the
main screen's first for `clear`, and the region's top for a scroll, or the row below the region
for a scroll up that names it (`below`). -/
@[expose]
def Unpad.next (s : Sticky) : Unpad → Nat
  | .print y _ _ | .insert y _ _ | .el y _ _ | .ed y _ | .ech y _ _ | .ich y _ _ | .dch y _ _ |
    .il y _ | .dl y _ => y
  | .clear => 0
  | .su b _ | .ind b | .lf b | .nel b => if b then s.bot + 1 else s.top
  | .sd _ | .ri => s.top

/-- The rows `k` moves `R` up: those a scroll up that names the row below the region moves the
region's bottom row, and none for any other. -/
@[expose]
def Unpad.rise : Unpad → Nat
  | .su true n => count n
  | .ind true | .lf true | .nel true => 1
  | _ => 0

/-- The bytes of `k` on a screen whose region `s` gives. -/
@[expose]
def Unpad.bytes (s : Sticky) : Unpad → List UInt8
  | .print y x c => Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.print c)
  | .insert y x c =>
    csi [4] 0x68 ++ Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.print c) ++ csi [4] 0x6C
  | .el y x m => Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.el m)
  | .ed y x => Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.ed 0)
  | .ech y x n => Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.ech n)
  | .ich y x n => Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.ich n)
  | .dch y x n => Seq.bytes (.cup (y + 1) (x + 1)) ++ Seq.bytes (.dch n)
  | .il y n => Seq.bytes (.cup (y + 1) 1) ++ Seq.bytes (.il n)
  | .dl y n => Seq.bytes (.cup (y + 1) 1) ++ Seq.bytes (.dl n)
  | .clear => Seq.bytes (.ed 2)
  | .su _ n => Seq.bytes (.su n)
  | .ind _ => Seq.bytes (.cup (s.bot + 1) 1) ++ Seq.bytes .ind
  | .lf _ => Seq.bytes (.cup (s.bot + 1) 1) ++ Seq.bytes .lf
  | .nel _ => Seq.bytes (.cup (s.bot + 1) 1) ++ Seq.bytes .nel
  | .sd n => Seq.bytes (.sd n)
  | .ri => Seq.bytes (.cup (s.top + 1) 1) ++ Seq.bytes .ri

/-- Whether `k` names rows and columns that a screen of `cols` columns and `rows` rows, whose region
`s` gives, has as `k` says: `S` on the screen, an edit at column 0 or 1, a print of a printable
character one column wide, or two wide in column 1 where they fit, IL and DL on a row of the
region, and a scroll up below the screen's first row, or, naming the row below the region, which
the screen has, one that leaves the region's bottom row in it. -/
@[expose]
def Unpad.Fits (cols rows : Nat) (s : Sticky) : Unpad → Prop
  | .print y x c | .insert y x c =>
    y < rows ∧ Render.Printable c ∧ (width c = 1 ∧ x ≤ 1 ∨ width c = 2 ∧ x = 1 ∧ 3 ≤ cols)
  | .el y x _ | .ed y x | .ech y x _ | .ich y x _ | .dch y x _ => y < rows ∧ x ≤ 1
  | .il y _ | .dl y _ => s.top ≤ y ∧ y ≤ s.bot
  | .clear | .sd _ | .ri => True
  | .su b n => if b then s.top + count n ≤ s.bot ∧ s.bot + 1 < rows else 0 < s.top
  | .ind b | .lf b | .nel b => if b then s.top < s.bot ∧ s.bot + 1 < rows else 0 < s.top

/-- Whether `k` applies to `v`, through the emulator's accessors: origin mode is off, `k` fits the
screen (`Fits`), and `R`, the row above `S`, or the history's newest while the main screen is
shown when `S` is its first row, ends padded. -/
@[expose]
def Unpad.Padded {V : Type} (colCount rowCount : V → Nat) (rowEnd : V → Nat → End)
    (historyEnds : V → List End) (getModes : V → Modes) (stick : V → Sticky) (k : Unpad) (v : V) :
    Prop :=
  (getModes v).origin = false ∧
    k.Fits (colCount v) (rowCount v) (stick v) ∧
    if k.next (stick v) = 0 then (stick v).alt = false ∧ (historyEnds v).getLast? = some .padded
    else rowEnd v (k.next (stick v) - 1) = .padded

/-- How `k`, applied to `v`, leaves `R` in `u`, through the emulator's accessors: ending soft, or
padded while the row below still begins with a glyph of two columns. `R` is the history's newest
when `S` is the main screen's first row, and else the row above `S`, moved up by the rows `k` moves
it (`rise`). -/
@[expose]
def Unpad.Unpadded {V : Type} (getRow : V → Nat → Row) (rowEnd : V → Nat → End)
    (historyEnds : V → List End) (stick : V → Sticky) (k : Unpad) (v u : V) : Prop :=
  if k.next (stick v) = 0 then
    (historyEnds u).getLast? = some .soft ∨
      (historyEnds u).getLast? = some .padded ∧ ((getRow u 0).getD 0 default).width = 2
  else
    rowEnd u (k.next (stick v) - 1 - k.rise) = .soft ∨
      rowEnd u (k.next (stick v) - 1 - k.rise) = .padded ∧
        ((getRow u (k.next (stick v) - k.rise)).getD 0 default).width = 2

/-- How `k`, applied to `v`, leaves `R` in `u` where it took the glyph away: ending soft. -/
@[expose]
def Unpad.Softens {V : Type} (rowEnd : V → Nat → End) (historyEnds : V → List End)
    (stick : V → Sticky) (k : Unpad) (v u : V) : Prop :=
  if k.next (stick v) = 0 then (historyEnds u).getLast? = some .soft
  else rowEnd u (k.next (stick v) - 1 - k.rise) = .soft

/-- Whether `j` is of `k`'s kind: the same edit, of a character as wide or not as two columns for
a print and of the same mode for EL, the same row move, or the same scroll, of the region's top row
or of the row below it, whatever the rows, columns and counts. -/
@[expose]
def Unpad.like : Unpad → Unpad → Bool
  | .print _ _ c, .print _ _ d | .insert _ _ c, .insert _ _ d => (width c == 2) == (width d == 2)
  | .el _ _ m, .el _ _ n => m == n
  | .ed .., .ed .. | .ech .., .ech .. | .ich .., .ich .. | .dch .., .dch .. | .il .., .il .. |
    .dl .., .dl .. | .clear, .clear | .sd _, .sd _ | .ri, .ri => true
  | .su b _, .su c _ | .ind b, .ind c | .lf b, .lf c | .nel b, .nel c => b == c
  | _, _ => false

/-- Whether `p` is what a terminal tracks of the mouse: no protocol (0), or one a program sets,
X10's (9), 1000, 1002 or 1003. -/
@[expose]
def Tracking (p : Nat) : Prop := p = 0 ∨ p = 9 ∨ p = 1000 ∨ p = 1002 ∨ p = 1003

/-- Whether `c` ends or cancels an OSC, as BEL and ESC end one and CAN and SUB cancel it, so that
no title a run sets holds it. -/
@[expose]
def titleStop (c : Char) : Bool := c == '\x07' || c == '\x1B' || c == '\x18' || c == '\x1A'

/-- Whether `t` is a title a run sets: at most `titleCap` bytes of UTF-8, and none of its
characters one that ends or cancels an OSC (`titleStop`). -/
@[expose]
def Titled (t : String) : Prop := t.utf8ByteSize ≤ titleCap ∧ ∀ c ∈ t.toList, titleStop c = false

/-- **A title as a run sets it from its text**: its longest start within `titleCap` bytes of UTF-8
that ends between glyphs (`glyphsWithin`), so that a title past linger's own bound shows its start
rather than a stale title, where terminals vary: Ghostty 1.4.0 ignores an OSC past the 2048 bytes
it keeps, VTE 0.84.3 one past 4096 characters and resets a title past 1024 bytes, tmux 3.8a
ignores one past its 1 MiB input buffer, and kitty 0.51.1 keeps a title of up to 256 KiB. A glyph
is the reference's (`Typing.joins`), which parts an emoji ZWJ sequence before each emoji, as
VTE 0.84.3 measures one (`splits`, `vt_never_narrower`). -/
@[expose]
def titleCut (text : List Char) : List Char := glyphsWithin Char.utf8Size titleCap text

/-- **A title's text as a run reads it from the bytes an OSC keeps of it**, `bs`, those after
`0;` or `2;`: their UTF-8; or, when they fill the `titleCap` and four bytes kept, the UTF-8 of the
longest of them and of them less one, two or three bytes at the end that is UTF-8, since the cap
may cut a character short; `none` when none is. -/
@[expose]
def titleText (bs : List UInt8) : Option (List Char) :=
  (if bs.length < titleCap + 4 then [0] else [0, 1, 2, 3]).findSome? fun cut =>
    (String.fromUTF8? ⟨(bs.take (bs.length - cut)).toArray⟩).map String.toList

/-- The resets of every mouse protocol, X10's (9), 1000, highlight tracking (1001), 1002 and
1003, which leave a terminal tracking none, whichever it tracked. -/
@[expose]
def mouseOff : List Seq := [9, 1000, 1001, 1002, 1003].map fun n => .set (.mouse n) false

/-- The resets of every mouse encoding, 1005, 1006, 1015 and 1016, which leave a terminal with
none, whichever it had. -/
@[expose]
def encodingOff : List Seq :=
  [Encoding.utf8, .sgr, .urxvt, .pixels].map fun e => .set (.encoding e) false

/-- What leaves a terminal tracking the mouse protocol `p`, whichever it tracked: every protocol's
reset (`mouseOff`), then `p` set when it is one a program sets, X10's (9), 1000, 1002 or 1003,
and nothing more for any other, which leaves none. -/
@[expose]
def mouseTo (p : Nat) : List Seq :=
  mouseOff ++ if p = 9 ∨ p = 1000 ∨ p = 1002 ∨ p = 1003 then [.set (.mouse p) true] else []

/-- What leaves a terminal with the mouse encoding `e`, whichever it had: every encoding's reset
(`encodingOff`), then `e` set when it is one. -/
@[expose]
def encodingTo (e : Encoding) : List Seq :=
  encodingOff ++ if e = .none then [] else [.set (.encoding e) true]

/-! ### What linger skips -/

/-- A sequence outside the model that linger skips: a sixel image (`DCS q … ST`), an APC string
such as a kitty graphics command (`APC … ST`) and an OSC 8 hyperlink (`OSC 8 ; params ; uri BEL`)
are skipped as strings, so they change nothing a terminal shows. -/
inductive Kept where
  /-- A sixel image's data. -/
  | sixel (data : List UInt8)
  /-- An APC string's data. -/
  | apc (data : List UInt8)
  /-- A hyperlink's parameters and URI. -/
  | hyperlink (params uri : List UInt8)

/-- The bytes of a skipped sequence. -/
@[expose]
def Kept.bytes : Kept → List UInt8
  | .sixel d => [0x1B, 0x50, 0x71] ++ d ++ [0x1B, 0x5C]
  | .apc d => [0x1B, 0x5F] ++ d ++ [0x1B, 0x5C]
  | .hyperlink p u => [0x1B, 0x5D, 0x38, 0x3B] ++ p ++ [0x3B] ++ u ++ [0x07]

/-- A string's data holds no ESC, CAN or SUB, so the string ends where its terminator is, and no
BEL, which rings in a DCS or APC string and ends a hyperlink. -/
@[expose]
def Kept.Ok : Kept → Prop
  | .sixel d | .apc d => ∀ b ∈ d, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A
  | .hyperlink p u => ∀ b ∈ p ++ u, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A

/-- A mark a glyph keeps: a printable character of no column. -/
@[expose]
def isMark (m : Char) : Bool := decide (Render.Printable m) && width m == 0

/-- What a glyph whose base is `base` keeps of the marks `marks`: a first regional indicator after
a regional indicator, and the marks (`isMark`), eight at most. -/
@[expose]
def keptMarks (base : Char) : List Char → List Char
  | m :: rest =>
    if regional base && regional m then (m :: rest.filter isMark).take 8
    else ((m :: rest).filter isMark).take 8
  | [] => []

end Ref

/-! ## Lines, and a record of other widths laid out at these

How the rows of a screen and its history join into lines, how a line is printed anew into the rows
of a terminal of some width, and what the fit at the decoder's door makes of a record that other
widths laid out (`Relayed`). -/

/-- Each of `rows` with how it ends: as `ends` says in the same place, and hard past its end. -/
@[expose]
def ended : List Row → List End → List (Row × End)
  | [], _ => []
  | row :: rows, [] => (row, .hard) :: ended rows []
  | row :: rows, e :: es => (row, e) :: ended rows es

/-- `cells` less the blanks in the default pen at its end, which a row holds where nothing was
written. -/
@[expose]
def trimBlanks (cells : List Cell) : List Cell := (cells.reverse.dropWhile (· == default)).reverse

/-- The lines of `rows`, oldest first, the first continuing `acc`, the cells of a line the rows
before ran on into: a row that ends soft runs its line on into the row after it, and one that ends
padded does so less its last cell, the pad; a row that ends hard ends its line, and the last row
ends the last line, whatever its end. A line is the cells of its rows less the blanks in the
default pen at its end (`trimBlanks`), but a last line that runs on past the last row keeps them
when `keep` says so. -/
@[expose]
def linesOf (keep : Bool) : Option (List Cell) → List (Row × End) → List (List Cell)
  | none, [] => []
  | some acc, [] => [if keep then acc else trimBlanks acc]
  | acc, (row, .soft) :: rest => linesOf keep (some (acc.getD [] ++ row.toList)) rest
  | acc, (row, .padded) :: rest => linesOf keep (some (acc.getD [] ++ row.toList.dropLast)) rest
  | acc, (row, .hard) :: rest => trimBlanks (acc.getD [] ++ row.toList) :: linesOf keep none rest

/-- The lines of `rows`, oldest first, each less the blanks in the default pen at its end
(`linesOf`). -/
@[expose]
def lines (rows : List (Row × End)) : List (List Cell) := linesOf false none rows

/-- A line being printed into the rows of a terminal (`wrapLine`). -/
structure LinePrint where
  /-- The rows the line has filled, oldest first, with how each ends. -/
  done : List (Row × End)
  /-- The row the line prints into. -/
  row : Row
  /-- The column the next character prints at. -/
  x : Nat
  /-- A print filled the row's last column, so the next one wraps first. -/
  pending : Bool

/-- A line's print before its first cell: a row `cols` columns wide of blanks in the default
pen. -/
@[expose]
def LinePrint.start (cols : Nat) : LinePrint :=
  { done := [], row := Array.replicate cols default, x := 0, pending := false }

/-- `s` with `row` done, ending `e`, and a row `cols` columns wide of blanks in the default pen
begun at its first column. -/
@[expose]
def LinePrint.next (cols : Nat) (s : LinePrint) (row : Row) (e : End) : LinePrint :=
  { done := s.done ++ [(row, e)], row := Array.replicate cols default, x := 0, pending := false }

/-- `s` after printing `c` in its pen, its character and then its marks, as a terminal `cols`
columns wide prints under autowrap: a shadow prints nothing, as the wide character before it wrote
it; a print after one that filled the last column ends the row soft and goes on at the first
column of the next row, as `Ref.Screen.print` does for the characters one column wide it covers;
a character two columns wide that does not fit in the last column of a terminal two columns wide
or more leaves a pad there (`Ref.blank`), ends the row padded and goes on likewise
(`Ref.WrapsEarly`), and one column wide prints as a blank with the marks a blank keeps
(`Ref.keptMarks`) but VS16 (U+FE0F). A row the print fills holds its cells alone, whatever the row
held before. -/
@[expose]
def LinePrint.print (cols : Nat) (s : LinePrint) (c : Cell) : LinePrint :=
  if c.width = 0 then s
  else
    let s := if s.pending then s.next cols s.row .soft else s
    let s :=
      if c.width = 2 ∧ 2 ≤ cols ∧ cols ≤ s.x + 1 then
        s.next cols (s.row.setIfInBounds s.x (Ref.blank c.pen)) .padded
      else s
    let row :=
      if c.width = 2 ∧ cols ≤ s.x + 1 then
        s.row.setIfInBounds s.x
          { c with
            base := ' ', marks := (Ref.keptMarks ' ' c.marks).filter (· != '\uFE0F'), width := 1 }
      else
        if c.width = 2 then
          (s.row.setIfInBounds s.x c).setIfInBounds (s.x + 1) { width := 0, pen := c.pen }
        else s.row.setIfInBounds s.x c
    if cols ≤ s.x + c.width then
      { s with
        row := row, x := cols - 1, pending := true }
    else
      { s with
        row := row, x := s.x + c.width, pending := false }

/-- `s`'s rows with its last, which ends as far as a print can end it as the line runs on past it,
as `e` says: soft when the line runs on and the print filled the last column; padded, its last
cell the pad `Ref.blank pad`, when the line runs on and the print stopped one column short of the
last on a terminal two columns wide or more, where a character two columns wide wraps early
(`Ref.WrapsEarly`); and hard otherwise, blank in the default pen past the line, as a repaint
erases it. -/
@[expose]
def LinePrint.close (cols : Nat) (e : End) (pad : Pen) (s : LinePrint) : List (Row × End) :=
  if e ≠ .hard ∧ s.pending then s.done ++ [(s.row, .soft)]
  else
    if e ≠ .hard ∧ 2 ≤ cols ∧ s.x + 1 = cols then
      s.done ++ [(s.row.setIfInBounds s.x (Ref.blank pad), .padded)]
    else s.done ++ [(s.row, .hard)]

/-- The rows a terminal `cols` columns wide prints `line` into from the first column of a blank
row under autowrap, cell by cell (`LinePrint.print`), with how each ends, the last as
`LinePrint.close` ends it for a line that runs on as `e` says, with the pad `pad`. -/
@[expose]
def wrapLine (cols : Nat) (e : End) (pad : Pen) (line : List Cell) : List (Row × End) :=
  (line.foldl (LinePrint.print cols) (LinePrint.start cols)).close cols e pad

namespace Ref

/-- A cell as a glyph of these widths: a printable base of one column or two, with the marks it
keeps (`keptMarks`), as wide as they make it (`glyphWidth`), and any other cell a blank of its
pen. -/
@[expose]
def glyphOf (c : Cell) : Cell :=
  if Render.Printable c.base ∧ width c.base ≠ 0 then
    { base := c.base, marks := keptMarks c.base c.marks,
      width := glyphWidth c.base (keptMarks c.base c.marks), pen := c.pen }
  else { pen := c.pen }

/-- Glyphs with each regional indicator with no marks joined by a regional indicator after it, from
the left, as a flag. -/
@[expose]
def paired : List Cell → List Cell
  | a :: b :: rest =>
    if regional a.base && a.marks.isEmpty && regional b.base then
      { a with marks := keptMarks a.base (b.base :: b.marks) } :: paired rest
    else a :: paired (b :: rest)
  | l => l

/-- The glyphs of `cells`, from the left: each cell but the shadows as a glyph (`glyphOf`), with
flags paired (`paired`). -/
@[expose]
def glyphsOf (cells : List Cell) : List Cell :=
  paired ((cells.filter fun c => c.width != 0).map glyphOf)

/-- The glyphs of a row, from the left (`glyphsOf`). -/
@[expose]
def glyphs (row : Row) : List Cell := glyphsOf row.toList

/-- Glyphs put from column `x` of a row `n` columns wide: each that fits takes its columns, one of
two columns with its shadow on its right (`shadowOf`); the first that does not fit, and every one
after it, is left out, the columns it leaves blank in its pen's background (`blank`); and the
columns past the glyphs are blank. -/
@[expose]
def placeFrom (n : Nat) : Nat → List Cell → List Cell
  | x, [] => List.replicate (n - x) {}
  | x, g :: rest =>
    if x + g.width ≤ n then
      (if g.width = 2 then [g, shadowOf g] else [g]) ++ placeFrom n (x + g.width) rest
    else List.replicate (n - x) (blank g.pen)

/-- Whether a row is laid out as these widths lay glyphs out: each cell a glyph (`glyphOf`) or the
shadow (`shadowOf`) of the glyph of two columns on its left, and each glyph of two columns followed
by a shadow. -/
@[expose]
def laid (row : Row) : Bool :=
  (List.range row.size).all fun x =>
    let c := row.getD x default
    if c.width = 0 then
      x != 0 && (row.getD (x - 1) default).width == 2 &&
        decide (c = shadowOf (row.getD (x - 1) default))
    else
      decide (c = glyphOf c) &&
        (c.width != 2 || decide (x + 1 < row.size) && (row.getD (x + 1) default).width == 0)

/-- Whether `v`'s cursor waits to wrap, as a print tells it on a terminal two columns wide or more:
the cursor stands at the last column, and a character printed under autowrap (DECAWM) with insert
mode off (IRM, `CSI 4 l`), `A`, or `B` on a cell that holds `A`, does not land on the cursor's
cell, as a print that wraps first does not, where one that does not wrap lands there. -/
@[expose]
def pends {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat) (cursorPos : V → Nat × Nat)
    (getRow : V → Nat → Row) (v : V) : Bool :=
  let x := (cursorPos v).1
  let y := (cursorPos v).2
  let c := if ((getRow v y).getD x default).base = 'A' then 'B' else 'A'
  let w := feed v (Seq.bytes (.set .wrap true) ++ csi [4] 0x6C ++ Seq.bytes (.print c))
  x + 1 == colCount v && ((getRow w y).getD x default).base != c

/-! #### The alternate screen, row by row in place -/

/-- A row of the alternate screen as these widths lay it out in place, ending `e`: itself and `e`
when it is laid out so (`laid`); and else its glyphs (`glyphs`) put from its first column
(`placeFrom`), cut at the first that does not fit, ending hard. -/
@[expose]
def clipped (row : Row) (e : End) : Row × End :=
  if laid row then (row, e) else ((placeFrom row.size 0 (glyphs row)).toArray, .hard)

/-- The alternate screen's rows as these widths lay them out, each in place (`clipped`), and each
ending as the decoder's door loads it before the row after it (`loadedEnds`). -/
@[expose]
def altRelaid (rows : List (Row × End)) : List (Row × End) :=
  loadedEnds (rows.map fun r => clipped r.1 r.2)

/-- Where the alternate screen's cursor at column `x` of `row`, holding when `pending` says so, goes
as the row is laid out in place (`clipped`), as a column and whether it holds: where it is when the
row is kept; and else past the glyphs of the columns before it, on the second column of a glyph of
two columns when it stood on that glyph's shadow or second half, at the last column at most, and
holding only there. -/
@[expose]
def clippedAt (row : Row) (x : Nat) (pending : Bool) : Nat × Bool :=
  let before := glyphs (row.extract 0 x)
  let through := glyphs (row.extract 0 (x + 1))
  let col :=
    min (row.size - 1)
      (if through.length = before.length then (through.map Cell.width).sum - 1
      else (before.map Cell.width).sum)
  if laid row then (x, pending) else (col, pending && col + 1 == row.size)

/-! #### The main screen and its history, line by line -/

/-- The runs of `rows` that their ends join into lines, in order, the first continuing `acc`: each
up to a row that ends hard, and the last up to the last row. -/
@[expose]
def runsOf : List (Row × End) → List (Row × End) → List (List (Row × End))
  | acc, [] => if acc.isEmpty then [] else [acc]
  | acc, r :: rest =>
    if r.2 = .hard then (acc ++ [r]) :: runsOf [] rest else runsOf (acc ++ [r]) rest

/-- The runs of `rows` that their ends join into lines (`runsOf`). -/
@[expose]
def runs (rows : List (Row × End)) : List (List (Row × End)) := runsOf [] rows

/-- The columns a run's rows take: as many as its last row's. -/
@[expose]
def runWidth (run : List (Row × End)) : Nat := (run.getLast?.map fun r => r.1.size).getD 0

/-- A run of rows as these widths lay it out, at `least` columns at least: itself when each of its
rows is laid out so (`laid`); and else the glyphs (`glyphsOf`) of its line (`lines`) printed into
rows as wide as its last, or `least` when that is wider (`wrapLine`), the last ending hard, and
then, while they are fewer than the run's rows, rows of blanks in the default pen that end hard, so
that a line printed anew never takes fewer rows. -/
@[expose]
def relaidRun (least : Nat) (run : List (Row × End)) : List (Row × End) :=
  if run.all fun r => laid r.1 then run
  else
    wrapLine (max least (runWidth run)) .hard default (glyphsOf (lines run).flatten) ++
      List.replicate
        (run.length -
          (wrapLine (max least (runWidth run)) .hard default (glyphsOf (lines run).flatten)).length)
        (Array.replicate (max least (runWidth run)) default, End.hard)

/-- Rows as these widths lay them out, each ending as the decoder's door loads it before the row
after it (`loadedEnds`), run by run, at `least` columns at least (`relaidRun`): each line that
holds a row other widths laid out is printed anew at its width, and every other line is kept. -/
@[expose]
def relay (least : Nat) (rows : List (Row × End)) : List (Row × End) :=
  (runs (loadedEnds rows)).flatMap (relaidRun least)

/-- The rows the main screen shows once its history `H` and its rows `S`, with how each ends, are
laid out together at `least` columns at least (`relay`): the last as many as it has. -/
@[expose]
def mainShown (least : Nat) (H S : List (Row × End)) : List (Row × End) :=
  newest S.length (relay least (H ++ S))

/-- The history the main screen keeps once its history `H` and its rows `S`, with how each ends,
are laid out together at `least` columns at least (`relay`): the rows before those it shows
(`mainShown`), of which it keeps the newest `cap`. -/
@[expose]
def mainKept (cap least : Nat) (H S : List (Row × End)) : List (Row × End) :=
  newest cap ((relay least (H ++ S)).take ((relay least (H ++ S)).length - S.length))

/-- A line's print of the glyphs (`glyphsOf`) of `cells` from the first column of a blank row of a
terminal `cols` columns wide (`LinePrint.print`). -/
@[expose]
def printed (cols : Nat) (cells : List Cell) : LinePrint :=
  (glyphsOf cells).foldl (LinePrint.print cols) (LinePrint.start cols)

/-- Where a cursor on the `o`th of the cells `text` of a line, holding when `pending` says so, goes
as the line is printed anew at `cols` columns (`printed`), as a row of those the line prints into, a
column and whether it holds. On a cell of the text, a cursor that holds goes where the print of the
cells up to its own leaves the cursor, and one that does not goes on that cell's glyph, on the
glyph's second column when the cell was its shadow or second half. Past the text, it goes as many
columns past the text's end as it stood past the text, and to the last column, holding, when that is
past the row or the text filled the row. -/
@[expose]
def wrappedAt (cols : Nat) (text : List Cell) (o : Nat) (pending : Bool) : Nat × Nat × Bool :=
  if o < text.length then
    let s := printed cols (text.take (o + 1))
    let g := glyphsOf (text.take (o + 1))
    let w := if (g.getLast?.map Cell.width) = some 2 ∧ 2 ≤ cols then 2 else 1
    let second := if g.length = (glyphsOf (text.take o)).length then 1 else 0
    if pending then (s.done.length, s.x, s.pending)
    else (s.done.length, min (cols - 1) ((if s.pending then cols else s.x) - w + second), false)
  else
    let s := printed cols text
    let b := o - text.length
    if s.pending ∨ cols ≤ s.x + b then (s.done.length, cols - 1, true)
    else (s.done.length, s.x + b, false)

/-- Where a cursor at column `x` of the `i`th of the rows of `runs`, the first of which is the
`before`th of the rows laid out, goes as they are laid out run by run at `least` columns at least
(`relaidRun`), holding when `pending` says so, as a row of the rows laid out, a column and whether
it holds: in a run kept, where it is; in a run printed anew, where its cell's place in the run's
line puts it (`wrappedAt`); and past the runs, as many rows past the rows laid out as it stood past
the runs. -/
@[expose]
def placeIn (least : Nat) : List (List (Row × End)) → Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | [], before, i, x, pending => (before + i, x, pending)
  | run :: rest, before, i, x, pending =>
    if i < run.length then
      if run.all fun r => laid r.1 then (before + i, x, pending)
      else
        let p :=
          wrappedAt (max least (runWidth run)) (lines run).flatten
            ((linesOf true none (run.take i)).flatten.length + x) pending
        (before + p.1, p.2)
    else placeIn least rest (before + (relaidRun least run).length) (i - run.length) x pending

/-- Where the main screen's cursor at column `x` of row `y` of a terminal `cols` columns wide,
holding when `pending` says so, goes once its history `H` and its rows `S`, with how each ends, are
laid out together at two columns at least, or `cols` when that is fewer (`relay`), as a row of those
it shows (`mainShown`), the first when its row went up into the history, a column and whether it
holds (`placeIn`), among the runs of the rows ending as the decoder's door loads them
(`loadedEnds`). -/
@[expose]
def fitCursor (cols : Nat) (H S : List (Row × End)) (x y : Nat) (pending : Bool) :
    Nat × Nat × Bool :=
  let p := placeIn (min 2 cols) (runs (loadedEnds (H ++ S))) 0 (H.length + y) x pending
  (p.1 - ((relay (min 2 cols) (H ++ S)).length - S.length), p.2)

/-! #### A state laid out -/

/-- The rows of `v`'s screen, with how each ends. -/
@[expose]
def screenOf {V : Type} (rowCount : V → Nat) (getRow : V → Nat → Row) (rowEnd : V → Nat → End)
    (v : V) : List (Row × End) := (List.range (rowCount v)).map fun y => (getRow v y, rowEnd v y)

/-- The rows `v`'s screen shows once these widths lay it out, with how each ends: the alternate
screen's in place (`altRelaid`), and the main screen's laid out with its history before it, whose
lines run on into it, at two columns at least, or as many as the terminal has when that is fewer
(`mainShown`). -/
@[expose]
def fitRows {V : Type} (colCount rowCount : V → Nat) (getRow : V → Nat → Row)
    (rowEnd : V → Nat → End) (scrollback : V → List Row) (historyEnds : V → List End)
    (stick : V → Sticky) (v : V) : List (Row × End) :=
  if (stick v).alt then altRelaid (screenOf rowCount getRow rowEnd v)
  else
    mainShown (min 2 (colCount v)) (ended (scrollback v) (historyEnds v))
      (screenOf rowCount getRow rowEnd v)

/-- The rows of `v`'s scroll region, its top and its bottom, as the cursor tells them under origin
mode (DECOM), where CUP counts rows from the region's top and stops at its bottom: CUP 1;1 puts the
cursor on the top row, and CUP 1000;1, past the last row of any screen, on the bottom one. -/
@[expose]
def region {V : Type} (feed : V → List UInt8 → V) (cursorPos : V → Nat × Nat) (v : V) : Nat × Nat :=
  ((cursorPos (feed v (Seq.bytes (.cup 1 1)))).2, (cursorPos (feed v (Seq.bytes (.cup 1000 1)))).2)

/-- Where `v`'s cursor goes once these widths lay its screen out (`fitRows`), as its position and
whether it holds there (`cursorHolds`): where it is, holding as it holds, when it holds away from
the last column, stands past it, or stands outside the scroll region (`region`) under origin mode
(DECOM); else on the alternate screen, on its row (`clippedAt`); and on the main screen, where its
cell goes (`fitCursor`), on the nearest row of the scroll region under origin mode. -/
@[expose]
def fitPlace {V : Type} (feed : V → List UInt8 → V) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Row) (rowEnd : V → Nat → End) (cursorPos : V → Nat × Nat)
    (cursorHolds : V → Bool) (scrollback : V → List Row) (historyEnds : V → List End)
    (stick : V → Sticky) (getModes : V → Modes) (v : V) : (Nat × Nat) × Bool :=
  let x := (cursorPos v).1
  let y := (cursorPos v).2
  let r := region feed cursorPos v
  let a := clippedAt (getRow v y) x (cursorHolds v)
  let m :=
    fitCursor (colCount v) (ended (scrollback v) (historyEnds v))
      (screenOf rowCount getRow rowEnd v) x y (cursorHolds v)
  if
      cursorHolds v && x + 1 != colCount v || decide (colCount v ≤ x) ||
        (getModes v).origin && !(decide (r.1 ≤ y) && decide (y ≤ r.2)) then
    ((x, y), cursorHolds v)
  else
    if (stick v).alt then ((a.1, y), a.2)
    else
      if (getModes v).origin then ((m.2.1, min (max m.1 r.1) r.2), m.2.2) else ((m.2.1, m.1), m.2.2)

/-- `u` shows what `w` shows once these widths lay it out (`fitRows`), as a record of other widths
loads: the same size and sticky fields, each row of the screen with how it ends, and, with the
main screen shown, the history, with how each of its rows ends, that the main screen keeps
(`mainKept`). -/
@[expose]
def FitShows {V : Type} (cap : Nat) (colCount rowCount : V → Nat) (getRow : V → Nat → Row)
    (rowEnd : V → Nat → End) (scrollback : V → List Row) (historyEnds : V → List End)
    (stick : V → Sticky) (u w : V) : Prop :=
  colCount u = colCount w ∧
    rowCount u = rowCount w ∧
    stick u = stick w ∧
    (∀ y < rowCount w,
      (getRow u y, rowEnd u y) =
        (fitRows colCount rowCount getRow rowEnd scrollback historyEnds stick w).getD y
          (#[], .hard)) ∧
    ((stick w).alt = false →
      ended (scrollback u) (historyEnds u) =
        mainKept cap (min 2 (colCount w)) (ended (scrollback w) (historyEnds w))
          (screenOf rowCount getRow rowEnd w))

/-- The glyphs (`glyphsOf`) of each line of `rows` (`lines`) that holds any, less the blanks in the
default pen at its end (`trimBlanks`), oldest first. -/
@[expose]
def glyphLines (rows : List (Row × End)) : List (List Cell) :=
  ((lines rows).map fun l => trimBlanks (glyphsOf l)).filter (· ≠ [])

end Ref

/-- **`fit` lays `v` out under these widths**, as a record of other widths loads, of each state's
size, rows, how each ends, cursor, whether it holds and waits to wrap, history and how each of its
rows ends: `fit v` shows what `v` shows laid out (`Ref.FitShows`); with the main screen shown, on a
terminal two columns wide or more, it keeps the glyphs of every line of the main screen and its
history (`Ref.glyphLines`), each row ending as the decoder's door loads it (`Ref.loadedEnds`), all
of them while the history holds fewer than `cap` rows, and else all but the first line, which the
cap may cut; it leaves a cursor that holds away from the last column, which no print leaves, where
it is, holding and waiting as it did; and between sequences, where the screen's rows are as wide as
the terminal, it puts the cursor where its cell goes, holding where it holds (`Ref.fitPlace`) and
waiting to wrap where it holds but where it held without waiting; lays the other screen out too
(mode 47); puts the cursor DECSC saved for each screen where its cell goes, holding and waiting
where it does, as DECRC restores it without origin mode; and keeps the tab stops (CHA, then HT). -/
@[expose]
def Relayed {V : Type} (cap : Nat) (feed : V → List UInt8 → V) (fit : V → V)
    (colCount rowCount : V → Nat) (getRow : V → Nat → Row) (rowEnd : V → Nat → End)
    (cursorPos : V → Nat × Nat) (cursorHolds cursorWaits : V → Bool) (scrollback : V → List Row)
    (historyEnds : V → List End) (stick : V → Sticky) (getModes : V → Modes) (atBoundary : V → Bool)
    (v : V) : Prop :=
  let screens := fun (on : Bool) => Ref.Seq.bytes (.set .altScreen on)
  let restore := fun (on : Bool) => Ref.Seq.bytes (.set .altScreen on) ++ Ref.Seq.bytes .decrc
  let tab := fun (x : Nat) => Ref.Seq.bytes (.cha (x + 1)) ++ Ref.Seq.bytes .ht
  let text := fun (u : V) =>
    Ref.glyphLines
      (Ref.loadedEnds
        (ended (scrollback u) (historyEnds u) ++ Ref.screenOf rowCount getRow rowEnd u))
  let place :=
    Ref.fitPlace feed colCount rowCount getRow rowEnd cursorPos cursorHolds scrollback historyEnds
      stick getModes v
  Ref.FitShows cap colCount rowCount getRow rowEnd scrollback historyEnds stick (fit v) v ∧
    ((stick v).alt = false →
      2 ≤ colCount v →
      ((scrollback (fit v)).length < cap → text (fit v) = text v) ∧
        (text (fit v)).tail <:+ text v) ∧
    (cursorHolds v = true →
      (cursorPos v).1 + 1 ≠ colCount v →
      cursorPos (fit v) = cursorPos v ∧
        cursorHolds (fit v) = true ∧ cursorWaits (fit v) = cursorWaits v) ∧
    (atBoundary v = true →
      ((∀ y < rowCount v, (getRow v y).size = colCount v) →
          cursorPos (fit v) = place.1 ∧
            cursorHolds (fit v) = place.2 ∧
            cursorWaits (fit v) = (place.2 && (cursorWaits v || !cursorHolds v))) ∧
        (∀ on : Bool,
          Ref.FitShows cap colCount rowCount getRow rowEnd scrollback historyEnds stick
            (feed (fit v) (screens on)) (feed v (screens on))) ∧
        (∀ on : Bool,
          (getModes (feed v (restore on))).origin = false →
            cursorPos (feed (fit v) (restore on)) = cursorPos (fit (feed v (restore on))) ∧
              cursorHolds (feed (fit v) (restore on)) = cursorHolds (fit (feed v (restore on))) ∧
              cursorWaits (feed (fit v) (restore on)) = cursorWaits (fit (feed v (restore on)))) ∧
        ∀ x : Nat, (cursorPos (feed (fit v) (tab x))).1 = (cursorPos (feed v (tab x))).1)

/-! ## The pads a row ends in -/

/-- A row ends in a pad at a width of `cols` columns: `cols` is at least two, and the row's last
cell is blank in some pen's background (`Ref.blank`). -/
@[expose]
def EndsInPad (cols : Nat) (row : Row) : Prop :=
  2 ≤ cols ∧ ∃ p, row.getD (cols - 1) default = Ref.blank p

/-- Each of `rows` that ends padded keeps its pad before the row after it (`Ref.padsBefore`); how
the last row ends is left open. -/
@[expose]
def PadsBefore (rows : List (Row × End)) : Prop :=
  ∀ i,
    i + 1 < rows.length →
      (rows.getD i default).2 = .padded →
      Ref.padsBefore (rows.getD i default).1 (rows.getD (i + 1) default).1 = true

/-- Every row of `v` that ends padded ends in a pad (`EndsInPad`), each row of its screen at the
screen's width and each row of its history at the row's own width. Each pad comes before a glyph of
two columns (`PadsBefore`): each row of the screen before the next, each row of the history before
the next, and the history's newest, while the main screen is shown, before the screen's first
row. -/
@[expose]
def PadsKept {V : Type} (colCount rowCount : V → Nat) (getRow : V → Nat → Row)
    (rowEnd : V → Nat → End) (scrollback : V → List Row) (historyEnds : V → List End)
    (stick : V → Sticky) (v : V) : Prop :=
  (∀ y, y < rowCount v → rowEnd v y = .padded → EndsInPad (colCount v) (getRow v y)) ∧
    (∀ row e,
      (row, e) ∈ (scrollback v).zip (historyEnds v) → e = .padded → EndsInPad row.size row) ∧
    PadsBefore ((List.range (rowCount v)).map fun y => (getRow v y, rowEnd v y)) ∧
    PadsBefore
      (ended (scrollback v) (historyEnds v) ++
        if (stick v).alt then []
        else (List.range (rowCount v)).map fun y => (getRow v y, rowEnd v y))

/-! ## Rows a print lays out -/

/-- A row laid out as a print lays it out (`Ref.laid`). -/
@[expose]
def RowFits (row : Row) : Prop := Ref.laid row = true

/-- Every row of `v`'s screen and of its history fits (`RowFits`): each cell is one a print
writes. -/
@[expose]
def CellsFit {V : Type} (rowCount : V → Nat) (getRow : V → Nat → Row) (scrollback : V → List Row)
    (v : V) : Prop := (∀ y < rowCount v, RowFits (getRow v y)) ∧ ∀ row ∈ scrollback v, RowFits row

/-! ## The ends a resize leaves -/

/-- How a row a grow takes back ends once the fit leaves it `cols` columns wide, the history having
it end `e`: hard when it ended padded and no longer ends in a pad (`EndsInPad`), and `e`
otherwise. -/
@[expose]
def takenEnd (cols : Nat) (row : Row) (e : End) : End :=
  if
      e = .padded ∧
        ¬(2 ≤ cols ∧ row.getD (cols - 1) default = Ref.blank (row.getD (cols - 1) default).pen) then
    .hard
  else e

/-- `rs` with its last row ending hard when `always` says so, or when a grow took rows back
(`taken`) and that row is not `cols` columns wide. -/
@[expose]
def hardenNewest (always taken : Bool) (cols : Nat) : List (Row × End) → List (Row × End)
  | [] => []
  | [(row, e)] => [(row, if always || (taken && row.size != cols) then End.hard else e)]
  | r :: rest => r :: hardenNewest always taken cols rest

/-- The history a resize leaves, oldest first, with how each row ends: the old history's rows
`kept`, then the rows the screen moves into it, `added`, of which it keeps the newest `cap`. Its
newest row ends hard at another width (`same` false), and when a grow took rows back (`taken`) and
left there a row not `cols` columns wide. -/
@[expose]
def resizedHistory (cap cols : Nat) (same taken : Bool) (kept added : List (Row × End)) :
    List (Row × End) := newest cap (hardenNewest (!same) taken cols (kept ++ added))

/-- How a resize from `v` to `u` leaves each row's end, its rows moving as `Resized` says: at
another width every row of the screen ends hard, and at the same width each keeps its end as it
moves, but the last row and a padded row a grow takes back without its pad (`takenEnd`), which end
hard. The history keeps the ends of its rows and of the rows the screen moves into it, but for its
newest (`resizedHistory`), and with the alternate screen shown the main screen behind it takes
rows back as `Resized` says and moves rows into the history as it leaves open. -/
@[expose]
def ResizedEnds {S : Type} (cap : Nat) (colCount rowCount : S → Nat) (getRow : S → Nat → Row)
    (cursorPos : S → Nat × Nat) (rowEnd : S → Nat → End) (scrollback : S → List Row)
    (historyEnds : S → List End) (stick : S → Sticky) (v u : S) : Prop :=
  let same := colCount u == colCount v
  let y := (cursorPos v).2
  let H := ended (scrollback v) (historyEnds v)
  let k := y + 1 - rowCount u
  let p := if (stick v).alt then 0 else min (rowCount u - rowCount v) H.length
  (∀ i < rowCount u,
      rowEnd u i =
        if !same || decide (rowCount u ≤ i + 1) then End.hard
        else
          if i < p then
            takenEnd (colCount u) (getRow u i) (H.getD (H.length - p + i) (#[], .hard)).2
          else if i - p + k < rowCount v then rowEnd v (i - p + k) else .hard) ∧
    ((stick v).alt = false →
      ended (scrollback u) (historyEnds u) =
        resizedHistory cap (colCount u) same (decide (0 < p)) (H.take (H.length - p))
          ((List.range k).map fun i => (getRow v i, rowEnd v i))) ∧
    ((stick v).alt = true →
      ∃ added : List (Row × End),
        ended (scrollback u) (historyEnds u) =
          resizedHistory cap (colCount u) same (decide (0 < min (rowCount u - rowCount v) H.length))
            (H.take (H.length - min (rowCount u - rowCount v) H.length)) added)

/-! ## How each step moves a history's counts -/

/-- **How each step from the state `v` moves its history's counts**, of rows pushed onto it
(`pushes`), of its newest rows taken back onto the screen (`takes`) and of its erasures whole
(`erases`): a feed takes no row back; at a boundary, a feed that may not erase (`mayErase`) erases
nothing and pushes the rows `added` it leaves after the history, which it leaves alone after ED 3
(`Ref.eraseSaved`) when it opens with no REP that repeats a character `v` holds (`repLed`), a REP
of at most 65535 that repeats one moves the history as its prints do (`Ref.prints`), at most a
screenful, and RIS and ED 3 each erase once and push nothing; a resize leaves a state at a boundary
exactly when it was at one (`atBoundary`), erases nothing, takes back the rows `Resized` takes back
and, on the main screen, pushes the rows it moves into the history, and on the alternate screen the
rows the history shows it pushed; and forgetting partial parser state moves no count. -/
@[expose]
def Recounted {S : Type} (cap : Nat) (colCount rowCount : S → Nat) (cursorPos : S → Nat × Nat)
    (scrollback : S → List Row) (stick : S → Sticky) (atBoundary : S → Bool)
    (repeats : S → Option Char) (feed : S → List UInt8 → S) (resize : S → Nat → Nat → S)
    (quiesce : S → S) (pushes takes erases : S → Nat) (v : S) : Prop :=
  (∀ bytes, takes (feed v bytes) = takes v) ∧
    (atBoundary v = true →
      (∀ bytes,
          mayErase bytes = false →
            erases (feed v bytes) = erases v ∧
              ∃ added : List Row,
                scrollback (feed v bytes) = newest cap (scrollback v ++ added) ∧
                  pushes (feed v bytes) = pushes v + added.length ∧
                  (repLed bytes = false ∨ repeats v = none →
                    scrollback (feed v (Ref.eraseSaved ++ bytes)) = newest cap added)) ∧
        (∀ (c : Char) (n : Nat),
          repeats v = some c →
            n ≤ 65535 →
            scrollback (feed v (Ref.Seq.bytes (.rep n))) =
                scrollback (feed v (Ref.prints c (min (Ref.count n) (colCount v * rowCount v)))) ∧
              pushes (feed v (Ref.Seq.bytes (.rep n))) =
                pushes (feed v (Ref.prints c (min (Ref.count n) (colCount v * rowCount v))))) ∧
        erases (feed v [0x1B, 0x63]) = erases v + 1 ∧
        pushes (feed v [0x1B, 0x63]) = pushes v ∧
        erases (feed v Ref.eraseSaved) = erases v + 1 ∧ pushes (feed v Ref.eraseSaved) = pushes v) ∧
    (∀ cols rows,
      atBoundary (resize v cols rows) = atBoundary v ∧
        erases (resize v cols rows) = erases v ∧
        ((stick v).alt = false →
          takes (resize v cols rows) =
              takes v + min (rowCount (resize v cols rows) - rowCount v) (scrollback v).length ∧
            pushes (resize v cols rows) =
              pushes v + ((cursorPos v).2 + 1 - rowCount (resize v cols rows))) ∧
        ((stick v).alt = true →
          takes (resize v cols rows) =
              takes v + min (rowCount (resize v cols rows) - rowCount v) (scrollback v).length ∧
            ∃ added : List Row,
              scrollback (resize v cols rows) =
                  newest cap
                    ((scrollback v).take
                        ((scrollback v).length -
                          min (rowCount (resize v cols rows) - rowCount v) (scrollback v).length) ++
                      added) ∧
                pushes (resize v cols rows) = pushes v + added.length)) ∧
    pushes (quiesce v) = pushes v ∧ takes (quiesce v) = takes v ∧ erases (quiesce v) = erases v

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

/-- `CSI ? 2026 $ p`, DECRQM for private mode 2026: whether a synchronized update is open. -/
@[expose]
def syncAsk : Bytes := [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x32, 0x36, 0x24, 0x70]

/-- `CSI ? 2026 ; 2 $ y`, the DECRPM that answers `syncAsk` with the mode reset: no synchronized
update is open. A terminal of the family that keeps updates closes an open one when its size
changes and answers this after: Ghostty 1.4.0 (`Terminal.resize`, Terminal.zig 4189), kitty
0.51.1 (`screen_resize`, screen.c 811) and tmux 3.8a (`window_pane_resize`, window.c 1712); VTE
0.84.3 and xterm 414 keep none. A resize to the same size is a variation point: linger keeps the
update open, as tmux does, which returns before closing it (window.c 1709-1710), and as kitty
does, which resizes a window's screen only on its first layout or a change of size
(`set_geometry`, window.py 1197); Ghostty closes it on every resize, the same size included
(Terminal.zig 4162-4164). -/
@[expose]
def syncReset : Bytes := [0x1B, 0x5B, 0x3F, 0x32, 0x30, 0x32, 0x36, 0x3B, 0x32, 0x24, 0x79]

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
  /-- OSC 8 with no parameters and no URI, ended by ST: the end of a hyperlink. -/
  | unlink
  /-- OSC `code` with no parameters, ended by ST: xterm's reset of the colours `code` names to the
  terminal's own, the palette's (104), the default foreground's (110), the default background's
  (111) and the cursor's (112). -/
  | colourReset (code : Nat)
  /-- A control sequence with a parameter marker other than `?`: CSI, the marker, `<`, `=` or `>`,
  the parameters and the final byte. -/
  | marked (marker : UInt8) (params : List Nat) (final : UInt8)

/-- The bytes of a write: a title's text in UTF-8, the parameters in decimal, separated by `;`. -/
@[expose]
def Write.bytes : Write → Bytes
  | .title text => [0x1B, 0x5D, 0x32, 0x3B] ++ text.flatMap String.utf8EncodeChar ++ [0x07]
  | .csi priv params inter final =>
    [0x1B, 0x5B] ++ (if priv then [0x3F] else []) ++ Vt.Ref.params params ++ inter ++ [final]
  | .esc inter final => 0x1B :: inter ++ [final]
  | .control byte => [byte]
  | .unlink => [0x1B, 0x5D, 0x38, 0x3B, 0x3B, 0x1B, 0x5C]
  | .colourReset code => [0x1B, 0x5D] ++ Vt.Ref.dec code ++ [0x1B, 0x5C]
  | .marked marker params final => [0x1B, 0x5B, marker] ++ Vt.Ref.params params ++ [final]

end Terminal.Render

namespace Terminal.Keys

/-- `CSI > 4 m`: xterm's modifyOtherKeys back to the resource the person set, which kitty reads as
nothing (`Terminal.Keys.csi`). Where a terminal drops the marker and reads it as SGR 4, an SGR 0
after it undoes it. -/
@[expose]
def reset : Render.Write := .marked 0x3E [4] 0x6D

/-- `CSI < 99 u`: every entry of kitty's keyboard flags on the screen shown popped, as 99 is more
than kitty keeps (`Terminal.Keys.depth`), which xterm reads as nothing: xterm 414 ignores the whole
of a control sequence that begins with `<` (VTPrsTbl.c 477 and 555, `CASE_CSI_IGNORE`). -/
@[expose]
def pop : Render.Write := .marked 0x3C [99] 0x75

/-- **Keyboard quiet**, what linger writes on a screen so that keys arrive there as legacy bytes
(`Terminal.Keys.Legacy`) whatever a previous occupant of the terminal left: modifyOtherKeys back to
the person's own (`reset`), then every entry of the screen's keyboard flags popped (`pop`). -/
@[expose]
def quiet : List Render.Write := [reset, pop]

end Terminal.Keys

namespace Terminal.Render

/-- What a repaint writes first, after its opening bracket: ST (`ESC \`), which ends a string a
program left open; the left and right margins off (`?69l`), which the program the client runs, or
a previous occupant of its terminal, may have left and which would confine the paint as a scroll
region would; the main screen (`?1049l`); the end of a hyperlink (`OSC 8 ; ; ST`), which would
otherwise link what follows, after `?1049l`, since tmux 3.8 gives back at `?1049l` the pen it
saved at `?1049h`, a hyperlink with it, even on the main screen (screen.c 742-751); and keyboard
quiet on the main screen (`Terminal.Keys.quiet`), xterm's modifyOtherKeys the person's own and
kitty's keyboard flags popped there, so that keys arrive as legacy bytes whatever a previous
occupant of the terminal left (`Terminal.Keys.Legacy`). -/
@[expose]
def lead : List Write :=
  [.esc [] 0x5C, .csi true [69] [] 0x6C, .csi true [1049] [] 0x6C, .unlink, Keys.reset, Keys.pop]

/-- What a replay writes between its lead (`lead`) and the history lines (`historyLines`) of a
screen `rows` rows high: insert mode and origin mode off, autowrap on, the whole screen as the
scroll region, ASCII in G0 and G1 and shifted in, the default pen, the screen erased back from its
last cell and home, then the history erased, the default pen and home. -/
@[expose]
def historyHead (rows : Nat) : List Write :=
  [.csi false [4] [] 0x6C, .csi true [6] [] 0x6C, .csi true [7] [] 0x68,
    .csi false [1, rows] [] 0x72, .esc [0x28] 0x42, .esc [0x29] 0x42, .control 0x0F,
    .csi false [0] [] 0x6D, .csi false [9999, 9999] [] 0x48, .csi false [1] [] 0x4A,
    .csi false [] [] 0x48, .csi false [3] [] 0x4A, .csi false [0] [] 0x6D, .csi false [] [] 0x48]

/-- The cells a replay writes of a history row that ends `e`: when it ends hard, the row without
the cells erased in the default pen (`Vt.Ref.blank {}`) that end it, else the whole row. -/
@[expose]
def written (row : Vt.Row) (e : Vt.End) : Vt.Row :=
  if e = .hard then (row.toList.reverse.dropWhile (· == Vt.Ref.blank {})).reverse.toArray else row

/-- The history lines a replay writes from the pen `pen`: each row's written cells (`written`)
painted by `paint`, SGR 0 when the pen the paint leaves has a background other than the default,
then CR LF. -/
@[expose]
def historyLines (paint : Vt.Row → Vt.Pen → Bytes × Vt.Pen) :
    List (Vt.Row × Vt.End) → Vt.Pen → Bytes
  | [], _ => []
  | (row, e) :: rest, pen =>
    (paint (written row e) pen).1 ++
      (if (paint (written row e) pen).2.bg = .default then [] else [0x1B, 0x5B, 0x30, 0x6D]) ++
      [0x0D, 0x0A] ++
      historyLines paint rest
        (if (paint (written row e) pen).2.bg = .default then (paint (written row e) pen).2 else {})

/-- The tab stops a terminal `width` columns wide starts with, one every eight columns, written
over whatever stops a program left: every stop cleared (TBC 3, `CSI 3 g`); at each column `i` of
the terminal, counted from 0, that is a multiple of eight but the first, the cursor moved there
(CHA, `CSI i+1 G`) and a stop set (HTS, `ESC H`); then DECST8C
(`CSI ? 5 W`), with which xterm, VTE and kitty set every stop eight apart however wide the terminal
becomes, as xterm keeps stops past its width and sets none there when it widens, and which tmux 3.8
ignores, so that the stops the pairs set stand there. A terminal whose width linger has not read,
0, gets DECST8C alone, so that one that knows it still gets its stops and none loses every stop to
`CSI 3 g`. A parameter is capped at 65535, so CHA cannot reach a column past 65534: on a terminal
more than 65536 columns wide, wider than any 16-bit `ws_col`, each stop past it is set at 65534
instead. -/
@[expose]
def tabStops (width : Nat) : List Write :=
  (if width = 0 then []
    else
      .csi false [3] [] 0x67 ::
        ((List.range width).filter fun i => i % 8 == 0 && i != 0).flatMap fun i =>
          [.csi false [i + 1] [] 0x47, .esc [] 0x48]) ++
    [.csi true [5] [] 0x57]

/-- What linger writes to hand the terminal back as a client detaches, for a terminal `width`
columns wide, the width the client last read, and nothing more: the reset of each setting a program
may have left that would hamper the shell after it. In order: ST (`ESC \`), which ends a string the
program left open; the left and right margins off (`?69l`), since neither DECSC nor `?1049h` saves
them, so `?1049l` cannot set them again, and under the origin mode xterm's `?1049l` restores, CHA
counts from the left margin; a visit to the alternate screen, `?1049h`, DECST8C (`CSI ? 5 W`),
kitty's keyboard flags popped there (`Terminal.Keys.pop`) and `?1049l`, the main screen, the
handback's only `?1049l`, so that kitty, which keeps each screen's stops (screen.c 202-205) and
keyboard flags apart and whose DECST8C resets the shown screen's stops alone (vt-parser.c 1422-1425,
screen.c 5224-5226), resets its alternate screen's stops and flags whichever screen the handback
starts on: neither kitty, tmux nor xterm changes screens at `?1049h` on the alternate screen or at
`?1049l` on the main one, though xterm 414's `?1049h` there still saves the cursor and clears the
alternate screen it then leaves (charproc.c, `srm_OPT_ALTBUF_CURSOR`), which kitty and tmux leave;
the end of a hyperlink (`OSC 8 ; ; ST`), after `?1049l`, since tmux 3.8 gives back at `?1049l` the
pen it saved at `?1049h`, a hyperlink with it, even on the main screen; the terminal's own colours,
every colour a program sets (OSC 4, 10, 11 and 12) reset, the palette's (OSC 104), the default
foreground's and background's (OSC 110, 111) and the cursor's (OSC 112), as xterm, tmux 3.8, VTE
and kitty read them; the tab stops the terminal starts with (`tabStops`), for the main screen's
stops and for a terminal without DECST8C, such as tmux 3.8, which keeps one set for both screens;
replace mode (`4l`); the cursor steady (`?12l`), then in the terminal's own shape (`0 SP q`,
`7 SP q`), so that the terminal's own cursor is last: Ghostty, kitty, VTE and tmux read 0 as their
own cursor, blinking or steady as set, which a later `?12l` would leave steady, and xterm reads 0 as
DEC's blinking block and 7 as the cursor its resources set, a steady block by default, which
Ghostty, VTE and tmux ignore and kitty reads as 0; the cursor shown (`?25h`); bracketed paste off
(`?2004l`); mouse reports off, every protocol (`?9l`, `?1000l`, `?1001l`, `?1002l`, `?1003l`) and
every encoding (`?1005l`, `?1006l`, `?1015l`, `?1016l`), and focus reports off (`?1004l`);
normal cursor keys (`?1l`) and keypad (`ESC >`); keyboard
quiet on the main screen (`Terminal.Keys.quiet`), xterm's modifyOtherKeys the person's own and
kitty's keyboard flags popped there, so that keys reach the shell as legacy bytes on either screen
whatever a program left (`Terminal.Keys.QuietsBoth`); reverse video off (`?5l`); origin mode off
(`?6l`) and autowrap on (`?7h`); no synchronized update open (`?2026l`); the whole screen to scroll
(`CSI r`); ASCII in G0 and G1 (`ESC ( B`, `ESC ) B`), with G0 shifted in (SI); the cursor at the
bottom left (`CSI 999 ; 1 H`), wherever the visit and the tab stops' CHAs left it; the default pen
(`SGR 0`); and the empty title. Under xterm's `cursorBlink` resource, 7 leaves the cursor steady,
as xterm inverts there the blinking a sequence asks for (`cursorBlinkXOR`). -/
@[expose]
def handback (width : Nat) : List Write :=
  [.esc [] 0x5C, .csi true [69] [] 0x6C, .csi true [1049] [] 0x68, .csi true [5] [] 0x57, Keys.pop,
      .csi true [1049] [] 0x6C, .unlink, .colourReset 104, .colourReset 110, .colourReset 111,
      .colourReset 112] ++
    tabStops width ++
    [.csi false [4] [] 0x6C, .csi true [12] [] 0x6C, .csi false [0] [0x20] 0x71,
      .csi false [7] [0x20] 0x71, .csi true [25] [] 0x68, .csi true [2004] [] 0x6C,
      .csi true [9] [] 0x6C, .csi true [1000] [] 0x6C, .csi true [1001] [] 0x6C,
      .csi true [1002] [] 0x6C, .csi true [1003] [] 0x6C, .csi true [1005] [] 0x6C,
      .csi true [1006] [] 0x6C, .csi true [1015] [] 0x6C, .csi true [1016] [] 0x6C,
      .csi true [1004] [] 0x6C, .csi true [1] [] 0x6C, .esc [] 0x3E, Keys.reset, Keys.pop,
      .csi true [5] [] 0x6C, .csi true [6] [] 0x6C, .csi true [7] [] 0x68, .csi true [2026] [] 0x6C,
      .csi false [] [] 0x72, .esc [0x28] 0x42, .esc [0x29] 0x42, .control 0x0F,
      .csi false [999, 1] [] 0x48, .csi false [0] [] 0x6D, .title []]

/-- What linger writes to hand the terminal back as a client detaches, for a terminal `width`
columns wide, from where what the client was shown left its terminal: the handback for that width
(`handback width`) when between sequences and characters (`atBoundary`), and else CAN first. CAN
(ECMA-48 8.3.6) cancels the sequence or string the terminal is inside, which linger will never
finish, so that the terminal applies none of it, as the handback's ST would apply a title the
session's program had begun; linger writes it only then, as clients are owed a CAN only when they
are inside a sequence the mediator withholds the rest of, and where the terminal did not take all
that it was written, the rest of which linger dropped, so that it may be inside any. A terminal that
reads CAN as data within a string, as kitty does, then ends the string at the handback's ST. tmux 3.8 applies the string at
CAN, as at ST, since its parser runs a string's handler however the string ends (input.c): under
tmux the title cut short still shows until the handback's own. An xterm whose decTerminalID is 100
to 199 draws ▒ (U+2592) at the cursor for this CAN, as a VT100 does for a sequence it cancels
(charproc.c 3680-3692). At xterm's default, 420, it draws nothing. -/
@[expose]
def leaveWrites (atBoundary : Bool) (width : Nat) : List Write :=
  (if atBoundary then [] else [.control 0x18]) ++ handback width

/-- The handback's resets of what a terminal sends but keys: every mouse protocol (`?9l`, `?1000l`,
`?1001l`, `?1002l`, `?1003l`), every mouse encoding (`?1005l`, `?1006l`, `?1015l`, `?1016l`) and
focus reports (`?1004l`) off, and the keypad's numeric mode (DECKPNM, `ESC >`). -/
@[expose]
def inputOff : List Write :=
  [.csi true [9] [] 0x6C, .csi true [1000] [] 0x6C, .csi true [1001] [] 0x6C,
    .csi true [1002] [] 0x6C, .csi true [1003] [] 0x6C, .csi true [1005] [] 0x6C,
    .csi true [1006] [] 0x6C, .csi true [1015] [] 0x6C, .csi true [1016] [] 0x6C,
    .csi true [1004] [] 0x6C, .esc [] 0x3E]

/-- **Input quiet**, what linger writes so that what a person types, presses and does with the
mouse arrives as the bytes the person set the terminal to send, whatever a previous occupant left:
the handback's resets of mouse and focus reports and of the keypad (`inputOff`), then keyboard
quiet (`Terminal.Keys.quiet`). -/
@[expose]
def inputQuiet : List Write := inputOff ++ Keys.quiet

end Terminal.Render

namespace Terminal.Title

/-- The most characters of a title linger writes. -/
@[expose]
def cap : Nat := 500

/-- The window title linger writes for `title`: its characters, each scrubbed, so that none ends
the title or begins a sequence of its own, as many as end between glyphs within `cap` of them
(`Vt.Ref.glyphsWithin`), so that no glyph loses a character that joins it. -/
@[expose]
def shown (title : String) : List Char :=
  Vt.Ref.glyphsWithin (fun _ => 1) cap (title.toList.map Render.scrub)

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

/-- Maximum retained bytes for one possible owned CSI request: more than the 183, `ESC [` included,
that a control sequence of 30 parameters of at most 65535 takes with a private marker and an
intermediate byte, so that what linger writes for a longer one (`Stream.longVerdict`) is never the
sequence itself. -/
@[expose]
def csiCap : Nat := 192

/-- Maximum retained bytes for one possible owned OSC request. -/
@[expose]
def oscCap : Nat := 256

/-- Maximum retained bytes for one possible owned DCS request. -/
@[expose]
def dcsCap : Nat := 2048

/-- Maximum bytes the scanner holds of an OSC clients are shown, from its `ESC ]`: it releases one
whole, with its terminator's last byte, in at most 65536 bytes, which one 64 KiB output frame
carries, so that a client receives it in one frame and its terminal never holds part of it. -/
@[expose]
def holdCap : Nat := 65535

/-- What an OSC clients are shown is, as the scanner holds one longer than `oscCap` whole
(`Scan.oscHeld`): a title, whose text the terminal reads from the bytes it keeps of it
(`Vt.oscKept`); a data string, which has no small natural size: a clipboard's set or an iTerm2
file; or a control string, any other OSC clients are shown: an icon's name, a hyperlink, a colour,
a notification, a mark or a working directory. -/
inductive Held where
  /-- A title: held to what the terminal keeps of it and released as the terminal read it. -/
  | title
  /-- A data string: held within `holdCap` bytes, past which it streams. -/
  | data
  /-- A control string: held within `holdCap` bytes, past which it is withheld whole. -/
  | control
  deriving Repr, DecidableEq, Inhabited

/-- The state of the scanner between the pty and the presentation clients. Candidate buffers
are reversed, making byte-at-a-time accumulation O(1). A sequence is held until the scanner can
tell what it is: an escape sequence until its final byte, a control sequence within `csiCap`
bytes, and past them followed, as the terminal collects it, to its final byte, an OSC within
`oscCap` bytes, and one clients are shown within `holdCap`, a DCS's head within `csiCap` bytes and
an XTGETTCAP or DECRQSS request within `dcsCap`, an APC until its first byte, and a UTF-8 character
until its last byte, so that clients are shown it whole, or the U+FFFD the terminal draws for it
when a byte cuts it short; it is then released, rewritten or withheld, and a string that passes
streams its payload. Passthrough states retain no payload, but the ESC that may begin a string's
ST. A state that withholds the rest of a sequence keeps whether clients are inside it (`cancels`),
as they are when an older linger released its start: clients are then owed a CAN, released when
the sequence ends, is cancelled or is abandoned. -/
inductive Scan where
  /-- Outside any sequence and character: every byte but ESC and a UTF-8 lead byte is released at
  once, or withheld or rewritten when the terminal reads it otherwise than a client would. -/
  | ground
  /-- A UTF-8 character's bytes so far, reversed, from its lead byte, `C2` to `F4`: held until the
  byte that ends it or cuts it short, as the terminal's decoder reads them. -/
  | lead (rev : Bytes)
  /-- After ESC, which is held until the next byte. -/
  | esc
  /-- After ESC and its first intermediate byte, `first`, held until the final byte. -/
  | escInter (first : UInt8)
  /-- An escape sequence withheld until its final byte; `cancels` marks that clients are inside
  it, and are owed a CAN. -/
  | escDrop (cancels : Bool)
  /-- A control sequence, held within `csiCap` bytes. -/
  | csi (rev : Bytes)
  /-- A control sequence withheld until its final byte; `cancels` marks that clients are inside
  it, and are owed a CAN. -/
  | csiDrop (cancels : Bool)
  /-- A control sequence longer than `csiCap` bytes, of which the scanner holds nothing and
  clients have seen nothing: the terminal collects it, its parameters as numbers, and at its
  final byte clients are shown what `Stream.longVerdict` shows of what the terminal read. -/
  | csiLong
  /-- An OSC sequence, held within `oscCap` bytes; `escSeen` marks a trailing ESC. -/
  | osc (rev : Bytes) (escSeen : Bool)
  /-- An OSC longer than `oscCap` that clients are shown, of the kind `kind`, held whole within
  `holdCap` bytes until BEL or ST, of which clients have been shown nothing: its bytes so far,
  reversed, from its `ESC ]`, a title's but those past the text the terminal keeps of it
  (`Vt.oscKept`), and `count`, how many they are; `escSeen` marks a trailing ESC, which may begin
  ST. -/
  | oscHeld (kind : Held) (rev : Bytes) (count : Nat) (escSeen : Bool)
  /-- A data string clients are shown past `holdCap` bytes, released byte by byte until BEL or ST;
  `escSeen` marks an ESC held, which may begin ST. -/
  | oscPass (escSeen : Bool)
  /-- An OSC withheld until BEL or ST; `escSeen` marks an ESC, which may begin ST, and `cancels`
  that clients are inside it, and are owed a CAN. -/
  | oscDrop (escSeen : Bool) (cancels : Bool)
  /-- A DCS's `ESC P` and its parameter and intermediate bytes, held within `csiCap` bytes until
  its final byte. -/
  | dcsHead (rev : Bytes)
  /-- An XTGETTCAP or DECRQSS request held within `dcsCap` bytes; `escSeen` marks an ESC
  held outside the payload, which may begin ST. -/
  | dcs (kind : UInt8) (payloadRev : Bytes) (escSeen : Bool)
  /-- After `ESC _`, held until the APC's first byte. -/
  | apcIntro
  /-- A DCS or APC string that clients are shown, a sixel or ReGIS image or a kitty graphics
  command, released byte by byte until ST but for a BEL: `rang` marks a BEL within it, which rang
  the terminal and which clients are owed once the string ends; `escSeen` marks an ESC held,
  which may begin ST. -/
  | strPass (escSeen : Bool) (rang : Bool)
  /-- A DCS, SOS, PM or APC string withheld until ST: `sos` marks SOS, whose BEL is data;
  `escSeen` marks an ESC, which may begin ST; `cancels` marks that clients are inside the string,
  and are owed a CAN; and `rang` that they are owed a BEL that rang the terminal within it. -/
  | strDrop (sos : Bool) (escSeen : Bool) (cancels : Bool) (rang : Bool)
  /-- After a C1 byte within the sequence `inner`, which no client is shown, held for the byte
  after it. -/
  | c1 (inner : Scan)
  deriving Repr, DecidableEq, Inhabited

/-- What clients are owed of the bytes the scanner holds, which no client has seen yet, should the
sequence end with them: those bytes, in the order they came, an ESC, an escape sequence's first
intermediate byte, a candidate request, the head of a DCS, the start of an APC, or the ESC that may
begin the ST of a string clients are shown; for a UTF-8 character cut short, the one U+FFFD the
terminal draws for its bytes, as Unicode §3.9 has a decoder replace a maximal subpart
(`Vt.Ref.decode`); and nothing of an OSC held whole (`oscHeld`), which clients are shown only as
it ends. -/
@[expose]
def Scan.held : Scan → Bytes
  | .lead _ => [0xEF, 0xBF, 0xBD]
  | .esc => [ESC]
  | .escInter first => [ESC, first]
  | .csi rev => rev.reverse
  | .osc rev _ => rev.reverse
  | .oscPass escSeen => if escSeen then [ESC] else []
  | .dcsHead rev => rev.reverse
  | .dcs kind payloadRev escSeen =>
    [ESC, 0x50, kind, 0x71] ++ payloadRev.reverse ++ (if escSeen then [ESC] else [])
  | .apcIntro => [ESC, 0x5F]
  | .strPass escSeen _ => if escSeen then [ESC] else []
  | .c1 inner => inner.held
  | .ground | .escDrop _ | .csiDrop _ | .csiLong | .oscHeld .. | .oscDrop _ _ | .strDrop _ _ _ _ =>
    []

/-- The bell the scanner owes clients: a BEL within a DCS, PM or APC string that clients were
inside, which rang the terminal and reaches clients once the string ends. -/
@[expose]
def Scan.owed : Scan → Bytes
  | .strPass _ rang | .strDrop _ _ _ rang => if rang then [0x07] else []
  | .c1 inner => inner.owed
  | _ => []

/-- Whether clients are inside a sequence the scanner withholds the rest of, and are owed the CAN
that ends it. -/
@[expose]
def Scan.cancels : Scan → Bool
  | .escDrop cancels | .csiDrop cancels | .oscDrop _ cancels | .strDrop _ _ cancels _ => cancels
  | .c1 inner => inner.cancels
  | _ => false

/-- Whether clients are inside the sequence the scanner is in once they are shown what it holds
(`Scan.held`), and so are owed the CAN that cancels it should it be cut short: inside a sequence
it holds the start of or passes, and inside one it withholds the rest of where they were inside it
before (`Scan.cancels`); not inside a character, a control sequence longer than `csiCap`, an OSC
held whole or a sequence withheld, of which they were shown nothing, so that their terminal is in
ground, where a CAN would be a signal with nothing to mean. -/
@[expose]
def Scan.inside : Scan → Bool
  | .ground | .lead _ | .csiLong | .oscHeld .. => false
  | .escDrop cancels | .csiDrop cancels | .oscDrop _ cancels | .strDrop _ _ cancels _ => cancels
  | .c1 inner => inner.inside
  | _ => true

/-- The scanner retains at most its caps: the memory bound a session state keeps. -/
@[expose]
def Scan.Bounded : Scan → Prop
  | .lead rev => rev.length ≤ 3
  | .csi rev => rev.length ≤ csiCap
  | .osc rev _ => rev.length ≤ oscCap
  | .oscHeld _ rev count _ => count = rev.length ∧ rev.length ≤ holdCap
  | .dcsHead rev => rev.length ≤ csiCap
  | .dcs kind payloadRev escSeen =>
    ([ESC, 0x50, kind, 0x71] ++ payloadRev.reverse ++ (if escSeen then [ESC] else [])).length ≤
      dcsCap
  | .c1 inner => inner.Bounded
  | _ => True

/-- A scanner state cut to what its caps let it hold (`Scan.Bounded`), its newest bytes kept:
three of a UTF-8 character, `csiCap` of a control sequence and of a DCS's head, `oscCap` of an
OSC, `holdCap` of one held whole, with its count what it then holds, and of a held DCS what
`dcsCap` leaves of its payload; and within a C1 byte's sequence the same, where a second C1 byte,
which the scanner never holds, cuts it to nothing (`ground`). A state is its own cut exactly when it
holds no more than its caps let it, counts what it holds and holds no C1 byte within a C1 byte's
sequence. -/
@[expose]
def Scan.capped : Scan → Scan
  | .lead rev => .lead (rev.take 3)
  | .csi rev => .csi (rev.take csiCap)
  | .osc rev escSeen => .osc (rev.take oscCap) escSeen
  | .oscHeld kind rev _ escSeen =>
    .oscHeld kind (rev.take holdCap) (rev.take holdCap).length escSeen
  | .dcsHead rev => .dcsHead (rev.take csiCap)
  | .dcs kind payloadRev escSeen =>
    .dcs kind (payloadRev.take (dcsCap - 4 - if escSeen then 1 else 0)) escSeen
  | .c1 (.c1 _) => .ground
  | .c1 inner => .c1 inner.capped
  | s => s

/-- The command line a shell gives with a `C` mark, as the mediator read it: the bytes it
decoded, and whether they are all of it. A mark longer than `oscCap`, of which the mediator keeps
the bytes within its first `oscCap`, or a value that stops decoding, gives the bytes read before
that, not whole. -/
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

/-- A clipboard write a program asked for, an OSC 52 that sets: the selections it names and the
data, each as it wrote them but for their format effectors. -/
structure Clip where
  /-- The selections, as written but for format effectors: `c` for the clipboard, `p` for the
  primary selection. -/
  selection : String
  /-- The data, as written but for format effectors. -/
  data : String
  deriving DecidableEq, Repr

/-- Whether a byte is a format effector, BS to CR (00/08 to 00/13), which ECMA-48 allows in a
command string. -/
@[expose]
def formatEffector (b : UInt8) : Bool := 0x08 ≤ b && b ≤ 0x0D

/-- The selections and the data of an OSC 52's payload after its `52;`, without its format
effectors (`formatEffector`): what comes before its first `;`, and what comes after it. -/
@[expose]
def clipParts (rest : List UInt8) : List UInt8 × List UInt8 :=
  ((rest.filter (!formatEffector ·)).takeWhile (· != 0x3B),
    ((rest.filter (!formatEffector ·)).dropWhile (· != 0x3B)).drop 1)

/-- Whether an OSC's payload `p` is an OSC 52 that sets: `52;`, then its selections, `;` and its
data (`clipParts`), each byte printable ASCII other than `?` or a format effector. -/
@[expose]
def clipSets (p : List UInt8) : Bool :=
  match p with
  | 0x35 :: 0x32 :: 0x3B :: rest =>
    rest.contains 0x3B && rest.all fun b => 0x20 ≤ b && b < 0x7F && b != 0x3F || formatEffector b
  | _ => false

/-- Whether an OSC's payload `p` begins as an OSC 52 that sets (`clipSets`) does: `52;`, then bytes
each printable ASCII other than `?` or a format effector, whether or not its `;` is among them. -/
@[expose]
def clipBegins (p : List UInt8) : Bool :=
  match p with
  | 0x35 :: 0x32 :: 0x3B :: rest =>
    rest.all fun b => 0x20 ≤ b && b < 0x7F && b != 0x3F || formatEffector b
  | _ => false

/-- The payload clients are shown of an OSC whose payload is `p`: one that sets a clipboard
(`clipSets`) without its format effectors, as tmux drops the controls inside an OSC, and any other
as written. -/
@[expose]
def shownPayload (p : List UInt8) : List UInt8 :=
  if clipSets p then p.filter (!formatEffector ·) else p

/-- The clipboard write an OSC's payload `p` asks for, of an OSC that takes `size` bytes from its
`ESC ]` to its terminator's last byte: the write `p` sets (`clipSets`), read past its format
effectors (`clipParts`), when the scanner holds the OSC whole, in at most one byte more than
`holdCap`; none, a write too long to hold, when it does not and the first `oscCap - 2` bytes of
`p`, on which the scanner decides, begin a set (`clipBegins`), whether or not a `;` follows them,
since clients are then shown the OSC as it streams; and nothing else. -/
@[expose]
def clipOf (p : List UInt8) (size : Nat) : Option (Option Clip) :=
  if size ≤ holdCap + 1 then
    if clipSets p then
      some
        (some
          { selection := String.ofList ((clipParts (p.drop 3)).1.map fun b => Char.ofNat b.toNat),
            data := String.ofList ((clipParts (p.drop 3)).2.map fun b => Char.ofNat b.toNat) })
    else none
  else if clipBegins (p.take (oscCap - 2)) then some none else none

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
  /-- The clipboard writes the chunk completed, in order (`clipOf`), none for one too long to
  hold. -/
  clips : List (Option Clip) := []

/-- What two chunks fed one after the other give, `first` then `second`, fed where `first` left
the terminal and the scanner: where `second` leaves them, the bytes released to clients, the
replies, the marks and the clipboard writes of both, in order, that the chunks asked for someone
when either did, the later notification and progress report, or the earlier when the later chunk
has none, and that they added rows to the history when either did. -/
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
  clips := first.clips ++ second.clips

end Terminal.Mediation

namespace Terminal.Stream

/-- A whole unit of terminal output, as ECMA-48 divides a stream and DEC's parser (vt100.net)
reads it: a printable ASCII character, a C0 control other than ESC or DEL, a control sequence
(`CSI`, with or without a private marker, `<`, `=`, `>` or `?`), as its numbers write it or as its
bytes do, an operating system command (`OSC`) ended by BEL or by ST, a DCS, SOS, PM or APC string ended by ST, an escape sequence with a final byte and
intermediate bytes or none, a control or escape sequence written with a byte raised to 8 bits, a
character from U+0080 in UTF-8, or a byte that begins no UTF-8 character. -/
inductive Token where
  /-- A printable ASCII character. -/
  | text (c : Char)
  /-- A C0 control other than ESC, or DEL. -/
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
  /-- `CSI`, parameter bytes, `0` to `?`, intermediate bytes, ` ` to `/`, and a final byte: a
  control sequence as its bytes write it, whether `csi` writes it or not, as with an empty or
  zero-led parameter, a sub-parameter (`:`) or an intermediate byte. -/
  | seq (params inters : List UInt8) (final : UInt8)
  /-- `ESC`, intermediate bytes and a final byte, as ECMA-35 writes a designation. -/
  | escSeq (inters : List UInt8) (final : UInt8)
  /-- A character from U+0080, in UTF-8. -/
  | char (c : Char)
  /-- A byte that begins no UTF-8 character, `80` to `C1` or `F5` to `FF`, between characters. -/
  | stray (b : UInt8)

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
  | .seq ps is f => [0x1B, 0x5B] ++ ps ++ is ++ [f]
  | .escSeq is f => [0x1B] ++ is ++ [f]
  | .char c => String.utf8EncodeChar c
  | .stray b => [b]

/-- A token a program may write with a byte raised (`Token.raised`): a control sequence, whether
its numbers or its bytes write it, REP among them, or an escape sequence. -/
@[expose]
def Token.Raisable : Token → Prop
  | .csi _ _ _ | .seq _ _ _ | .esc _ | .escSeq _ _ => True
  | _ => False

/-- A token as a program writes one: a character is printable ASCII, a control is a C0 control
but ESC, or DEL, a control sequence has a private marker, if any, from `<` to `?`, at most 30
parameters of at most 65535 and a final byte from `@` to `~`, a string's data holds no BEL, ESC,
CAN or SUB and an OSC's payload neither, and fits the 256 bytes the mediator holds of a possible
request, `ESC ]` and an ending ESC included; an escape sequence's final byte is from `0` to `~` and
begins no control sequence or string; and a raised token raises a byte after the ESC of a token it
may raise. A control sequence written by its bytes, of any length, has parameter bytes, `0` to
`?`, then, from an intermediate byte, ` ` to `/`, bytes from ` ` to `?`, parameter bytes after an
intermediate one among them, then a final byte from `@` to `~`; an escape sequence with
intermediate bytes has one at least and a final byte from `0` to `~`; a character is one from
U+0080; and a byte that begins no character is one from `80` to `C1` or from `F5`. -/
@[expose]
def Token.Ok : Token → Prop
  | .text c => 0x20 ≤ c.toNat ∧ c.toNat < 0x7F
  | .control b => b < 0x20 ∧ b ≠ 0x1B ∨ b = 0x7F
  | .csi m ps f =>
    (∀ b ∈ m, 0x3C ≤ b ∧ b ≤ 0x3F) ∧ ps.length ≤ 30 ∧ (∀ n ∈ ps, n ≤ 65535) ∧ 0x40 ≤ f ∧ f ≤ 0x7E
  | .osc p _ =>
    (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧ p.length + 3 ≤ Mediation.oscCap
  | .str i d =>
    (i = 0x50 ∨ i = 0x58 ∨ i = 0x5E ∨ i = 0x5F) ∧ ∀ b ∈ d, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A
  | .esc f => 0x30 ≤ f ∧ f ≤ 0x7E ∧ f ≠ 0x50 ∧ f ≠ 0x58 ∧ f ≠ 0x5B ∧ f ≠ 0x5D ∧ f ≠ 0x5E ∧ f ≠ 0x5F
  | .raised t i => t.Ok ∧ t.Raisable ∧ 1 ≤ i ∧ i < t.bytes.length
  | .seq ps is f =>
    (∀ b ∈ ps, 0x30 ≤ b ∧ b ≤ 0x3F) ∧
      (∀ b ∈ is.take 1, 0x20 ≤ b ∧ b ≤ 0x2F) ∧ (∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x3F) ∧ 0x40 ≤ f ∧ f ≤ 0x7E
  | .escSeq is f => is ≠ [] ∧ (∀ b ∈ is, 0x20 ≤ b ∧ b ≤ 0x2F) ∧ 0x30 ≤ f ∧ f ≤ 0x7E
  | .char c => 0x80 ≤ c.toNat
  | .stray b => 0x80 ≤ b ∧ b ≤ 0xC1 ∨ 0xF5 ≤ b

/-- The window title after a token: OSC 0 and OSC 2 (xterm's `ctlseqs`) set it to their text when
it is UTF-8, as a run reads and cuts one (`Vt.Ref.titleText`, `Vt.Ref.titleCut`), and `0` or `2`
alone to the empty one; nothing else sets it, OSC 1, the icon name, among them, nor RIS (`ESC c`),
which keeps it, as Ghostty 1.4.0, kitty 0.51.1 and tmux 3.8a do, where VTE 0.84.3 empties it. -/
@[expose]
def Token.retitle (title : String) : Token → String
  | .osc [0x30] _ | .osc [0x32] _ => ""
  | .osc (0x30 :: 0x3B :: rest) _ | .osc (0x32 :: 0x3B :: rest) _ =>
    ((Vt.Ref.titleText rest).map fun cs => String.ofList (Vt.Ref.titleCut cs)).getD title
  | _ => title

/-- The clipboard write a token asks for: an OSC's, in the bytes it takes (`Mediation.clipOf`). -/
@[expose]
def Token.clip : Token → Option (Option Mediation.Clip)
  | .osc p st => Mediation.clipOf p (p.length + if st then 4 else 3)
  | _ => none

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
column and row, from 0, whether origin mode is set, the top row of the scroll region, from 0, the
screen's width and height, the modes and whether the alternate screen is shown. -/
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
  /-- The modes. -/
  modes : Vt.Modes
  /-- Whether the alternate screen is shown. -/
  alt : Bool

/-- What a reply reads of a terminal, through the emulator's accessors. -/
@[expose]
def seenOf {V : Type} (colCount rowCount : V → Nat) (cursorPos : V → Nat × Nat)
    (getModes : V → Vt.Modes) (stick : V → Vt.Sticky) (v : V) : Seen :=
  { cursor := cursorPos v, origin := (getModes v).origin, top := (stick v).top, cols := colCount v,
    rows := rowCount v, modes := getModes v, alt := (stick v).alt }

/-- The row a cursor position report gives, from 1: under origin mode from the scroll region's
top, a cursor above the region on its first row, and otherwise from the screen's top. A variation
point for a cursor outside the region under origin mode: linger saturates at the region's top, as
Ghostty 1.4.0 (`cursorReportPos`, stream_handler.zig 848-856) and kitty 0.51.1 (screen.c 3564) do,
counting a row below the region on past its bottom, where VTE 0.84.3 reports such a row as the
region's bottom (vteseq.cc 6272) and tmux 3.8a reports every row from the screen's top (input.c
1731). -/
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

/-! ## A control sequence as the terminal collects it -/

/-- What linger's terminal holds of a control sequence it collects, between `CSI` and the final
byte: the private marker it read first, the parameters it closed, the one it is reading, whether a
colon introduced that one and whether a digit was read since the last separator, the intermediate
bytes it read, and whether the sequence is one it acts on nothing for. -/
structure Csi.Collect where
  /-- The private marker, `<`, `=`, `>` or `?`, read as the sequence's first byte. -/
  marker : Option UInt8 := none
  /-- The closed parameters, in order: each value, at most 65535, and whether a colon introduced
  it, a sub-parameter. -/
  params : List (Nat × Bool) := []
  /-- The parameter being read, saturating at 65535. -/
  cur : Nat := 0
  /-- Whether a colon introduced the parameter being read. -/
  curSub : Bool := false
  /-- Whether a digit was read since the last separator. -/
  haveCur : Bool := false
  /-- The intermediate bytes, in order. -/
  inters : List UInt8 := []
  /-- Whether more than 30 parameters came, a private marker came after the first byte, or a
  parameter byte came after an intermediate byte. No terminal acts on a sequence of the last two
  kinds, as DEC's parser reads them. Terminals part ways on many parameters: tmux 3.8 drops a
  sequence of more than 23, xterm 414 keeps 30 and runs the 30th parameter's digits on past further
  separators, and VTE 0.84.3 ignores one of more than 32 parameters and sub-parameters; linger keeps
  30, as xterm does, and acts on none past them. A tmux client drops a program's sequence of 24 to
  30 parameters, which linger acts on, as it would without linger; the SGRs a repaint writes carry
  at most 10 (`Render.penSgr`). -/
  ignored : Bool := false

/-- The collector at a separator, `;` or, with `sub`, `:`: the parameter read so far is closed,
an omitted one as 0, unless 30 are, when the sequence is one the terminal ignores. -/
@[expose]
def Csi.Collect.push (c : Csi.Collect) (sub : Bool) : Csi.Collect :=
  if 30 ≤ c.params.length then
    { c with
      ignored := true, cur := 0, haveCur := false }
  else
    { c with
      params := c.params ++ [(min c.cur 65535, c.curSub)], cur := 0, curSub := sub,
      haveCur := false }

/-- The collector after a byte of a control sequence before its final byte, as linger's terminal
reads it: a digit adds to the parameter it reads, `;` and `:` close it, a private marker counts
as the sequence's first byte only, an intermediate byte is kept, a parameter byte after one makes
a sequence no terminal acts on, and a control or DEL, which the terminal executes or ignores
without leaving the sequence, changes nothing. -/
@[expose]
def Csi.Collect.step (c : Csi.Collect) (b : UInt8) : Csi.Collect :=
  let late := c.ignored || !c.inters.isEmpty
  if 0x30 ≤ b ∧ b ≤ 0x39 then
    { c with
      cur := min (c.cur * 10 + (b.toNat - 0x30)) 65535, haveCur := true, ignored := late }
  else
    if b = 0x3B then { c.push false with ignored := late || (c.push false).ignored }
    else
      if b = 0x3A then { c.push true with ignored := late || (c.push true).ignored }
      else
        if 0x3C ≤ b ∧ b ≤ 0x3F then
          if c.marker = none ∧ c.params = [] ∧ c.haveCur = false ∧ c.inters = [] then
            { c with marker := some b }
          else { c with ignored := true }
        else if 0x20 ≤ b ∧ b ≤ 0x2F then { c with inters := c.inters ++ [b] } else c

/-- The collector as the final byte closes it: the digits it read, or a trailing omitted
parameter, closed as a separator closes them, unless 30 parameters are. -/
@[expose]
def Csi.Collect.close (c : Csi.Collect) : Csi.Collect :=
  if c.haveCur then
    if 30 ≤ c.params.length then { c with ignored := true }
    else { c with params := c.params ++ [(min c.cur 65535, c.curSub)] }
  else if c.params = [] then c else c.push false

/-- A control sequence as linger's terminal reads it, from the bytes between `CSI` and the final
byte: its private marker, its parameters, each with whether a colon introduced it, its
intermediate bytes, and whether the terminal acts on nothing for it (`Csi.Collect`). -/
structure Csi where
  /-- The private marker, read as the sequence's first byte. -/
  marker : Option UInt8
  /-- The parameters, in order: each value and whether it is a sub-parameter. -/
  params : List (Nat × Bool)
  /-- The intermediate bytes, in order. -/
  inters : List UInt8
  /-- Whether the terminal acts on nothing for the sequence (`Csi.Collect.ignored`). -/
  ignored : Bool

/-- The control sequence the bytes between `CSI` and the final byte write, as linger's terminal
collects them (`Csi.Collect.step`, `Csi.Collect.close`). -/
@[expose]
def Csi.read (body : List UInt8) : Csi :=
  let c := (body.foldl Csi.Collect.step {}).close
  { marker := c.marker, params := c.params, inters := c.inters, ignored := c.ignored }

/-- A sequence's parameters' values, sub-parameters among them, as the terminal indexes them. -/
@[expose]
def Csi.values (c : Csi) : List Nat := c.params.map (·.1)

/-- A sequence's parameter `i`, 0 when it has none, before the default the terminal reads for 0. -/
@[expose]
def Csi.value (c : Csi) (i : Nat) : Nat := c.values.getD i 0

/-- Whether a control sequence, by what it reads as and its final byte, is a request a client's
terminal would answer and linger's answers with nothing: tertiary device attributes, DA3
(`CSI = c`, `CSI = 0 c`); a DEC device status report but the two linger answers, 996 among them,
whose answer the colour OSC 11 gives already (`CSI ? Ps n`); xterm's key modifier queries,
XTQMODKEYS (`CSI ? Pp m`) and XTQFMTKEYS (`CSI > Pp g`); xterm's window reports, the window's
state (11), its position (13), the screen's size in pixels (15), its size in characters (19) and
every spelling of the text area's size and the titles (18, 20, 21) but the ones `csiRequests`
lists; DECREQTPARM (`CSI Ps x`); the presentation state, terminal state and preferred
supplemental set reports, DECRQPSR (`CSI Ps $ w`), DECRQTSR (`CSI Ps $ u`) and DECRQUPSS
(`CSI & u`); the locator's position, DECRQLP (`CSI Ps ' |`); a rectangle's checksum, DECRQCRA
(`CSI … * y`); and xterm's reports of the pen, the colour stack and the title stack, XTREPORTSGR
(`CSI … # |`), XTREPORTCOLORS (`CSI # R`) and XTTITLEPOS (`CSI # S`). -/
@[expose]
def Csi.asks (c : Csi) (final : UInt8) : Bool :=
  !c.ignored &&
    match c.marker, c.inters, final with
    | some 0x3D, [], 0x63 => c.values == [] || c.values == [0]
    | some 0x3F, [], 0x6E => true
    | some 0x3F, [], 0x6D => true
    | some 0x3E, [], 0x67 => true
    | none, [], 0x74 => [11, 13, 15, 18, 19, 20, 21].contains (c.value 0)
    | none, [], 0x78 => true
    | none, [0x24], 0x77 => true
    | none, [0x24], 0x75 => true
    | none, [0x26], 0x75 => true
    | none, [0x27], 0x7C => true
    | none, [0x2A], 0x79 => true
    | none, [0x23], 0x7C => true
    | none, [0x23], 0x52 => true
    | none, [0x23], 0x53 => true
    | _, _, _ => false

/-- Whether a control sequence, by what it reads as and its final byte, is DECRQM, the request
for a mode's state: `CSI Ps $ p` for an ANSI mode and `CSI ? Ps $ p` for a DEC private one. -/
@[expose]
def Csi.modeAsked (c : Csi) (final : UInt8) : Bool :=
  !c.ignored && final == 0x70 && c.inters == [0x24] && (c.marker == none || c.marker == some 0x3F)

/-- A mode's state as DECRPM reports it, from what the terminal shows once the request has been
fed, a DEC private mode when `dec`, else an ANSI one: 1 when set and 2 when reset, for the modes
the terminal keeps: the cursor keys (1), reverse video (5), origin mode (6), autowrap (7), the
cursor's blinking (12) and visibility (25), the keypad (66), focus reports (1004), bracketed
paste (2004) and a synchronized update (2026); a mouse protocol (9, 1000, 1002, 1003) set when it
is the one tracked and an encoding (1005, 1006, 1015, 1016) when it is the one selected; the
alternate screens (47, 1047, 1049) set when the alternate screen is shown; and insert mode (4).
xterm's meta key's eighth bit (1034), which no sequence sets, is permanently reset, 4. Every other
mode, 1001 and 1048, which the terminal does not keep, and the modes it lets through to its
clients unread, among them, is not recognized, 0. -/
@[expose]
def modeState (s : Seen) (dec : Bool) (n : Nat) : Nat :=
  if dec then
    match n with
    | 1 => if s.modes.appCursor then 1 else 2
    | 5 => if s.modes.reverseVideo then 1 else 2
    | 6 => if s.modes.origin then 1 else 2
    | 7 => if s.modes.wrap then 1 else 2
    | 12 => if s.modes.cursorBlink then 1 else 2
    | 25 => if s.modes.cursorVisible then 1 else 2
    | 66 => if s.modes.appKeypad then 1 else 2
    | 1004 => if s.modes.focusEvents then 1 else 2
    | 1034 => 4
    | 2004 => if s.modes.bracketedPaste then 1 else 2
    | 2026 => if s.modes.synchronized then 1 else 2
    | 9 | 1000 | 1002 | 1003 => if s.modes.mouse = n then 1 else 2
    | 1005 | 1006 | 1015 | 1016 => if s.modes.mouseEncoding.mode = n then 1 else 2
    | 47 | 1047 | 1049 => if s.alt then 1 else 2
    | _ => 0
  else if n = 4 then if s.modes.insert then 1 else 2 else 0

/-- The reply to DECRQM, `c`, which asks for the mode its first parameter names, 0 when it has
none: DECRPM, `CSI ? Ps ; Pm $ y` for a DEC private mode and `CSI Ps ; Pm $ y` for an ANSI one,
`Pm` the mode's state (`modeState`). -/
@[expose]
def modeReply (s : Seen) (c : Csi) : List UInt8 :=
  [0x1B, 0x5B] ++ c.marker.toList ++ Vt.Ref.dec (c.value 0) ++ [0x3B] ++
    Vt.Ref.dec (modeState s (c.marker == some 0x3F) (c.value 0)) ++
    [0x24, 0x79]

/-- The reply to a control sequence, by the bytes between `CSI` and its final byte and that byte:
DECRQM's, as the terminal reads it (`modeReply`), and any other's by its bytes (`csiReply`). -/
@[expose]
def csiAnswer (version : String) (s : Seen) (body : List UInt8) (final : UInt8) : List UInt8 :=
  if (Csi.read body).modeAsked final then modeReply s (Csi.read body)
  else csiReply version s ([0x1B, 0x5B] ++ body ++ [final])

/-- Whether the terminal owns a control sequence, by the bytes between `CSI` and its final byte
and that byte: one `csiRequests` lists, as it spells it, a request it answers with nothing
(`Csi.asks`), as it reads it, or DECRQM (`Csi.modeAsked`), which it answers from the modes it
keeps, as it reads it. -/
@[expose]
def csiOwned (body : List UInt8) (final : UInt8) : Bool :=
  csiRequests.contains ([0x1B, 0x5B] ++ body ++ [final]) || (Csi.read body).asks final ||
    (Csi.read body).modeAsked final

/-- An OSC's number, the decimal digits its payload begins with, up to its first `;` or its end,
written as a number is, with no leading zero. -/
@[expose]
def oscNumber (payload : List UInt8) : Option Nat :=
  let ds := payload.takeWhile (· != 0x3B)
  if ds = [] ∨ (ds.length ≠ 1 ∧ ds.head? = some 0x30) ∨ ds.any (fun b => b < 0x30 || 0x39 < b) then
    none
  else some (ds.foldl (fun n b => n * 10 + (b.toNat - 0x30)) 0)

/-- Whether an OSC payload is a query a client's terminal would answer and linger's answers with
nothing: xterm's queries of the features it allows and disallows, OSC 60, 61 and 62. -/
@[expose]
def oscAsks (payload : List UInt8) : Bool := [60, 61, 62].contains ((oscNumber payload).getD 0)

/-- Whether the terminal owns a token, answering it itself and withholding it from every client: a
control sequence it owns (`csiOwned`), whether its numbers or its bytes write it, an OSC query
(`oscQuery`, `oscAsks`), an XTGETTCAP or DECRQSS request, `DCS + q` or `DCS $ q` and a payload,
that fits what the terminal holds of one, `Mediation.dcsCap` bytes with its `ESC P`, kind, `q` and
the ESC that begins its ST, xterm's resource query, XTGETXRES (`DCS + Q`), which it answers with
nothing, and DECID (`ESC Z`), the VT100's request for its attributes. A longer request reaches
no client either (`Stream.Token.verdict`), and is not answered. A token written with a raised byte
is owned as it reads. -/
@[expose]
def Token.owned : Token → Bool
  | .csi m ps f => csiOwned (m.toList ++ Vt.Ref.params ps) f
  | .seq ps is f => csiOwned (ps ++ is) f
  | .osc p _ => oscQuery p || oscAsks p
  | .str 0x50 (k :: 0x71 :: payload) =>
    (k == 0x2B || k == 0x24) && decide (payload.length + 5 ≤ Mediation.dcsCap)
  | .str 0x50 (0x2B :: 0x51 :: _) => true
  | .esc 0x5A => true
  | .raised t _ => t.owned
  | _ => false

/-- The reply the terminal writes to the program for a token, from the terminal's version and
what it shows once the token has been fed: a control sequence's (`csiAnswer`), whether its
numbers or its bytes write it, but one longer than the scanner holds of one, `Mediation.csiCap`
bytes with its `ESC [` but not its final byte, by its bytes, so that a DECRQM so long has none; an
OSC query's (`oscReply`), a DCS request's the terminal owns (`dcsReply`), DECID's, which is DA1's,
a raised token's as it reads, and nothing for any other token. -/
@[expose]
def Token.reply (version : String) (s : Seen) : Token → List UInt8
  | .csi m ps f => csiAnswer version s (m.toList ++ Vt.Ref.params ps) f
  | .seq ps is f =>
    if 2 + ps.length + is.length ≤ Mediation.csiCap then csiAnswer version s (ps ++ is) f
    else csiReply version s (Token.seq ps is f).bytes
  | .osc p _ => oscReply p
  | .str 0x50 (k :: 0x71 :: payload) =>
    if (k == 0x2B || k == 0x24) && decide (payload.length + 5 ≤ Mediation.dcsCap) then
      dcsReply k payload
    else []
  | .esc 0x5A => csiReply version s [0x1B, 0x5B, 0x63]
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

end Terminal.Stream
