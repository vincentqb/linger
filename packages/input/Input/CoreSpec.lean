module

public section

/-! # What the input package's headlines are stated in

The physical input events a terminal application reads, the decoder's state between bytes, and the
events a client sends with the bytes a terminal sends of each under the modes a program set. Which
action an event requests is the application's own binding, which the decoder does not know. The
wrong decoders, the wrong flush and the wrong encoders the kills put in place of the package's are
in `Input.CoreSpec.Wrong`. -/

namespace Input

/-- Physical input events. C0 bytes without a dedicated key retain their byte
identity; consumers decide which of them have an application binding. -/
inductive Key where
  /-- A decoded Unicode scalar; `feed` delivers only printable ones. -/
  | text (char : Char)
  /-- A C0 byte other than BS, HT, LF, CR and ESC. -/
  | control (byte : UInt8)
  /-- BS (8) or DEL (127). -/
  | backspace
  /-- HT (9). -/
  | tab
  /-- CR (13) or LF (10). -/
  | enter
  /-- ESC with no sequence after it, reported by `flush` outside paste. -/
  | escape
  /-- CSI A or SS3 A. -/
  | up
  /-- CSI B or SS3 B. -/
  | down
  /-- CSI H, SS3 H, CSI 1 ~ or CSI 7 ~. -/
  | home
  /-- CSI F, SS3 F, CSI 4 ~ or CSI 8 ~. -/
  | end
  deriving BEq, Repr, DecidableEq

/-- CSI parameter prefixes with a recognized meaning; any other prefix is `other`. -/
inductive Parameter where
  /-- No parameter bytes yet. -/
  | empty
  /-- Exactly 1; with a final ~ it is Home. -/
  | one
  /-- Exactly 2, a prefix of both paste markers. -/
  | two
  /-- Exactly 4; with a final ~ it is End. -/
  | four
  /-- Exactly 7; with a final ~ it is Home. -/
  | seven
  /-- Exactly 8; with a final ~ it is End. -/
  | eight
  /-- Exactly 20, a prefix of both paste markers. -/
  | twenty
  /-- Exactly 200; with a final ~ it starts bracketed paste. -/
  | pasteStart
  /-- Exactly 201; with a final ~ it ends bracketed paste. -/
  | pasteEnd
  /-- Any other prefix. It absorbs later parameter bytes, and its final byte yields no key. -/
  | other
  deriving BEq, Repr, DecidableEq

/-- Progress through an escape, CSI, SS3 or UTF-8 sequence or a mouse report, retaining at most
three bytes. -/
inductive Mode where
  /-- Between sequences. -/
  | idle
  /-- After ESC, awaiting [ or O. -/
  | escape
  /-- After ESC O, awaiting a final byte. -/
  | ss3
  /-- After ESC [, with the parameter recognized so far. -/
  | csi (parameter : Parameter)
  /-- After the lead byte of a two-byte scalar. -/
  | utf2 (first : UInt8)
  /-- After the lead byte of a three-byte scalar. -/
  | utf3 (first : UInt8)
  /-- After the lead byte of a four-byte scalar. -/
  | utf4 (first : UInt8)
  /-- Two bytes of a three-byte scalar, awaiting the last. -/
  | utf3Last (first second : UInt8)
  /-- Two bytes of a four-byte scalar, awaiting the third. -/
  | utf4Next (first second : UInt8)
  /-- Three bytes of a four-byte scalar, awaiting the last. -/
  | utf4Last (first second third : UInt8)
  /-- After `CSI M` outside paste: a mouse report, its next value awaited and `left` more after
  it. -/
  | mouse (left : Fin 3)
  /-- After a byte of a mouse report that leads a two-byte UTF-8 scalar, `left` more values after
  it: one that continues it ends a value of two bytes (private mode 1005), and any other byte
  makes the lead a value of its own and is then read as in `mouse`, the next value or ESC, which
  abandons the report and begins a sequence; once `left` is 0, the report is whole, and the byte
  is what follows it. -/
  | mouseLead (left : Fin 3)
  deriving BEq, Repr, DecidableEq

/-- Decoder state between bytes. Paste suppression survives sequence resets. -/
structure State where
  /-- Inside bracketed paste. Only the paste end marker clears it. -/
  paste : Bool := false
  /-- Progress through the current sequence. -/
  mode : Mode := .idle
  deriving BEq, Repr, DecidableEq

/-! ## The keys linger reads, as their standards send them

A reference for the key sequences a terminal sends for the keys linger binds, and for the ones it
reads and leaves unbound: xterm's `ctlseqs` (PC-style function keys: the cursor keys as `CSI` or,
in application mode, `SS3`, Home and End as `CSI H`/`CSI F`, `SS3 H`/`SS3 F` or VT220's `CSI 1 ~`,
`CSI 7 ~`, `CSI 4 ~` and `CSI 8 ~`, Page Up and Page Down as `CSI 5 ~` and `CSI 6 ~`, and bracketed
paste's `CSI 200 ~` and `CSI 201 ~`), and ASCII for Enter (CR, or LF), Backspace (DEL, or BS), Tab
and the Ctrl-letters, Ctrl-H, Ctrl-I, Ctrl-J and Ctrl-M being BS, HT, LF and CR. ESC alone is the
Escape key once the wait for a sequence after it ends, which a caller reads as `flush`; an ESC
that a sequence follows begins that sequence. The keys linger binds none of, Left, Right, Page Up
and Page Down, decode to no key. So does a mouse report, which a terminal sends while a program's
mouse tracking is on (xterm's private modes 9, 1000, 1002 and 1003): `CSI M` and three values, the
button, the column and the row, each 32 and the value, as one byte (X10's encoding) or as one
UTF-8 scalar (private mode 1005), or, in urxvt's encoding (private mode 1015), `CSI`, the three as
decimal numbers with `;` between them, and `M`. So do a focus report (private mode 1004), `CSI I`
or `CSI O`, and every control sequence with a private marker, `CSI` and a byte from `<` to `?`,
which no key sends: SGR's mouse reports (private modes 1006 and 1016), `CSI <`, three decimal
values and `M` or `m`, and the replies a terminal gives to queries, to DA1 and DA2, to DECRQM, to
kitty's query of its keyboard flags, to XTQMODKEYS and to DECXCPR. In a mouse report ESC is never
a value: it abandons the report, a lead before it being a value of its own, and begins a sequence,
while every other byte, a C0 one among them, is a value, as every byte but ESC belongs to a CSI.
That leaves three residuals: in X10's encoding a value byte from 0xC2 to 0xDF (a column or row
from 162 to 191) followed by one from 0x80 to 0xBF (a next value from 96 to 159) is read as one
value of private mode 1005, so the report takes one byte more, which can be the next byte a person
types; SCO's F1 sends `CSI M`, so up to three bytes typed after it before the wait for more ends
are read as its report's values (xterm's F1 sends `SS3 P`); and inside a paste `CSI M` and the
bytes after it stay text. -/

/-- A key sequence. -/
inductive Seq where
  /-- Up: `CSI A`, or `SS3 A` when `ss3`. -/
  | up (ss3 : Bool)
  /-- Down: `CSI B`, or `SS3 B`. -/
  | down (ss3 : Bool)
  /-- Right: `CSI C`, or `SS3 C`. -/
  | right (ss3 : Bool)
  /-- Left: `CSI D`, or `SS3 D`. -/
  | left (ss3 : Bool)
  /-- Home: `CSI H`, `SS3 H`, `CSI 1 ~` or `CSI 7 ~`. -/
  | home (form : Fin 4)
  /-- End: `CSI F`, `SS3 F`, `CSI 4 ~` or `CSI 8 ~`. -/
  | end_ (form : Fin 4)
  /-- Page Up: `CSI 5 ~`. -/
  | pageUp
  /-- Page Down: `CSI 6 ~`. -/
  | pageDown
  /-- Enter: CR, or LF when `lf`. -/
  | enter (lf : Bool)
  /-- Backspace: DEL, or BS when `bs`. -/
  | backspace (bs : Bool)
  /-- Tab: HT. -/
  | tab
  /-- Escape: ESC alone, then the end of the wait for a sequence. -/
  | escape
  /-- Ctrl and the letter, `A` for 0: its C0 byte. -/
  | ctrl (letter : Fin 26)
  /-- The printable ASCII character `i` after space. -/
  | text (i : Fin 95)
  /-- Bracketed paste starts: `CSI 200 ~`. -/
  | pasteStart
  /-- Bracketed paste ends: `CSI 201 ~`, read while a paste is in progress. -/
  | pasteEnd
  /-- A mouse report in X10's encoding: `CSI M` and the button, the column and the row, each 32
  and the value as one byte, below 162 so that the byte leads no two-byte UTF-8 scalar. -/
  | mouse (button column row : Fin 162)
  /-- A mouse report in UTF-8 (private mode 1005): `CSI M` and the button, the column and the row,
  each 32 and the value as one UTF-8 scalar (`Seq.wide`). -/
  | mouseWide (button column row : Fin 2016)
  /-- A control sequence with a private marker: `CSI`, the marker, a byte from `<` to `?` (0x3C to
  0x3F), the bytes `body`, each from 0x20 to 0x3F, and a final byte from `@` to `~` (0x40 to 0x7E).
  No key sends one: SGR's mouse reports (private modes 1006 and 1016) and the replies a terminal
  gives to queries carry one. -/
  | privateCsi (marker : Fin 4) (body : List (Fin 32)) (final : Fin 63)
  /-- A mouse report in urxvt's encoding (private mode 1015): `CSI`, the button, the column and
  the row as decimal numbers with `;` between them (`Seq.decimal`), and `M`. -/
  | mouseDecimal (button column row : Nat)
  /-- A focus report (private mode 1004): `CSI I` as the terminal gains focus, when `into`, and
  `CSI O` as it loses it. -/
  | focus (into : Bool)

/-- The decimal digits of `n`, as ASCII bytes. -/
@[expose]
def Seq.decimal (n : Nat) : List UInt8 := (Nat.toDigits 10 n).map fun c => UInt8.ofNat c.toNat

/-- A value of a mouse report in UTF-8 (private mode 1005): 32 and `v` as one UTF-8 scalar, one
byte below 128 and two from there. -/
@[expose]
def Seq.wide (v : Nat) : List UInt8 :=
  if 32 + v < 128 then [UInt8.ofNat (32 + v)]
  else [UInt8.ofNat (0xC0 + (32 + v) / 64), UInt8.ofNat (0x80 + (32 + v) % 64)]

/-- The bytes a terminal sends for a key sequence. -/
@[expose]
def Seq.bytes : Seq → List UInt8
  | .up ss3 => [0x1B, if ss3 then 0x4F else 0x5B, 0x41]
  | .down ss3 => [0x1B, if ss3 then 0x4F else 0x5B, 0x42]
  | .right ss3 => [0x1B, if ss3 then 0x4F else 0x5B, 0x43]
  | .left ss3 => [0x1B, if ss3 then 0x4F else 0x5B, 0x44]
  | .home f =>
    [[0x1B, 0x5B, 0x48], [0x1B, 0x4F, 0x48], [0x1B, 0x5B, 0x31, 0x7E],
          [0x1B, 0x5B, 0x37, 0x7E]].getD
      f.val []
  | .end_ f =>
    [[0x1B, 0x5B, 0x46], [0x1B, 0x4F, 0x46], [0x1B, 0x5B, 0x34, 0x7E],
          [0x1B, 0x5B, 0x38, 0x7E]].getD
      f.val []
  | .pageUp => [0x1B, 0x5B, 0x35, 0x7E]
  | .pageDown => [0x1B, 0x5B, 0x36, 0x7E]
  | .enter lf => [if lf then 0x0A else 0x0D]
  | .backspace bs => [if bs then 0x08 else 0x7F]
  | .tab => [0x09]
  | .escape => [0x1B]
  | .ctrl l => [UInt8.ofNat (l.val + 1)]
  | .text i => [UInt8.ofNat (0x20 + i.val)]
  | .pasteStart => [0x1B, 0x5B, 0x32, 0x30, 0x30, 0x7E]
  | .pasteEnd => [0x1B, 0x5B, 0x32, 0x30, 0x31, 0x7E]
  | .mouse b x y =>
    [0x1B, 0x5B, 0x4D, UInt8.ofNat (32 + b.val), UInt8.ofNat (32 + x.val), UInt8.ofNat (32 + y.val)]
  | .mouseWide b x y => [0x1B, 0x5B, 0x4D] ++ Seq.wide b.val ++ Seq.wide x.val ++ Seq.wide y.val
  | .privateCsi m body f =>
    [0x1B, 0x5B, UInt8.ofNat (0x3C + m.val)] ++ body.map (fun b => UInt8.ofNat (0x20 + b.val)) ++
      [UInt8.ofNat (0x40 + f.val)]
  | .mouseDecimal b x y =>
    [0x1B, 0x5B] ++ Seq.decimal b ++ [0x3B] ++ Seq.decimal x ++ [0x3B] ++ Seq.decimal y ++ [0x4D]
  | .focus into => [0x1B, 0x5B, if into then 0x49 else 0x4F]

/-- The keys a sequence is. -/
@[expose]
def Seq.keys : Seq → List Key
  | .up _ => [.up]
  | .down _ => [.down]
  | .home _ => [.home]
  | .end_ _ => [.end]
  | .enter _ => [.enter]
  | .backspace _ => [.backspace]
  | .tab => [.tab]
  | .escape => [.escape]
  | .ctrl l =>
    if l.val + 1 = 8 then [.backspace]
    else
      if l.val + 1 = 9 then [.tab]
      else
        if l.val + 1 = 10 ∨ l.val + 1 = 13 then [.enter] else [.control (UInt8.ofNat (l.val + 1))]
  | .text i => [.text (Char.ofNat (0x20 + i.val))]
  | _ => []

/-- Whether a paste is in progress before a sequence: only a paste's end is read inside one. -/
@[expose]
def Seq.pasting : Seq → Bool
  | .pasteEnd => true
  | _ => false

/-- Whether a paste is in progress after a sequence. -/
@[expose]
def Seq.pastes : Seq → Bool
  | .pasteStart => true
  | _ => false

/-- Whether a sequence ends with the wait for more: ESC alone. -/
@[expose]
def Seq.waits : Seq → Bool
  | .escape => true
  | _ => false

/-- The state and keys a decoder's steps reach from `state` over `bytes`. -/
@[expose]
def run (feed : State → UInt8 → State × List Key) (state : State) : List UInt8 → State × List Key
  | [] => (state, [])
  | b :: bs =>
    ((run feed (feed state b).1 bs).1, (feed state b).2 ++ (run feed (feed state b).1 bs).2)

/-- What a decoder makes of a sequence: its steps from the state before it, then, for ESC alone,
the end of the wait. -/
@[expose]
def reads (feed : State → UInt8 → State × List Key) (flush : State → State × List Key) (s : Seq) :
    State × List Key :=
  if s.waits then
    ((flush (run feed { paste := s.pasting } s.bytes).1).1,
      (run feed { paste := s.pasting } s.bytes).2 ++
        (flush (run feed { paste := s.pasting } s.bytes).1).2)
  else run feed { paste := s.pasting } s.bytes

/-! ## The events a client sends, as a terminal sends them

The bytes a program reads of a key, a paste or a mouse event, under the modes it set. Where
terminals differ, the first of these rules that decides does: the sequence the session's terminfo,
xterm-256color's, names; a legacy encoding over CSI u; a mode honoured exactly when linger's
terminal keeps it, as the mode's definition reads it, xterm's for private modes 9, 1000 to 1006 and
1016 and urxvt's for 1015; no report of a coordinate a mode's encoding cannot carry; and the bytes
most of Ghostty, kitty, VTE and tmux send. A paste, which those rules leave split two to two, is
what it means: between bracketed paste's markers, which xterm defines to hold the text pasted, that
text, its line endings as it has them, as kitty and Ghostty send it; without them, the keys that
type it, each line ending the CR that Enter sends, as VTE and kitty send it; and in both, every
other control but HT its picture. -/

/-- The modifiers held with a key or a mouse event. -/
structure Mods where
  /-- Shift. -/
  shift : Bool := false
  /-- Alt, which terminals also call Meta. -/
  alt : Bool := false
  /-- Ctrl. -/
  ctrl : Bool := false
  deriving BEq, Repr, DecidableEq

/-- The modifier parameter of a function key's sequence: 1 plus 1 for Shift, 2 for Alt and 4 for
Ctrl. -/
@[expose]
def Mods.param (m : Mods) : Nat :=
  1 + (if m.shift then 1 else 0) + (if m.alt then 2 else 0) + (if m.ctrl then 4 else 0)

/-- A key a client names: one that types a character, Shift already applied to it, or a function
key. -/
inductive Named where
  /-- A key that types the character `c`. -/
  | char (c : Char)
  /-- Enter. -/
  | enter
  /-- Tab. -/
  | tab
  /-- Backspace. -/
  | backspace
  /-- Escape. -/
  | escape
  /-- Up. -/
  | up
  /-- Down. -/
  | down
  /-- Right. -/
  | right
  /-- Left. -/
  | left
  /-- Home. -/
  | home
  /-- End. -/
  | end_
  /-- Page Up. -/
  | pageUp
  /-- Page Down. -/
  | pageDown
  /-- Insert. -/
  | insert
  /-- Delete. -/
  | delete
  /-- The function key F`n + 1`. -/
  | f (n : Fin 12)
  deriving BEq, Repr, DecidableEq

/-- A mouse button, or none, for motion with no button held. -/
inductive Button where
  /-- The left button. -/
  | left
  /-- The middle button. -/
  | middle
  /-- The right button. -/
  | right
  /-- No button. -/
  | none
  /-- The wheel, up. -/
  | wheelUp
  /-- The wheel, down. -/
  | wheelDown
  deriving BEq, Repr, DecidableEq

/-- What a mouse event reports: a press, a release or motion. -/
inductive Action where
  /-- A press. -/
  | press
  /-- A release. -/
  | release
  /-- Motion. -/
  | motion
  deriving BEq, Repr, DecidableEq

/-- A mouse event: what it reports, its button, the column and row of its cell, from 0, the
modifiers held, and its position in pixels when the client knows it. -/
structure Mouse where
  /-- What it reports. -/
  action : Action
  /-- Its button. -/
  button : Button
  /-- Its cell's column, from 0. -/
  column : Nat
  /-- Its cell's row, from 0. -/
  row : Nat
  /-- The modifiers held. -/
  mods : Mods := {}
  /-- Its position in pixels, its column and row from 0 at the top left of the terminal's text
  area, when the client knows it. -/
  pixels : Option (Nat × Nat) := none
  deriving BEq, Repr, DecidableEq

/-- What a client sends a program: a key with the modifiers held, a paste of text, or a mouse
event. -/
inductive Event where
  /-- A key, with the modifiers held. -/
  | key (key : Named) (mods : Mods)
  /-- A paste of text. -/
  | paste (text : String)
  /-- A mouse event. -/
  | mouse (mouse : Mouse)
  deriving BEq, Repr, DecidableEq

/-- The mouse events a program asked a terminal to report: none, X10's presses (private mode 9),
presses and releases (1000), those and motion with a button held (1002), or all motion too
(1003). -/
inductive Tracking where
  /-- None. -/
  | off
  /-- Presses (9). -/
  | x10
  /-- Presses and releases (1000). -/
  | normal
  /-- Those, and motion with a button held (1002). -/
  | button
  /-- Those, and all motion (1003). -/
  | any
  deriving BEq, Repr, DecidableEq

/-- How a terminal writes a mouse report: X10's bytes, UTF-8 (private mode 1005), SGR's (1006),
urxvt's (1015) or SGR's in pixels (1016). -/
inductive Coding where
  /-- X10's bytes. -/
  | x10
  /-- UTF-8 (1005). -/
  | utf8
  /-- SGR's (1006). -/
  | sgr
  /-- urxvt's (1015). -/
  | urxvt
  /-- SGR's, in pixels (1016). -/
  | pixels
  deriving BEq, Repr, DecidableEq

/-- The modes a program set that decide the bytes of an event: the cursor keys' (DECCKM, private
mode 1), bracketed paste (2004), and the mouse's tracking and coding. -/
structure Modes where
  /-- Application cursor keys (DECCKM). -/
  appCursor : Bool := false
  /-- Bracketed paste (2004). -/
  bracketedPaste : Bool := false
  /-- The mouse events reported. -/
  tracking : Tracking := .off
  /-- How a mouse report is written. -/
  coding : Coding := .x10
  deriving BEq, Repr, DecidableEq

/-- Whether a character is text a decoder delivers: no C0 or C1 control, and not DEL. -/
@[expose]
def printing (c : Char) : Bool := 32 ≤ c.toNat && (c.toNat < 127 || 160 ≤ c.toNat)

/-- The bytes of a cursor key, Home or End whose final byte is `final`: `CSI final`, or `SS3 final`
under DECCKM, and with modifiers `CSI 1 ; param final` (`Mods.param`). -/
@[expose]
def Named.cursor (m : Modes) (mods : Mods) (final : UInt8) : List UInt8 :=
  if mods.param = 1 then [0x1B, if m.appCursor then 0x4F else 0x5B, final]
  else [0x1B, 0x5B, 0x31, 0x3B] ++ Seq.decimal mods.param ++ [final]

/-- The bytes of VT220's function key `n`: `CSI n ~`, and with modifiers `CSI n ; param ~`. -/
@[expose]
def Named.tilde (mods : Mods) (n : Nat) : List UInt8 :=
  [0x1B, 0x5B] ++ Seq.decimal n ++
    (if mods.param = 1 then [] else 0x3B :: Seq.decimal mods.param) ++
    [0x7E]

/-- The bytes of F1 to F4, whose final byte is `final`: `SS3 final`, and with modifiers
`CSI 1 ; param final`. -/
@[expose]
def Named.function (mods : Mods) (final : UInt8) : List UInt8 :=
  if mods.param = 1 then [0x1B, 0x4F, final]
  else [0x1B, 0x5B, 0x31, 0x3B] ++ Seq.decimal mods.param ++ [final]

/-- The character Ctrl and `c` type: the C0 control of `c`'s low five bits, of `@` to `~`; NUL of
space and `2`, ESC to US of `3` to `7`, US of `/` and `-`, DEL of `?` and `8`; and `c` itself of
any other character. -/
@[expose]
def Named.ctrlChar (c : Char) : Char :=
  if 0x40 ≤ c.toNat ∧ c.toNat ≤ 0x7E then Char.ofNat (c.toNat % 0x20)
  else
    if c = ' ' ∨ c = '2' then Char.ofNat 0
    else
      if 0x33 ≤ c.toNat ∧ c.toNat ≤ 0x37 then Char.ofNat (c.toNat - 0x18)
      else
        if c = '/' ∨ c = '-' then Char.ofNat 0x1F
        else if c = '?' ∨ c = '8' then Char.ofNat 0x7F else c

/-- **The bytes of a key**, under the modes `m`: Alt sends ESC first, whatever private modes 1034
and 1036 say, except before Shift-Tab, which is `CSI Z`, and before the cursor and function keys,
which carry their modifiers, Alt among them, as a parameter; a key that types a printing character
sends it in UTF-8, through Ctrl when held, and one that types any other sends nothing; Ctrl and
Shift change nothing of Enter, Escape and Tab but Shift-Tab; and Ctrl-Backspace is BS. -/
@[expose]
def Named.bytes (m : Modes) (mods : Mods) : Named → List UInt8
  | .char c =>
    if printing c then
      (if mods.alt then [0x1B] else []) ++
        String.utf8EncodeChar (if mods.ctrl then Named.ctrlChar c else c)
    else []
  | .enter => (if mods.alt then [0x1B] else []) ++ [0x0D]
  | .tab => if mods.shift then [0x1B, 0x5B, 0x5A] else (if mods.alt then [0x1B] else []) ++ [0x09]
  | .backspace => (if mods.alt then [0x1B] else []) ++ [if mods.ctrl then 0x08 else 0x7F]
  | .escape => (if mods.alt then [0x1B] else []) ++ [0x1B]
  | .up => Named.cursor m mods 0x41
  | .down => Named.cursor m mods 0x42
  | .right => Named.cursor m mods 0x43
  | .left => Named.cursor m mods 0x44
  | .home => Named.cursor m mods 0x48
  | .end_ => Named.cursor m mods 0x46
  | .insert => Named.tilde mods 2
  | .delete => Named.tilde mods 3
  | .pageUp => Named.tilde mods 5
  | .pageDown => Named.tilde mods 6
  | .f n =>
    if n.val < 4 then Named.function mods (UInt8.ofNat (0x50 + n.val))
    else Named.tilde mods ([15, 17, 18, 19, 20, 21, 23, 24].getD (n.val - 4) 0)

/-- The picture of a control character: U+2400 and its code of a C0 control, U+2421 of DEL, and
U+FFFD of a C1 control. -/
@[expose]
def controlPicture (c : Char) : Char :=
  if c.toNat < 0x20 then Char.ofNat (0x2400 + c.toNat)
  else if c.toNat = 0x7F then Char.ofNat 0x2421 else Char.ofNat 0xFFFD

/-- **The characters a program reads of a paste between bracketed paste's markers**, the text
pasted: each character as the text has it, its line endings CR, LF and CR LF among them, but every
control other than HT, CR and LF, which shows its picture (`controlPicture`). -/
@[expose]
def bracketedChars (text : List Char) : List Char :=
  text.map fun c => if printing c || c = '\t' || c = '\r' || c = '\n' then c else controlPicture c

/-- **The characters a program reads of a paste without bracketed paste**, the keys that type it:
each line ending, CR LF, LF or CR, the one CR that Enter sends (`Named.bytes`), and every other
control but HT its picture (`controlPicture`). -/
@[expose]
def typedChars : List Char → List Char
  | [] => []
  | '\r' :: '\n' :: rest => '\r' :: typedChars rest
  | '\n' :: rest => '\r' :: typedChars rest
  | c :: rest =>
    if printing c || c = '\t' || c = '\r' then c :: typedChars rest
    else controlPicture c :: typedChars rest

/-- **The bytes of a paste**, under the modes `m`: while bracketed paste is on, the text pasted
(`bracketedChars`) in UTF-8 between `CSI 200 ~` and `CSI 201 ~`, and else the keys that type it
(`typedChars`) in UTF-8. -/
@[expose]
def pasteBytes (m : Modes) (text : String) : List UInt8 :=
  if m.bracketedPaste then
    Seq.bytes .pasteStart ++ (bracketedChars text.toList).flatMap String.utf8EncodeChar ++
      Seq.bytes .pasteEnd
  else (typedChars text.toList).flatMap String.utf8EncodeChar

/-- A button's code in a mouse report: 0, 1 and 2 for left, middle and right, 3 for none, and 64
and 65 for the wheel. -/
@[expose]
def Button.code : Button → Nat
  | .left => 0
  | .middle => 1
  | .right => 2
  | .none => 3
  | .wheelUp => 64
  | .wheelDown => 65

/-- Whether a button is one of the three a person holds down: left, middle or right. -/
@[expose]
def Button.held (b : Button) : Bool := b == .left || b == .middle || b == .right

/-- Whether the tracking `t` reports a mouse event: X10's a press of a held button, normal tracking
a press of any button and a release of a held one, button tracking those and motion with a button
held, and any-event tracking those and all motion. -/
@[expose]
def Tracking.reports (t : Tracking) (e : Mouse) : Bool :=
  match t, e.action with
  | .off, _ => false
  | .x10, .press => e.button.held
  | .x10, _ => false
  | _, .press => e.button != .none
  | _, .release => e.button.held
  | .normal, .motion => false
  | .button, .motion => e.button.held
  | .any, .motion => e.button.held || e.button == .none

/-- The code a mouse report carries: its button's, or 3 for a release outside SGR's codings, in
cells and in pixels, with 4 for Shift, 8 for Alt and 16 for Ctrl but under X10's tracking, and 32
for motion. -/
@[expose]
def Mouse.code (m : Modes) (e : Mouse) : Nat :=
  (if e.action == .release && m.coding != .sgr && m.coding != .pixels then 3 else e.button.code) +
    (if m.tracking == .x10 then 0
    else
      (if e.mods.shift then 4 else 0) + (if e.mods.alt then 8 else 0) +
        (if e.mods.ctrl then 16 else 0)) +
    if e.action == .motion then 32 else 0

/-- **The bytes of a mouse event**, under the modes `m`: nothing that its tracking does not report,
and else its code, column and row, each from 1, as X10's `CSI M` and three bytes, nothing past 223,
as `CSI M` and three UTF-8 scalars (1005), nothing past 2015, as SGR's `CSI < code ; x ; y`, `M`,
or `m` for a release, or as urxvt's `CSI code + 32 ; x ; y M`, and in pixels (1016) SGR's report of
its position in pixels, each from 0, or nothing when the client does not know it. -/
@[expose]
def Mouse.bytes (m : Modes) (e : Mouse) : List UInt8 :=
  if m.tracking.reports e then
    match m.coding with
    | .x10 =>
      if e.column + 1 ≤ 223 ∧ e.row + 1 ≤ 223 then
        [0x1B, 0x5B, 0x4D, UInt8.ofNat (32 + Mouse.code m e), UInt8.ofNat (32 + (e.column + 1)),
          UInt8.ofNat (32 + (e.row + 1))]
      else []
    | .utf8 =>
      if e.column + 1 ≤ 2015 ∧ e.row + 1 ≤ 2015 then
        [0x1B, 0x5B, 0x4D] ++ Seq.wide (Mouse.code m e) ++ Seq.wide (e.column + 1) ++
          Seq.wide (e.row + 1)
      else []
    | .sgr =>
      [0x1B, 0x5B, 0x3C] ++ Seq.decimal (Mouse.code m e) ++ [0x3B] ++ Seq.decimal (e.column + 1) ++
        [0x3B] ++
        Seq.decimal (e.row + 1) ++
        [if e.action == .release then 0x6D else 0x4D]
    | .urxvt =>
      [0x1B, 0x5B] ++ Seq.decimal (32 + Mouse.code m e) ++ [0x3B] ++ Seq.decimal (e.column + 1) ++
        [0x3B] ++
        Seq.decimal (e.row + 1) ++
        [0x4D]
    | .pixels =>
      match e.pixels with
      | some (x, y) =>
        [0x1B, 0x5B, 0x3C] ++ Seq.decimal (Mouse.code m e) ++ [0x3B] ++ Seq.decimal x ++ [0x3B] ++
          Seq.decimal y ++
          [if e.action == .release then 0x6D else 0x4D]
      | none => []
  else []

/-- **The bytes a program reads of an event**, under the modes `m`: a key's (`Named.bytes`), a
paste's (`pasteBytes`) or a mouse event's (`Mouse.bytes`). -/
@[expose]
def Event.bytes (m : Modes) : Event → List UInt8
  | .key k mods => Named.bytes m mods k
  | .paste text => pasteBytes m text
  | .mouse e => Mouse.bytes m e

/-- The keys a decoder reads of a character typed alone: Escape, Backspace of BS and DEL, Tab,
Enter of LF and CR, any other C0 control as itself, text, and nothing of a C1 control. -/
@[expose]
def Key.ofChar (c : Char) : List Key :=
  if c.toNat = 0x1B then [.escape]
  else
    if c.toNat = 8 ∨ c.toNat = 0x7F then [.backspace]
    else
      if c.toNat = 9 then [.tab]
      else
        if c.toNat = 10 ∨ c.toNat = 13 then [.enter]
        else
          if c.toNat < 0x20 then [.control (UInt8.ofNat c.toNat)]
          else if printing c then [.text c] else []

/-- The keys a decoder reads of a key's bytes: Escape of the Escape key, with any modifiers, and of
Alt and Ctrl with a character whose Ctrl is ESC; nothing of any other key with Alt; of a character
without Alt, what it types alone (`Key.ofChar`), through Ctrl when held; Enter, Tab and Backspace
of those keys, Tab only without Shift; Up, Down, Home and End of those keys without modifiers; and
nothing of any other key. -/
@[expose]
def Named.keys (mods : Mods) : Named → List Key
  | .char c =>
    if printing c then
      if mods.alt then
        if (if mods.ctrl then Named.ctrlChar c else c).toNat = 0x1B then [.escape] else []
      else Key.ofChar (if mods.ctrl then Named.ctrlChar c else c)
    else []
  | .enter => if mods.alt then [] else [.enter]
  | .tab => if mods.alt || mods.shift then [] else [.tab]
  | .backspace => if mods.alt then [] else [.backspace]
  | .escape => [.escape]
  | .up => if mods.param = 1 then [.up] else []
  | .down => if mods.param = 1 then [.down] else []
  | .home => if mods.param = 1 then [.home] else []
  | .end_ => if mods.param = 1 then [.end] else []
  | _ => []

/-- **The keys a decoder reads of an event's bytes**, under the modes `m`: a key's (`Named.keys`),
a paste's text, and only its text inside the bracketed paste markers, and none of a mouse
event. -/
@[expose]
def Event.keys (m : Modes) : Event → List Key
  | .key k mods => Named.keys mods k
  | .paste text =>
    if m.bracketedPaste then ((bracketedChars text.toList).filter printing).map Key.text
    else (typedChars text.toList).flatMap Key.ofChar
  | .mouse _ => []

/-- Whether an event's bytes under the modes `m` (`Event.bytes`) end in no ESC, `ESC [` or `ESC O`,
which a longer sequence could continue, and are no mouse report in X10's encoding whose column or
row byte is from 0xC2 to 0xDF, a byte that may lead a UTF-8 scalar. Bytes that settle leave a
decoder that read them from its first state nothing to wait for; the X10 reports this excludes
include some that leave it nothing either, those whose column byte is from 0xC2 to 0xDF and whose
row byte is from neither 0x80 to 0xBF nor 0xC2 to 0xDF. -/
@[expose]
def Event.settles (m : Modes) (e : Event) : Bool :=
  !([0x1B] : List UInt8).isSuffixOf (Event.bytes m e) &&
    !([0x1B, 0x5B] : List UInt8).isSuffixOf (Event.bytes m e) &&
    !([0x1B, 0x4F] : List UInt8).isSuffixOf (Event.bytes m e) &&
    match Event.bytes m e with
    | [0x1B, 0x5B, 0x4D, _, c, r] => !(0xC2 ≤ c && c ≤ 0xDF || 0xC2 ≤ r && r ≤ 0xDF)
    | _ => true

/-- What a decoder makes of bytes from its first state, then the end of the wait for more: the
state it ends in, and the keys it read. -/
@[expose]
def readBack (feed : State → UInt8 → State × List Key) (flush : State → State × List Key)
    (bytes : List UInt8) : State × List Key :=
  ((flush (run feed {} bytes).1).1, (run feed {} bytes).2 ++ (flush (run feed {} bytes).1).2)

end Input
