module

public import Terminal.CoreSpec
public import Terminal.CoreSpec.Classes

public section

/-! # The controls a terminal reads inside sequences and strings

What the headlines of CAN and SUB, of the bytes from 0x80 inside a sequence, of an ESC, a DEL or a
control inside a sequence or a string, of UTF-8's ill-formed sequences, of what a terminal holds
of unfinished output, of the marks a repaint writes and of the history a repaint keeps are stated
in: an escape or control sequence still open, an OSC or a string still open, a DCS, PM or APC
string still open, the escape sequences a control may interrupt, the output after which a terminal
folds the next byte, a UTF-8 decoder as Unicode §3.9 defines one, the bytes of an OSC a terminal
keeps and what it holds of unfinished output, the scanner states that hold a string's ESC, how a
terminal reads output for whether a combining mark joins the character before it
(`Render.MarksJoined`), and a client that moves its screen into its history at an erase in
display, with the terminals that do (`Vt.keeping`). Bodies are exposed: each definition here is
its own specification. -/

namespace Terminal.Vt

/-- An OSC still open, as a program writes one: `ESC ]` and a payload holding no BEL, ESC, CAN or
SUB, any of which would end or cancel it. -/
@[expose]
def OpenOsc (pre : List UInt8) : Prop :=
  ∃ payload,
    pre = 0x1B :: 0x5D :: payload ∧ ∀ b ∈ payload, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A

/-- An OSC or a DCS, SOS, PM or APC string still open, as a program writes one: an open OSC
(`OpenOsc`), or `ESC P`, `ESC X`, `ESC ^` or `ESC _` and data holding no ESC, CAN or SUB, nor a
BEL, which rings in a DCS, PM or APC string, but in SOS (`ESC X`), whose BEL is data. -/
@[expose]
def OpenString (pre : List UInt8) : Prop :=
  OpenOsc pre ∨
    ∃ intro data,
      pre = 0x1B :: intro :: data ∧
        (intro = 0x50 ∨ intro = 0x58 ∨ intro = 0x5E ∨ intro = 0x5F) ∧
        ∀ b ∈ data, b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A ∧ (intro = 0x58 ∨ b ≠ 0x07)

/-- A DCS, PM or APC string still open, as a program writes one: `ESC P`, `ESC ^` or `ESC _`, the
command strings of ECMA-48 §5.6 but OSC, and data holding no BEL, which rings in such a string,
nor an ESC, CAN or SUB, which would end or cancel it. -/
@[expose]
def OpenCommand (pre : List UInt8) : Prop :=
  ∃ intro data,
    pre = 0x1B :: intro :: data ∧
      (intro = 0x50 ∨ intro = 0x5E ∨ intro = 0x5F) ∧
      ∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A

/-- An escape or control sequence still open, as a program writes one: ESC alone or with
intermediate bytes, `0x20` to `0x2F`, or `ESC [` with parameter, private-marker and intermediate
bytes, `0x20` to `0x3F`. -/
@[expose]
def OpenSequence (pre : List UInt8) : Prop :=
  (∃ inter, pre = 0x1B :: inter ∧ ∀ b ∈ inter, 0x20 ≤ b ∧ b ≤ 0x2F) ∨
    ∃ body, pre = 0x1B :: 0x5B :: body ∧ ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F

/-- How many bytes of an OSC's payload linger's terminal keeps, the first that came: at the OSC's
end it reads the OSC from them alone. -/
@[expose]
def oscKept : Nat := 2048

namespace Ref

/-- Intermediate bytes and a final byte that end an escape sequence, as ECMA-35 and DEC's parser
read them: after an intermediate byte any final byte does, and without one a final byte
that begins no control sequence or string (`Stream.Token.Ok`). `ESC [`, `ESC ]`, `ESC P`, `ESC X`,
`ESC ^` and `ESC _` begin one instead, and leave the terminal inside it, where a control it
executed before the ESC has already dropped the character REP repeats, which a control it
executes after the ESC keeps until the sequence ends. -/
@[expose]
def Ends (inters : List UInt8) (final : UInt8) : Prop := inters ≠ [] ∨ (Stream.Token.esc final).Ok

/-- Output after which a terminal reads the next byte inside a sequence, where xterm folds a byte
from A0 to FE to the byte 0x80 below it (`fold`), as ECMA-48 §9 reads 8-bit codes: ESC alone or
with intermediate bytes, `0x20` to `0x2F`; `ESC [` with parameter, private-marker and intermediate
bytes, `0x20` to `0x3F`; or an open OSC or string (`OpenString`) and the ESC that may begin its
ST. -/
@[expose]
def Opening (pre : List UInt8) : Prop :=
  (∃ inter, pre = 0x1B :: inter ∧ ∀ b ∈ inter, 0x20 ≤ b ∧ b ≤ 0x2F) ∨
    (∃ body, pre = 0x1B :: 0x5B :: body ∧ ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) ∨
    ∃ s, OpenString s ∧ pre = s ++ [0x1B]

/-- What a UTF-8 decoder holds between bytes, as Unicode §3.9 reads them: the bytes the character
it reads still needs, none between characters, the bits it has read of the character, and the
bounds of its next byte, which Table 3-7 narrows after `E0`, `ED`, `F0` and `F4`. -/
structure Decoding where
  /-- The bytes the character still needs. -/
  need : Nat
  /-- The bits read of the character. -/
  acc : Nat
  /-- The least byte that continues the character. -/
  lo : UInt8
  /-- The greatest byte that continues the character. -/
  hi : UInt8

/-- Between characters. -/
@[expose]
def Decoding.idle : Decoding := ⟨0, 0, 0x80, 0xBF⟩

/-- A byte read between characters: the characters it completes, itself when it is ASCII and
U+FFFD when it begins no character, `80` to `C1` or `F5` to `FF`, and what the decoder holds after
it, a lead byte waiting for the bytes Table 3-7 lets follow it. -/
@[expose]
def Decoding.lead (b : UInt8) : List Char × Decoding :=
  if b < 0x80 then ([Char.ofNat b.toNat], .idle)
  else
    if b < 0xC2 then (['\uFFFD'], .idle)
    else
      if b < 0xE0 then ([], ⟨1, b.toNat - 0xC0, 0x80, 0xBF⟩)
      else
        if b < 0xF0 then
          ([],
            ⟨2, b.toNat - 0xE0, if b = 0xE0 then 0xA0 else 0x80, if b = 0xED then 0x9F else 0xBF⟩)
        else
          if b < 0xF5 then
            ([],
              ⟨3, b.toNat - 0xF0, if b = 0xF0 then 0x90 else 0x80, if b = 0xF4 then 0x8F else 0xBF⟩)
          else (['\uFFFD'], .idle)

/-- The characters UTF-8 bytes decode to from what the decoder holds, as Unicode §3.9 has a
decoder read them: each well-formed character, and one U+FFFD for each maximal subpart of an
ill-formed sequence, the bytes of a character cut short by a byte that cannot continue it, which
is then read afresh, or by the end, and each byte that begins no character. -/
@[expose]
def Decoding.decode (d : Decoding) : List UInt8 → List Char
  | [] => if d.need = 0 then [] else ['\uFFFD']
  | b :: bs =>
    if d.need ≠ 0 ∧ d.lo ≤ b ∧ b ≤ d.hi then
      if d.need = 1 then Char.ofNat (d.acc * 64 + (b.toNat - 0x80)) :: Decoding.idle.decode bs
      else (⟨d.need - 1, d.acc * 64 + (b.toNat - 0x80), 0x80, 0xBF⟩ : Decoding).decode bs
    else
      (if d.need = 0 then [] else ['\uFFFD']) ++ (Decoding.lead b).1 ++
        (Decoding.lead b).2.decode bs

/-- The characters UTF-8 bytes decode to between characters (`Decoding.decode`). -/
@[expose]
def decode (bytes : List UInt8) : List Char := Decoding.idle.decode bytes

/-- What a terminal holds of unfinished output (`Unfinished`), written as the output that leaves it
holding the same: an escape sequence's ESC and at most its first two intermediate bytes, past which
the terminal tells none apart; a control sequence's `ESC [` and what its collector holds
(`Stream.Csi.Collect.spelling`); an OSC's `ESC ]`, the first `oscKept` bytes of its payload and the
ESC that may begin its ST; a DCS, SOS, PM or APC string's ESC and introducer and that ESC, the
terminal keeping none of its data; and the first bytes of a character, as they came. -/
@[expose]
def held : List UInt8 → List UInt8
  | 0x1B :: intro :: rest =>
    if intro = 0x5B then [0x1B, 0x5B] ++ (rest.foldl Stream.Csi.Collect.step {}).spelling
    else
      if intro = 0x5D then
        [0x1B, 0x5D] ++ (rest.filter (· != 0x1B)).take oscKept ++ rest.filter (· == 0x1B)
      else
        if intro = 0x50 ∨ intro = 0x58 ∨ intro = 0x5E ∨ intro = 0x5F then
          [0x1B, intro] ++ rest.filter (· == 0x1B)
        else (0x1B :: intro :: rest).take 3
  | bytes => bytes

end Ref

end Terminal.Vt

namespace Terminal.Mediation

/-- A scanner state after a string's ESC, the next byte deciding whether it begins ST: an OSC's,
held within `oscCap`, held whole, passed or withheld, a held DCS's, or a passed or withheld DCS,
SOS, PM or APC string's. -/
@[expose]
def EscapedString : Scan → Prop
  | .osc _ escSeen | .oscHeld _ _ _ escSeen | .oscPass escSeen | .oscDrop escSeen _ |
    .dcs _ _ escSeen | .strPass escSeen _ | .strDrop _ escSeen _ _ => escSeen = true
  | _ => False

end Terminal.Mediation

namespace Terminal.Render

/-- Where a terminal's reading of output stands, for whether a combining mark written next joins a
character: in text, after a character a mark joins or after anything else; after an ESC, alone or
with intermediate bytes; inside a control sequence; or inside an OSC or a DCS, SOS, PM or APC
string. -/
inductive Reading where
  /-- In text: `joins` when the last character read is a printable one of some width, or a mark
  that joined one, so that a mark read now joins it too. -/
  | text (joins : Bool)
  /-- After an ESC. -/
  | esc
  /-- After an ESC and intermediate bytes. -/
  | escInter
  /-- Inside a control sequence, after `ESC [`. -/
  | csi
  /-- Inside an OSC (`osc`) or a DCS, SOS, PM or APC string, just after an ESC that may begin its
  ST (`escSeen`). -/
  | str (osc : Bool) (escSeen : Bool)
  deriving DecidableEq

/-- What follows an ESC, alone or after intermediate bytes (`inter`): CAN and SUB cancel the
sequence, another ESC begins one afresh, a C0 control or DEL runs inside it, an intermediate byte
continues it, and a final byte ends it, where `[`, `]`, `P`, `X`, `^` and `_` without intermediate
bytes begin a control sequence, an OSC or a string instead. A character from U+0080 has no place
in it. -/
@[expose]
def Reading.afterEsc (inter : Bool) (c : Char) : Option Reading :=
  if c.toNat = 0x18 ∨ c.toNat = 0x1A then some (.text false)
  else
    if c.toNat = 0x1B then some .esc
    else
      if c.toNat < 0x20 ∨ c.toNat = 0x7F then some (if inter then .escInter else .esc)
      else
        if c.toNat < 0x30 then some .escInter
        else
          if 0x80 ≤ c.toNat then none
          else
            if inter then some (.text false)
            else
              if c.toNat = 0x5B then some .csi
              else
                if c.toNat = 0x5D then some (.str true false)
                else
                  if c.toNat = 0x50 ∨ c.toNat = 0x58 ∨ c.toNat = 0x5E ∨ c.toNat = 0x5F then
                    some (.str false false)
                  else some (.text false)

/-- Where the reading stands after one more character, or `none` where a terminal could join a mark
to nothing or execute a C1 control, or where a character from U+0080 comes inside an escape or
control sequence, which has no place for one. In text, ESC begins a sequence, a C0 control or DEL
leaves no character for a mark to join, a character of no width (`Vt.Ref.width`) is a mark that
joins the character before it only when nothing came between them, and any other character is one
a mark joins. A control sequence runs to its final byte, CAN or SUB, and an OSC or a string to its
ST, an OSC also to BEL; inside an OSC or a string every character but a C1 control and ESC is data,
a mark too. -/
@[expose]
def Reading.read : Reading → Char → Option Reading
  | .text joins, c =>
    if c.toNat = 0x1B then some .esc
    else
      if c.toNat < 0x20 ∨ c.toNat = 0x7F then some (.text false)
      else
        if 0x80 ≤ c.toNat ∧ c.toNat < 0xA0 then none
        else
          if Vt.Ref.width c = 0 then if joins then some (.text true) else none
          else some (.text true)
  | .esc, c => Reading.afterEsc false c
  | .escInter, c => Reading.afterEsc true c
  | .csi, c =>
    if c.toNat = 0x18 ∨ c.toNat = 0x1A then some (.text false)
    else
      if c.toNat = 0x1B then some .esc
      else
        if c.toNat < 0x40 ∨ c.toNat = 0x7F then some .csi
        else if c.toNat < 0x7F then some (.text false) else none
  | .str osc escSeen, c =>
    if c.toNat = 0x18 ∨ c.toNat = 0x1A then some (.text false)
    else
      if escSeen ∧ c.toNat = 0x5C then some (.text false)
      else
        if osc ∧ c.toNat = 0x07 then some (.text false)
        else
          if c.toNat = 0x1B then some (.str osc true)
          else
            if 0x80 ≤ c.toNat ∧ c.toNat < 0xA0 then none
            else
              if escSeen then
                if c.toNat < 0x20 ∨ c.toNat = 0x7F then some (.str osc true)
                else if 0x80 ≤ c.toNat then none else Reading.afterEsc false c
              else some (.str osc false)

/-- Where the reading stands after `chars`, read in turn from `r`, or `none` at the first that
`Reading.read` refuses. -/
@[expose]
def Reading.run : Reading → List Char → Option Reading
  | r, [] => some r
  | r, c :: cs => (r.read c).bind fun r => r.run cs

/-- Every combining mark in `bytes` is written right after the printable character it joins, or
after another mark that joined it, with no control or sequence between them, and `bytes` hold no
C1 control and, inside an escape or control sequence, no character from U+0080: read in text as
Unicode §3.9 decodes them (`Vt.Ref.decode`), no mark comes where a terminal would join it to
nothing or to a character it moved away from (`Reading.run`). A mark in an OSC or a string is its
data and joins nothing. -/
@[expose, reducible]
def MarksJoined (bytes : Bytes) : Prop :=
  ((Reading.text false).run (Vt.Ref.decode bytes)).isSome = true

end Terminal.Render

namespace Terminal.Vt

/-- Where a terminal's reading of output stands, for the erases in display it finds
(`Erasing.keeping`): in text; after an ESC, with intermediate bytes (`inter`) or alone; inside a
control sequence; or after `C2`, the lead byte of a character from U+0080 to U+00BF, U+009B, CSI,
among them. -/
inductive Erasing where
  /-- In text, an OSC's or a string's data among it. -/
  | text
  /-- After an ESC, with intermediate bytes (`inter`) or alone. -/
  | esc (inter : Bool)
  /-- Inside a control sequence, with the bytes read since its CSI, the latest first. -/
  | csi (rev : List UInt8)
  /-- After `C2`, with where the reading stood before it (`was`). -/
  | lead (was : Erasing)
  deriving DecidableEq

/-- Where the reading stands after one more byte from a state but `lead`, and the bytes between
CSI and the final byte of an erase in display, ED (`CSI … J`), that the byte ends, as DEC's parser
reads output but for its strings. CAN and SUB cancel a sequence and ESC begins one afresh. After
an ESC an intermediate byte, `0x20` to `0x2F`, continues the sequence, `[` with none before it
begins a control sequence and any other final byte ends it. A control sequence collects its
parameter and intermediate bytes, `0x20` to `0x3F`, to its final byte. Inside either a C0
control runs, DEL is ignored and a byte from `0x80` stays. `C2` begins a character from U+0080
to U+00BF, which may be U+009B, CSI (`Erasing.step`). An OSC or a DCS, SOS, PM or APC string is
read as text, so that an erase written inside one, which a terminal would not execute, is found
too. -/
@[expose]
def Erasing.plain (s : Erasing) (b : UInt8) : Erasing × Option (List UInt8) :=
  if b = 0x18 ∨ b = 0x1A then (.text, none)
  else
    if b = 0x1B then (.esc false, none)
    else
      if b = 0xC2 then (.lead s, none)
      else
        match s with
        | .esc inter =>
          if b < 0x20 ∨ b = 0x7F ∨ 0x80 ≤ b then (s, none)
          else
            if b < 0x30 then (.esc true, none)
            else if b = 0x5B ∧ inter = false then (.csi [], none) else (.text, none)
        | .csi rev =>
          if b < 0x20 ∨ b = 0x7F ∨ 0x80 ≤ b then (s, none)
          else
            if b < 0x40 then (.csi (b :: rev), none)
            else (.text, if b = 0x4A then some rev.reverse else none)
        | _ => (.text, none)

/-- Where the reading stands after one more byte, and the bytes of the erase it ends
(`Erasing.plain`), a byte after `C2` ending the character: `9B` begins a control sequence, any
other byte to `9F` a C1 control, ends a sequence, one to `BF` leaves the reading where it stood
before `C2`, and any other byte is read afresh there, after a character cut short. -/
@[expose]
def Erasing.step (s : Erasing) (b : UInt8) : Erasing × Option (List UInt8) :=
  match s with
  | .lead was =>
    if b = 0x9B then (.csi [], none)
    else
      if 0x80 ≤ b ∧ b < 0xA0 then (.text, none)
      else if 0xA0 ≤ b ∧ b < 0xC0 then (was, none) else was.plain b
  | _ => s.plain b

/-- A client fed `bytes`, one at a time, from where its reading stands, that before it feeds the
final byte of each erase in display `keeps` takes, its parameters read as linger's terminal
collects them (`Stream.Csi.read`), applies `keep`: what such a client does there, such as moving
its screen into its history. -/
@[expose]
def Erasing.keeping {V : Type} (keeps : Stream.Csi → Bool) (keep : V → V)
    (feed : V → List UInt8 → V) : Erasing → V → List UInt8 → V
  | _, v, [] => v
  | s, v, b :: bs =>
    Erasing.keeping keeps keep feed (s.step b).1
      (feed (if (s.step b).2.any fun ps => keeps (Stream.Csi.read ps) then keep v else v) [b]) bs

/-- A client fed `bytes` between characters and sequences (`Erasing.keeping`), as a terminal is
that moves its screen into its history at the erases in display `keeps` takes. Each of these does,
at the erases its predicate here takes, and none at ED 1, which erases above the cursor, or at
ED 3, which erases the history: VTE (`vteKeeps`), tmux (`tmuxKeeps`), Ghostty (`ghosttyKeeps`) and
kitty (`kittyKeeps`).

What `keep` adds is only what an erase moves into a history. Like linger's terminal, each of
these and xterm also moves into its history a line scrolled off the top of a region of the whole
screen, at a line feed on its last row or an autowrap past its last cell, and kitty, Ghostty and
xterm at SU too. xterm (`xtermScroll`, util.c), kitty (`screen_index`, `screen_scroll`,
kitty/screen.c) and Ghostty (`index`, `scrollUp`, `cursorScrollAbove`, src/terminal/Terminal.zig
and Screen.zig) do so in a region whose top margin is the screen's first row and which stops above
its last too, where linger's terminal moves nothing into its history, and xterm moves into its
history the lines DL deletes with the cursor on the first row (`DeleteLine`, util.c).

A repaint of a session with no history (`Replay.start`) writes no such scroll to a client of the
session's size, the size the daemon takes, as it attaches, from the client that sizes the session.
It paints each screen's rows from the first row down, one CRLF between two, under a region of the
whole screen, which its prologue sets, so that none is written on the last row. After it sets the
session's own region, it writes the tab stops, the title, the modes, the character sets, the pen and
the cursor, with no line feed of any kind (LF, VT, FF, IND, NEL), SU or DL among them, and the one
glyph it may print there, which leaves a wrap pending, is printed after a CUP to the cell from which
it fills its row to the last column, so it does not wrap.

A repaint of a session with history writes one erase in display besides the clean slates' ED 1:
ED 3, which erases the client's history before the history's rows scroll into it. It writes ED 3
with the main screen shown (`altErases`), where each of these erases its history at ED 3, as
linger's terminal does on either screen; on the alternate screen VTE and tmux erase the main
screen's history too, and Ghostty and kitty none.

The handback (`Render.leaveFrom`) writes no erase in display, and of its writes only the CAN that
begins it where the client was not between sequences can move a row into a history, in linger's
terminal or in any of these: CAN cancels a sequence or a string and moves nothing, but ends a
character cut short, which linger's mediator never leaves a client inside, with U+FFFD, as each of
these prints it (`char_cut`), which scrolls the top row into the history when a wrap was pending on
the last row of a region of the whole screen. Its visit to the alternate screen (`?1049h`,
`?1049l`) erases only the alternate screen, its reset of the scroll region (`CSI r`) homes the
cursor, and its CUP to the last row (`CSI 999 ; 1 H`) stops at the screen's edge.

One behaviour stands outside these: tmux 3.8 applies at `?1049l` the resize of the main screen it
put off while the alternate screen showed (`screen_alternate_off`, screen.c), and moves into its
history there the rows that linger's terminal moves at the resize itself (`Vt.resize`), so rows a
repaint's or the handback's `?1049l` moves into tmux's history belong to that resize. -/
@[expose]
def keeping {V : Type} (keeps : Stream.Csi → Bool) (keep : V → V) (feed : V → List UInt8 → V)
    (v : V) (bytes : List UInt8) : V := Erasing.text.keeping keeps keep feed v bytes

/-- The erase in display VTE moves its screen into its history at: ED 2, the whole display, before
which it scrolls every row of the screen into the history (`clear_screen`, src/vteseq.cc). At
ED 3 it erases the main screen's history on either screen (`drop_scrollback`, src/vte.cc). -/
@[expose]
def vteKeeps (c : Stream.Csi) : Bool := c.marker.isNone && c.inters.isEmpty && c.value 0 == 2

/-- The erases in display tmux 3.8 moves the lines in use into its history at, with
`scroll-on-clear` on, as it is by default: ED 2, and ED 0 from the top left corner, which this
takes from anywhere (`screen_write_clearscreen`, `screen_write_clearendofscreen`,
screen-write.c). At ED 3 it erases the main screen's history on either screen, as its alternate
screen draws on the grid that holds it (`screen_write_clearhistory`, screen-write.c;
`screen_alternate_on`, screen.c). -/
@[expose]
def tmuxKeeps (c : Stream.Csi) : Bool :=
  c.marker.isNone && c.inters.isEmpty && (c.value 0 == 0 || c.value 0 == 2)

/-- The erases in display Ghostty 1.4 moves its screen into its history at, as ED or as DECSED:
ED 2 when the last row in use holds a prompt, which this takes wherever the prompt is, and ED 22
(`eraseDisplay`, `scrollClear`, src/terminal/Terminal.zig). At ED 3 it erases the history of the
screen shown, and so none on the alternate screen, which keeps none (`eraseDisplay`,
src/terminal/Terminal.zig; `eraseHistory`, src/terminal/Screen.zig). -/
@[expose]
def ghosttyKeeps (c : Stream.Csi) : Bool :=
  (c.marker.isNone || c.marker == some 0x3F) && c.inters.isEmpty &&
    (c.value 0 == 2 || c.value 0 == 22)

/-- The erase in display kitty 0.51 moves its screen into its history at: ED 22, its own, which
then erases as ED 2 does (`screen_erase_in_display`, `screen_move_into_scrollback`,
kitty/screen.c). This takes it with any private marker. At ED 3 it erases its display, and its
history on the main screen alone (`screen_erase_in_display`, `screen_clear_scrollback`,
kitty/screen.c). -/
@[expose]
def kittyKeeps (c : Stream.Csi) : Bool := c.inters.isEmpty && c.value 0 == 22

/-- ED 3, the erase in display of the history (`CSI 3 J`), with no private marker or intermediate
byte. -/
@[expose]
def erasesHistory (c : Stream.Csi) : Bool := c.marker.isNone && c.inters.isEmpty && c.value 0 == 3

/-- Whether a client fed `bytes` from `v` (`keeping`) is fed an ED 3 (`erasesHistory`) where `alt`
holds of it before the erase's final byte: whether the bytes erase its history with its alternate
screen shown, where the terminals of `keeping` differ (`vteKeeps`, `tmuxKeeps`, `ghosttyKeeps`,
`kittyKeeps`). -/
@[expose]
def altErases {V : Type} (alt : V → Bool) (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) :
    Bool :=
  (keeping erasesHistory (fun p : V × Bool => (p.1, p.2 || alt p.1))
      (fun p bs => (feed p.1 bs, p.2)) (v, false) bytes).2

end Terminal.Vt
