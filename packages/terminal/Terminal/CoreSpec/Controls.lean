module

public import Terminal.CoreSpec
public import Terminal.CoreSpec.Classes

public section

/-! # The controls a terminal reads inside sequences and strings

What the headlines of CAN and SUB, of the bytes from 0x80 inside a sequence, of an ESC, a DEL or a
control inside a sequence or a string, of UTF-8's ill-formed sequences and of what a terminal holds
of unfinished output are stated in: an escape or control sequence still open, an OSC or a string
still open, a DCS, PM or APC string still open, the escape sequences a control may interrupt, the
output after which a terminal folds the next byte, a UTF-8 decoder as Unicode §3.9 defines one, the
bytes of an OSC a terminal keeps and what it holds of unfinished output, and the scanner states
that hold a string's ESC. Bodies are exposed: each definition here is its own specification. -/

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
held, passed or withheld, a held DCS's, or a passed or withheld DCS, SOS, PM or APC string's. -/
@[expose]
def EscapedString : Scan → Prop
  | .osc _ escSeen | .oscPass escSeen | .oscDrop escSeen _ | .dcs _ _ escSeen | .strPass escSeen _ |
    .strDrop _ escSeen _ _ => escSeen = true
  | _ => False

end Terminal.Mediation
