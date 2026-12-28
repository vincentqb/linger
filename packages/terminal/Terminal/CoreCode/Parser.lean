module

public import Terminal.CoreCode.Vt
import Terminal.CoreCode.Cut
import Terminal.CoreSpec.Modes
-- The parser reads a terminal's parser fields; it builds no terminal.
import all Terminal.CoreCode.Vt

public section

/-! # Terminal.Vt.Parser — the emulator's parser alone

`Parser` holds the fields of a terminal that its parser reads and writes, with the window title and
the modes a key event is read under (`Modes.ofKeys`), which only sequences set, and `Parser.step` is
`Vt.step` on them (`Vt.Parser.of_step`), so that whoever passes a terminal's output on can write the
bytes of its keys without a screen of their own. -/

namespace Terminal.Vt

/-- What XTSAVE saved of the modes a key event is read under (`Modes.ofKeys`), every other slot as a
terminal starts with it. -/
private def Slots.ofKeys (s : Slots) : Slots where
  appCursor := s.appCursor
  bracketedPaste := s.bracketedPaste
  x10 := s.x10
  mouse := s.mouse
  mouseEncoding := s.mouseEncoding

/-- A terminal's parser state between bytes, the UTF-8 character it holds, its window title, and the
modes a key event is read under with what XTSAVE saved of them. -/
structure ParserRec where
  private pstate : PState := .ground
  private u8need : Nat := 0
  private u8acc : Nat := 0
  private title : String := ""
  private modes : Modes := {}
  private slots : Slots := {}

/-- A terminal's parser, as the headline theorems name it: a definition over the sealed record
`ParserRec`. -/
abbrev Parser : Type := ParserRec

namespace Parser

/-- The parser of the terminal `v`. -/
def of (v : Vt) : Parser :=
  { pstate := v.pstate, u8need := v.u8need, u8acc := v.u8acc, title := v.title,
    modes := v.modes.ofKeys, slots := v.slots.ofKeys }

/-- Whether `b` continues the character `p` holds, as `Vt.fits` reads it. -/
private def fits (p : Parser) (b : UInt8) : Bool :=
  if p.u8need == 3 && p.u8acc == 0 then 0x90 ≤ b && b < 0xC0
  else
    if p.u8need == 3 && p.u8acc == 4 then 0x80 ≤ b && b < 0x90
    else
      if p.u8need == 2 && p.u8acc == 0 then 0xA0 ≤ b && b < 0xC0
      else if p.u8need == 2 && p.u8acc == 0xD then 0x80 ≤ b && b < 0xA0 else 0x80 ≤ b && b < 0xC0

/-- `Vt.abortUtf8` on the parser: a byte that does not continue the character held ends it. -/
private def abortUtf8 (p : Parser) (b : UInt8) : Parser :=
  if p.u8need > 0 && !p.fits b then
    { p with
      u8need := 0, u8acc := 0 }
  else p

/-- `Vt.resume` on the parser: a held C1 byte meets the byte after it. -/
private def resume (p : Parser) (b : UInt8) : Parser :=
  match p.pstate with
  | .c1 inner => { p with pstate := if 0x21 ≤ b && b ≤ 0x7F then inner else .ground }
  | _ => p

/-- `Vt.high` on the parser: a byte from 0x80 that the sequence `q` meets. -/
private def high (p : Parser) (q : PState) (b : UInt8) : Parser :=
  { p with pstate := if b < 0xA0 then .c1 q else .ground }

/-- `Vt.cancel` on the parser: back in ground. -/
private def cancel (p : Parser) : Parser := { p with pstate := .ground }

/-- `Vt.stepGround` on the parser. -/
private def stepGround (p : Parser) (b : UInt8) : Parser :=
  if b == 0x1B then { p with pstate := .esc }
  else
    if b < 0x20 then p
    else
      if b == 0x7F then p
      else
        if b < 0x80 then p
        else
          if p.u8need != 0 then
            if p.u8need == 1 then
              { p with
                u8need := 0, u8acc := 0 }
            else
              { p with
                u8need := p.u8need - 1, u8acc := min (p.u8acc * 64 + (b.toNat - 0x80)) 2097151 }
          else
            if b < 0xC2 then p
            else
              if b < 0xE0 then
                { p with
                  u8need := 1, u8acc := b.toNat - 0xC0 }
              else
                if b < 0xF0 then
                  { p with
                    u8need := 2, u8acc := b.toNat - 0xE0 }
                else
                  if b < 0xF5 then
                    { p with
                      u8need := 3, u8acc := b.toNat - 0xF0 }
                  else p

/-- `Vt.stepEsc` on the parser. -/
private def stepEsc (p : Parser) (b : UInt8) : Parser :=
  let b := fold b
  if b == 0x18 || b == 0x1A then p.cancel
  else
    if 0x80 ≤ b then p.high .esc b
    else
      match b with
      | 0x5B => { p with pstate := .csi {} }
      | 0x5D => { p with pstate := .osc #[] false }
      | 0x50 | 0x5E | 0x5F => { p with pstate := .str false false }
      | 0x58 => { p with pstate := .str true false }
      | 0x37 => { p with pstate := .ground }
      | 0x38 => { p with pstate := .ground }
      | 0x44 => { p with pstate := .ground }
      | 0x45 => { p with pstate := .ground }
      | 0x48 => { p with pstate := .ground }
      | 0x4D => { p with pstate := .ground }
      | 0x63 => { title := p.title }
      | 0x3D => { p with pstate := .ground }
      | 0x3E => { p with pstate := .ground }
      | 0x1B | 0x7F => p
      | _ =>
        if b ≥ 0x20 && b ≤ 0x2F then { p with pstate := .escInter b }
        else if b ≥ 0x30 && b ≤ 0x7E then { p with pstate := .ground } else p

/-- `Vt.stepEscInter` on the parser. -/
private def stepEscInter (p : Parser) (i b : UInt8) : Parser :=
  let b := fold b
  if b == 0x18 || b == 0x1A then p.cancel
  else
    if 0x80 ≤ b then p.high (.escInter i) b
    else
      if b ≥ 0x30 && b ≤ 0x7E then { p with pstate := .ground }
      else
        if b == 0x1B then { p with pstate := .esc }
        else
          if b ≥ 0x20 && b ≤ 0x2F then { p with pstate := .escInter 0 }
          else if b < 0x20 then p else { p with pstate := .escInter i }

/-- `Vt.setMode` on the modes the parser keeps. -/
private def setMode (p : Parser) (priv : Bool) (n : Nat) (on : Bool) : Parser :=
  if priv then
    match n with
    | 1 => { p with modes := { p.modes with appCursor := on } }
    | 9 => { p with modes := { p.modes with mouse := if on then 9 else 0 } }
    | 1000 | 1002 | 1003 => { p with modes := { p.modes with mouse := if on then n else 0 } }
    | 1001 => if on then p else { p with modes := { p.modes with mouse := 0 } }
    | 1005 =>
      { p with
        modes := { p.modes with mouseEncoding := encodingAfter .utf8 on p.modes.mouseEncoding } }
    | 1006 =>
      { p with
        modes := { p.modes with mouseEncoding := encodingAfter .sgr on p.modes.mouseEncoding } }
    | 1015 =>
      { p with
        modes := { p.modes with mouseEncoding := encodingAfter .urxvt on p.modes.mouseEncoding } }
    | 1016 =>
      { p with
        modes := { p.modes with mouseEncoding := encodingAfter .pixels on p.modes.mouseEncoding } }
    | 2004 => { p with modes := { p.modes with bracketedPaste := on } }
    | _ => p
  else p

/-- `Vt.saveMode` on what the parser keeps of the slots. -/
private def saveMode (p : Parser) (n : Nat) : Parser :=
  { p with slots := (Ref.saveSlot p.modes p.slots n).ofKeys }

/-- `Vt.restoreMode` on the modes the parser keeps. -/
private def restoreMode (p : Parser) (n : Nat) : Parser :=
  match n with
  | 1 => { p with modes := { p.modes with appCursor := p.slots.appCursor } }
  | 9 => { p with modes := { p.modes with mouse := protocolOf p.slots.x10 } }
  | 1000 | 1001 | 1002 | 1003 =>
    { p with modes := { p.modes with mouse := protocolOf p.slots.mouse } }
  | 1005 | 1006 | 1015 | 1016 =>
    { p with modes := { p.modes with mouseEncoding := p.slots.mouseEncoding } }
  | 2004 => { p with modes := { p.modes with bracketedPaste := p.slots.bracketedPaste } }
  | _ => p

/-- `Vt.csiDispatch` on the parser: SM and RM, and with `?` XTSAVE and XTRESTORE, change the modes
and the slots it keeps, and no other final byte does. -/
private def csiDispatch (p : Parser) (s : CsiState) (final : UInt8) : Parser :=
  if s.ignore || !s.takes final then p
  else
    match final with
    | 0x68 => s.params.toList.foldl (fun q n => q.setMode (s.priv == 0x3F) n.1 true) p
    | 0x6C => s.params.toList.foldl (fun q n => q.setMode (s.priv == 0x3F) n.1 false) p
    | 0x72 => if s.priv == 0x3F then s.params.toList.foldl (fun q n => q.restoreMode n.1) p else p
    | 0x73 => if s.priv == 0x3F then s.params.toList.foldl (fun q n => q.saveMode n.1) p else p
    | _ => p

/-- `Vt.csiFinish` on the parser. -/
private def csiFinish (p : Parser) (s : CsiState) (final : UInt8) : Parser :=
  { p.csiDispatch s.close final with pstate := .ground }

/-- `Vt.csiInterEnd` on the parser: DECSTR resets DECCKM. -/
private def csiInterEnd (p : Parser) (s : CsiState) (final : UInt8) : Parser :=
  let p := { p with pstate := .ground }
  if s.close.softResets final then { p with modes := { p.modes with appCursor := false } } else p

/-- `Vt.stepCsi` on the parser. -/
private def stepCsi (p : Parser) (s : CsiState) (b : UInt8) : Parser :=
  let b := fold b
  if b == 0x18 || b == 0x1A then p.cancel
  else
    if 0x80 ≤ b then p.high (.csi s) b
    else
      if b ≥ 0x30 && b ≤ 0x39 then
        { p with
          pstate :=
            .csi
              { s with
                  cur := min (s.cur * 10 + (b.toNat - 0x30)) 65535, haveCur := true }.late }
      else
        if b == 0x3B then { p with pstate := .csi (csiPush s false).late }
        else
          if b == 0x3A then { p with pstate := .csi (csiPush s true).late }
          else
            if b ≥ 0x3C && b ≤ 0x3F then { p with pstate := .csi (s.mark b) }
            else
              if b ≥ 0x20 && b ≤ 0x2F then { p with pstate := .csi (s.withInter b) }
              else
                if b ≥ 0x40 && b ≤ 0x7E then
                  if s.inter != 0 then p.csiInterEnd s b else p.csiFinish s b
                else
                  if b == 0x1B then { p with pstate := .esc }
                  else if b == 0x7F then p else if b < 0x20 then p else { p with pstate := .ground }

/-- `Vt.oscFinish` on the parser: OSC 0 and OSC 2 set the title, cut as a run sets one
(`Cut.title`). -/
private def oscFinish (p : Parser) (acc : Array UInt8) : Parser :=
  let p := { p with pstate := .ground }
  match acc.toList with
  | [0x30] | [0x32] => { p with title := "" }
  | 0x30 :: 0x3B :: text | 0x32 :: 0x3B :: text =>
    match Cut.title text with
    | some title => { p with title }
    | none => p
  | _ => p

/-- `Vt.oscEscape` on the parser: an OSC's ESC meets the byte after it. -/
private def oscEscape (p : Parser) (acc : Array UInt8) (b : UInt8) : Parser :=
  if 0x80 ≤ b then p.high (.osc acc true) b
  else
    if b == 0x5C || b == 0x07 then p.oscFinish acc
    else
      if b == 0x1B || b == 0x7F then p
      else if b < 0x20 then p else stepEsc { p with pstate := .esc } b

/-- `Vt.stepOsc` on the parser. -/
private def stepOsc (p : Parser) (acc : Array UInt8) (esc : Bool) (b : UInt8) : Parser :=
  if b == 0x18 || b == 0x1A then p.cancel
  else
    if esc then p.oscEscape acc (fold b)
    else
      if b == 0x07 then p.oscFinish acc
      else
        if b == 0x1B then { p with pstate := .osc acc true }
        else
          if acc.size ≥ 2048 then { p with pstate := .osc acc false }
          else { p with pstate := .osc (acc.push b) false }

/-- `Vt.strEscape` on the parser: a string's ESC meets the byte after it. -/
private def strEscape (p : Parser) (sos : Bool) (b : UInt8) : Parser :=
  if 0x80 ≤ b then p.high (.str sos true) b
  else
    if b == 0x5C then { p with pstate := .ground }
    else
      if b == 0x1B || b == 0x7F then p
      else if b < 0x20 then p else stepEsc { p with pstate := .esc } b

/-- `Vt.stepStr` on the parser. -/
private def stepStr (p : Parser) (sos esc : Bool) (b : UInt8) : Parser :=
  if b == 0x18 || b == 0x1A then p.cancel
  else
    if esc then p.strEscape sos (fold b)
    else
      if b == 0x1B then { p with pstate := .str sos true }
      else if b == 0x07 && !sos then p else { p with pstate := .str sos false }

/-- One byte: `Vt.step` on the parser. -/
def step (p : Parser) (b : UInt8) : Parser :=
  let p := (p.resume b).abortUtf8 b
  match p.pstate with
  | .ground => p.stepGround b
  | .esc => p.stepEsc b
  | .escInter i => p.stepEscInter i b
  | .csi s => p.stepCsi s b
  | .osc acc esc => p.stepOsc acc esc b
  | .str sos esc => p.stepStr sos esc b
  | .c1 _ => { p with pstate := .ground }

/-- A read: `step` for each of its bytes. -/
def feed (p : Parser) (bytes : List UInt8) : Parser := bytes.foldl step p

/-- Whether the parser holds no partial sequence and no partial character. -/
def atBoundary (p : Parser) : Bool := p.pstate == .ground && p.u8need == 0

/-- The window title. -/
def windowTitle (p : Parser) : String := p.title

/-- The modes a key event is read under (`Modes.ofKeys`), every other as a terminal starts with
it. -/
def keyModes (p : Parser) : Modes := p.modes

end Parser

end Terminal.Vt
