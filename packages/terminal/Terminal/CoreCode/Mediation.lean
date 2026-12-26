module

public import Terminal.CoreCode.Vt
public import Terminal.CoreSpec.Classes
import Terminal.CoreCode.Render
import Terminal.CoreCode.Cut
import Terminal.CoreSpec.Controls
-- `Vt`'s fields are `private` (the seal). Mediation
-- is a toolkit module and reads cursor, decoder and mode state to answer owned queries and to
-- tell a byte that begins no character, so it is a friend by construction, not an escape hatch.
import all Terminal.CoreCode.Vt

public section

/-! # Terminal.Mediation — terminal mediation

`Vt` is the screen model. This module adds the other half of owning a PTY: it answers the
requests the terminal owns (`Stream.Token.owned`) and withholds them from presentation clients,
and it shows clients every other token as its verdict has it (`Stream.Token.verdict`): as
written, as what the terminal reads it as, or not at all, so that each client draws what the
terminal draws. Beside the scanner, it hears what the output tells of its program: a bell or a
notification, and a shell's marks. Title updates are `Terminal.Title`.

The scanner holds a sequence until it can tell what it is, within bounds: an escape sequence
until its final byte, a control sequence within `csiCap` bytes, and past them nothing, the
terminal's own collector, whose parameters are numbers within its caps, telling at the final byte
what it read, an OSC within `oscCap`, a DCS's head within `csiCap` and an XTGETTCAP or DECRQSS
request within `dcsCap`, an APC until its first byte, and a UTF-8 character until its last byte,
released whole, or as the U+FFFD the terminal draws when a byte cuts it short, so that every
client draws as many as the terminal, whatever its own decoder would draw for the bytes. An OSC
clients are shown that outgrows `oscCap` is held whole to its end within `holdCap` bytes, a title
to the bytes the terminal keeps of it, and clients are shown it whole or not at all, as its whole
payload's verdict has it, so that a client is never left inside an OSC whose end never comes. A
string clients are shown, an image or a clipboard's set longer than `holdCap`, then passes byte by
byte, and one they are not shown passes nothing, so kitty APC and sixel DCS payloads take constant
scanner memory and linear time.
-/

namespace Terminal.Mediation

open Terminal.Vt Terminal.Render

/-- The bell byte, which also terminates OSC. -/
abbrev BEL : UInt8 := 0x07

/-- The final byte of the string terminator `ESC \`. -/
abbrev STFinal : UInt8 := 0x5C

/-- Primary device attributes reply: a VT100 with advanced video. -/
def da1Reply : Bytes := [ESC, 0x5B, 0x3F, 0x31, 0x3B, 0x32, 0x63]

/-- The version `linger --version`, `TERM_PROGRAM_VERSION` and XTVERSION report. -/
def versionNumber : String := "0.1.0"

/-- What a reply reads of the terminal `v` once the request it answers has been fed: its cursor,
origin mode, the scroll region's top and its size (`Stream.seenOf`). -/
def seen (v : Vt) : Stream.Seen :=
  Stream.seenOf Vt.colCount Vt.rowCount Vt.cursorPos Vt.getModes stick v

/-! ## What clients are shown -/

/-- What clients are shown of a whole token the scanner has read, `bytes` as the terminal reads
them, every byte after ESC folded (`fold`), by its verdict `verdict`: the bytes when the verdict
shows the token as written (`Stream.Verdict.written`), the verdict's own bytes when it rewrites
the token, and nothing when it withholds it, when the terminal owns it or when it is REP, which
`repRelease` shows. A token withheld reaches no client but for the controls within it that the
terminal executes, which the scanner releases as it meets them (`ctlShown`), and the BELs that
ring the terminal within a string, which it releases at once, or, when clients are inside the
string, once the string ends (`Scan.owed`). -/
def release (verdict : Stream.Verdict) (bytes : Bytes) : Bytes :=
  match verdict with
  | .rewrites bs => bs
  | verdict => if verdict.written then bytes else []

/-- What clients are shown of a whole control sequence, `bytes` as the terminal reads them, by its
verdict `verdict`, from `u`, the terminal before its final byte: what the verdict restates of the
modes and what XTSAVE saved that `u` keeps (`Stream.Restate.bytes`), and otherwise as `release`
shows it. -/
def csiRelease (u : Vt) (verdict : Stream.Verdict) (bytes : Bytes) : Bytes :=
  match verdict with
  | .restates r => r.bytes u.getModes u.getSlots
  | verdict => release verdict bytes

/-- What clients are shown of a C0 control or DEL `b` where the terminal executes or ignores it:
what its verdict shows of it (`Stream.controlVerdict`), so that a control the terminal ignores,
ENQ and DEL among them, reaches no client. -/
def ctlShown (b : UInt8) : Bytes := release (Stream.controlVerdict b) [b]

/-! ## Bounded scanner -/

/-- The payload of an OSC the scanner holds, from its reversed buffer: the bytes after `ESC ]`,
without an ESC that may begin its terminator. -/
def heldPayload (rev : Bytes) : Bytes := (rev.dropWhile (· == ESC)).reverse.drop 2

/-- What the mediator keeps of the payload of an OSC the scanner holds whole, to hear what it tells,
from its reversed buffer: the bytes within the OSC's first `oscCap`. -/
def keptPayload (rev : Bytes) : Bytes := (heldPayload rev).take (oscCap - 2)

/-- One scanner step: the next state, bytes released to clients and replies to the child. -/
structure ScanStep where
  /-- The scanner's next state. -/
  scan : Scan
  /-- Bytes released to presentation clients. -/
  visible : Bytes := []
  /-- Bytes to write to the child. -/
  replies : Bytes := []
  deriving Repr, DecidableEq

/-- CAN or SUB from `s`: back in ground, clients are shown what the scanner held, then CAN, which
cancels the sequence a client is in, then, for SUB, `␦` (U+2426) as UTF-8, which the terminal
draws for it, then the bell a string owed (`Scan.owed`). -/
private def Scan.cancel (s : Scan) (b : UInt8) : ScanStep :=
  { scan := .ground,
    visible := s.held ++ [0x18] ++ (if b == 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed }

/-- A byte in ground, `idle` when the terminal's decoder holds no character once it has met the
byte (`Vt.abortUtf8`): ESC and a byte that leads a UTF-8 character, `C2` to `F4`, are held;
printable ASCII is released, and a control or DEL as `ctlShown` gives it; a byte that begins no
character, `80` to `C1` or from `F5`, for which the terminal draws U+FFFD, is rewritten to
U+FFFD's UTF-8; and a byte that continues a character the terminal holds and the scanner does not,
whose lead an older linger released, is released. -/
private def groundStep (idle : Bool) (b : UInt8) : ScanStep :=
  if b == ESC then { scan := .esc }
  else
    if b < 0x80 then
      { scan := .ground, visible := if 0x20 ≤ b && b < 0x7F then [b] else ctlShown b }
    else
      if 0xC2 ≤ b && b < 0xF5 then { scan := .lead [b] }
      else
        if idle then { scan := .ground, visible := [0xEF, 0xBF, 0xBD] }
        else { scan := .ground, visible := [b] }

/-- After ESC, the byte after it, folded, neither CAN nor SUB nor from 0x80: a control sequence,
an OSC, a DCS or an APC is held until the scanner can tell what it is; SOS and PM, which no client
is shown, are withheld to their ST; ESC begins the escape afresh and DEL leaves it pending, neither
shown; a control is released as `ctlShown` gives it, the ESC still held, as the terminal executes
it with the ESC pending; an intermediate byte is held with the ESC; DECID (`ESC Z`) is answered as
DA1; and any other final byte ends an escape sequence clients are shown as `Stream.escVerdict`
has it. -/
private def escStep (b : UInt8) : ScanStep :=
  if b == 0x5B then { scan := .csi [0x5B, ESC] }
  else
    if b == 0x5D then { scan := .osc [0x5D, ESC] false }
    else
      if b == 0x50 then { scan := .dcsHead [0x50, ESC] }
      else
        if b == 0x5F then { scan := .apcIntro }
        else
          if b == 0x58 || b == 0x5E then { scan := .strDrop (b == 0x58) false false false }
          else
            if b == ESC || b == 0x7F then { scan := .esc }
            else
              if b < 0x20 then { scan := .esc, visible := ctlShown b }
              else
                if b ≤ 0x2F then { scan := .escInter b }
                else
                  if b == 0x5A then { scan := .ground, replies := da1Reply }
                  else { scan := .ground, visible := release (Stream.escVerdict b) [ESC, b] }

/-- A control sequence's final byte `f` after the bytes `rev` held, reversed, from `ESC [`, with
`u` the terminal before it and `v` the terminal after it: a request the terminal owns
(`Stream.csiOwned`) is answered as `Stream.csiAnswer` answers it and shown to no client, and any
other sequence is shown as its verdict has it (`Stream.csiVerdict`, `csiRelease`). -/
private def csiEnd (u v : Vt) (rev : Bytes) (f : UInt8) : ScanStep :=
  if Stream.csiOwned (rev.reverse.drop 2) f then
    { scan := .ground, replies := Stream.csiAnswer versionNumber (seen v) (rev.reverse.drop 2) f }
  else
    { scan := .ground,
      visible := csiRelease u (Stream.csiVerdict (rev.reverse.drop 2) f) (f :: rev).reverse }

/-- What the terminal read in a control sequence with at most one intermediate byte, from its
collector `c` once closed (`CsiState.close`), as `Stream.Csi.read` states it: the private marker,
the parameters, the intermediate byte and whether it acts on nothing for it. -/
def reading (c : CsiState) : Stream.Csi :=
  { marker := if c.priv == 0 then none else some c.priv, params := c.params.toList,
    inters := if c.inter == 0 then [] else [c.inter], ignored := c.ignore }

/-- A control sequence longer than `csiCap` bytes, of which the scanner holds nothing, ends with
`f`, from `u`, the terminal before it, whose collector tells what it read: a request the terminal
owns (`Stream.Csi.asks`, `Stream.Csi.modeAsked`), which it answers with nothing, and a sequence
with more than one intermediate byte, which no terminal acts on, reach no client, and any other is
shown as `Stream.longVerdict` has it (`csiRelease`), which needs none of its bytes. -/
private def csiLongEnd (u : Vt) (f : UInt8) : ScanStep :=
  match (u.resume f).pstate with
  | .csi s =>
    let c := s.close
    if c.inter == 0xFF || (reading c).asks f || (reading c).modeAsked f then { scan := .ground }
    else { scan := .ground, visible := csiRelease u (Stream.longVerdict (reading c) f) [] }
  | _ => { scan := .ground }

/-- An OSC's end, its payload `p` and its terminator `t` as the terminal reads them: a query the
terminal owns (`Stream.oscQuery`, `Stream.oscAsks`) is answered as `Stream.oscReply` answers it and
shown to no client, a title is shown as the terminal keeps it (`Cut.kept`), and any other OSC as
its verdict has it (`Stream.oscVerdict`), a clipboard's set without its format effectors
(`shownPayload`). -/
private def oscEnd (p t : Bytes) : ScanStep :=
  if Stream.oscQuery p || Stream.oscAsks p then { scan := .ground, replies := Stream.oscReply p }
  else
    let q := if Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2 then Cut.kept p else p
    { scan := .ground,
      visible := release (Stream.oscVerdict q) ([ESC, 0x5D] ++ shownPayload q ++ t) }

/-- A DCS's final byte `f` after its head, held reversed in `rev` from `ESC P`: an XTGETTCAP or
DECRQSS request (`+ q`, `$ q`) is held for its payload, xterm's resource query (`+ Q`), which the
terminal owns and answers with nothing, is withheld, an image clients are shown as written
(`Stream.strVerdict`) streams, and any other DCS is withheld. -/
private def dcsHeadEnd (rev : Bytes) (f : UInt8) : ScanStep :=
  let head := rev.reverse.drop 2
  if f == 0x71 && (head == [0x2B] || head == [0x24]) then { scan := .dcs (head.headD 0) [] false }
  else
    if f == 0x51 && head == [0x2B] then { scan := .strDrop false false false false }
    else
      if (Stream.strVerdict 0x50 (head ++ [f])).written then
        { scan := .strPass false false, visible := (f :: rev).reverse }
      else { scan := .strDrop false false false false }

/-- Whether `u`, which holds a character's bytes but its last, drops a VS16 there, as
`Stream.dropsVs16` judges the terminal with its decoder expecting no byte. -/
private def vs16Dropped (u : Vt) : Bool :=
  Stream.dropsVs16 Vt.feed Vt.colCount Vt.getRow Vt.cursorPos Vt.getModes { u with u8need := 0 }

/-- One scanner step for a byte the state reads as it came, or folded within a sequence, neither
CAN nor SUB, nor from 0x80 within a sequence, from `u`, the terminal before it, to `v`, the terminal
after it. A UTF-8 character's bytes are held until its last, which releases them, but for a C1
control's, which the terminal ignores, and a VS16's the terminal drops (`vs16Dropped`); a byte
that does not continue it, as the terminal's decoder reads it (`Vt.fits`), cuts it short, and
clients are shown the U+FFFD the terminal draws for it before the byte, read afresh in ground. A
control or DEL the terminal executes or ignores where it meets it is released as `ctlShown` gives
it, the sequence still held. A string's ESC is held: `\`
ends the string, and BEL an OSC's too; a control after it reaches clients at once, after a CAN
when clients are inside the string, which they then are not; and any other byte abandons the
string, which clients are shown cancelled before the escape that byte begins when they are inside
it (`Scan.inside`), and are shown nothing of when they are not. A sequence withheld to its end,
`cancels` when clients are inside it, ends for them with a CAN, and a BEL within a string clients
are shown is owed to them until the string ends. An OSC clients are shown is held past `oscCap`
whole (`Stream.oscKind`): to its end within `holdCap` bytes, and released then as `oscEnd` releases
a shorter one, a title to the bytes the terminal keeps of it (`Vt.oscKept`), whatever its length,
and past `holdCap` a data string is released as it stands and then streams, and any other OSC is
withheld whole. A control sequence that outgrows `csiCap` bytes is followed to its final byte
holding nothing (`csiLongEnd`). -/
private def Scan.stepLow (s : Scan) (u v : Vt) (b : UInt8) : ScanStep :=
  match s with
  | .ground => groundStep (u.u8need == 0 || !u.fits b) b
  | .lead rev =>
    if u.u8need == 0 || !u.fits b then
      let g := groundStep true b
      { g with visible := [0xEF, 0xBF, 0xBD] ++ g.visible }
    else
      if u.u8need == 1 then
        { scan := .ground,
          visible :=
            if u.prints b && !((b :: rev).reverse == Vt.Ref.utf8 [0xFE0F] && vs16Dropped u) then
              (b :: rev).reverse
            else [] }
      else
        if rev.length < 3 then { scan := .lead (b :: rev) }
        else { scan := .ground, visible := (b :: rev).reverse }
  | .esc => escStep b
  | .escInter first =>
    if 0x30 ≤ b && b ≤ 0x7E then
      { scan := .ground, visible := release (Stream.escSeqVerdict [first] b) [ESC, first, b] }
    else
      if 0x20 ≤ b && b ≤ 0x2F then { scan := .escDrop false }
      else
        if b == ESC then { scan := .esc }
        else if b == 0x7F then { scan := s } else { scan := s, visible := ctlShown b }
  | .escDrop cancels =>
    if 0x30 ≤ b && b ≤ 0x7E then { scan := .ground, visible := if cancels then [0x18] else [] }
    else
      if b == ESC then { scan := .esc, visible := if cancels then [0x18] else [] }
      else if b < 0x20 then { scan := s, visible := ctlShown b } else { scan := s }
  | .csi rev =>
    if 0x40 ≤ b && b ≤ 0x7E then csiEnd u v rev b
    else
      if b == ESC then { scan := .esc }
      else
        if b < 0x20 then { scan := s, visible := ctlShown b }
        else
          if b == 0x7F then { scan := s }
          else if rev.length < csiCap then { scan := .csi (b :: rev) } else { scan := .csiLong }
  | .csiLong =>
    if 0x40 ≤ b && b ≤ 0x7E then csiLongEnd u b
    else
      if b == ESC then { scan := .esc }
      else if b < 0x20 then { scan := s, visible := ctlShown b } else { scan := s }
  | .csiDrop cancels =>
    if 0x40 ≤ b && b ≤ 0x7E then { scan := .ground, visible := if cancels then [0x18] else [] }
    else
      if b == ESC then { scan := .esc, visible := if cancels then [0x18] else [] }
      else if b < 0x20 then { scan := s, visible := ctlShown b } else { scan := s }
  | .osc rev escSeen =>
    if escSeen then
      if b == STFinal || b == BEL then oscEnd (heldPayload rev) [ESC, STFinal]
      else
        if b == ESC || b == 0x7F then { scan := s }
        else
          if b < 0x20 then { scan := s, visible := ctlShown b }
          else
            let e := escStep b
            { e with visible := rev.reverse.dropLast ++ [0x18] ++ e.visible }
    else
      if b == BEL then oscEnd (rev.reverse.drop 2) [BEL]
      else
        if rev.length < oscCap then { scan := .osc (b :: rev) (b == ESC) }
        else
          match Stream.oscKind (rev.reverse.drop 2) with
          | some kind => { scan := .oscHeld kind (b :: rev) (rev.length + 1) (b == ESC) }
          | none => { scan := .oscDrop (b == ESC) false }
  | .oscHeld kind rev count escSeen =>
    if escSeen then
      if b == STFinal || b == BEL then oscEnd (heldPayload rev) [ESC, STFinal]
      else
        if b == ESC || b == 0x7F then { scan := s }
        else if b < 0x20 then { scan := s, visible := ctlShown b } else escStep b
    else
      if b == BEL then oscEnd (rev.reverse.drop 2) [BEL]
      else
        if count < holdCap then
          if kind == .title && Vt.oscKept + 2 ≤ count then
            if b == ESC then { scan := .oscHeld kind (b :: rev) (count + 1) true }
            else { scan := s }
          else { scan := .oscHeld kind (b :: rev) (count + 1) (b == ESC) }
        else
          if kind == .data then
            if b == ESC then { scan := .oscPass true, visible := rev.reverse }
            else { scan := .oscPass false, visible := (b :: rev).reverse }
          else { scan := .oscDrop (b == ESC) false }
  | .oscPass escSeen =>
    if escSeen then
      if b == STFinal || b == BEL then { scan := .ground, visible := [ESC, STFinal] }
      else
        if b == ESC || b == 0x7F then { scan := s }
        else
          if b < 0x20 then { scan := .oscDrop true false, visible := 0x18 :: ctlShown b }
          else
            let e := escStep b
            { e with visible := 0x18 :: e.visible }
    else
      if b == BEL then { scan := .ground, visible := [BEL] }
      else if b == ESC then { scan := .oscPass true } else { scan := s, visible := [b] }
  | .oscDrop escSeen cancels =>
    if escSeen then
      if b == STFinal || b == BEL then
        { scan := .ground, visible := if cancels then [0x18] else [] }
      else
        if b == ESC || b == 0x7F then { scan := s }
        else
          if b < 0x20 then
            { scan := .oscDrop true false,
              visible := (if cancels then [0x18] else []) ++ ctlShown b }
          else
            let e := escStep b
            { e with visible := (if cancels then [0x18] else []) ++ e.visible }
    else
      if b == BEL then { scan := .ground, visible := if cancels then [0x18] else [] }
      else if b == ESC then { scan := .oscDrop true cancels } else { scan := s }
  | .dcsHead rev =>
    if 0x40 ≤ b && b ≤ 0x7E then dcsHeadEnd rev b
    else
      if 0x20 ≤ b && b ≤ 0x3F then
        if rev.length < csiCap then { scan := .dcsHead (b :: rev) }
        else { scan := .strDrop false false false false }
      else
        if b == ESC then { scan := .strDrop false true false false }
        else
          if b == BEL then { scan := s, visible := [BEL] }
          else { scan := .strDrop false false false false }
  | .dcs kind payloadRev escSeen =>
    if escSeen then
      if b == STFinal then { scan := .ground, replies := Stream.dcsReply kind payloadRev.reverse }
      else
        if b == ESC || b == 0x7F then { scan := s }
        else
          if b < 0x20 then { scan := s, visible := ctlShown b }
          else
            let e := escStep b
            { e with visible := (Scan.dcs kind payloadRev false).held ++ [0x18] ++ e.visible }
    else
      if b == ESC then
        if payloadRev.length + 5 ≤ dcsCap then { scan := .dcs kind payloadRev true }
        else { scan := .strDrop false true false false }
      else
        if b == BEL then { scan := s, visible := [BEL] }
        else
          if payloadRev.length + 5 ≤ dcsCap then { scan := .dcs kind (b :: payloadRev) false }
          else { scan := .strDrop false false false false }
  | .apcIntro =>
    if b == 0x47 then { scan := .strPass false false, visible := [ESC, 0x5F, 0x47] }
    else
      if b == ESC then { scan := .strDrop false true false false }
      else
        if b == BEL then { scan := .strDrop false false false false, visible := [BEL] }
        else { scan := .strDrop false false false false }
  | .strPass escSeen rang =>
    if escSeen then
      if b == STFinal then { scan := .ground, visible := [ESC, STFinal] ++ s.owed }
      else
        if b == BEL then { scan := .strPass true true }
        else
          if b == ESC || b == 0x7F then { scan := s }
          else
            if b < 0x20 then
              { scan := .strDrop false true false false, visible := [0x18] ++ s.owed ++ ctlShown b }
            else
              let e := escStep b
              { e with visible := [0x18] ++ s.owed ++ e.visible }
    else
      if b == ESC then { scan := .strPass true rang }
      else if b == BEL then { scan := .strPass false true } else { scan := s, visible := [b] }
  | .strDrop sos escSeen cancels rang =>
    if escSeen then
      if b == STFinal then
        { scan := .ground, visible := (if cancels then [0x18] else []) ++ s.owed }
      else
        if b == BEL then
          if cancels then { scan := .strDrop sos true true true }
          else { scan := s, visible := [BEL] }
        else
          if b == ESC || b == 0x7F then { scan := s }
          else
            if b < 0x20 then
              { scan := .strDrop sos true false false,
                visible := (if cancels then [0x18] else []) ++ s.owed ++ ctlShown b }
            else
              let e := escStep b
              { e with visible := (if cancels then [0x18] else []) ++ s.owed ++ e.visible }
    else
      if b == ESC then { scan := .strDrop sos true cancels rang }
      else
        if b == BEL && !sos then
          if cancels then { scan := .strDrop sos false true true }
          else { scan := s, visible := [BEL] }
        else { scan := s }
  | .c1 inner => { scan := inner }

/-- Whether the terminal folds the bytes from 0x80 that `s` meets (`fold`): after an ESC, alone,
with intermediate bytes or within a string, and within a control sequence. -/
private def Scan.folds : Scan → Bool
  | .esc | .escInter _ | .escDrop _ | .csi _ | .csiLong | .csiDrop _ => true
  | .osc _ escSeen | .oscHeld _ _ _ escSeen | .oscPass escSeen | .oscDrop escSeen _ |
    .dcs _ _ escSeen | .strPass escSeen _ | .strDrop _ escSeen _ _ => escSeen
  | _ => false

/-- One scanner step from `u`, the terminal before byte `b`, to `v`, the terminal after it. CAN
and SUB cancel (`Scan.cancel`). Within a sequence a byte from A0 to FE is read folded (`fold`), a
C1 byte is held for the byte after it, and FF drops the sequence, as the terminal reads them; a
held C1 byte before a byte from 21 to 7F reaches no client, and before any other drops the
sequence, the byte then read in ground. Clients are shown a sequence dropped cancelled when they
are inside it (`Scan.inside`), and nothing of it when they are not. -/
private def Scan.step (s : Scan) (u v : Vt) (b : UInt8) : ScanStep :=
  if b == 0x18 || b == 0x1A then s.cancel b
  else
    match s with
    | .c1 inner =>
      if 0x21 ≤ b && b ≤ 0x7F then inner.stepLow u v b
      else
        let g := groundStep true b
        { g with
          visible :=
            inner.held ++ (if inner.inside then [0x18] else []) ++ inner.owed ++ g.visible }
    | s =>
      if s.folds then
        if 0x80 ≤ fold b then
          if b < 0xA0 then { scan := .c1 s }
          else { scan := .ground, visible := s.held ++ (if s.inside then [0x18] else []) ++ s.owed }
        else s.stepLow u v (fold b)
      else s.stepLow u v b

/-- The state a held C1 byte leaves for `b`: the sequence it was in before a byte from 21 to 7F,
else ground; any other state as it is. -/
private def Scan.resumed (s : Scan) (b : UInt8) : Scan :=
  match s with
  | .c1 inner => if 0x21 ≤ b && b ≤ 0x7F then inner else .ground
  | s => s

/-- What clients see of a REP of `k` prints from `u`, the terminal before its final byte: for each
row the terminal's REP takes from `u` back in ground (`Stream.repRuns`), the character the terminal
repeats, as text (`textChar`), then a REP of one fewer than the row's prints, or the character
alone for one print, and a regional indicator twice, then a REP of two fewer, or the prints alone
for two (`Stream.repShown`); and nothing when the terminal holds none. -/
def repOut (u : Vt) (k : Nat) : Bytes :=
  match u.last with
  | some ch =>
    (Stream.repRuns Vt.feed Vt.colCount Vt.cursorPos Vt.getModes { u with pstate := .ground }
          (some ch) k).flatMap
      fun m =>
      utf8s [textChar ch] ++
        if Ref.regional ch = true then
          (if 2 ≤ m then utf8s [textChar ch] else []) ++ if 3 ≤ m then csiNum (m - 2) 0x62 else []
        else if 2 ≤ m then csiNum (m - 1) 0x62 else []
  | none => []

/-- What clients see of the byte `b` that ends REP, `CSI Ps b` with no marker and no
intermediate, from `u`, the terminal before it, when the terminal acts on it: its prints, at most
a screenful (`Vt.repeatAtMost`), as `repOut` writes them, so that each client draws what the
terminal draws whatever character it holds itself, and no REP a client is shown wraps, wherever
its own REP would stop; `none` for any other byte. -/
def repRelease (u : Vt) (b : UInt8) : Option Bytes :=
  match (u.resume b).pstate with
  | .csi s =>
    if fold b == 0x62 && s.inter == 0 && !s.close.ignore && s.close.takes 0x62 then
      some (repOut u (min (s.close.arg 0 1) (u.cols * u.rows)))
    else none
  | _ => none

/-- One scanner step from `u`, the terminal before byte `b`, to `v`, the terminal after it: a REP
the terminal acts on within a control sequence the scanner holds or follows past `csiCap` is
released as `repRelease` writes it, and any other byte as `Scan.step` releases it. -/
private def Scan.advance (s : Scan) (u v : Vt) (b : UInt8) : ScanStep :=
  match s.resumed b, repRelease u b with
  | .csi _, some out | .csiLong, some out => { scan := .ground, visible := out }
  | _, _ => s.step u v b

/-- What clients are shown of what a scanner holds as the program's output ends: the bytes of a
sequence it holds (`Scan.held`), and nothing of a UTF-8 character it holds, which the terminal's
decoder holds too and draws nothing of, since no byte comes to cut it short. -/
def Scan.atEnd : Scan → Bytes
  | .lead _ => []
  | s => s.held

/-- Flush an incomplete prefix exactly once, as `Scan.atEnd` gives it, and reset the scanner. The
bytes have already reached `Vt`, so callers must only broadcast them. -/
def finish (s : Scan) : Bytes × Scan := (s.atEnd, .ground)

/-! ## A program that asks for someone

A program asks for its user as a terminal hears it: it rings the bell or posts a desktop
notification. The bell is BEL as a control: in ground, after ESC or within a control sequence,
where a terminal executes it, never the BEL that ends an OSC string, nor one within SOS. A
notification is OSC 9, `ESC ] 9 ; text`, as iTerm2 and Ghostty post it, unless its payload is
digits followed by `;`, a ConEmu sub-command such as `9;4;…` progress, or OSC 777,
`ESC ] 777 ; notify ; title ; body`, ended by BEL or ST. The mediator hears either as it scans the
byte that completes it (`Scan.hears`), beside the scanner, whose decisions it leaves as they were:
a notification still reaches every client unchanged, so the outer terminal can show its own. A
progress report, ConEmu's OSC `9;4` with a state from 0 to 4 (`progressOf`), is heard the same way,
as BEL or ST completes it, and reaches every client unchanged too, so a terminal such as Ghostty
still shows the program's progress.

A notification longer than `oscCap`, which the scanner holds whole (`Scan.oscHeld`), is heard as it
ends, as clients are shown it, with the text within its first `oscCap` bytes (`keptPayload`):
every buffer input fills has a cap, and this one bounds the text kept, never whether a
notification is heard. One the scanner withholds whole past `holdCap` is not heard, as clients are
not shown it. -/

/-- What one byte of the program's output tells of it asking for someone. -/
structure Heard where
  /-- The byte rang the bell, or posted a notification. -/
  asks : Bool := false
  /-- The text of the notification the byte posted: the OSC 9 text, or the OSC 777 title and
  body. -/
  notice : Option Bytes := none
  /-- The progress report the byte completed, ConEmu's OSC `9;4`: the state it sets, `none` when
  it removes the progress. -/
  progress : Option (Option Progress) := none
  deriving Repr, DecidableEq

/-- What an OSC payload tells: a notification asks, with its text, a progress report sets or
removes the progress, and any other payload tells nothing. -/
def heardOsc (payload : Bytes) : Heard :=
  { asks := (noticeOf payload).isSome, notice := noticeOf payload, progress := progressOf payload }

/-- What scanning `b` from `s` hears of the program asking for someone: a bell, a BEL the terminal
executes, outside every string, within a DCS, PM or APC string and after a string's ESC, or the
notification an OSC posts, as BEL or ST completes it, from the bytes within its first `oscCap`
when the scanner held it whole. -/
def Scan.hears (s : Scan) (b : UInt8) : Heard :=
  if b == 0x18 || b == 0x1A then {}
  else
    match s with
    | .ground | .lead _ | .esc | .escInter _ | .escDrop _ | .csi _ | .csiLong | .csiDrop _ |
      .dcsHead _ | .dcs .. | .apcIntro | .strPass .. => { asks := b == BEL }
    | .strDrop sos escSeen _ _ => { asks := b == BEL && (escSeen || !sos) }
    | .c1 inner => if 0x21 ≤ b && b ≤ 0x7F then inner.hears b else { asks := b == BEL }
    | .osc rev escSeen =>
      if escSeen then if fold b == BEL || fold b == STFinal then heardOsc (heldPayload rev) else {}
      else if b == BEL then heardOsc (heldPayload rev) else {}
    | .oscHeld _ rev _ escSeen =>
      if escSeen then if fold b == BEL || fold b == STFinal then heardOsc (keptPayload rev) else {}
      else if b == BEL then heardOsc (keptPayload rev) else {}
    | .oscPass _ | .oscDrop _ _ => {}

/-! ## A shell's marks

A shell marks its prompt and each command it runs with OSC 133, FinalTerm's semantic prompts, as
iTerm2, kitty, WezTerm, Ghostty, Windows Terminal and VS Code read them: `A` as a prompt starts,
`B` as the command's input starts, `C` as the command runs, its output following, and `D` as it
finished, each possibly followed by `;` parameters, and ended by BEL or ST. A `C` may give the
command line as kitty defines it, `cmdline_url=` and the line as UTF-8 %-escaped text, or
`cmdline=` and the line quoted as `printf %q` quotes it, and a `D` gives the command's exit
status as its first parameter, a decimal number. The mediator hears a mark as it scans the byte
that completes it (`Scan.mark`), beside the scanner, whose decisions it leaves as they were: a
mark still reaches every client unchanged. What a mark says is read as the terminal's spec reads
it (`markOf`).

A mark longer than `oscCap`, which the scanner holds whole (`Scan.oscHeld`), is heard as it ends,
from the bytes within its first `oscCap` (`keptPayload`): the cap bounds the command line kept,
never whether a mark is heard, and a command line it cuts is not whole. One the scanner withholds
whole past `holdCap` is not heard. A value that stops decoding gives the bytes read before it, not
whole either, so a command line tells less than the shell said, never something else. -/

/-- The mark scanning `b` from `s` completes: the mark an OSC string is, as BEL or ST completes
it, from the bytes within its first `oscCap` when the scanner held it whole, which are then not the
whole payload. -/
def Scan.mark (s : Scan) (b : UInt8) : Option Mark :=
  if b == 0x18 || b == 0x1A then none
  else
    match s with
    | .osc rev escSeen =>
      if escSeen then
        if fold b == BEL || fold b == STFinal then markOf (heldPayload rev) true else none
      else if b == BEL then markOf (heldPayload rev) true else none
    | .oscHeld _ rev _ escSeen =>
      if escSeen then
        if fold b == BEL || fold b == STFinal then markOf (keptPayload rev) false else none
      else if b == BEL then markOf (keptPayload rev) false else none
    | .c1 inner => if 0x21 ≤ b && b ≤ 0x7F then inner.mark b else none
    | _ => none

/-! ## Clipboard writes

A program sets a clipboard with OSC 52, `ESC ] 52 ; selections ; data`, ended by BEL or ST
(`clipSets`). The mediator hears the write as it scans the byte that completes it (`Scan.clip`),
beside the scanner, whose decisions it leaves as they were, and reads it past its format effectors
(`clipOf`). A write the scanner held whole is heard with its selections and data; one that
streamed past `holdCap` is heard as a write too long to hold, `none`, when the first `oscCap - 2`
bytes of its payload, which the terminal's collector still holds (`passedClip`), begin a set,
whether or not a `;` follows them. One cancelled or abandoned is not heard. -/

/-- The clipboard write an OSC too long to hold asks for, from `u`, the terminal before its end:
none, a write too long to hold, when the first `oscCap - 2` bytes its collector holds begin a set
(`clipBegins`), and nothing otherwise. -/
def passedClip (u : Vt) : Option (Option Clip) :=
  match u.pstate with
  | .osc acc _ => if clipBegins (acc.toList.take (oscCap - 2)) then some none else none
  | _ => none

/-- The clipboard write scanning `b` from `s` completes, from `u`, the terminal before it: an OSC's,
as BEL or ST completes it, read from the bytes the scanner holds (`clipOf`), and one that streamed
past `holdCap` as `passedClip` reads it. -/
def Scan.clip (s : Scan) (u : Vt) (b : UInt8) : Option (Option Clip) :=
  if b == 0x18 || b == 0x1A then none
  else
    match s with
    | .osc rev escSeen =>
      if escSeen then
        if fold b == BEL || fold b == STFinal then clipOf (heldPayload rev) (rev.length + 1)
        else none
      else if b == BEL then clipOf (heldPayload rev) (rev.length + 1) else none
    | .oscHeld _ rev count escSeen =>
      if escSeen then
        if fold b == BEL || fold b == STFinal then clipOf (heldPayload rev) (count + 1) else none
      else if b == BEL then clipOf (heldPayload rev) (count + 1) else none
    | .oscPass escSeen =>
      if escSeen then if fold b == BEL || fold b == STFinal then passedClip u else none
      else if b == BEL then passedClip u else none
    | .c1 inner => if 0x21 ≤ b && b ≤ 0x7F then inner.clip (u.resume b) b else none
    | _ => none

/-! ## Lines that enter the history

A step of the emulator adds rows to the history exactly when it pushes them into the scrollback
ring, which then holds more rows, or, full, has moved its oldest one: what the mediator reads of
each byte. An erase of the history, `CSI 3 J`, empties the ring, which adds nothing. -/

/-- Whether a step from `before` to `after` added rows to the history: the scrollback ring holds
more rows, or as many and its oldest moved. -/
def addedLines (before after : Vt) : Bool :=
  before.sb.data.size < after.sb.data.size ||
    (before.sb.data.size == after.sb.data.size && before.sb.start != after.sb.start)

-- No `deriving Repr`: it would need `Repr Vt`, which the seal withholds because it would
-- publicly read every private field of `VtRec`. Nothing used the instance.

/-- Feed child output byte-by-byte. Per-step output is prepended with a bounded
left append (normally a singleton), so megabyte passthrough remains linear. -/
def feed (v : Vt) (scan : Scan) : Bytes → Result Vt
  | [] => { vt := v, scan, visible := [], replies := [] }
  | b :: bs =>
      let v' := v.step b
      let out := scan.advance v v' b
      let heard := scan.hears b
      let rest := feed v' out.scan bs
      { vt := rest.vt, scan := rest.scan, visible := out.visible ++ rest.visible,
        replies := out.replies ++ rest.replies, asks := heard.asks || rest.asks,
        notice := rest.notice.or heard.notice, marks := (scan.mark b).toList ++ rest.marks,
        progress := rest.progress.or heard.progress, lines := addedLines v v' || rest.lines,
        clips := (scan.clip v b).toList ++ rest.clips }

/-! ## Feeding in place

`feed` reads the terminal before a byte after stepping it, and builds its result as its recursion
unwinds, so each step copies what it changes of a terminal still held, a history's arrays among
them for every row it pushes, and every state stays alive until the chunk ends. `feedLinear`, which
compiled code runs in its place (`feed_eq_feedLinear`), reads what it needs of the terminal before
each step and gathers its result as it goes: each byte's step consumes the terminal, which a
terminal only the caller holds then updates in place. -/

/-- Whether the scanner's step for `b` from `s` below a held C1 byte reads the terminal after the
byte: at a final byte that ends a control sequence the terminal owns, which `csiEnd` answers from
the terminal the byte leaves. -/
private def Scan.lowReads (s : Scan) (b : UInt8) : Bool :=
  match s with
  | .csi rev => Stream.csiOwned (rev.reverse.drop 2) b
  | _ => false

/-- Whether the scanner's step for `b` from `s` reads the terminal after the byte (`Scan.lowReads`),
`b` as the step meets it, folded within a sequence. -/
private def Scan.readsAfter (s : Scan) (b : UInt8) : Bool :=
  match s with
  | .c1 inner => inner.lowReads b
  | s => s.lowReads (fold b)

/-- A low step that does not read the terminal after its byte is the same whatever that terminal. -/
private theorem Scan.stepLow_after (s : Scan) (u v w : Vt) (b : UInt8) (h : s.lowReads b = false) :
    s.stepLow u v b = s.stepLow u w b := by
  cases s
  case csi rev =>
    simp only [Scan.lowReads] at h
    simp only [Scan.stepLow, csiEnd, h, Bool.false_eq_true, ↓reduceIte]
  all_goals rfl

/-- A step that does not read the terminal after its byte (`Scan.readsAfter`) is the same whatever
that terminal. -/
private theorem Scan.advance_after (s : Scan) (u v w : Vt) (b : UInt8)
    (h : s.readsAfter b = false) : s.advance u v b = s.advance u w b := by
  have hstep : s.step u v b = s.step u w b := by
    cases s
    case c1 inner =>
      simp only [Scan.readsAfter] at h
      simp only [Scan.step, Scan.stepLow_after inner u v w b h]
    case csi rev =>
      simp only [Scan.readsAfter] at h
      simp only [Scan.step, Scan.folds, ↓reduceIte, Scan.stepLow_after (.csi rev) u v w (fold b) h]
    all_goals rfl
  simp only [Scan.advance, hstep]

/-- What `feedOnto` has gathered of the bytes it fed, each list newest first: the bytes released,
the replies, the marks and the clipboard writes, whether they asked for someone, their last
notification and progress report, and whether they added lines to the history. -/
private structure Gathered where
  /-- The bytes released, newest first. -/
  visible : Bytes := []
  /-- The replies, newest first. -/
  replies : Bytes := []
  /-- Whether a byte asked for someone. -/
  asks : Bool := false
  /-- The last notification. -/
  notice : Option Bytes := none
  /-- The marks, newest first. -/
  marks : List Mark := []
  /-- The last progress report. -/
  progress : Option (Option Progress) := none
  /-- Whether a byte added lines to the history. -/
  lines : Bool := false
  /-- The clipboard writes, newest first. -/
  clips : List (Option Clip) := []

/-- `g` and then one byte's: what its scanner step `out` released and replied, what it heard, its
mark and clipboard write, and whether it added lines. -/
private def Gathered.add (g : Gathered) (out : ScanStep) (heard : Heard) (mark : Option Mark)
    (clip : Option (Option Clip)) (lines : Bool) : Gathered :=
  { visible := out.visible.reverseAux g.visible, replies := out.replies.reverseAux g.replies,
    asks := g.asks || heard.asks, notice := heard.notice.or g.notice,
    marks := mark.toList.reverseAux g.marks, progress := heard.progress.or g.progress,
    lines := g.lines || lines, clips := clip.toList.reverseAux g.clips }

/-- Whether a step to `after` from a terminal whose history held `size` rows, its oldest at
`start`, added rows to the history, as `addedLines` reads it. -/
private def addedSince (size start : Nat) (after : Vt) : Bool :=
  size < after.sb.data.size || (size == after.sb.data.size && start != after.sb.start)

/-- How many of the first bytes of `bs` are a run of plain text that the terminal takes at once
(`Vt.plainRun`), the scanner between sequences, where it releases each as it is. -/
private def Scan.plainRun (s : Scan) (v : Vt) (bs : Bytes) : Nat :=
  match s with
  | .ground => v.plainRun bs
  | _ => 0

/-- `feed` from `v` and `scan`, after the bytes `g` gathered, in one pass: what the scanner, the
mediator and the history's count read of the terminal before a byte is read before its step, which
then consumes the terminal, but at the end of a control sequence the terminal owns
(`Scan.readsAfter`), whose answer reads the terminal after it too. A run of plain text is laid at
once (`Scan.plainRun`). -/
private def feedOnto (v : Vt) (scan : Scan) (g : Gathered) : Bytes → Result Vt
  | [] =>
    { vt := v, scan, visible := g.visible.reverse, replies := g.replies.reverse, asks := g.asks,
      notice := g.notice, marks := g.marks.reverse, progress := g.progress, lines := g.lines,
      clips := g.clips.reverse }
  | b :: bs =>
    let k := scan.plainRun v (b :: bs)
    if _ : k ≠ 0 then
      feedOnto (v.layPlain (b :: bs) k) scan
        { g with visible := ((b :: bs).take k).reverseAux g.visible } ((b :: bs).drop k)
    else
      let heard := scan.hears b
      let mark := scan.mark b
      let clip := scan.clip v b
      let size := v.sb.data.size
      let start := v.sb.start
      if scan.readsAfter b then
        let v' := v.step b
        let out := scan.advance v v' b
        feedOnto v' out.scan (g.add out heard mark clip (addedSince size start v')) bs
      else
        let out := scan.advance v v b
        let v' := v.step b
        feedOnto v' out.scan (g.add out heard mark clip (addedSince size start v')) bs
termination_by bs => bs.length
decreasing_by
  · simp only [List.length_drop, List.length_cons]; omega
  · simp
  · simp

/-- A printable ASCII byte in ground is released as it is, and tells nothing else, where its step
leaves the history as it was. -/
private theorem feed_plain (v : Vt) (b : UInt8) (bs : List UInt8) (hb : plain b = true)
    (hsb : (v.step b).sb = v.sb) :
    feed v .ground (b :: bs) =
      { feed (v.step b) .ground bs with visible := b :: (feed (v.step b) .ground bs).visible } := by
  have hn : 0x20 ≤ b.toNat ∧ b.toNat < 0x7F := by
    simpa [plain, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] using hb
  have ne (c : UInt8) (hc : c.toNat < 0x20) : (b == c) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← UInt8.toNat_inj]; omega
  have hlow : b < 0x80 := by
    rw [UInt8.lt_iff_toNat_lt]; exact Nat.lt_trans hn.2 (by decide)
  have hadvance : Scan.advance .ground v (v.step b) b = { scan := .ground, visible := [b] } := by
    show Scan.step .ground v (v.step b) b = _
    unfold Scan.step
    rw [ite_eq_right (by simp [ne 0x18 (by decide), ne 0x1A (by decide)])]
    show groundStep _ b = _
    unfold groundStep
    unfold plain at hb
    rw [ite_eq_right (by simp [ne ESC (by decide)]), ite_eq_left hlow, ite_eq_left hb]
  have hlines : addedLines v (v.step b) = false := by simp [addedLines, hsb]
  have hhears : Scan.hears .ground b = {} := by
    unfold Scan.hears
    rw [ite_eq_right (by simp [ne 0x18 (by decide), ne 0x1A (by decide)])]
    simp [ne BEL (by decide)]
  have hmark : Scan.mark .ground b = none := by
    unfold Scan.mark; split <;> rfl
  have hclip : Scan.clip .ground v b = none := by
    unfold Scan.clip; split <;> rfl
  simp [feed, hadvance, hlines, hhears, hmark, hclip]

/-- The bytes a run counts are laid at once and released as they are. -/
private theorem feed_run (k : Nat) :
    ∀ (v : Vt) (bs : List UInt8),
      v.RunsPlain →
        k + 1 ≤ v.line.plainRun v.cursor.x (v.cols - 1 - v.cursor.x) bs →
        feed v .ground bs =
          { feed (v.layPlain bs (k + 1)) .ground (bs.drop (k + 1)) with
            visible :=
              bs.take (k + 1) ++ (feed (v.layPlain bs (k + 1)) .ground (bs.drop (k + 1))).visible
            } := by
  induction k with
  | zero =>
    intro v bs h hk
    obtain ⟨b, rest, rfl, hb, hstep, -, -⟩ := h.step hk
    rw [feed_plain v b rest hb
        (by
          rw [hstep]; rfl),
      hstep]
    rfl
  | succ k ih =>
    intro v bs h hk
    obtain ⟨b, rest, rfl, hb, hstep, htail, hrest⟩ := h.step hk
    rw [feed_plain v b rest hb
        (by
          rw [hstep]; rfl),
      ih _ _ htail hrest, hstep, v.layPlain_succ]
    rfl

/-- `feedOnto` after the bytes `g` gathered is `feed`, with what `g` gathered before. -/
private theorem feedOnto_eq (v : Vt) (scan : Scan) (g : Gathered) (bs : Bytes) :
    feedOnto v scan g bs =
      { feed v scan bs with
        visible := g.visible.reverse ++ (feed v scan bs).visible,
        replies := g.replies.reverse ++ (feed v scan bs).replies,
        asks := g.asks || (feed v scan bs).asks, notice := (feed v scan bs).notice.or g.notice,
        marks := g.marks.reverse ++ (feed v scan bs).marks,
        progress := (feed v scan bs).progress.or g.progress,
        lines := g.lines || (feed v scan bs).lines,
        clips := g.clips.reverse ++ (feed v scan bs).clips } := by
  fun_induction feedOnto v scan g bs with
  | case1 v scan g => simp [feed]
  | case2 v scan g b bs k hk ih =>
    rw [ih]
    cases scan with
    | ground =>
      obtain ⟨hv, hrun⟩ := v.plainRun_spec (b :: bs) hk
      have :=
        feed_run (k - 1) v (b :: bs) hv
          (by
            rw [← hrun]; show k - 1 + 1 ≤ k; omega)
      rw [show k - 1 + 1 = k by omega] at this
      rw [this]
      simp [List.reverseAux_eq]
    | _ => exact absurd rfl hk
  | case3 v scan g b bs k hk heard mark clip size start hr v' out
    ih =>
    rw [ih]
    simp [feed, Gathered.add, addedSince, addedLines, List.reverseAux_eq, Bool.or_assoc,
      Option.or_assoc, heard, mark, clip, size, start, v', out]
  | case4 v scan g b bs k hk heard mark clip size start hr out v'
    ih =>
    rw [ih]
    have hout : out = scan.advance v (v.step b) b :=
      Scan.advance_after scan v v (v.step b) b (by simpa using hr)
    simp [feed, Gathered.add, addedSince, addedLines, List.reverseAux_eq, Bool.or_assoc,
      Option.or_assoc, heard, mark, clip, size, start, v', hout]

/-- `feed` in one pass that consumes the terminal at each step (`feedOnto`), so that a terminal only
the caller holds is updated in place and a chunk's states do not outlive their bytes, and that lays
a run of plain text at once. -/
def feedLinear (v : Vt) (scan : Scan) (bytes : Bytes) : Result Vt := feedOnto v scan {} bytes

/-- `feed` and `feedLinear` are the same function, so compiled code runs the latter. Global, so
callers in other modules run it too; a `@[csimp]` theorem must then be public. -/
@[csimp]
theorem feed_eq_feedLinear : @feed = @feedLinear := by
  funext v scan bytes
  simp [feedLinear, feedOnto_eq]

end Terminal.Mediation
