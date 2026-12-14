module

public import Terminal.CoreCode.Vt
import Terminal.CoreCode.Render
-- `Vt`'s fields are `private` (the seal). Mediation
-- is a toolkit module and reads cursor/mode state to answer owned queries,
-- so it is a friend by construction, not an escape hatch.
import all Terminal.CoreCode.Vt

public section

/-! # Terminal.Mediation — terminal mediation

`Vt` remains the screen model. This module adds the other half of owning a
PTY: recognizing the small documented query profile, replying to the child,
and withholding only those owned requests from presentation clients.
Everything else is emitted byte-for-byte. Beside the scanner, it hears what
the output tells of its program: a bell or a notification, and a shell's
marks. Title updates are `Terminal.Title`.

Potential CSI/OSC/DCS requests are bounded. Once a sequence is known to be
unowned, passthrough states emit each subsequent byte immediately, so kitty
APC and sixel DCS payloads take constant scanner memory and linear time.
-/

namespace Terminal.Mediation

open Terminal.Vt Terminal.Render

/-- The bell byte, which also terminates OSC. -/
abbrev BEL : UInt8 := 0x07

/-- The final byte of the string terminator `ESC \`. -/
abbrev STFinal : UInt8 := 0x5C

/-! ## Exact profile replies -/

/-- Primary device attributes reply: a VT100 with advanced video. -/
def da1Reply : Bytes := [ESC, 0x5B, 0x3F, 0x31, 0x3B, 0x32, 0x63]

/-- Secondary device attributes reply: `CSI > 0 ; 0 ; 0 c`. -/
def da2Reply : Bytes := [ESC, 0x5B, 0x3E, 0x30, 0x3B, 0x30, 0x3B, 0x30, 0x63]

/-- Device status reply: the terminal is OK (`CSI 0 n`, or `CSI ? 0 n` when private). -/
private def statusReply (private_ : Bool) : Bytes :=
  [ESC, 0x5B] ++ (if private_ then [0x3F] else []) ++ [0x30, 0x6E]

/-- The 1-based row a cursor position report gives, relative to the region under DECOM. Origin
mode and the region's top are read through the terminal's public surface. -/
private def cprRow (v : Vt) : Nat :=
  if v.getModes.origin then if v.cursor.y < (stick v).top then 1 else v.cursor.y - (stick v).top + 1
  else v.cursor.y + 1

/-- Cursor position report `CSI row ; column R`, with `?` when private. -/
private def cprReply (v : Vt) (private_ : Bool) : Bytes :=
  [ESC, 0x5B] ++ (if private_ then [0x3F] else []) ++ digits (cprRow v) ++ [0x3B] ++
    digits (v.cursor.x + 1) ++
    [0x52]

/-- The version `linger --version`, `TERM_PROGRAM_VERSION` and XTVERSION report. -/
def versionNumber : String := "0.1.0"

/-- XTVERSION reply: `DCS > | linger 0.1.0 ST`; `Terminal.Tests.Mediation` ties these
bytes to
`versionNumber`. -/
def versionReply : Bytes :=
  [ESC, 0x50, 0x3E, 0x7C, 0x6C, 0x69, 0x6E, 0x67, 0x65, 0x72, 0x20, 0x30, 0x2E, 0x31, 0x2E, 0x30,
    ESC, STFinal]

/-- Text-area size reply for `CSI 18 t`: `CSI 8 ; rows ; cols t`. -/
private def textAreaReply (v : Vt) : Bytes :=
  [ESC, 0x5B, 0x38, 0x3B] ++ digits v.rows ++ [0x3B] ++ digits v.cols ++ [0x74]

/-- Fixed virtual palette reply for OSC 10/11/12. `selector` is the final
ASCII digit and `hex` is `f` for white or `0` for black. -/
private def paletteReply (selector hex : UInt8) : Bytes :=
  [ESC, 0x5D, 0x31, selector, 0x3B, 0x72, 0x67, 0x62, 0x3A] ++ List.replicate 4 hex ++ [0x2F] ++
    List.replicate 4 hex ++
    [0x2F] ++
    List.replicate 4 hex ++
    [ESC, STFinal]

/-- The legal XTGETTCAP payload alphabet: hex digits and the `;` that
separates capability names. Everything a well-formed request carries. -/
private def capByte (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x46) || (0x61 ≤ b && b ≤ 0x66) || b == 0x3B

/-- XTGETTCAP is answered negatively for every capability, echoing the
requested name so the child knows *which* is unsupported. The echo is
**filtered to the legal alphabet**, because the reply is written into the
child's own input (`Session.step .ptyOut → .writePty`), and a request is
child-controlled output — a `cat` of a hostile file, an ssh stream, a log
tail. A raw payload could carry a CR and a shell command; on a cooked-mode
tty the CR commits a line, so echoing it verbatim would let untrusted output
run a command (terminal-reply injection). A conforming request is hex, so the
filter is the identity on it; a malformed one loses exactly the bytes that
could terminate a line. `feed_replies_noNl` states the guarantee this
buys: no reply linger ever writes to the child contains a line terminator. -/
def xtgetcapReply (payload : Bytes) : Bytes :=
  [ESC, 0x50, 0x30, 0x2B, 0x72] ++ payload.filter capByte ++ [ESC, STFinal]

/-- DECRQSS reply: every setting request is answered as invalid. -/
def decrqssReply : Bytes := [ESC, 0x50, 0x30, 0x24, 0x72, ESC, STFinal]

/-- A complete request's classification: passed through, or owned with its reply. -/
inductive Decision where
  /-- Outside the profile: clients receive the sequence unchanged. -/
  | unowned
  /-- In the profile: the sequence is withheld from clients and `reply` goes to the child. -/
  | owned (reply : Bytes)
  deriving Repr, DecidableEq

/-- Exact CSI rows from the normative profile. No prefix or parameter
normalization is intentional: every unlisted spelling is passthrough. The title reports
`CSI 20 t` and `CSI 21 t` are owned with no reply: a client's terminal would answer with the
title it shows, which the program would read as typed. -/
def classifyCsi (v : Vt) (seq : Bytes) : Decision :=
  if seq == [ESC, 0x5B, 0x63] || seq == [ESC, 0x5B, 0x30, 0x63] then .owned da1Reply
  else
    if seq == [ESC, 0x5B, 0x3E, 0x63] || seq == [ESC, 0x5B, 0x3E, 0x30, 0x63] then .owned da2Reply
    else
      if seq == [ESC, 0x5B, 0x35, 0x6E] then .owned (statusReply false)
      else
        if seq == [ESC, 0x5B, 0x3F, 0x35, 0x6E] then .owned (statusReply true)
        else
          if seq == [ESC, 0x5B, 0x36, 0x6E] then .owned (cprReply v false)
          else
            if seq == [ESC, 0x5B, 0x3F, 0x36, 0x6E] then .owned (cprReply v true)
            else
              if seq == [ESC, 0x5B, 0x3E, 0x71] || seq == [ESC, 0x5B, 0x3E, 0x30, 0x71] then
                .owned versionReply
              else
                if seq == [ESC, 0x5B, 0x31, 0x38, 0x74] then .owned (textAreaReply v)
                else
                  if
                      seq == [ESC, 0x5B, 0x3F, 0x75] || seq == [ESC, 0x5B, 0x32, 0x30, 0x74] ||
                        seq == [ESC, 0x5B, 0x32, 0x31, 0x74] then
                    .owned []
                  else .unowned

/-- Whether bytes end a request: BEL, or ST. -/
private def terminated (rest : Bytes) : Bool := rest == [BEL] || rest == [ESC, STFinal]

/-- A selection, any bytes but `;`, then `; ?` and the terminator: what follows `52 ;` in a
clipboard query. -/
private def selectionQuery : Bytes → Bool
  | [] => false
  | b :: rest =>
    if b == 0x3B then rest.head? == some 0x3F && terminated rest.tail else selectionQuery rest

/-- Decimal digits, then `; ?` and the terminator. -/
private def digitsQuery : Bytes → Bool
  | [] => false
  | b :: rest =>
    if b == 0x3B then rest.head? == some 0x3F && terminated rest.tail
    else 0x30 ≤ b && b ≤ 0x39 && digitsQuery rest

/-- A decimal colour index, then `; ?` and the terminator: what follows `4 ;` or `5 ;` in a
colour query. -/
private def indexQuery : Bytes → Bool
  | [] => false
  | b :: rest => 0x30 ≤ b && b ≤ 0x39 && digitsQuery rest

/-- The OSC queries no terminal answers to the program, by what follows their `ESC ]`: a
client's terminal would answer them from what it keeps for its user, and linger's terminal keeps
none of it. A clipboard query, `52 ; <selection> ; ?`, a palette or special colour query,
`4 ; <index> ; ?` or `5 ; <index> ; ?`, and a query of a dynamic colour past the three linger
answers, `13 ; ?` to `19 ; ?`, each ended by BEL or ST: one query per request, as xterm documents
it. -/
private def unansweredOsc : Bytes → Bool
  | 0x35 :: 0x32 :: 0x3B :: rest => selectionQuery rest
  | 0x34 :: 0x3B :: rest => indexQuery rest
  | 0x35 :: 0x3B :: rest => indexQuery rest
  | 0x31 :: d :: 0x3B :: 0x3F :: rest => 0x33 ≤ d && d ≤ 0x39 && terminated rest
  | _ => false

/-- Whether a complete request is an OSC query no terminal answers (`unansweredOsc`). -/
private def unanswered : Bytes → Bool
  | 0x1B :: 0x5D :: rest => unansweredOsc rest
  | _ => false

/-- Exact fixed-palette OSC rows, and the queries no terminal answers (`unansweredOsc`), owned
with no reply: a program's query is answered by linger's terminal or by nobody, never by a
client's, whose answer the program would read as typed input. Both BEL and ST terminate
requests; replies always use ST. A clipboard write and every other OSC pass through, as does a
request longer than `oscCap`, which the scanner releases before it ends. -/
private def classifyOsc (seq : Bytes) : Decision :=
  if
      seq == [ESC, 0x5D, 0x31, 0x30, 0x3B, 0x3F, BEL] ||
        seq == [ESC, 0x5D, 0x31, 0x30, 0x3B, 0x3F, ESC, STFinal] then
    .owned (paletteReply 0x30 0x66)
  else
    if
        seq == [ESC, 0x5D, 0x31, 0x31, 0x3B, 0x3F, BEL] ||
          seq == [ESC, 0x5D, 0x31, 0x31, 0x3B, 0x3F, ESC, STFinal] then
      .owned (paletteReply 0x31 0x30)
    else
      if
          seq == [ESC, 0x5D, 0x31, 0x32, 0x3B, 0x3F, BEL] ||
            seq == [ESC, 0x5D, 0x31, 0x32, 0x3B, 0x3F, ESC, STFinal] then
        .owned (paletteReply 0x32 0x66)
      else if unanswered seq then .owned [] else .unowned

/-! ## Bounded scanner -/

/-- One scanner step: the next state, bytes released to clients and replies to the child. -/
structure ScanStep where
  /-- The scanner's next state. -/
  scan : Scan
  /-- Bytes released to presentation clients. -/
  visible : Bytes := []
  /-- Bytes to write to the child. -/
  replies : Bytes := []
  deriving Repr, DecidableEq

/-- Complete one buffered candidate: owned requests disappear from visible
output and produce their one prescribed reply stream; unowned candidates are
released unchanged. -/
private def complete (decision : Decision) (seq : Bytes) : ScanStep :=
  match decision with
  | .unowned => { scan := .ground, visible := seq }
  | .owned reply => { scan := .ground, replies := reply }

/-- CAN or SUB from `s`: back in ground, clients are shown what the scanner held, then CAN, which
cancels the sequence a client is in, then, for SUB, `␦` (U+2426) as UTF-8, which the terminal
draws for it, then the bell a string owed (`Scan.owed`). -/
private def Scan.cancel (s : Scan) (b : UInt8) : ScanStep :=
  { scan := .ground,
    visible := s.held ++ [0x18] ++ (if b == 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed }

/-- After ESC, the byte after it, folded, neither CAN nor SUB nor from 0x80: a CSI, OSC or DCS
that may be owned is held; a control or DEL is released at once, the ESC still held, as the
terminal executes the control with the ESC pending; any other escape is released. -/
private def escStep (b : UInt8) : ScanStep :=
  if b == 0x5B then { scan := .csi [0x5B, ESC] }
  else
    if b == 0x5D then { scan := .osc [0x5D, ESC] false }
    else
      if b == 0x50 then { scan := .dcsIntro }
      else
        if b == 0x58 || b == 0x5E || b == 0x5F then
          { scan := .strPass (b == 0x58) false false, visible := [ESC, b] }
        else
          if b == ESC then { scan := .esc, visible := [ESC] }
          else
            if b < 0x20 || b == 0x7F then { scan := .esc, visible := [b] }
            else
              if b ≤ 0x2F then { scan := .inter, visible := [ESC, b] }
              else { scan := .ground, visible := [ESC, b] }

/-- One scanner step for a byte the state reads as it came, or folded within a sequence, neither
CAN nor SUB, nor from 0x80 within a sequence. A string's ESC is held: `\\` releases it as ST,
and BEL as ST too after an OSC's; a control after it reaches clients at once, after a CAN when
clients are in the string, as the terminal executes it with the string pending; and any other
byte abandons the string, which clients see cancelled before the escape that byte begins. A BEL
within a held DCS reaches clients at once, one within a passed DCS, PM or APC once the string
ends, and one within SOS, which is data, none. -/
private def Scan.stepLow (s : Scan) (v : Vt) (b : UInt8) : ScanStep :=
  match s with
  | .ground => if b == ESC then { scan := .esc } else { scan := .ground, visible := [b] }
  | .esc => escStep b
  | .inter =>
    if b == ESC then { scan := .esc }
    else
      if 0x30 ≤ b && b ≤ 0x7E then { scan := .ground, visible := [b] }
      else { scan := .inter, visible := [b] }
  | .csi rev =>
    if b == ESC then { scan := .esc, visible := rev.reverse }
    else
      if 0x40 ≤ b && b ≤ 0x7E then
        let seq := (b :: rev).reverse
        complete (classifyCsi v seq) seq
      else
        if rev.length < csiCap then { scan := .csi (b :: rev) }
        else { scan := .csiPass, visible := (b :: rev).reverse }
  | .csiPass =>
    if b == ESC then { scan := .esc }
    else
      if 0x40 ≤ b && b ≤ 0x7E then { scan := .ground, visible := [b] }
      else { scan := .csiPass, visible := [b] }
  | .osc rev escSeen =>
    if escSeen then
      if b == STFinal || b == BEL then
        let seq := rev.reverse ++ [STFinal]
        complete (classifyOsc seq) seq
      else
        if b == ESC || b == 0x7F then { scan := s }
        else
          if b < 0x20 then { scan := s, visible := [b] }
          else
            let e := escStep b
            { e with visible := rev.reverse.dropLast ++ [0x18] ++ e.visible }
    else
      if b == BEL then
        let seq := (b :: rev).reverse
        complete (classifyOsc seq) seq
      else
        if b == ESC then
          if rev.length < oscCap then { scan := .osc (b :: rev) true }
          else { scan := .oscPass true, visible := rev.reverse }
        else
          if rev.length < oscCap then { scan := .osc (b :: rev) false }
          else { scan := .oscPass false, visible := (b :: rev).reverse }
  | .oscPass escSeen =>
    if escSeen then
      if b == STFinal || b == BEL then { scan := .ground, visible := [ESC, STFinal] }
      else
        if b == ESC || b == 0x7F then { scan := s }
        else
          if b < 0x20 then { scan := s, visible := [0x18, b] }
          else
            let e := escStep b
            { e with visible := 0x18 :: e.visible }
    else
      if b == BEL then { scan := .ground, visible := [b] }
      else
        if b == ESC then { scan := .oscPass true } else { scan := .oscPass false, visible := [b] }
  | .dcsIntro =>
    if b == 0x2B || b == 0x24 then { scan := .dcsKind b }
    else
      if b == ESC then { scan := .strPass false true false, visible := [ESC, 0x50] }
      else
        if b == BEL then { scan := s, visible := [b] }
        else { scan := .strPass false false false, visible := [ESC, 0x50, b] }
  | .dcsKind kind =>
    if b == 0x71 then { scan := .dcs kind [] false }
    else
      if b == ESC then { scan := .strPass false true false, visible := [ESC, 0x50, kind] }
      else
        if b == BEL then { scan := s, visible := [b] }
        else { scan := .strPass false false false, visible := [ESC, 0x50, kind, b] }
  | .dcs kind payloadRev escSeen =>
    if escSeen then
      if b == STFinal then
        let payload := payloadRev.reverse
        let seq := s.held ++ [b]
        if kind == 0x2B then complete (.owned (xtgetcapReply payload)) seq
        else if kind == 0x24 then complete (.owned decrqssReply) seq else complete .unowned seq
      else
        if b == ESC || b == 0x7F then { scan := s }
        else
          if b < 0x20 then { scan := s, visible := [b] }
          else
            let e := escStep b
            { e with visible := (Scan.dcs kind payloadRev false).held ++ [0x18] ++ e.visible }
    else
      if b == ESC then
        if payloadRev.length + 5 ≤ dcsCap then { scan := .dcs kind payloadRev true }
        else { scan := .strPass false true false, visible := s.held }
      else
        if b == BEL then { scan := s, visible := [b] }
        else
          if payloadRev.length + 5 ≤ dcsCap then { scan := .dcs kind (b :: payloadRev) false }
          else { scan := .strPass false false false, visible := s.held ++ [b] }
  | .strPass sos escSeen rang =>
    if escSeen then
      if b == STFinal then { scan := .ground, visible := [ESC, STFinal] ++ s.owed }
      else
        if b == BEL then { scan := .strPass sos true true }
        else
          if b == ESC || b == 0x7F then { scan := s }
          else
            if b < 0x20 then { scan := .strPass sos true false, visible := [0x18] ++ s.owed ++ [b] }
            else
              let e := escStep b
              { e with visible := [0x18] ++ s.owed ++ e.visible }
    else
      if b == ESC then { scan := .strPass sos true rang }
      else
        if b == BEL then { scan := .strPass sos false (rang || !sos) }
        else { scan := s, visible := [b] }
  | .c1 inner => { scan := inner }

/-- Whether the terminal folds the bytes from 0x80 that `s` meets (`fold`): after an ESC, alone,
with intermediate bytes or within a string, and within a control sequence. -/
private def Scan.folds : Scan → Bool
  | .esc | .inter | .csi _ | .csiPass => true
  | .osc _ escSeen | .oscPass escSeen | .dcs _ _ escSeen | .strPass _ escSeen _ => escSeen
  | _ => false

/-- One scanner step. `v` is the VT state after this byte, so a CPR samples the cursor at the
query's exact stream position. CAN and SUB cancel (`Scan.cancel`). Within a sequence a byte from
A0 to FE is read folded (`fold`) and released so, a C1 byte is held for the byte after it, and FF
drops the sequence, which clients see cancelled, as the terminal reads them; a held C1 byte
before a byte from 21 to 7F reaches no client, and before any other drops the sequence, which
clients see cancelled, the byte then read in ground. -/
private def Scan.step (s : Scan) (v : Vt) (b : UInt8) : ScanStep :=
  if b == 0x18 || b == 0x1A then s.cancel b
  else
    match s with
    | .c1 inner =>
      if 0x21 ≤ b && b ≤ 0x7F then inner.stepLow v b
      else
        let g := Scan.ground.stepLow v b
        { g with visible := inner.held ++ [0x18] ++ inner.owed ++ g.visible }
    | s =>
      if s.folds then
        if 0x80 ≤ fold b then
          if b < 0xA0 then { scan := .c1 s }
          else { scan := .ground, visible := s.held ++ [0x18] ++ s.owed }
        else s.stepLow v (fold b)
      else s.stepLow v b

/-- The state a held C1 byte leaves for `b`: the sequence it was in before a byte from 21 to 7F,
else ground; any other state as it is. -/
private def Scan.resumed (s : Scan) (b : UInt8) : Scan :=
  match s with
  | .c1 inner => if 0x21 ≤ b && b ≤ 0x7F then inner else .ground
  | s => s

/-- What clients see of the byte `b` that ends REP, `CSI Ps b` with no marker and no
intermediate, from `u`, the terminal before it, when the terminal acts on it: the character the
terminal repeats, as text (`textChar`), then a REP of one fewer, so that each client draws what the
terminal draws whatever character it holds itself, at most a screenful (`Vt.repeatAtMost`), and
nothing when the terminal holds none; `none` for any other byte. -/
def repRelease (u : Vt) (b : UInt8) : Option Bytes :=
  match (u.resume b).pstate with
  | .csi s =>
    if fold b == 0x62 && s.inter == 0 && !s.close.ignore && s.close.takes 0x62 then
      some
        (match u.last with
        | some ch =>
          let k := min (s.close.arg 0 1) (u.cols * u.rows)
          utf8s [textChar ch] ++ (if 2 ≤ k then csiNum (k - 1) 0x62 else [])
        | none => [])
    else none
  | _ => none

/-- One scanner step from `u`, the terminal before byte `b`, to `v`, the terminal after it: a REP
the terminal acts on is released as `repRelease` writes it, after the controls it held, which the
terminal executed, and any other byte as `Scan.step` releases it. -/
private def Scan.advance (s : Scan) (u v : Vt) (b : UInt8) : ScanStep :=
  match s.resumed b, repRelease u b with
  | .csi rev, some out =>
    { scan := .ground, visible := rev.reverse.filter (fun x => x < 0x20 && x != ESC) ++ out }
  | _, _ => s.step v b

/-- Flush an incomplete prefix exactly once and reset the scanner. The bytes
have already reached `Vt`, so callers must only broadcast them. -/
def finish (s : Scan) : Bytes × Scan := (s.held, .ground)

/-! ## A program that asks for someone

A program asks for its user as a terminal hears it: it rings the bell or posts a desktop
notification. The bell is BEL as a control: in ground, after ESC or within a control sequence,
where a terminal executes it, never the BEL that ends an OSC string, nor one within a DCS, SOS, PM
or APC string. A notification is OSC 9, `ESC ] 9 ; text`, as iTerm2 and Ghostty post it, unless
its payload is digits followed by `;`, a ConEmu sub-command such as `9;4;…` progress, or OSC 777,
`ESC ] 777 ; notify ; title ; body`, ended by BEL or ST. The mediator hears either as it scans the
byte that completes it (`Scan.hears`), beside the scanner, whose decisions it leaves as they were:
a notification still reaches every client unchanged, so the outer terminal can show its own. A
progress report, ConEmu's OSC `9;4` with a state from 0 to 4 (`progressOf`), is heard the same way,
as BEL or ST completes it, and reaches every client unchanged too, so a terminal such as Ghostty
still shows the program's progress.

A notification longer than `oscCap`, which the scanner releases unclassified, is heard as the
scanner releases it, with the text the scanner held: every buffer input fills has a cap, and this
one bounds the text kept, never whether a notification is heard. -/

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

/-- The payload of an OSC the scanner holds, from its reversed buffer: the bytes after `ESC ]`,
without an ESC that may begin its terminator. -/
def heldPayload (rev : Bytes) : Bytes := (rev.dropWhile (· == ESC)).reverse.drop 2

/-- What an OSC payload tells: a notification asks, with its text, a progress report sets or
removes the progress, and any other payload tells nothing. -/
def heardOsc (payload : Bytes) : Heard :=
  { asks := (noticeOf payload).isSome, notice := noticeOf payload, progress := progressOf payload }

/-- What scanning `b` from `s` hears of the program asking for someone: a bell, a BEL outside
every string, or the notification an OSC posts, as BEL or ST completes it, or, past `oscCap`, as
the scanner releases it unclassified. -/
def Scan.hears (s : Scan) (b : UInt8) : Heard :=
  if b == 0x18 || b == 0x1A then {}
  else
    match s with
    | .ground | .esc | .inter | .csi _ | .csiPass | .dcsIntro | .dcsKind _ | .dcs .. =>
      { asks := b == BEL }
    | .strPass sos escSeen _ => { asks := b == BEL && (escSeen || !sos) }
    | .c1 inner => if 0x21 ≤ b && b ≤ 0x7F then inner.hears b else { asks := b == BEL }
    | .osc rev escSeen =>
      if escSeen then if fold b == BEL || fold b == STFinal then heardOsc (heldPayload rev) else {}
      else
        if b == BEL then heardOsc (heldPayload rev)
        else
          if rev.length < oscCap then {}
          else heardOsc (heldPayload (if b == ESC then rev else b :: rev))
    | .oscPass _ => {}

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

A mark longer than `oscCap`, which the scanner releases unclassified, is heard as the scanner
releases it, from the bytes it held: the cap bounds the command line kept, never whether a mark
is heard, and a command line it cuts is not whole. A value that stops decoding gives the bytes
read before it, not whole either, so a command line tells less than the shell said, never
something else. -/

/-- The mark scanning `b` from `s` completes: the mark an OSC string is, as BEL or ST completes
it, or, past `oscCap`, as the scanner releases it unclassified, from the bytes it held, which are
then not the whole payload. -/
def Scan.mark (s : Scan) (b : UInt8) : Option Mark :=
  if b == 0x18 || b == 0x1A then none
  else
    match s with
    | .osc rev escSeen =>
      if escSeen then
        if fold b == BEL || fold b == STFinal then markOf (heldPayload rev) true else none
      else
        if b == BEL then markOf (heldPayload rev) true
        else
          if rev.length < oscCap then none
          else markOf (heldPayload (if b == ESC then rev else b :: rev)) false
    | .c1 inner => if 0x21 ≤ b && b ≤ 0x7F then inner.mark b else none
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
        progress := rest.progress.or heard.progress, lines := addedLines v v' || rest.lines }

end Terminal.Mediation
