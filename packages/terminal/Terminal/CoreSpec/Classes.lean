module

public import Terminal.CoreSpec

public section

/-! # What clients are shown of each token

A client is a terminal of its own, which draws what it is sent as its own parser reads it, and the
mediator shows it the program's output so that it draws what linger's terminal draws, which, within
linger's own bounds that no input does unbounded work, reads a sequence as Ghostty, kitty, VTE and
tmux agree on it, each that implements it, then, where they split, as `xterm-256color`, the entry
linger advertises, has it, then as the standard that defines it has it; where none of these picks,
the sequence is a variation point, named with linger's choice and the members on each side, xterm
cited as evidence that decides nothing alone. Each token has a verdict (`Token.verdict`): the
terminal answers it itself (`Token.owned`); it reaches clients as written when the terminal reads
it as the model of `Terminal.Vt.Ref` does (`Token.reads`), when it is ED 3, when no terminal draws
anything for it, or when it departs from the model for a reason a constructor of `Departure`
names; it is rewritten to what the terminal reads it as when a client would read the written
bytes otherwise, or when the scanner holds too little of it to show it as written; it is restated
as what the terminal reads it as from what it holds as the token comes when that depends on it
(`Verdict.restates`): XTRESTORE, which restores what XTSAVE saved in the terminal, and a mouse
encoding's reset; XTSAVE is withheld, read as the model reads it, so that a client keeps what it
saved itself until a RIS empties it; and it is withheld when none of these holds. What a repaint
leaves its receiver holding, and what the receiver then holds of what clients are shown, is
`Terminal.Vt.Restores`. Bodies are exposed: each definition here is its own specification. -/

namespace Terminal.Stream

/-- Why a token the model does not state as a client reads it reaches clients as written. -/
inductive Departure where
  /-- The alternate screens, `?47`, `?1047` and `?1049`, which a client may switch otherwise than
  the model does: kitty 0.51.1 homes the cursor and resets the pen as it shows the alternate
  screen, and tmux 3.8a keeps no alternate screen between switches. -/
  | screens
  /-- An attribute of the pen the model does not state: blinking, strike-through, the bright
  colours, the attributes' resets but underlining's and concealment's, an underline's style and
  its colour. -/
  | pen
  /-- A scroll, a tab stop or the soft reset: SU, SD, CBT, TBC and HTS, which the model does not
  state, and DECSTR, which also resets in a client what the terminal does not keep. -/
  | unmodelled
  /-- A character of no column but a format character and VS16, one of two columns, or insert
  mode. -/
  | text
  /-- Left and right margins, DECLRMM (`?69`) and DECSLRM, which the terminal does not keep:
  clients confine their writing to them. Without `?69h` the bytes of DECSLRM, `CSI Pl ; Pr s`, are
  SCOSC with parameters, which the terminal ignores, as Ghostty 1.4.0, kitty 0.51.1 and xterm 414
  do: a variation point, as VTE 0.84.3 and tmux 3.8a save the cursor there, which their next DECRC
  restores. -/
  | margins
  /-- A colour of the palette or a dynamic colour set or reset, which the terminal does not keep:
  a client draws in its own colours. -/
  | palette
  /-- A hyperlink, OSC 8, which the terminal does not keep. -/
  | hyperlink
  /-- An image, a sixel or ReGIS one, a kitty graphics command or an iTerm2 file, or a query of a
  client's cells' size or its graphics, which a client draws or answers live: linger keeps no
  image, and a program asks only a client's terminal what size its images take. -/
  | images
  /-- A reset of 132-column mode or smooth scrolling, `?3 l` and `?4 l`, which `xterm-256color`'s
  reset strings send: neither changes what a client draws unless it was set. -/
  | columns
  /-- A clipboard set, OSC 52, which the terminal does not keep: a client sets its own. -/
  | clipboard
  /-- The icon's name, OSC 1, which the terminal does not keep. -/
  | iconName
  deriving Repr, DecidableEq

/-- The model's sequences that restore the DEC private mode `n` from what XTSAVE saved, `sl`, as
the terminal restores it, written as the DECSET and DECRST every terminal reads alike, since no
client sees a program's XTSAVE: the mode's own slot set or reset, but the keypad's (66), which
`ESC =` or `ESC >` sets, which every terminal reads; the mouse protocol X10's mode (9) or 1000 to
1003 saved (`Vt.Ref.mouseTo`); the encoding 1005, 1006, 1015 or 1016 saved (`Vt.Ref.encodingTo`);
and nothing for any other mode, the alternate screens, 1048, 132 columns, smooth scrolling, the
left and right margins and a synchronized update among them, which the terminal does not restore,
as kitty 0.51.1 restores no alternate screen, where Ghostty 1.4.0, VTE 0.84.3 and xterm 414 restore
which screen was shown. -/
@[expose]
def restoreSeqs (sl : Vt.Slots) : Nat → List Vt.Ref.Seq
  | 1 => [.set .keys sl.appCursor]
  | 5 => [.set .reverse sl.reverseVideo]
  | 6 => [.set .origin sl.origin]
  | 7 => [.set .wrap sl.wrap]
  | 12 => [.set .blink sl.cursorBlink]
  | 25 => [.set .cursor sl.cursorVisible]
  | 66 => [.keypad sl.appKeypad]
  | 1004 => [.set .focus sl.focusEvents]
  | 2004 => [.set .paste sl.bracketedPaste]
  | 9 => Vt.Ref.mouseTo sl.x10
  | 1000 | 1001 | 1002 | 1003 => Vt.Ref.mouseTo sl.mouse
  | 1005 | 1006 | 1015 | 1016 => Vt.Ref.encodingTo sl.mouseEncoding
  | _ => []

/-- A token clients are shown as what the terminal reads it as from the modes it holds and what
XTSAVE saved as the token comes (`Restate.bytes`), since each client holds its own. -/
inductive Restate where
  /-- DECRST of mouse encodings, `encodings`, with what else it resets, `before`: the terminal
  resets an encoding only when it is the one selected, as xterm 414, tmux 3.8a and VTE 0.84.3 keep
  the one selected through the reset of another, where Ghostty 1.4.0 and kitty 0.51.1 reset
  whichever is selected. -/
  | resets (before : List UInt8) (encodings : List Vt.Encoding)
  /-- XTRESTORE (`CSI ? Pm r`) of the modes `ns`, which restores what XTSAVE saved in the
  terminal, where a client would restore what it saved itself. -/
  | restore (ns : List Nat)

/-- What clients are shown of a restated token, from the terminal's modes `m` and what XTSAVE saved
in it, `sl`, as the token comes: an encodings' reset as `before`, then every encoding's reset
(`Vt.Ref.encodingOff`) when the encoding selected is one of `encodings`, and nothing more when it
is not; and XTRESTORE as the sequences that restore each mode in turn (`restoreSeqs`). -/
@[expose]
def Restate.bytes (m : Vt.Modes) (sl : Vt.Slots) : Restate → List UInt8
  | .resets before es =>
    before ++ if m.mouseEncoding ∈ es then Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes else []
  | .restore ns => ns.flatMap fun n => (restoreSeqs sl n).flatMap Vt.Ref.Seq.bytes

/-- What the mediator does with a token. -/
inductive Verdict where
  /-- Clients are shown it as written: the terminal reads it as it reads the model's sequences
  `ss`, whose bytes may differ from it. -/
  | reads (ss : List Vt.Ref.Seq)
  /-- Clients are shown it as written: ED 3, which erases the history (`Vt.Ref.eraseSaved`) and
  leaves the screen, as Ghostty 1.4.0, VTE 0.84.3, tmux 3.8a and xterm 414 read it: a variation
  point, as kitty 0.51.1 clears its screen too, and clear(1) sends it beside a clear of the
  screen. -/
  | erasesSaved
  /-- Clients are shown it as written: no terminal draws anything for it. -/
  | inert
  /-- Clients are shown it as written, though the model does not state it as a client reads it,
  for the reason `why`. -/
  | departs (why : Departure)
  /-- Clients are shown `bytes` instead, what the terminal reads it as. -/
  | rewrites (bytes : List UInt8)
  /-- REP, which clients are shown as the character the terminal repeats (`visible`). -/
  | repeated
  /-- Clients are shown what the terminal reads it as from what it holds as the token comes
  (`Restate.bytes`, `visible`). -/
  | restates (r : Restate)
  /-- VS16 (U+FE0F), which widens the glyph before the cursor: clients are shown it as written
  unless the terminal drops it (`dropsVs16`, `visible`). -/
  | widens
  /-- XTSAVE (`CSI ? Pm s`), which the terminal reads as it reads the model's sequences `ss`, and
  of which clients are shown nothing: each keeps what it saved itself. -/
  | saves (ss : List Vt.Ref.Seq)
  /-- Clients are shown nothing of it. -/
  | withheld
  /-- The terminal answers it itself, and clients are shown nothing of it (`Token.owned`). -/
  | owned

/-- Whether a verdict shows a token as written. -/
@[expose]
def Verdict.written : Verdict → Bool
  | .reads _ | .erasesSaved | .inert | .departs _ => true
  | _ => false

/-- A verdict as it stands for a token written with a byte raised: one that shows the token as
written shows it lowered instead, `bytes`, and any other stands. -/
@[expose]
def Verdict.lowered (bytes : List UInt8) (v : Verdict) : Verdict :=
  if v.written then .rewrites bytes else v

/-! ## Controls and escape sequences -/

/-- A C0 control's or DEL's verdict: the controls the terminal executes are read as the model
reads them, VT and FF as LF; CAN, between tokens, is inert; SUB is rewritten to CAN, which cancels
nothing between tokens, and `␦` (U+2426), which the terminal draws for SUB, so that a client draws
`␦` whatever it would draw for SUB, as Ghostty 1.4.0, kitty 0.51.1 and tmux 3.8a draw nothing for
it; and every other control, which the terminal ignores and a client may not, is withheld, ENQ,
which a client answers with its answerback, among them, and DEL. -/
@[expose]
def controlVerdict : UInt8 → Verdict
  | 0x07 => .reads [.bel]
  | 0x08 => .reads [.bs]
  | 0x09 => .reads [.ht]
  | 0x0A | 0x0B | 0x0C => .reads [.lf]
  | 0x0D => .reads [.cr]
  | 0x0E => .reads [.shift true]
  | 0x0F => .reads [.shift false]
  | 0x18 => .inert
  | 0x1A => .rewrites ([0x18] ++ String.utf8EncodeChar '␦')
  | _ => .withheld

/-- An escape sequence's verdict by its final byte: DECSC, DECRC, IND, NEL (as CR then LF), RI,
RIS and the keypad's modes (`ESC =`, `ESC >`) are read as the model reads them; HTS departs from
it; and every other, which the terminal ignores, is withheld: the single shifts, the locking shifts
of G2 and G3, DECBI, DECFI, `ESC F` and `ESC k` among them, and HP's memory lock and unlock
(`ESC l`, `ESC m`), which `xterm-256color` declares (`meml`, `memu`) and Ghostty 1.4.0, kitty
0.51.1, VTE 0.84.3 and tmux 3.8a ignore, where xterm 414 moves the region's top. -/
@[expose]
def escVerdict : UInt8 → Verdict
  | 0x37 => .reads [.decsc]
  | 0x38 => .reads [.decrc]
  | 0x44 => .reads [.ind]
  | 0x45 => .reads [.cr, .lf]
  | 0x4D => .reads [.ri]
  | 0x63 => .reads [.ris]
  | 0x3D => .reads [.keypad true]
  | 0x3E => .reads [.keypad false]
  | 0x48 => .departs .unmodelled
  | _ => .withheld

/-- An escape sequence's verdict by its intermediate bytes and final byte: a designation of G0 or
G1 (`ESC (` or `ESC )`) as DEC Special Graphics (`0`) or ASCII (`B`) is read as the model reads
it, Ghostty 1.4.0, kitty 0.51.1, VTE 0.84.3, tmux 3.8a and xterm 414 drawing alike the characters
of DEC Special Graphics that `xterm-256color` lists in `acsc`, and each the others as its own
table has them: a variation point, as Ghostty and tmux draw `_` as itself, kitty as a no-break
space and xterm as an empty cell, where the terminal draws a space, kitty draws `h` as a shaded
block, and kitty and tmux draw `+`, `,`, `-`, `.` and `0` as arrows and a block, which the
terminal draws as themselves; one of any other 94-character set is rewritten to ASCII's, which the
terminal reads it as; and every other is withheld: a designation of G2 or G3, of a 96-character set
or of a set named by more than one byte, DECALN and the line sizes (`ESC #`), the 7- and 8-bit
controls' announcements (`ESC SP`) and the coding systems (`ESC %`) among them. -/
@[expose]
def escSeqVerdict : List UInt8 → UInt8 → Verdict
  | [0x28], 0x30 => .reads [.designate false true]
  | [0x28], 0x42 => .reads [.designate false false]
  | [0x28], _ => .rewrites [0x1B, 0x28, 0x42]
  | [0x29], 0x30 => .reads [.designate true true]
  | [0x29], 0x42 => .reads [.designate true false]
  | [0x29], _ => .rewrites [0x1B, 0x29, 0x42]
  | _, _ => .withheld

/-- A character's verdict, from U+0080: a C1 control, which the terminal ignores and a client may
execute, is withheld; a format character and a printable character of one column are read as the
model reads them; VS16 widens (`Verdict.widens`); and any other, of no column or of two, departs
from it. -/
@[expose]
def charVerdict (c : Char) : Verdict :=
  if c.toNat < 0xA0 then .withheld
  else
    if Vt.Ref.inRanges Vt.Ref.formatting c.toNat then .reads [.format c]
    else
      if c = '\uFE0F' then .widens
      else if Vt.Ref.width c = 1 then .reads [.print c] else .departs .text

/-! ## Control sequences -/

/-- A DEC private mode's verdict when set (`on`) or reset, but a mouse protocol's or encoding's and
the keypad's (`decModes`): the model's own modes, the cursor keys (1), reverse video (5), origin
mode (6), autowrap (7), the cursor's blinking (12) and visibility (25), focus reports (1004),
bracketed paste (2004) and synchronized output (2026), are read as it reads them, and so is 1048,
DECSC when set and DECRC when reset; a mode the model does not state as a client reads it departs
from it for the reason `Departure` gives; and every other is none, which the terminal ignores: 132
columns (3) and smooth scrolling (4) when set, xterm's highlight tracking (1001) when set, its
meta key's eighth bit (1034), win32 input (9001), theme reports (2031) and the other modes xterm
reads, among them. -/
@[expose]
def decMode (on : Bool) : Nat → Option Verdict
  | 1 => some (.reads [.set .keys on])
  | 5 => some (.reads [.set .reverse on])
  | 6 => some (.reads [.set .origin on])
  | 7 => some (.reads [.set .wrap on])
  | 12 => some (.reads [.set .blink on])
  | 25 => some (.reads [.set .cursor on])
  | 1004 => some (.reads [.set .focus on])
  | 2004 => some (.reads [.set .paste on])
  | 2026 => some (.reads [.set .sync on])
  | 1048 => some (.reads [if on then .decsc else .decrc])
  | 47 | 1047 | 1049 => some (.departs .screens)
  | 69 => some (.departs .margins)
  | 3 | 4 => if on then none else some (.departs .columns)
  | 80 | 1070 | 8452 => some (.departs .images)
  | _ => none

/-- An ANSI mode's verdict when set or reset: insert mode (4) departs from the model, and every
other is none, keyboard action (2), send/receive (12) and newline (20) among them. -/
@[expose]
def ansiMode : Nat → Option Verdict
  | 4 => some (.departs .text)
  | _ => none

/-- The verdict of DECSET or DECRST when `priv`, else of SM or RM, with the modes `ns`, ending
with `final`, `h` or `l`, which sets them when `on`, each mode's verdict by `decMode` or
`ansiMode`: read as the model reads them when it reads each mode; as written when each is one it
reads or departs from, for the first departure's reason; else rewritten to the modes kept, in
order, or withheld when none is. -/
@[expose]
def modesVerdict (priv on : Bool) (ns : List Nat) (final : UInt8) : Verdict :=
  let each := fun n => if priv then decMode on n else ansiMode n
  let kept := ns.filter fun n => (each n).isSome
  let why :=
    ns.findSome? fun n =>
      match each n with
      | some (.departs d) => some d
      | _ => none
  if kept = [] then .withheld
  else
    if kept.length = ns.length then
      match why with
      | some d => .departs d
      | none =>
        .reads
          (ns.flatMap fun n =>
            match each n with
            | some (.reads ss) => ss
            | _ => [])
    else .rewrites ([0x1B, 0x5B] ++ (if priv then [0x3F] else []) ++ Vt.Ref.params kept ++ [final])

/-- The verdict of DECSET when `on`, else of DECRST, with the DEC private modes `ns`, ending with
`final`: `modesVerdict`'s when none is a mouse protocol's, highlight tracking's (1001) when reset,
an encoding's or the keypad's (66); else rewritten so that a client tracks the mouse, its
encoding and the keypad as the terminal does whatever it tracked: to the modes `decMode` keeps,
in order, then, when set, the protocol set last (`Vt.Ref.mouseTo`) and, when reset, every
protocol's reset (`Vt.Ref.mouseOff`), as the reset of any protocol leaves none in the terminal and
in Ghostty 1.4.0, kitty 0.51.1, tmux 3.8a and xterm 414, so that VTE 0.84.3, which keeps a mode for
each protocol, leaves none either, then the keypad's mode as `ESC =` or `ESC >`, and, when set, the
encoding set last (`Vt.Ref.encodingTo`); and an encodings' reset restated with them
(`Restate.resets`). -/
@[expose]
def decModes (on : Bool) (ns : List Nat) (final : UInt8) : Verdict :=
  let plain := ns.filter fun n => (decMode on n).isSome
  let head : List UInt8 :=
    if plain = [] then [] else [0x1B, 0x5B, 0x3F] ++ Vt.Ref.params plain ++ [final]
  let mouse : List Vt.Ref.Seq :=
    if on then
      match (ns.filter fun n => n == 9 || n == 1000 || n == 1002 || n == 1003).getLast? with
      | some p => Vt.Ref.mouseTo p
      | none => []
    else if ns.any fun n => n == 9 || (1000 ≤ n && n ≤ 1003) then Vt.Ref.mouseOff else []
  let keypad : List Vt.Ref.Seq := if ns.contains 66 then [.keypad on] else []
  let encs := ns.filterMap Vt.Encoding.ofMode
  let enc : List Vt.Ref.Seq :=
    match encs.getLast? with
    | some e => if on then Vt.Ref.encodingTo e else []
    | none => []
  if on = false ∧ encs ≠ [] then
    .restates (.resets (head ++ (mouse ++ keypad).flatMap Vt.Ref.Seq.bytes) encs)
  else
    if mouse ++ keypad ++ enc = [] then modesVerdict true on ns final
    else .rewrites (head ++ (mouse ++ keypad ++ enc).flatMap Vt.Ref.Seq.bytes)

/-! ### SGR -/

/-- An attribute of an SGR sequence, as the terminal reads it: one the model states, or one it
does not, kept with its parameters as linger writes them, or the underline's direct colour. -/
inductive SgrEntry where
  /-- An attribute the model states. -/
  | ref (a : Vt.Ref.Sgr)
  /-- An attribute the model does not state, with its parameters as linger writes them, each with
  whether a colon introduces it. -/
  | departs (ps : List (Nat × Bool))
  /-- 58's direct colour, the underline's, which the model does not state, by its red, green and
  blue values. -/
  | underlineRgb (r g b : Nat)

/-- The attribute of the model an entry is, if it is one. -/
@[expose]
def SgrEntry.attr : SgrEntry → Option Vt.Ref.Sgr
  | .ref a => some a
  | .departs _ => none
  | .underlineRgb _ _ _ => none

/-- An entry's parameters, each with whether a colon introduces it, the underline's direct colour's
without a colour space. -/
@[expose]
def SgrEntry.params : SgrEntry → List (Nat × Bool)
  | .ref a => a.params.map fun n => (n, false)
  | .departs ps => ps
  | .underlineRgb r g b => [(58, false), (2, true), (r, true), (g, true), (b, true)]

/-- An entry's fields as linger writes them, each a value, or none for an empty one, with whether a
colon introduces it: its parameters, the underline's direct colour's with an empty colour space,
`58:2::r:g:b`, when `space` holds. -/
@[expose]
def SgrEntry.fields (space : Bool) : SgrEntry → List (Option Nat × Bool)
  | .ref a => a.params.map fun n => (some n, false)
  | .departs ps => ps.map fun p => (some p.1, p.2)
  | .underlineRgb r g b =>
    (some 58, false) ::
      (some 2, true) ::
      ((if space then [(none, true)] else []) ++ [(some r, true), (some g, true), (some b, true)])

/-- A single SGR code's entries, as the terminal reads it alone: the attributes the model states,
0 to 4, 7, 8, 21, 24, 28, 30 to 37, 39, 40 to 47 and 49; those the terminal reads and the model
does not, 5, 6, 9, 22, 23, 25, 27, 29, 90 to 97 and 100 to 107, and 59, the underline's default
colour, which a client reads; and none for any other, which the terminal ignores, 10 to 20, 26,
50 to 57 and 60 to 75 among them. -/
@[expose]
def sgrCode (n : Nat) : List SgrEntry :=
  match n with
  | 0 => [.ref .reset]
  | 1 => [.ref .bold]
  | 2 => [.ref .faint]
  | 3 => [.ref .italic]
  | 4 => [.ref .underline]
  | 7 => [.ref .inverse]
  | 8 => [.ref .conceal]
  | 21 => [.ref .doubleUnderline]
  | 24 => [.ref .notUnderlined]
  | 28 => [.ref .reveal]
  | 39 => [.ref .fgDefault]
  | 49 => [.ref .bgDefault]
  | _ =>
    if h : 30 ≤ n ∧ n < 38 then [.ref (.fg8 ⟨n - 30, by omega⟩)]
    else
      if h : 40 ≤ n ∧ n < 48 then [.ref (.bg8 ⟨n - 40, by omega⟩)]
      else
        if
            n = 5 ∨
              n = 6 ∨
              n = 9 ∨
              n = 22 ∨
              n = 23 ∨
              n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 59 ∨ (90 ≤ n ∧ n ≤ 97) ∨ (100 ≤ n ∧ n ≤ 107) then
          [.departs [(n, false)]]
        else []

/-- An SGR sequence's parameters as the terminal reads them, attribute by attribute: a
sub-parameter no code leads is skipped; 38, 48 and 58 take a palette colour, `5;i`, or a direct
one, `2;r;g;b` or `2:cs:r:g:b` with its colour space, from their sub-parameters alone when a colon
follows the code, and are skipped with them when they are too few for a colour, as xterm 414, kitty
0.51.1, VTE 0.84.3 and tmux 3.8 read 38 and 48, and otherwise from the parameters that follow,
whatever separates them, as kitty reads them where those clients part ways, so that linger writes
the colour in a form they read alike (`sgrVerdict`); 38 and 48 take each value at most 255, skip
`2` with fewer values, and with anything else end what the terminal reads of the sequence; 58, the
underline's colour, departs from the model, and is skipped alone with no colour; a code with
sub-parameters is read as kitty's underline style when it is `4:k` with `k` at most 5, which
departs from the model, and is skipped otherwise; and any other code is read alone (`sgrCode`). -/
@[expose]
def sgrEntries : List (Nat × Bool) → List SgrEntry
  | [] => []
  | (_, true) :: rest => sgrEntries rest
  | (n, false) :: rest =>
    if n = 38 ∨ n = 48 then
      match rest with
      | (5, true) :: (i, true) :: r | (5, false) :: (i, _) :: r =>
        .ref
            (if n = 38 then .fg256 (UInt8.ofNat (min i 255))
            else .bg256 (UInt8.ofNat (min i 255))) ::
          sgrEntries r
      | (2, _) :: (_, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r |
        (2, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r |
        (2, false) :: (r1, _) :: (g1, _) :: (b1, _) :: r =>
        .ref
            (if n = 38 then
              .fgRgb (UInt8.ofNat (min r1 255)) (UInt8.ofNat (min g1 255))
                (UInt8.ofNat (min b1 255))
            else
              .bgRgb (UInt8.ofNat (min r1 255)) (UInt8.ofNat (min g1 255))
                (UInt8.ofNat (min b1 255))) ::
          sgrEntries r
      | (2, _) :: r | (5, true) :: r => sgrEntries r
      | _ => []
    else
      if n = 58 then
        match rest with
        | (5, true) :: (i, true) :: r | (5, false) :: (i, _) :: r =>
          .departs [(58, false), (5, true), (i, true)] :: sgrEntries r
        | (2, _) :: (_, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r |
          (2, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r |
          (2, false) :: (r1, _) :: (g1, _) :: (b1, _) :: r => .underlineRgb r1 g1 b1 :: sgrEntries r
        | r => sgrEntries r
      else
        (match rest with
          | (k, true) :: _ =>
            if n = 4 ∧ k ≤ 5 then [.departs ((4, false) :: rest.takeWhile fun p => p.2)] else []
          | _ => sgrCode n) ++
          sgrEntries rest

/-- Parameters with their separators: each value in decimal, but the first after a colon when one
introduces it and after a semicolon otherwise. -/
@[expose]
def subParams : List (Nat × Bool) → List UInt8
  | [] => []
  | (n, _) :: rest =>
    Vt.Ref.dec n ++ rest.flatMap fun p => [if p.2 then 0x3A else 0x3B] ++ Vt.Ref.dec p.1

/-- Fields with their separators, as `subParams` writes parameters, an empty field as nothing. -/
@[expose]
def subFields : List (Option Nat × Bool) → List UInt8
  | [] => []
  | (n, _) :: rest =>
    n.elim [] Vt.Ref.dec ++
      rest.flatMap fun p => [if p.2 then 0x3A else 0x3B] ++ p.1.elim [] Vt.Ref.dec

/-- An SGR sequence's verdict, from the bytes between `CSI` and `m` and the parameters the
terminal reads in them: with none it resets, as the model reads it; else, when the bytes are its
entries' fields as linger writes them (`sgrEntries`), with the underline's direct colours' empty
colour spaces unless they would take the sequence past 30 parameters, it is read as the model reads
it if the model states each entry, and departs from it otherwise; and when they are not, it is
rewritten to what the terminal reads in it, without what it ignores, 38 and 48 as the model writes
them, each value at most 255, and 58 in its colon form, which xterm 414 skips and kitty 0.51.1, VTE
0.84.3 and tmux 3.8 read as the same colour, or withheld when it reads nothing in it. -/
@[expose]
def sgrVerdict (body : List UInt8) (ps : List (Nat × Bool)) : Verdict :=
  if ps = [] then .reads [.sgr []]
  else
    let es := sgrEntries ps
    let space := decide ((es.flatMap (SgrEntry.fields true)).length ≤ 30)
    let written := subFields (es.flatMap (SgrEntry.fields space))
    if written = body ∧ es ≠ [] then
      if es.all fun e => e.attr.isSome then .reads [.sgr (es.filterMap SgrEntry.attr)]
      else .departs .pen
    else if es = [] then .withheld else .rewrites ([0x1B, 0x5B] ++ written ++ [0x6D])

/-! ### By final byte -/

/-- The verdict of a control sequence with no private marker and no intermediate byte, from the
bytes between `CSI` and its final byte, `f`, and the parameters the terminal reads in them, by
`f`: the motions, erasures, insertions and deletions the model states, as it reads them, CNL and
CPL as a vertical motion and CR, CHT as that many HT, HPA as CHA, HPR as CUF, VPR as CUD and HVP
as CUP; ED and EL as the model reads them, but ED 3, which erases the history, and an ED of 3
written otherwise, which is rewritten to ED 3; DECSTBM, but with a bottom of 0 written, which the
terminal reads as its last row and VTE 0.84.3 and tmux 3.8a read as row 1, refusing the region,
and which is rewritten with the bottom omitted; SCOSC and SCORC with no parameter, and SCORC with
parameters, which the terminal, Ghostty 1.4.0, VTE and tmux read as SCORC, kitty 0.51.1 ignores
and xterm 414 reads on past as the same sequence, rewritten with none; SU, SD with at most one
parameter, CBT and TBC, which depart from the model, and so does DECSLRM
(`CSI Pl ; Pr s`); REP; SGR (`sgrVerdict`); SM and RM (`modesVerdict`); the image size queries
(`CSI 14 t`, `CSI 16 t`), which depart from it; and every other withheld: an ED from 4 and an EL
from 3, which ECMA-48 does not define and the terminal ignores, as Ghostty 1.4.0, kitty 0.51.1,
VTE, tmux and xterm 414 ignore the EL and VTE, tmux and xterm the ED, where Ghostty and kitty read
ED 22 as pushing the screen into the history, then clearing it, xterm's highlight tracking (SD with
more parameters), the window operations, DECLL, CTC, ECMA-48's SD (`CSI Ps ^`), the media copy
(MC), which the terminal ignores and a client with a printer would print, and under MC 5 stop
drawing, what linger draws, and every request the terminal does not own, among them. -/
@[expose]
def plainVerdict (body : List UInt8) (ps : List (Nat × Bool)) (f : UInt8) : Verdict :=
  let vs := ps.map fun p => p.1
  let v0 := vs.getD 0 0
  let v1 := vs.getD 1 0
  match f with
  | 0x40 => .reads [.ich v0]
  | 0x41 => .reads [.cuu v0]
  | 0x42 => .reads [.cud v0]
  | 0x43 => .reads [.cuf v0]
  | 0x44 => .reads [.cub v0]
  | 0x45 => .reads [.cud v0, .cr]
  | 0x46 => .reads [.cuu v0, .cr]
  | 0x47 => .reads [.cha v0]
  | 0x48 => .reads [.cup v0 v1]
  | 0x49 => .reads (List.replicate (Vt.Ref.count v0) .ht)
  | 0x4A =>
    if h : v0 < 3 then .reads [.ed ⟨v0, h⟩]
    else
      if v0 = 3 then
        if [0x1B, 0x5B] ++ body ++ [0x4A] = Vt.Ref.eraseSaved then .erasesSaved
        else .rewrites Vt.Ref.eraseSaved
      else .withheld
  | 0x4B => if h : v0 < 3 then .reads [.el ⟨v0, h⟩] else .withheld
  | 0x4C => .reads [.il v0]
  | 0x4D => .reads [.dl v0]
  | 0x50 => .reads [.dch v0]
  | 0x53 | 0x5A | 0x67 => .departs .unmodelled
  | 0x54 => if vs.length ≤ 1 then .departs .unmodelled else .withheld
  | 0x58 => .reads [.ech v0]
  | 0x60 => .reads [.cha v0]
  | 0x61 => .reads [.cuf v0]
  | 0x62 => .repeated
  | 0x64 => .reads [.vpa v0]
  | 0x65 => .reads [.cud v0]
  | 0x66 => .reads [.cup v0 v1]
  | 0x68 => modesVerdict false true vs 0x68
  | 0x6C => modesVerdict false false vs 0x6C
  | 0x6D => sgrVerdict body ps
  | 0x72 =>
    if 2 ≤ vs.length ∧ v1 = 0 then .rewrites (Vt.Ref.csi (if v0 = 0 then [] else [v0]) 0x72)
    else .reads [.decstbm v0 v1]
  | 0x73 => if vs = [] then .reads [.scosc []] else .departs .margins
  | 0x74 => if v0 = 14 ∨ v0 = 16 then .departs .images else .withheld
  | 0x75 => if vs = [] then .reads [.scorc []] else .rewrites (Vt.Ref.Seq.scorc []).bytes
  | _ => .withheld

/-- The verdict of a control sequence with the private marker `?`, no intermediate byte and the
parameter values `vs`, by its final byte: DECSET and DECRST (`decModes`); DECSED and DECSEL as ED
and EL, which the terminal reads them as, an erasure of the history included, and withheld past
their last values, which it ignores as it ignores ED's and EL's; XTRESTORE, restated
(`Restate.restore`); XTSAVE, which saves the modes in the terminal alone (`Verdict.saves`); xterm's
graphics' attributes (XTSMGRAPHICS), which depart from the model; and every other withheld,
DECST8C and DEC's media copy among them. -/
@[expose]
def decVerdict (vs : List Nat) (f : UInt8) : Verdict :=
  let v0 := vs.getD 0 0
  match f with
  | 0x68 => decModes true vs 0x68
  | 0x6C => decModes false vs 0x6C
  | 0x4A =>
    if h : v0 < 3 then .reads [.ed ⟨v0, h⟩]
    else if v0 = 3 then .rewrites Vt.Ref.eraseSaved else .withheld
  | 0x4B => if h : v0 < 3 then .reads [.el ⟨v0, h⟩] else .withheld
  | 0x72 => .restates (.restore vs)
  | 0x73 => .saves [.save vs]
  | 0x53 => .departs .images
  | _ => .withheld

/-- The verdict of a control sequence with the private marker `marker`, one intermediate byte, the
final byte and the parameter values `vs`, by those bytes: DECSCUSR (`CSI Ps SP q`), by its first
parameter, which the terminal reads, as xterm 414, VTE 0.84.3 and tmux 3.8a do, an omitted one as
0, as they and Ghostty 1.4.0 do: of a shape the VT520 and `ctlseqs` define, 0 to 6, read as the
model reads it (`Vt.Ref.Seq.act`), and rewritten to that parameter alone (`Vt.Ref.Seq.shape`) when
it is written with none, which kitty 0.51.1 reads as 1, or with several, which Ghostty and kitty
ignore; of 7, xterm's cursor as its resources set it, which the terminal reads as the cursor the
model starts with, the terminal's own shape, steady, rewritten as that reading (`0 SP q`, then
`?12l`), since Ghostty, VTE and tmux ignore 7 and kitty reads it as its own shape, blinking; and of
any other, which the terminal, Ghostty, VTE, tmux and xterm ignore and kitty reads as its own
shape, blinking when the parameter is odd, withheld; DECSTR (`CSI ! p`), which departs from the
model; and every other withheld: the rectangle operations, the pen and colour stacks, the
protection, the bell's volume and the locator's settings among them. DECRQM (`CSI Ps $ p`,
`CSI ? Ps $ p`) the terminal owns (`Csi.modeAsked`). -/
@[expose]
def interVerdict (vs : List Nat) : Option UInt8 → UInt8 → UInt8 → Verdict
  | none, 0x20, 0x71 =>
    if h : vs.getD 0 0 < 7 then
      if vs.length = 1 then .reads [.shape ⟨vs.getD 0 0, h⟩]
      else .rewrites (Vt.Ref.Seq.shape ⟨vs.getD 0 0, h⟩).bytes
    else
      if vs.getD 0 0 = 7 then
        .rewrites ((Vt.Ref.Seq.shape 0).bytes ++ (Vt.Ref.Seq.set .blink false).bytes)
      else .withheld
  | none, 0x21, 0x70 => .departs .unmodelled
  | _, _, _ => .withheld

/-- The verdict of a control sequence the terminal does not own, from the bytes between `CSI` and
its final byte, `f`, as the terminal reads them (`Csi.read`): withheld when the terminal ignores
it; an SGR by `sgrVerdict`; any other by `plainVerdict` with no private marker and no
intermediate byte, by `decVerdict` with the marker `?` and no intermediate byte, and by
`interVerdict` with one intermediate byte, its sub-parameters read as parameters, as the terminal
reads them, and rewritten to that reading, a semicolon for each colon, when its verdict so read
shows it as written; and every other withheld, every sequence with `>`, `=` or `<` that is no
request the terminal owns among them: xterm's key modifiers, kitty's keyboard flags, and the
pointer's and the title's modes. -/
@[expose]
def csiVerdict (body : List UInt8) (f : UInt8) : Verdict :=
  let c := Csi.read body
  let flat : List (Nat × Bool) := c.params.map fun p => (p.1, false)
  let read : Verdict :=
    match c.marker, c.inters with
    | none, [] => plainVerdict body flat f
    | some 0x3F, [] => decVerdict c.values f
    | m, [i] => interVerdict c.values m i f
    | _, _ => .withheld
  if c.ignored then .withheld
  else
    if c.marker = none ∧ c.inters = [] ∧ f = 0x6D then sgrVerdict body c.params
    else
      if (c.params.any fun p => p.2) && read.written then
        .rewrites ([0x1B, 0x5B] ++ c.marker.toList ++ Vt.Ref.params c.values ++ c.inters ++ [f])
      else read

/-- What linger writes for what the terminal reads in a control sequence, `c`, between `CSI` and
the final byte: the private marker, the parameters, each in decimal, a sub-parameter after a colon
and any other after a semicolon (`subParams`), and the intermediate bytes. -/
@[expose]
def Csi.spelling (c : Csi) : List UInt8 := c.marker.toList ++ subParams c.params ++ c.inters

/-- What linger's terminal holds of a control sequence it is still collecting, `c`, written as the
bytes after `CSI` that leave it holding the same (`Csi.Collect.step`): the private marker, the
closed parameters with their separators (`subParams`) and the separator after the last, the digits
of the parameter it reads, the first two intermediate bytes, past which it tells none apart, and a
`?` after them, a private marker past the first byte, which no terminal acts on, when the
terminal ignores the sequence. -/
@[expose]
def Csi.Collect.spelling (c : Csi.Collect) : List UInt8 :=
  c.marker.toList ++ subParams c.params ++
    (if c.params = [] then [] else [if c.curSub then 0x3A else 0x3B]) ++
    (if c.haveCur then Vt.Ref.dec c.cur else []) ++
    c.inters.take 2 ++
    if c.ignored then [0x3F] else []

/-- The verdict of a control sequence longer than the scanner holds of one, `Mediation.csiCap`
bytes with its `ESC [` but not its final byte, from what the terminal reads in it, `c`, and its
final byte `f`: withheld when the terminal ignores it; and otherwise the verdict of what linger
writes for that reading (`Csi.spelling`), but rewritten to it where that verdict shows it as
written, since the scanner holds too little of the sequence to show it so. -/
@[expose]
def longVerdict (c : Csi) (f : UInt8) : Verdict :=
  if c.ignored then .withheld
  else
    if (csiVerdict c.spelling f).written then .rewrites ([0x1B, 0x5B] ++ c.spelling ++ [f])
    else csiVerdict c.spelling f

/-! ## Strings -/

/-- The verdict of a title's OSC, OSC 0 when `both`, which also names the icon, else OSC 2, by
its payload `p`: its text, after `0;` or `2;`, or the empty title when the payload is its number
alone, read as the model reads it when it is UTF-8, and withheld when it is not, which the
terminal ignores. -/
@[expose]
def titleVerdict (both : Bool) (p : List UInt8) : Verdict :=
  if p.length = 1 then .reads [.title both ""]
  else
    match String.fromUTF8? ⟨(p.drop 2).toArray⟩ with
    | some t => .reads [.title both t]
    | none => .withheld

/-- **What clients are shown of a title's payload** `p`, as linger's terminal keeps it: its number
and `;`, then its text as the terminal reads it (`Vt.Ref.titleText`), cut as a run sets a title
(`Vt.Ref.titleCut`); and `p` itself when that text is not UTF-8. -/
@[expose]
def titleKept (p : List UInt8) : List UInt8 :=
  match Vt.Ref.titleText (p.drop 2) with
  | some text => p.take 2 ++ (Vt.Ref.titleCut text).flatMap String.utf8EncodeChar
  | none => p

/-- The verdict of iTerm2's OSC 1337 by its key, the payload's bytes after `1337;` up to its first
`=`: its marks, `SetMark`, `CurrentDir`, `RemoteHost`, `ShellIntegrationVersion` and
`SetUserVar`, are inert; its files and its cell size query, `File`, `MultipartFile`, `FilePart`,
`FileEnd` and `ReportCellSize`, depart from the model; and every other key is withheld. -/
@[expose]
def itermVerdict (key : List UInt8) : Verdict :=
  if
      key = "SetMark".toUTF8.data.toList ∨
        key = "CurrentDir".toUTF8.data.toList ∨
        key = "RemoteHost".toUTF8.data.toList ∨
        key = "ShellIntegrationVersion".toUTF8.data.toList ∨
        key = "SetUserVar".toUTF8.data.toList then
    .inert
  else
    if
        key = "File".toUTF8.data.toList ∨
          key = "MultipartFile".toUTF8.data.toList ∨
          key = "FilePart".toUTF8.data.toList ∨
          key = "FileEnd".toUTF8.data.toList ∨ key = "ReportCellSize".toUTF8.data.toList then
      .departs .images
    else .withheld

/-- An OSC's verdict by its payload, as its number reads (`oscNumber`): a title, OSC 0 or OSC 2,
by `titleVerdict`; the icon's name, a hyperlink, a colour's set or reset and a clipboard's set
(`Mediation.clipSets`) depart from the model, but a colour's payload holding a `?` that is no query
the terminal owns, which a client would answer, and an OSC 52 that sets no clipboard are withheld;
the working directory (OSC 7), a notification (OSC 9, 99 and 777) or a progress report (OSC 9;4)
and the shell's marks (OSC 133, 633 and 3008) are inert; iTerm2's OSC 1337 by `itermVerdict`; and
every other is withheld: a font (OSC 50), a log file (OSC 46), the pointer's shape and colours,
xterm's other settings and every unknown number among them. -/
@[expose]
def oscVerdict (p : List UInt8) : Verdict :=
  match oscNumber p with
  | none => .withheld
  | some 0 => titleVerdict true p
  | some 2 => titleVerdict false p
  | some 1 => .departs .iconName
  | some 8 => .departs .hyperlink
  | some 52 => if Mediation.clipSets p then .departs .clipboard else .withheld
  | some 7 | some 9 | some 99 | some 133 | some 633 | some 777 | some 3008 => .inert
  | some 1337 => itermVerdict ((p.drop 5).takeWhile fun b => b != 0x3D)
  | some n =>
    if n = 4 ∨ n = 5 ∨ (10 ≤ n ∧ n ≤ 19) then
      if p.contains 0x3F then .withheld else .departs .palette
    else if n = 104 ∨ n = 105 ∨ n = 106 ∨ (110 ≤ n ∧ n ≤ 119) then .departs .palette else .withheld

/-- What an OSC clients are shown is, by its payload `p`, as the scanner holds one longer than
`Mediation.oscCap` whole (`Mediation.Held`): a title, OSC 0 or OSC 2, by its number, since the
bytes of its text so far may not decode; a data string, an OSC 52 whose bytes so far begin a
clipboard's set (`Mediation.clipBegins`), its `;` among them or yet to come, or one whose verdict
departs from the model for a clipboard's set or for an image, an iTerm2 file; a control string,
any other whose verdict shows it as written; and none, an OSC clients are not shown. A file iTerm2
sends in parts, `MultipartFile`, `FilePart` and `FileEnd`, is as many data strings, each held on
its own. -/
@[expose]
def oscKind (p : List UInt8) : Option Mediation.Held :=
  if oscNumber p = some 0 ∨ oscNumber p = some 2 then some .title
  else
    if Mediation.clipBegins p then some .data
    else
      match oscVerdict p with
      | .departs .clipboard | .departs .images => some .data
      | verdict => if verdict.written then some .control else none

/-- A DCS's head, the parameter bytes, `0` to `?`, then the intermediate bytes, ` ` to `/`, its
data begins with, and its final byte, `@` to `~`, when that comes within `Mediation.csiCap` bytes
of the `ESC P`. -/
@[expose]
def dcsHead (d : List UInt8) : Option (List UInt8 × List UInt8 × UInt8) :=
  let ps := d.takeWhile fun b => 0x30 ≤ b && b ≤ 0x3F
  let is := (d.drop ps.length).takeWhile fun b => 0x20 ≤ b && b ≤ 0x2F
  match d.drop (ps.length + is.length) with
  | f :: _ =>
    if 0x40 ≤ f ∧ f ≤ 0x7E ∧ 2 + ps.length + is.length ≤ Mediation.csiCap then some (ps, is, f)
    else none
  | [] => none

/-- A string's verdict, by its introducer and data: a sixel (`DCS Pn ; … q`) or ReGIS
(`DCS Pn ; … p`) image, its parameters digits and `;`, and a kitty graphics command (`APC G …`)
depart from the model; and every other is withheld: SOS, PM, any other APC and any other DCS,
xterm's capability sets (XTSETTCAP), DEC's user keys (DECUDK), the synchronized update brackets
(BSU and ESU), tmux's and screen's passthrough, which would carry what it holds past the mediator,
and an XTGETTCAP or DECRQSS request longer than the terminal holds, among them. -/
@[expose]
def strVerdict (intro : UInt8) (d : List UInt8) : Verdict :=
  if intro = 0x50 then
    match dcsHead d with
    | some (ps, [], f) =>
      if (f = 0x71 ∨ f = 0x70) ∧ ps.all (fun b => (0x30 ≤ b && b ≤ 0x39) || b == 0x3B) then
        .departs .images
      else .withheld
    | _ => .withheld
  else if intro = 0x5F ∧ d.head? = some 0x47 then .departs .images else .withheld

/-! ## Tokens -/

/-- A token's verdict but whether the terminal owns it (`Token.verdict`). -/
@[expose]
def Token.unowned : Token → Verdict
  | .text c => .reads [.print c]
  | .control b => controlVerdict b
  | .csi m ps f => csiVerdict (m.toList ++ Vt.Ref.params ps) f
  | .osc p st =>
    if Mediation.shownPayload p = p then oscVerdict p
    else .rewrites (Token.osc (Mediation.shownPayload p) st).bytes
  | .str i d => strVerdict i d
  | .esc f => escVerdict f
  | .raised t _ => t.unowned.lowered t.bytes
  | .seq ps is f =>
    if 2 + ps.length + is.length ≤ Mediation.csiCap then csiVerdict (ps ++ is) f
    else longVerdict (Csi.read (ps ++ is)) f
  | .escSeq is f => escSeqVerdict is f
  | .char c => charVerdict c
  | .stray _ => .rewrites [0xEF, 0xBF, 0xBD]

/-- What the mediator does with a token: it owns it (`Token.owned`), or, for a printable ASCII
character, reads it as the model does; a control by `controlVerdict`; a control sequence, written
by its numbers or by its bytes, by `csiVerdict`, and one longer than the scanner holds of one by
`longVerdict`; an OSC by `oscVerdict`, but one that sets a clipboard holding format effectors,
rewritten without them (`Mediation.shownPayload`); a string by `strVerdict`; an escape sequence
by `escVerdict` or `escSeqVerdict`; a character from U+0080 by `charVerdict`; a token written with
a raised byte as it reads, shown lowered (`Verdict.lowered`), whether or not a client folds it;
and a byte that begins no character, for which the terminal draws U+FFFD, rewritten to U+FFFD's
UTF-8, so that a client draws U+FFFD whatever it would draw for the byte. -/
@[expose]
def Token.verdict (t : Token) : Verdict := if t.owned then .owned else t.unowned

/-- The sequences of the model a token reads as, when the mediator shows it as written for that
or withholds it as XTSAVE (`Verdict.saves`). -/
@[expose]
def Token.reads (t : Token) : Option (List Vt.Ref.Seq) :=
  match t.verdict with
  | .reads ss | .saves ss => some ss
  | _ => none

/-- Whether clients are shown a token as written in every state: the terminal reads it as the model
does, it is ED 3, no terminal draws anything for it, or it departs from the model for a reason
`Departure` names. -/
@[expose]
def Token.passes (t : Token) : Bool := t.verdict.written

/-- What clients are shown of a token but REP, VS16 and a token restated (`visible`): the token as
written when it passes, what the terminal reads it as when it is rewritten, and nothing when it is
withheld, owned or XTSAVE. -/
@[expose]
def Token.shown (t : Token) : List UInt8 :=
  match t.verdict with
  | .rewrites b => b
  | v => if v.written then t.bytes else []

/-- A token clients are shown the same of whatever state the terminal is in before it: any but
REP (`Verdict.repeated`), however it is written, which repeats the terminal's character, a token
restated (`Verdict.restates`), which shows what the terminal holds, a character from U+0080 and a
byte that begins none, which the terminal may read as part of a character or a sequence it
holds. -/
@[expose]
def Token.Standalone (t : Token) : Prop :=
  t.verdict ≠ .repeated ∧ (∀ r, t.verdict ≠ .restates r) ∧ (∀ c, t ≠ .char c) ∧ ∀ b, t ≠ .stray b

/-- How many times REP repeats its character, as the terminal reads its first parameter, whether
its numbers or its bytes write it, and with a byte raised as without, which the terminal reads
folded: that parameter, or 1 when it is 0 or omitted. -/
@[expose]
def Token.repCount : Token → Nat
  | .csi _ ps _ => Vt.Ref.count (ps.headD 0)
  | .seq ps is _ => Vt.Ref.count ((Csi.read (ps ++ is)).value 0)
  | .raised t _ => t.repCount
  | _ => 1

/-- The runs of a REP's prints from `s`, the terminal after the print that brought the current run
to `m` prints, with `n` prints left, each of the bytes `b`, after the runs `acc`, latest first: a
print begins a run when autowrap is set (`Vt.Modes.wrap`) and the print wraps, which on a terminal
four columns wide or more it does exactly when it moves the cursor back (`cursorPos`), from the
last column to the second or the third, and on a narrower one every print begins one; any other
print lengthens the run. -/
@[expose]
def repRunsFrom {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat)
    (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes) (b : List UInt8) :
    V → Nat → List Nat → Nat → List Nat
  | _, m, acc, 0 => (m :: acc).reverse
  | s, m, acc, n + 1 =>
    if (getModes s).wrap = true ∧ (colCount s ≤ 3 ∨ (cursorPos (feed s b)).1 < (cursorPos s).1) then
      repRunsFrom feed colCount cursorPos getModes b (feed s b) 1 (m :: acc) n
    else repRunsFrom feed colCount cursorPos getModes b (feed s b) (m + 1) acc n

/-- The rows a REP of `n` takes from `v`, a terminal that holds `last` for REP, each as the number
of the REP's prints it takes, in order: none when the terminal holds no character or `n` is 0, and
otherwise the runs of `n` prints of its character (`repRunsFrom`), each written
`String.utf8EncodeChar (Render.scrub c)` and fed to the terminal, the first to `v`. -/
@[expose]
def repRuns {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat) (cursorPos : V → Nat × Nat)
    (getModes : V → Vt.Modes) (v : V) : Option Char → Nat → List Nat
  | none, _ => []
  | some _, 0 => []
  | some c, n + 1 =>
    repRunsFrom feed colCount cursorPos getModes (String.utf8EncodeChar (Render.scrub c))
      (feed v (String.utf8EncodeChar (Render.scrub c))) 1 [] n

/-- Whether `v` drops a VS16 (U+FE0F), through its accessors: a mark, U+0300, leaves the cursor's
row as it was, or joins its last cell, one column wide, which VS16 would make two, with autowrap
off or on a screen of one column. -/
@[expose]
def dropsVs16 {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes) (v : V) :
    Bool :=
  let row := getRow v (cursorPos v).2
  let probed := getRow (feed v (Vt.Ref.utf8 [0x300])) (cursorPos v).2
  let last := row.getD (colCount v - 1) default
  decide (probed = row) ||
    decide (probed.getD (colCount v - 1) default ≠ last) && last.width == 1 &&
      Vt.Ref.glyphWidth last.base (last.marks ++ ['\uFE0F']) == 2 &&
      (!(getModes v).wrap || colCount v == 1)

/-- What the clients see of a row that a REP of `c` takes `m` prints of: `c`, then a REP of one
fewer, or `c` alone for one print, and for a regional indicator (`Vt.Ref.regional`) `c` twice, then
a REP of two fewer, or the prints alone for two. A regional indicator's first print may join one
before it as a flag, which leaves a client's REP its own character, and one of two prints takes a
cell, which leaves it `c`. -/
@[expose]
def repShown (c : Char) (m : Nat) : List UInt8 :=
  String.utf8EncodeChar (Render.scrub c) ++
    if Vt.Ref.regional c = true then
      (if 2 ≤ m then String.utf8EncodeChar (Render.scrub c) else []) ++
        if 3 ≤ m then Vt.Ref.csi [m - 2] 0x62 else []
    else if 2 ≤ m then Vt.Ref.csi [m - 1] 0x62 else []

/-- What the clients see of a stream fed from `v`: each token as `Token.shown` gives it, but REP
(`Verdict.repeated`), however it is written, VS16 (`Verdict.widens`) and a token restated
(`Verdict.restates`). REP they see, for each row the terminal's REP takes (`repRuns`), as
`repShown` writes its prints of the character the terminal holds for REP as the REP comes
(`repeats`), at most as many prints as the terminal has cells as the REP comes (`Token.repCount`),
and as nothing when the terminal holds no character: each client then draws what the terminal
draws whatever character it holds itself, and no REP it is shown wraps, so that it draws the same
whether its own REP wraps, as Ghostty 1.4.0's and kitty 0.51.1's do, or stops at the line's end, as
VTE 0.84.3's and tmux 3.8a's do. VS16 they see as written unless the terminal drops it
(`dropsVs16`). A token restated they see as what the terminal reads it as from the modes it holds
and what XTSAVE saved in it as the token comes (`Restate.bytes`). -/
@[expose]
def visible {V : Type} (feed : V → List UInt8 → V) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes)
    (getSlots : V → Vt.Slots) (repeats : V → Option Char) : V → List Token → List UInt8
  | _, [] => []
  | v, t :: ts =>
    (match t.verdict, repeats v with
      | .repeated, some c =>
        (repRuns feed colCount cursorPos getModes v (some c)
              (min t.repCount (colCount v * rowCount v))).flatMap
          (repShown c)
      | .repeated, none => []
      | .restates r, _ => r.bytes (getModes v) (getSlots v)
      | .widens, _ => if dropsVs16 feed colCount getRow cursorPos getModes v then [] else t.bytes
      | _, _ => t.shown) ++
      visible feed colCount rowCount getRow cursorPos getModes getSlots repeats (feed v t.bytes) ts

/-- RIS, as written or raised, which clients are shown as RIS. -/
@[expose]
def Token.resets : Token → Bool
  | .esc f => f == 0x63
  | .raised t _ => t.resets
  | _ => false

end Terminal.Stream

namespace Terminal.Vt

/-- A row `cols` columns wide that ends in a glyph whose base is a regional indicator, after a
regional indicator of two columns with no marks, which that base joins as a flag when the two are
written in turn (`Ref.Screen.type`). -/
@[expose]
def EndsJoining (row : Row) (cols : Nat) : Prop :=
  4 ≤ cols ∧
    Ref.regional (row.getD (cols - 2) default).base = true ∧
    (row.getD (cols - 3) default).width = 0 ∧
    Ref.regional (row.getD (cols - 4) default).base = true ∧
    (row.getD (cols - 4) default).marks = []

/-- `v`, between sequences and characters, neither holds after a row that ends joining
(`EndsJoining`) nor, while the alternate screen is shown, keeps for the main screen a saved cursor
that holds after one. -/
@[expose]
def Rearms {S : Type} (feed : S → List UInt8 → S) (colCount : S → Nat) (getRow : S → Nat → Row)
    (cursorPos : S → Nat × Nat) (cursorHolds atBoundary : S → Bool)
    (stashedCursor : S → Option Ref.Saved) (v : S) : Prop :=
  atBoundary v = true →
    (cursorHolds v = true → ¬EndsJoining (getRow v (cursorPos v).2) (colCount v)) ∧
      ∀ ms,
        stashedCursor v = some ms →
          ms.pending = true →
          ¬EndsJoining (getRow (feed v (Ref.Seq.bytes (.set .alt false))) ms.y) (colCount v)

/-- `u`, what a receiver `w` holds once it has parsed a repaint of the terminal `v`, restores `v`
as far as `w` can show it, and leaves what XTSAVE saved in `w` as it was. Whatever `w` is, `u` has
`v`'s pen and every mode of `v`'s but the mouse protocol and a synchronized update, the cursor's
shape among them, has the mouse protocol too when that is off or one a program sets (9, 1000, 1002
or 1003), sits between control sequences and characters and holds what XTSAVE saved in `w`
(`Slots`), as it does once it has parsed what clients are shown (`Stream.visible`) of any output
fed to `v` but a RIS (`Stream.Token.resets`), after which it holds none. What clients are shown
reads the character the terminal holds for REP (`repeats`), and neither it nor a repaint saves or
restores a client's modes. When `w` is as tall as `v` and `v`'s scroll region is one DECSTBM sets,
two rows or more on a screen under 65535 rows, `u` has `v`'s `Sticky` fields. When `v` and `w` are
`live` and of one size, `u` shows the screen `v` shows (`Shows`), and, when `v` sits between control
sequences and characters, any output fed to `v`, and to `u` as clients are shown it, leaves the two
showing the same screen, with the same pen, the same modes but the mouse protocol and a synchronized
update, and both between sequences and characters or neither. A terminal inside a sequence or a
character holds a partial one its receiver does not. The history and the window title are not
compared, nor the mouse protocol once output follows. -/
@[expose]
def Restores {S : Type} (live : S → Prop) (feed : S → List UInt8 → S) (colCount rowCount : S → Nat)
    (getRow : S → Nat → Row) (cursorPos : S → Nat × Nat) (getPen : S → Pen) (getModes : S → Modes)
    (getSlots : S → Slots) (stick : S → Sticky) (atBoundary : S → Bool) (repeats : S → Option Char)
    (v w u : S) : Prop :=
  getPen u = getPen v ∧
    ({ getModes u with
          mouse := 0, synchronized := false } :
        Modes) =
      { getModes v with
        mouse := 0, synchronized := false } ∧
    ((getModes v).mouse = 0 ∨
        (getModes v).mouse = 9 ∨
        (getModes v).mouse = 1000 ∨ (getModes v).mouse = 1002 ∨ (getModes v).mouse = 1003 →
      (getModes u).mouse = (getModes v).mouse) ∧
    atBoundary u = true ∧
    getSlots u = getSlots w ∧
    (∀ ts : List Stream.Token,
      (∀ t ∈ ts, t.Ok) →
        getSlots
            (feed u
              (Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats v
                ts)) =
          if ts.any Stream.Token.resets then {} else getSlots w) ∧
    ((stick w).rows = (stick v).rows →
      (stick v).top < (stick v).bot →
      (stick v).bot < (stick v).rows → (stick v).rows < 65535 → stick u = stick v) ∧
    (live v →
      live w →
      colCount w = colCount v →
      rowCount w = rowCount v →
      Shows colCount rowCount getRow cursorPos stick v u ∧
        (atBoundary v = true →
          ∀ ts : List Stream.Token,
            (∀ t ∈ ts, t.Ok) →
              Shows colCount rowCount getRow cursorPos stick
                  (feed v (ts.flatMap Stream.Token.bytes))
                  (feed u
                    (Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots
                      repeats v ts)) ∧
                getPen
                    (feed u
                      (Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots
                        repeats v ts)) =
                  getPen (feed v (ts.flatMap Stream.Token.bytes)) ∧
                ({
                      getModes
                        (feed u
                          (Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots
                            repeats v ts)) with
                      mouse := 0, synchronized := false } :
                    Modes) =
                  { getModes (feed v (ts.flatMap Stream.Token.bytes)) with
                    mouse := 0, synchronized := false } ∧
                atBoundary
                    (feed u
                      (Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots
                        repeats v ts)) =
                  atBoundary (feed v (ts.flatMap Stream.Token.bytes))))

end Terminal.Vt
