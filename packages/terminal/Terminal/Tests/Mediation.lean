module

-- The mediator fixtures read cursor and mode state and run compiled under `native_decide`.
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import Terminal.CoreCode.Render
meta import Terminal.CoreCode.Mediation
meta import Terminal.CoreCode.Render

/-! # Terminal mediator behavior tests

The theorem layer proves stream laws. These fixtures pin every row of the normative profile, what
clients are shown of each class of token, every possible chunk split, cap overflow,
incomplete-prefix flushes, and graphics passthrough with query-looking payload bytes.
-/

namespace Terminal.Mediation.Tests

open Terminal.Vt Terminal.Render

structure OwnedCase where
  request : Bytes
  reply : Bytes

def profileVt : Vt :=
  { Vt.init 80 24 with
    cursor := { x := 6, y := 8 }, top := 3, bot := 20, modes := { origin := true } }

/-- The reply to the control sequence `request` from the terminal `v`, which no request the
terminal owns changes. -/
def csiAnswer (v : Vt) (request : Bytes) : Bytes := Stream.csiReply versionNumber (seen v) request

/-- A control sequence the terminal owns, with the reply it gets from `v`. -/
def owns (v : Vt) (request : Bytes) : OwnedCase := ⟨request, csiAnswer v request⟩

def ownedCases (v : Vt) : List OwnedCase :=
  [⟨[ESC, 0x5B, 0x63], da1Reply⟩, ⟨[ESC, 0x5B, 0x30, 0x63], da1Reply⟩, ⟨[ESC, 0x5A], da1Reply⟩,
    owns v [ESC, 0x5B, 0x3E, 0x63], owns v [ESC, 0x5B, 0x3E, 0x30, 0x63],
    owns v [ESC, 0x5B, 0x35, 0x6E], owns v [ESC, 0x5B, 0x3F, 0x35, 0x6E],
    owns v [ESC, 0x5B, 0x36, 0x6E], owns v [ESC, 0x5B, 0x3F, 0x36, 0x6E],
    owns v [ESC, 0x5B, 0x3E, 0x71], owns v [ESC, 0x5B, 0x3E, 0x30, 0x71],
    owns v [ESC, 0x5B, 0x31, 0x38, 0x74],
    ⟨[ESC, 0x5D, 0x31, 0x30, 0x3B, 0x3F, BEL], Stream.oscReply [0x31, 0x30, 0x3B, 0x3F]⟩,
    ⟨[ESC, 0x5D, 0x31, 0x30, 0x3B, 0x3F, ESC, STFinal], Stream.oscReply [0x31, 0x30, 0x3B, 0x3F]⟩,
    ⟨[ESC, 0x5D, 0x31, 0x31, 0x3B, 0x3F, BEL], Stream.oscReply [0x31, 0x31, 0x3B, 0x3F]⟩,
    ⟨[ESC, 0x5D, 0x31, 0x31, 0x3B, 0x3F, ESC, STFinal], Stream.oscReply [0x31, 0x31, 0x3B, 0x3F]⟩,
    ⟨[ESC, 0x5D, 0x31, 0x32, 0x3B, 0x3F, BEL], Stream.oscReply [0x31, 0x32, 0x3B, 0x3F]⟩,
    ⟨[ESC, 0x5D, 0x31, 0x32, 0x3B, 0x3F, ESC, STFinal], Stream.oscReply [0x31, 0x32, 0x3B, 0x3F]⟩,
    ⟨[ESC, 0x50, 0x2B, 0x71, 0x54, 0x4E, ESC, STFinal], Stream.dcsReply 0x2B [0x54, 0x4E]⟩,
    ⟨[ESC, 0x50, 0x24, 0x71, 0x6D, ESC, STFinal], Stream.dcsReply 0x24 [0x6D]⟩,
    ⟨[ESC, 0x5B, 0x3F, 0x75], []⟩, ⟨[ESC, 0x5B, 0x32, 0x30, 0x74], []⟩,
    ⟨[ESC, 0x5B, 0x32, 0x31, 0x74], []⟩,
    ⟨[ESC, 0x5D, 0x35, 0x32, 0x3B, 0x63, 0x3B, 0x3F, ESC, STFinal], []⟩,
    ⟨[ESC, 0x5D, 0x35, 0x32, 0x3B, 0x3B, 0x3F, BEL], []⟩,
    ⟨[ESC, 0x5D, 0x35, 0x32, 0x3B, 0x70, 0x63, 0x3B, 0x3F, BEL], []⟩,
    ⟨[ESC, 0x5D, 0x34, 0x3B, 0x31, 0x3B, 0x3F, BEL], []⟩,
    ⟨[ESC, 0x5D, 0x34, 0x3B, 0x32, 0x35, 0x35, 0x3B, 0x3F, ESC, STFinal], []⟩,
    ⟨[ESC, 0x5D, 0x35, 0x3B, 0x30, 0x3B, 0x3F, BEL], []⟩,
    ⟨[ESC, 0x5D, 0x31, 0x33, 0x3B, 0x3F, BEL], []⟩,
    ⟨[ESC, 0x5D, 0x31, 0x39, 0x3B, 0x3F, ESC, STFinal], []⟩, ⟨[ESC, 0x5B, 0x3D, 0x63], []⟩,
    ⟨[ESC, 0x5B, 0x3F, 0x39, 0x39, 0x36, 0x6E], []⟩, ⟨[ESC, 0x5B, 0x3F, 0x34, 0x6D], []⟩,
    ⟨[ESC, 0x5B, 0x31, 0x39, 0x74], []⟩, ⟨[ESC, 0x5B, 0x78], []⟩,
    ⟨[ESC, 0x5D, 0x36, 0x30, BEL], []⟩]

/-- The replies the owned requests get, as their bytes: DA1, which DECID gets too, DA2, DSR,
CPR, from the scroll region's top under origin mode and one-based, XTVERSION, with the version
`linger --version` and `TERM_PROGRAM_VERSION` report, the text area's size, the three dynamic
colours linger answers, and XTGETTCAP and DECRQSS, which know no capability nor setting. -/
example : da1Reply = [ESC, 0x5B, 0x3F, 0x31, 0x3B, 0x32, 0x63] := by native_decide

example :
    csiAnswer profileVt [ESC, 0x5B, 0x3E, 0x63] =
        [ESC, 0x5B, 0x3E, 0x30, 0x3B, 0x30, 0x3B, 0x30, 0x63] ∧
      csiAnswer profileVt [ESC, 0x5B, 0x35, 0x6E] = [ESC, 0x5B, 0x30, 0x6E] ∧
      csiAnswer profileVt [ESC, 0x5B, 0x3F, 0x35, 0x6E] = [ESC, 0x5B, 0x3F, 0x30, 0x6E] := by
  native_decide

/-- CPR samples origin-relative row and one-based column at the query. -/
example : csiAnswer profileVt [ESC, 0x5B, 0x36, 0x6E] = [ESC, 0x5B, 0x36, 0x3B, 0x37, 0x52] := by
  native_decide

example :
    csiAnswer profileVt [ESC, 0x5B, 0x3F, 0x36, 0x6E] =
      [ESC, 0x5B, 0x3F, 0x36, 0x3B, 0x37, 0x52] := by
  native_decide

/-- XTVERSION reports the same version as `linger --version` and `TERM_PROGRAM_VERSION`. -/
example :
    csiAnswer profileVt [ESC, 0x5B, 0x3E, 0x71] =
      [ESC, 0x50, 0x3E, 0x7C] ++ ("linger " ++ versionNumber).toUTF8.toList ++ [ESC, STFinal] := by
  native_decide

example :
    csiAnswer profileVt [ESC, 0x5B, 0x31, 0x38, 0x74] =
      [ESC, 0x5B, 0x38, 0x3B, 0x32, 0x34, 0x3B, 0x38, 0x30, 0x74] := by
  native_decide

example :
    Stream.oscReply [0x31, 0x31, 0x3B, 0x3F] =
        [ESC, 0x5D, 0x31, 0x31, 0x3B] ++ "rgb:0000/0000/0000".toUTF8.toList ++ [ESC, STFinal] ∧
      Stream.dcsReply 0x24 [0x6D] = [ESC, 0x50, 0x30, 0x24, 0x72, ESC, STFinal] := by
  native_decide

def ownedAtSplit (v : Vt) (c : OwnedCase) (i : Nat) : Bool :=
  let a := feed v .ground (c.request.take i)
  let b := feed a.vt a.scan (c.request.drop i)
  a.visible ++ b.visible == [] && a.replies ++ b.replies == c.reply && b.scan == .ground

def ownedAllSplits (v : Vt) (c : OwnedCase) : Bool :=
  (List.range (c.request.length + 1)).all (ownedAtSplit v c)

/-- Every owned grammar row, with both accepted spellings/terminators, emits its exact reply (or no
reply for kitty, for the requests a client's terminal would answer about itself and for what only
a client keeps: the titles, the clipboard and the colours past the three linger answers) and is
absent from presentation output at every possible chunk boundary. DECID (`ESC Z`) is answered as
DA1. -/
example : (ownedCases profileVt).length = 37 := by native_decide

example : (ownedCases profileVt).all (ownedAllSplits profileVt) = true := by native_decide

/-- DECID, the VT100's request for its attributes, is answered as DA1 is, at every split. -/
example :
    ownedAllSplits profileVt ⟨[ESC, 0x5A], [ESC, 0x5B, 0x3F, 0x31, 0x3B, 0x32, 0x63]⟩ = true := by
  native_decide

def finishAtPrefix (v : Vt) (c : OwnedCase) (i : Nat) : Bool :=
  let pref := c.request.take i
  let r := feed v .ground pref
  let flushed := finish r.scan
  r.visible ++ flushed.1 == pref && r.replies == [] && flushed.2 == .ground

def finishAllProperPrefixes (v : Vt) (c : OwnedCase) : Bool :=
  (List.range c.request.length).all (finishAtPrefix v c)

/-- EOF at every incomplete owned-query prefix releases exactly the bytes that were withheld,
emits no reply, and resets the scanner. -/
example : (ownedCases profileVt).all (finishAllProperPrefixes profileVt) = true := by native_decide

/-! ### What clients are shown of each class

What clients see of a token and what the child is answered, split at every byte: a token the
terminal reads as the model does, one no terminal draws anything for and one that departs from
the model for a reason its verdict names are shown as written; one linger owns is answered and
shown to no client; one the terminal reads as other bytes is shown those bytes; and one withheld
is shown nothing but the controls within it the terminal executes and the bells that ring it. -/

/-- What clients are shown of the chunk split at `i`, what the child is answered, and the scanner
after it. -/
def seenAtSplit (v : Vt) (seq : Bytes) (i : Nat) : Bytes × Bytes × Scan :=
  let a := feed v .ground (seq.take i)
  let b := feed a.vt a.scan (seq.drop i)
  (a.visible ++ b.visible, a.replies ++ b.replies, b.scan)

/-- Whether every split of the chunk shows, answers and leaves what `expected` says. -/
def seenAllSplits (v : Vt) (seq : Bytes) (expected : Bytes × Bytes × Scan) : Bool :=
  (List.range (seq.length + 1)).all fun i => seenAtSplit v seq i == expected

def passthroughAllSplits (v : Vt) (seq : Bytes) : Bool := seenAllSplits v seq (seq, [], .ground)

def withheldAllSplits (v : Vt) (seq : Bytes) : Bool := seenAllSplits v seq ([], [], .ground)

def passthroughWhole (v : Vt) (seq : Bytes) : Bool :=
  let r := feed v .ground seq
  r.visible == seq && r.replies == [] && r.scan == .ground

def withheldWhole (v : Vt) (seq : Bytes) : Bool :=
  let r := feed v .ground seq
  r.visible == [] && r.replies == [] && r.scan == .ground

/-- `ESC ] payload` and its terminator, ST when `st`, else BEL. -/
def osc (payload : String) (st : Bool) : Bytes :=
  [ESC, 0x5D] ++ payload.toUTF8.toList ++ (if st then [ESC, STFinal] else [BEL])

/-- `ESC [` and the text of a control sequence. -/
def csiOf (body : String) : Bytes := [ESC, 0x5B] ++ body.toUTF8.toList

/-- Read as the model reads them: a cursor motion, a title, a dynamic erase and the cursor keys'
mode; no terminal draws anything for a shell's current directory; and a pen attribute departs
from the model, for the reason `Departure.pen` names, as a clipboard write does below
(`Departure.clipboard`). -/
example :
    passthroughAllSplits profileVt (csiOf "A") = true ∧
      passthroughAllSplits profileVt (osc "2;x" false) = true ∧
      passthroughAllSplits profileVt (csiOf "2J") = true ∧
      passthroughAllSplits profileVt (osc "7;file://h/x" false) = true ∧
      passthroughAllSplits profileVt (csiOf "?1h") = true ∧
      passthroughAllSplits profileVt (csiOf "5m") = true := by
  native_decide

/-- A clipboard write, `52 ; c ; aGk=` with ST. -/
def clipboardSet : Bytes :=
  [ESC, 0x5D, 0x35, 0x32, 0x3B, 0x63, 0x3B, 0x61, 0x47, 0x6B, 0x3D, ESC, STFinal]

example : passthroughAllSplits profileVt clipboardSet = true := by native_decide

/-- A palette set passes as a departure; the requests that look like the owned queries but are
not one of their spellings are withheld: data other than `?`, a request of two pairs, an empty
index and the title stack's push (`CSI 22 ; 0 t`). -/
example : passthroughAllSplits profileVt (osc "4;1;rgb:f/0/0" false) = true := by native_decide

def unownedLookalikes : List Bytes :=
  [osc "52;c;?x" false, osc "4;1;?;2;?" false, osc "4;;?" false, csiOf "22;0t"]

example : unownedLookalikes.all (withheldAllSplits profileVt) = true := by native_decide

/-- An unknown control sequence and an unknown OSC are withheld. -/
example :
    withheldAllSplits profileVt (csiOf "99z") = true ∧
      withheldAllSplits profileVt (osc "1234;x" false) = true := by
  native_decide

/-- The printer's MC 0, 4 and 5 are withheld, its MC 0 written with no parameter too: linger keeps
no printer, and a client with one would print, and under MC 5 stop drawing, what linger draws. -/
example :
    withheldAllSplits profileVt (csiOf "i") = true ∧
      withheldAllSplits profileVt (csiOf "0i") = true ∧
      withheldAllSplits profileVt (csiOf "4i") = true ∧
      withheldAllSplits profileVt (csiOf "5i") = true := by
  native_decide

/-- The key encodings a client's terminal would switch to and send the detach key in, which
linger reads as 0x1C only: XTMODKEYS as fish 4 and vim 9 write it, kitty's push, set and pop, and
xterm's `CSI > Ps n`. Each is withheld, written with a byte raised to 8 bits too, and a UTF-8 C1
control, which the terminal ignores, is withheld before the text that follows it. -/
example :
    withheldAllSplits profileVt (csiOf ">4;1m") = true ∧
      withheldAllSplits profileVt (csiOf ">4;2m") = true ∧
      withheldAllSplits profileVt (csiOf ">1u") = true ∧
      withheldAllSplits profileVt (csiOf "=1;1u") = true ∧
      withheldAllSplits profileVt (csiOf "<u") = true ∧
      withheldAllSplits profileVt (csiOf ">4n") = true := by
  native_decide

example :
    withheldAllSplits profileVt [ESC, 0x5B, 0xBE, 0x34, 0x3B, 0x32, 0x6D] = true ∧
      withheldAllSplits profileVt [ESC, 0xDB, 0x3E, 0x34, 0x3B, 0x32, 0x6D] = true := by
  native_decide

example :
    seenAllSplits profileVt [0xC2, 0x9B, 0x3E, 0x34, 0x3B, 0x32, 0x6D]
        ([0x3E, 0x34, 0x3B, 0x32, 0x6D], [], .ground) =
      true := by
  native_decide

/-- The controls the terminal ignores are withheld, ENQ, which a client answers, and DEL among
them, between the characters around them. -/
example :
    seenAllSplits profileVt [0x61, 0x05, 0x62] ([0x61, 0x62], [], .ground) = true ∧
      seenAllSplits profileVt [0x61, 0x7F, 0x62] ([0x61, 0x62], [], .ground) = true := by
  native_decide

/-- An erase with a mode neither ECMA-48 nor xterm defines, which the terminal ignores, is
withheld: ED 4, EL 3, DECSED 4 and DECSEL 3. -/
example :
    withheldAllSplits profileVt (csiOf "4J") = true ∧
      withheldAllSplits profileVt (csiOf "3K") = true ∧
      withheldAllSplits profileVt (csiOf "?4J") = true ∧
      withheldAllSplits profileVt (csiOf "?3K") = true := by
  native_decide

/-- A PM is withheld, and still rings the bell, at once; SOS's content is data, and rings
nothing. -/
example :
    seenAllSplits profileVt [ESC, 0x5E, 0x61, BEL, 0x62, ESC, STFinal] ([BEL], [], .ground) = true ∧
      withheldAllSplits profileVt [ESC, 0x58, 0x61, BEL, 0x62, ESC, STFinal] = true := by
  native_decide

/-- xterm's resource query, which linger answers with nothing, and an XTGETTCAP request longer
than the scanner holds of one, which reaches no client and is not answered. -/
example :
    withheldAllSplits profileVt
        ([ESC, 0x50, 0x2B, 0x51] ++ "616c6c6f77".toUTF8.toList ++ [ESC, STFinal]) =
      true := by
  native_decide

example :
    withheldWhole profileVt
        ([ESC, 0x50, 0x2B, 0x71] ++ List.replicate dcsCap 0x34 ++ [ESC, STFinal]) =
      true := by
  native_decide

/-- A payload holding a C1 CSI and `c`, an 8-bit DA1 request, which a string keeps as data. -/
def apcPayload : Bytes := List.replicate 300 0x41 ++ [0x9B, 0x63] ++ List.replicate 300 0x42

/-- A kitty graphics command, an APC whose data starts with `G`, passes, and its twin with other
data is withheld. -/
def kittyApc : Bytes := [ESC, 0x5F, 0x47] ++ apcPayload ++ [ESC, STFinal]

def otherApc : Bytes := [ESC, 0x5F] ++ apcPayload ++ [ESC, STFinal]

example : passthroughWhole profileVt kittyApc = true := by native_decide

example : withheldWhole profileVt otherApc = true := by native_decide

def sixelPayload : Bytes := List.replicate 3000 0x23 ++ [0x9B, 0x63] ++ List.replicate 3000 0x7E

def sixel : Bytes := [ESC, 0x50, 0x71] ++ sixelPayload ++ [ESC, STFinal]

/-- Graphics protocols remain exact, including payloads larger than every candidate cap and bytes
that look like an owned query. -/
example : passthroughWhole profileVt sixel = true := by native_decide

/-- A sequence that crosses its cap: a hyperlink is held whole and released as it ends, and an OSC
of no number and a control sequence are withheld. -/
def longOsc : Bytes := osc ("8;;" ++ String.ofList (List.replicate oscCap 'a')) false

def longUnknownOsc : Bytes := [ESC, 0x5D] ++ List.replicate oscCap 0x41 ++ [BEL]

def longCsi : Bytes := [ESC, 0x5B] ++ List.replicate csiCap 0x30 ++ [0x7A]

example : passthroughWhole profileVt longOsc = true := by native_decide

/-- Whether the prefixes of `seq` of the lengths `is` show clients nothing, nor leave them anything
as the program's output ends past `oscCap` bytes: the scanner holds them whole. -/
def heldAt (v : Vt) (seq : Bytes) (is : List Nat) : Bool :=
  is.all fun i =>
    let r := feed v .ground (seq.take i)
    r.visible == [] && (i ≤ oscCap || (finish r.scan).1 == [])

/-- Whether no proper prefix of `seq` shows clients anything (`heldAt`). -/
def heldWhole (v : Vt) (seq : Bytes) : Bool := heldAt v seq (List.range seq.length)

example : heldWhole profileVt longOsc = true := by native_decide

example : withheldWhole profileVt longUnknownOsc = true := by native_decide

example : withheldWhole profileVt longCsi = true := by native_decide

/-! ### OSCs held whole

An OSC clients are shown is held whole past `oscCap` (`Scan.oscHeld`), of the kind its payload
gives (`Stream.oscKind`): a title by its number, a clipboard's set or an iTerm2 file as a data
string, and any other OSC clients are shown as a control string. A title is released as the
terminal read it, from the bytes it keeps (`Vt.oscKept`), or withheld when they do not decode;
past `holdCap` a data string streams and a control string is withheld whole, and neither asks. -/

example :
    Stream.oscKind "2;x".toUTF8.toList = some .title ∧
      Stream.oscKind "0;x".toUTF8.toList = some .title ∧
      Stream.oscKind "52;c;aGk=".toUTF8.toList = some .data ∧
      Stream.oscKind "1337;File=inline=1:aGk=".toUTF8.toList = some .data ∧
      Stream.oscKind "1337;MultipartFile=inline=1".toUTF8.toList = some .data ∧
      Stream.oscKind "1337;FilePart=aGk=".toUTF8.toList = some .data ∧
      Stream.oscKind "1337;FileEnd".toUTF8.toList = some .data ∧
      Stream.oscKind "8;;https://x".toUTF8.toList = some .control ∧
      Stream.oscKind "9;done".toUTF8.toList = some .control ∧
      Stream.oscKind "133;C;cmdline=ls".toUTF8.toList = some .control ∧
      Stream.oscKind "4;1;rgb:f/0/0".toUTF8.toList = some .control ∧
      Stream.oscKind "52;c;?".toUTF8.toList = none ∧
      Stream.oscKind "50;font".toUTF8.toList = none ∧ Stream.oscKind "x".toUTF8.toList = none := by
  native_decide

/-- The results of feeding `seq` from `v` in ground in chunks of `k` bytes, in order. -/
def fedChunks (v : Vt) (seq : Bytes) (k : Nat) : List (Result Vt) :=
  ((List.range ((seq.length + k - 1) / k)).foldl
          (fun (acc : Vt × Scan × List (Result Vt)) i =>
            let r := feed acc.1 acc.2.1 ((seq.drop (i * k)).take k)
            (r.vt, r.scan, r :: acc.2.2))
          (v, .ground, [])).2.2.reverse

/-- What clients are shown of `seq` fed in chunks of `k` bytes, whether it asks, and the scanner
after it. -/
def seenChunked (v : Vt) (seq : Bytes) (k : Nat) : Bytes × Bool × Scan :=
  let rs := fedChunks v seq k
  (rs.flatMap (·.visible), rs.any (·.asks), (rs.getLast?.map (·.scan)).getD .ground)

/-- A title longer than the terminal keeps is released as the terminal sets it, cut between
glyphs within the 2042 bytes of `Vt.Ref.titleCap`, and the same title the terminal shows is a
client's once it reads them. -/
def longTitle : Bytes := osc ("2;" ++ String.ofList (List.replicate 3000 'x')) false

def keptTitle : String := String.ofList (List.replicate 2042 'x')

example :
    seenAtSplit profileVt longTitle 0 = (osc ("2;" ++ keptTitle) false, [], .ground) ∧
      seenAtSplit profileVt longTitle 300 = (osc ("2;" ++ keptTitle) false, [], .ground) ∧
      seenAtSplit profileVt longTitle 3003 = (osc ("2;" ++ keptTitle) false, [], .ground) ∧
      (feed profileVt .ground longTitle).vt.windowTitle = keptTitle ∧
      ((Vt.init 80 24).feed (osc ("2;" ++ keptTitle) false)).windowTitle = keptTitle := by
  native_decide

example :
    heldAt profileVt longTitle [0, 3, 256, 257, 258, 1000, 2049, 2050, 2051, 2052, 3000, 3004] =
      true := by
  native_decide

/-- A title whose kept bytes cut a character short is released without it, as UTF-8 cut between
glyphs, and the terminal shows that title; a flag the cut would part is released and shown
without it. -/
def cutTitle : Bytes :=
  osc
    ("2;" ++ String.ofList (List.replicate (Vt.oscKept - 3) 'x') ++ "é" ++
      String.ofList (List.replicate 100 'x'))
    false

def flagTitle : Bytes :=
  osc
    ("2;" ++ String.ofList (List.replicate 2038 'x') ++ "🇫🇷" ++
      String.ofList (List.replicate 10 'x'))
    false

def flagKept : String := String.ofList (List.replicate 2038 'x')

example :
    seenAtSplit profileVt cutTitle 0 = (osc ("2;" ++ keptTitle) false, [], .ground) ∧
      seenAtSplit profileVt cutTitle 1000 = (osc ("2;" ++ keptTitle) false, [], .ground) ∧
      (feed profileVt .ground cutTitle).vt.windowTitle = keptTitle ∧
      seenAtSplit profileVt flagTitle 0 = (osc ("2;" ++ flagKept) false, [], .ground) ∧
      seenAtSplit profileVt flagTitle 2045 = (osc ("2;" ++ flagKept) false, [], .ground) ∧
      (feed profileVt .ground flagTitle).vt.windowTitle = flagKept := by
  native_decide

/-- A clipboard's set within `holdCap` is held whole and passes whole at its end, with BEL or ST;
past `holdCap` it streams, as an iTerm2 file does; and a hyperlink and a notification past it are
withheld whole, the notification asking nothing. -/
def clipOf (n : Nat) (st : Bool) : Bytes := osc ("52;c;" ++ String.ofList (List.replicate n 'A')) st

example :
    heldWhole profileVt (clipOf 300 true) = true ∧
      passthroughWhole profileVt (clipOf 300 true) = true ∧
      passthroughWhole profileVt (clipOf 300 false) = true := by
  native_decide

def bigClip : Bytes := clipOf 70000 false

def bigFile : Bytes := osc ("1337;File=inline=1:" ++ String.ofList (List.replicate 70000 'A')) true

def bigLink : Bytes := osc ("8;;" ++ String.ofList (List.replicate 70000 'a')) false

def bigNotice : Bytes := osc ("9;" ++ String.ofList (List.replicate 70000 'a')) true

example :
    seenChunked profileVt bigClip 4096 = (bigClip, false, .ground) ∧
      seenChunked profileVt bigFile 4096 = (bigFile, false, .ground) ∧
      seenChunked profileVt bigLink 4096 = ([], false, .ground) ∧
      seenChunked profileVt bigNotice 4096 = ([], false, .ground) := by
  native_decide

/-- The first `holdCap` bytes of a clipboard's set show clients nothing; the next byte releases
them with it. -/
example :
    (seenChunked profileVt (bigClip.take holdCap) 4096).1 = [] ∧
      (seenChunked profileVt (bigClip.take (holdCap + 1)) 4096).1 = bigClip.take (holdCap + 1) := by
  native_decide

/-- A clipboard's set whose base64 a program wrapped at 76 columns, a line feed between: the
clipboard takes the 80 characters without it, and clients are shown the set without it, with BEL
or ST. -/
def wrappedClip (st : Bool) : Bytes :=
  osc
    ("52;c;" ++ String.ofList (List.replicate 76 'Q') ++ "\n" ++
      String.ofList (List.replicate 4 'Q'))
    st

example :
    (feed profileVt .ground (wrappedClip false)).clips =
        [some { selection := "c", data := String.ofList (List.replicate 80 'Q') }] ∧
      (feed profileVt .ground (wrappedClip true)).clips =
        [some { selection := "c", data := String.ofList (List.replicate 80 'Q') }] ∧
      (feed profileVt .ground (wrappedClip false)).visible =
        osc ("52;c;" ++ String.ofList (List.replicate 80 'Q')) false ∧
      (feed profileVt .ground (wrappedClip true)).visible =
        osc ("52;c;" ++ String.ofList (List.replicate 80 'Q')) true := by
  native_decide

/-- A clipboard's set too long to hold is heard as a write too long to hold, `none`, an iTerm2 file
as none, and a set cancelled by CAN not at all. -/
example :
    (feed profileVt .ground bigClip).clips = [none] ∧
      (feed profileVt .ground bigFile).clips = [] ∧
      (feed profileVt .ground ((clipOf 10 false).dropLast ++ [0x18])).clips = [] := by
  native_decide

/-- A clipboard's set whose selections run past the first `oscCap - 2` payload bytes, on which the
scanner decides, its `;` among none of them, is held whole and passes whole at its end, and its
selections and data are heard. -/
def lateSelection : Bytes := osc ("52;" ++ String.ofList (List.replicate 300 'c') ++ ";aGk=") false

example :
    lateSelection.length = 311 ∧
      heldWhole profileVt lateSelection = true ∧
      (feed profileVt .ground lateSelection).visible = lateSelection ∧
      (feed profileVt .ground lateSelection).clips =
        [some { selection := String.ofList (List.replicate 300 'c'), data := "aGk=" }] := by
  native_decide

/-- An OSC 52 too long to hold whose first `oscCap - 2` payload bytes begin a set
(`clipBegins`) streams and is heard as a write too long to hold, `none`, whether or not a `;`
follows them. -/
def bigSelection (semi : Bool) : Bytes :=
  osc ("52;" ++ String.ofList (List.replicate 70000 'c') ++ if semi then ";aGk=" else "") false

example :
    seenChunked profileVt (bigSelection false) 4096 = (bigSelection false, false, .ground) ∧
      (feed profileVt .ground (bigSelection false)).clips = [none] ∧
      seenChunked profileVt (bigSelection true) 4096 = (bigSelection true, false, .ground) ∧
      (feed profileVt .ground (bigSelection true)).clips = [none] := by
  native_decide

/-! ### Rewrites

A token the terminal reads as other bytes reaches clients as those bytes, at every split: an SGR
keeps the attributes the model reads or a departure lists and drops the rest, a DECSET keeps the
modes that pass, in order, and either writes nothing when none remain; a designation of a set the
terminal reads as ASCII designates ASCII; a token written with a raised byte is lowered; a byte
that begins no character is the U+FFFD the terminal draws for it; REP is, for each row it takes,
the character it repeats and a REP of one fewer than its prints there, or a regional indicator
twice and a REP of two fewer; SUB is CAN and `␦`; DECSTBM with an explicit bottom of 0 is written
with the bottom omitted; and DECSCUSR 7 is the terminal's own shape, then steady. -/

example :
    seenAllSplits profileVt (csiOf "1;10m") (csiOf "1m", [], .ground) = true ∧
      withheldAllSplits profileVt (csiOf "10m") = true ∧
      seenAllSplits profileVt (csiOf "?25;9001h") (csiOf "?25h", [], .ground) = true ∧
      withheldAllSplits profileVt (csiOf "?9001h") = true ∧
      seenAllSplits profileVt [ESC, 0x28, 0x41] ([ESC, 0x28, 0x42], [], .ground) = true ∧
      seenAllSplits profileVt [ESC, 0x5B, 0xB1, 0x6D] (csiOf "1m", [], .ground) = true := by
  native_decide

example :
    seenAllSplits profileVt [0x61, ESC, 0x5B, 0x33, 0x62]
          ([0x61, 0x61] ++ csiOf "2b", [], .ground) =
        true ∧
      seenAllSplits profileVt [0x61, 0x1A] ([0x61, 0x18, 0xE2, 0x90, 0xA6], [], .ground) =
        true := by
  native_decide

/-- A REP of more than the terminal has cells, after `a` on a screen of eight: for each row it
takes, `a` and a REP of one fewer than its prints there, three, four and one, eight in all, as
many as the terminal repeats, so that no REP a client is shown wraps. -/
example :
    seenAllSplits (Vt.init 4 2) ([0x61] ++ csiOf "20b")
        ([0x61, 0x61] ++ csiOf "2b" ++ [0x61] ++ csiOf "3b" ++ [0x61], [], .ground) =
      true := by
  native_decide

/-- A REP after a combining mark, `e` then U+0301: `e`, which a mark leaves for REP, then a REP of
two, so that a client that holds the mark for REP, as tmux does, draws the `e`s the terminal
draws. -/
example :
    seenAllSplits profileVt ([0x65, 0xCC, 0x81] ++ csiOf "3b")
        ([0x65, 0xCC, 0x81, 0x65] ++ csiOf "2b", [], .ground) =
      true := by
  native_decide

/-- A REP after a flag, U+1F1EB then U+1F1F7: the flag, then U+1F1EB, the character the terminal
holds for REP once the second joins the first, as the mediator shows it at every split and as
`Stream.visible` states it. -/
example :
    seenAllSplits (Vt.init 4 1) ([0xF0, 0x9F, 0x87, 0xAB, 0xF0, 0x9F, 0x87, 0xB7] ++ csiOf "1b")
          ([0xF0, 0x9F, 0x87, 0xAB, 0xF0, 0x9F, 0x87, 0xB7, 0xF0, 0x9F, 0x87, 0xAB], [], .ground) =
        true ∧
      Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes Vt.getSlots
          Vt.repeats (Vt.init 4 1)
          [.char (Char.ofNat 0x1F1EB), .char (Char.ofNat 0x1F1F7), .csi none [1] 0x62] =
        [0xF0, 0x9F, 0x87, 0xAB, 0xF0, 0x9F, 0x87, 0xB7, 0xF0, 0x9F, 0x87, 0xAB] :=
  ⟨by native_decide, by decide +kernel⟩

/-- A REP of three after a regional indicator alone, U+1F1E6, whose first print joins it as a flag
and whose other two make a second: U+1F1E6 twice, then a REP of one, as the mediator shows it at
every split, from which a client a repaint restored, which holds the terminal's cells and cursor
and no character for REP, draws the two flags the terminal draws, pens and all. -/
example :
    seenAllSplits (Vt.init 4 1) ([0xF0, 0x9F, 0x87, 0xA6] ++ csiOf "3b")
          ([0xF0, 0x9F, 0x87, 0xA6, 0xF0, 0x9F, 0x87, 0xA6, 0xF0, 0x9F, 0x87, 0xA6] ++ csiOf "1b",
            [], .ground) =
        true ∧
      (((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6, 0x1B, 0x5B, 0x33, 0x62]).getRow 0).toList.map
          (fun c => (c.base, c.marks, c.width)) =
        [(Char.ofNat 0x1F1E6, [Char.ofNat 0x1F1E6], 2), (' ', [], 0),
          (Char.ofNat 0x1F1E6, [Char.ofNat 0x1F1E6], 2), (' ', [], 0)] ∧
      ((Vt.feed { (Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6] with last := none }
                  (Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
                    Vt.getSlots Vt.repeats ((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6])
                    [.csi none [3] 0x62])).getRow
              0).toList.map
          (fun c => (c.base, c.marks, c.width)) =
        [(Char.ofNat 0x1F1E6, [Char.ofNat 0x1F1E6], 2), (' ', [], 0),
          (Char.ofNat 0x1F1E6, [Char.ofNat 0x1F1E6], 2), (' ', [], 0)] ∧
      (Vt.feed { (Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6] with last := none }
              (Stream.visible Vt.feed Vt.colCount Vt.rowCount Vt.getRow Vt.cursorPos Vt.getModes
                Vt.getSlots Vt.repeats ((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6])
                [.csi none [3] 0x62])).getRow
          0 =
        ((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6, 0x1B, 0x5B, 0x33, 0x62]).getRow 0 ∧
      ({ (Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6] with last := none } : Vt).grid =
        ((Vt.init 4 1).feed (synced ((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6]))).grid ∧
      ({ (Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6] with last := none } : Vt).cursor =
        ((Vt.init 4 1).feed (synced ((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6]))).cursor ∧
      ({ (Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6] with last := none } : Vt).last =
        ((Vt.init 4 1).feed (synced ((Vt.init 4 1).feed [0xF0, 0x9F, 0x87, 0xA6]))).last :=
  ⟨by native_decide, by decide +kernel, by decide +kernel, by native_decide, by native_decide⟩

/-- A REP that crosses the line's end, after `12345678x` on a row of ten: `x` alone for the one
print left in the row, then `x` and a REP of three on the next, so that a client whose REP stops
at the line's end, as VTE's and tmux's do, draws the four the terminal draws there. -/
example :
    seenAllSplits (Vt.init 10 2) ("12345678x".toUTF8.toList ++ csiOf "5b")
        ("12345678x".toUTF8.toList ++ [0x78, 0x78] ++ csiOf "3b", [], .ground) =
      true := by
  native_decide

/-- DECSTBM with an explicit bottom of 0, which the terminal reads as the last row and VTE and tmux
as 1, refusing the region: `2;0r` as `2r`, and `0;0r` and `;0r` as `r`; with the bottom omitted
or not 0, as written. -/
example :
    seenAllSplits profileVt (csiOf "2;0r") (csiOf "2r", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "0;0r") (csiOf "r", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf ";0r") (csiOf "r", [], .ground) = true ∧
      passthroughAllSplits profileVt (csiOf "2r") = true ∧
      passthroughAllSplits profileVt (csiOf "2;5r") = true := by
  native_decide

/-- DECSCUSR 7, which no standard defines and xterm alone reads, as its resources' cursor: as the
terminal reads it, its own shape (`0 SP q`), then steady (`?12l`). -/
example :
    seenAllSplits profileVt (csiOf "7 q") (csiOf "0 q" ++ csiOf "?12l", [], .ground) = true := by
  native_decide

/-- DECSCUSR by its first parameter, as the terminal reads it: with none, which kitty reads as 1,
as `0 SP q`; with several, which Ghostty and kitty ignore, as its first alone, `1;2`, `1:2` and
`1;` as `1 SP q`, `;5` as `0 SP q` and `7;1` as 7 is; `9;1` withheld, as 9 is; and with one, a
zero-led one among them, as written. Under a steady bar the terminal reads each as what clients
are shown. -/
example :
    seenAllSplits profileVt (csiOf " q") (csiOf "0 q", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "1;2 q") (csiOf "1 q", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "1:2 q") (csiOf "1 q", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "1; q") (csiOf "1 q", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf ";5 q") (csiOf "0 q", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "7;1 q") (csiOf "0 q" ++ csiOf "?12l", [], .ground) = true ∧
      withheldAllSplits profileVt (csiOf "9;1 q") = true ∧
      passthroughAllSplits profileVt (csiOf "0 q") = true ∧
      passthroughAllSplits profileVt (csiOf "01 q") = true ∧
      passthroughAllSplits profileVt (csiOf "6 q") = true ∧
      ((profileVt.feed (csiOf "6 q")).feed (csiOf " q")).modes ==
        ((profileVt.feed (csiOf "6 q")).feed (csiOf "0 q")).modes ∧
      ((profileVt.feed (csiOf "6 q")).feed (csiOf "1;2 q")).modes ==
        ((profileVt.feed (csiOf "6 q")).feed (csiOf "1 q")).modes ∧
      ((profileVt.feed (csiOf "6 q")).feed (csiOf ";5 q")).modes ==
        ((profileVt.feed (csiOf "6 q")).feed (csiOf "0 q")).modes := by
  native_decide

/-- SCORC with parameters, which the terminal reads as SCORC, as DEC STD 070 ignores a parameter a
function does not implement: `1u`, `0u`, `1;2u` and `1:2u` shown as `u`, and `u` as written; and
after DECSC and a print the terminal restores the cursor for `1u` as for `u`. -/
example :
    seenAllSplits profileVt (csiOf "1u") (csiOf "u", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "0u") (csiOf "u", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "1;2u") (csiOf "u", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "1:2u") (csiOf "u", [], .ground) = true ∧
      passthroughAllSplits profileVt (csiOf "u") = true ∧
      ((profileVt.feed ([ESC, 0x37] ++ "ab".toUTF8.toList)).feed (csiOf "1u")).cursorPos ==
        ((profileVt.feed ([ESC, 0x37] ++ "ab".toUTF8.toList)).feed (csiOf "u")).cursorPos := by
  native_decide

/-- An SGR rewritten to what the terminal reads in it, `58;5;38;5;300`: the underline's colour,
entry 38 of the palette, blink, and 300, which is no attribute, shown as `58:5:38;5`; and the
terminal reads the two alike, 58 and its colour as one attribute. -/
example :
    seenAllSplits profileVt (csiOf "58;5;38;5;300m") (csiOf "58:5:38;5m", [], .ground) = true ∧
      ((profileVt.feed (csiOf "58;5;38;5;300m")).pen == (profileVt.feed (csiOf "58:5:38;5m")).pen) =
        true := by
  native_decide

/-- 58 reaches clients in its colon form, which xterm 414 skips and kitty, VTE and tmux read as the
same colour, the rest of its SGR as linger writes it: `58;5;1` as `58:5:1`, and `58;2;255;0;0` as
`58:2::255:0:0`, with its colour space empty, so that `1;58;2;255;0;0;4` is `1;58:2::255:0:0;4`;
`58:2:0:1:2:3`, whose colour space VTE 0.84.3 rejects, and `58:2:1:2:3` as `58:2::1:2:3`; and its
colon forms as written. The terminal reads each pair alike. -/
example :
    seenAllSplits profileVt (csiOf "58;5;1m") (csiOf "58:5:1m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "58;2;255;0;0m") (csiOf "58:2::255:0:0m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "1;58;2;255;0;0;4m")
          (csiOf "1;58:2::255:0:0;4m", [], .ground) =
        true ∧
      seenAllSplits profileVt (csiOf "58:2:0:1:2:3m") (csiOf "58:2::1:2:3m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "58:2:1:2:3m") (csiOf "58:2::1:2:3m", [], .ground) = true ∧
      passthroughAllSplits profileVt (csiOf "58:5:1m") = true ∧
      passthroughAllSplits profileVt (csiOf "58:2::255:0:0m") = true ∧
      ((profileVt.feed (csiOf "1;58;2;255;0;0;4m")).pen ==
          (profileVt.feed (csiOf "1;58:2::255:0:0;4m")).pen) =
        true := by
  native_decide

/-- A colour with too few sub-parameters, `58:5;1`, `38:5;1` and `58:2;3;9;7`, is skipped with
them, as xterm, kitty, VTE and tmux read it, and the rest is read as attributes, which clients are
shown alone: bold, and italic, struck through and inverse. -/
example :
    seenAllSplits profileVt (csiOf "58:5;1m") (csiOf "1m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "38:5;1m") (csiOf "1m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "58:2;3;9;7m") (csiOf "3;9;7m", [], .ground) = true ∧
      ((profileVt.feed (csiOf "58:5;1m")).pen == (profileVt.feed (csiOf "1m")).pen) = true ∧
      ((profileVt.feed (csiOf "38:5;1m")).pen == (profileVt.feed (csiOf "1m")).pen) = true := by
  native_decide

/-- 25 bolds after `58;2;1;2;3`: 30 parameters, which an empty colour space would take to 31, past
what the terminal reads, so 58's colour is written without one, `58:2:1:2:3`. -/
def boldAfter58 (head : String) : Bytes :=
  csiOf (head ++ String.join (List.replicate 25 ";1") ++ "m")

example :
    seenAllSplits profileVt (boldAfter58 "58;2;1;2;3") (boldAfter58 "58:2:1:2:3", [], .ground) =
        true ∧
      ((profileVt.feed (boldAfter58 "58;2;1;2;3")).pen == (profileVt.feed (csiOf "1m")).pen) =
        true := by
  native_decide

/-! ### Every spelling within the cap

A control sequence written as its bytes, whether or not its numbers write it so, is held to its
final byte within `csiCap` bytes and shown as its verdict has it: an empty parameter, a zero-led
one and an intermediate byte as written, where the terminal reads them as a client does; an SGR
with an empty or zero-led parameter or a sub-parameter rewritten to the SGR the terminal reads;
and an intermediate byte the terminal reads nothing for withheld. The longest sequence the
scanner holds is still read whole, and one byte more is read from the terminal's collector
(below). -/

example :
    passthroughAllSplits profileVt (csiOf ";5H") = true ∧
      passthroughAllSplits profileVt (csiOf "05A") = true ∧
      passthroughAllSplits profileVt (csiOf "2 q") = true ∧
      seenAllSplits profileVt (csiOf "01m") (csiOf "1m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf ";1m") (csiOf "0;1m", [], .ground) = true ∧
      seenAllSplits profileVt (csiOf "38:5:1m") (csiOf "38;5;1m", [], .ground) = true ∧
      withheldAllSplits profileVt (csiOf "1 z") = true := by
  native_decide

/-- The longest control sequence the scanner holds, `csiCap` bytes with its `ESC [`, then its final
byte: 189 zeros then `1 m`, which the terminal reads as `CSI 1 m`. -/
def longestCsi : Bytes := [ESC, 0x5B] ++ List.replicate (csiCap - 3) 0x30 ++ [0x31, 0x6D]

example :
    (longestCsi.length = csiCap + 1) ∧
      seenAllSplits profileVt longestCsi (csiOf "1m", [], .ground) = true ∧
      seenAllSplits profileVt ([ESC, 0x5B, 0x30] ++ longestCsi.drop 2) (csiOf "1m", [], .ground) =
        true := by
  native_decide

/-! ### Past the cap

A control sequence longer than `csiCap` bytes, of which the scanner holds nothing, is read at its
final byte from the terminal's collector, its parameters numbers within the terminal's caps, and
shown as the terminal read it (`Stream.longVerdict`), however long its padding: an SGR 1 as
`CSI 1 m`, DECSCUSR as `CSI 3 SP q` and a REP as the character it repeats, then a REP of one
fewer; and withheld as its reading says: xterm's key modifiers (`CSI > 4 ; 2 m`), which padding
does not get past, a sequence of 31 parameters and one with a parameter byte after an
intermediate byte, which no terminal acts on, and a request the terminal owns, which it answers
with nothing. A control within it reaches clients at once. -/

/-- `n` zeros, the padding that lengthens a parameter. -/
def zeros (n : Nat) : Bytes := List.replicate n 0x30

/-- `ESC [`, the text `pre`, `n` zeros and the text `post`: a control sequence padded past the
cap. -/
def padded (pre : String) (n : Nat) (post : String) : Bytes :=
  csiOf pre ++ zeros n ++ post.toUTF8.toList

example :
    seenAllSplits profileVt (padded "" 200 "1m") (csiOf "1m", [], .ground) = true ∧
      seenAllSplits profileVt (padded "" 200 "3 q") (csiOf "3 q", [], .ground) = true ∧
      seenAllSplits profileVt (padded "" 200 "1\x07;2H") ([BEL] ++ csiOf "1;2H", [], .ground) =
        true := by
  native_decide

example : withheldAllSplits profileVt (padded ">" 200 "4;2m") = true := by native_decide

example :
    withheldAllSplits profileVt (padded "" 200 ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;!p") = true ∧
      withheldAllSplits profileVt (padded "" 200 " 3q") = true ∧
      withheldAllSplits profileVt (padded "?" 200 "6n") = true := by
  native_decide

/-- A REP past the cap, after `a`, which it repeats: `a` then a REP of four, and with its `b`
raised to 8 bits, which the terminal reads folded, the same. -/
example :
    seenAllSplits profileVt ([0x61] ++ padded "" 200 "5b")
          ([0x61, 0x61] ++ csiOf "4b", [], .ground) =
        true ∧
      seenAllSplits profileVt ([0x61] ++ (padded "" 200 "5b").dropLast ++ [0xE2])
          ([0x61, 0x61] ++ csiOf "4b", [], .ground) =
        true := by
  native_decide

/-- `65535` 30 times, separated by `;`: the parameters of the longest control sequence of 30
parameters the terminal reads, 179 bytes. -/
def maxParams : Bytes :=
  (List.replicate 29 [0x36, 0x35, 0x35, 0x33, 0x35, 0x3B]).flatten ++ [0x36, 0x35, 0x35, 0x33, 0x35]

/-- Why `csiCap` is 192, not 128: CUP with 30 parameters of 65535, a token of 182 bytes, would
take the long path past a cap of 128, whose verdict would rewrite it to its own bytes, where
`rewrites_of` has a rewrite differ from them. Within 192 the scanner holds it, and clients are
shown it as written. -/
example :
    (Stream.Token.seq maxParams [] 0x48).Ok ∧
      (Stream.Token.seq maxParams [] 0x48).bytes.length = 182 ∧
      ¬2 + maxParams.length ≤ 128 ∧
      (match Stream.longVerdict (Stream.Csi.read maxParams) 0x48 with
        | .rewrites b => b == (Stream.Token.seq maxParams [] 0x48).bytes
        | _ => false) =
        true ∧
      (Stream.Token.seq maxParams [] 0x48).passes = true := by
  constructor
  · unfold Stream.Token.Ok; decide +kernel
  · decide +kernel

/-! ### Bytes that begin no character

A byte that begins no UTF-8 character, `80` to `C1` or from `F5`, reaches clients as the U+FFFD
linger's terminal draws for it, and a character cut short as the one U+FFFD the terminal draws for
the bytes read of it, so that every client draws as many U+FFFD as the terminal, whatever its own
decoder: `E2 82 41`, read per maximal subpart as Unicode §3.9 has it, is one U+FFFD and `A`, and
read byte by byte two and `A`. -/

/-- U+FFFD's UTF-8. -/
def fffd : Bytes := [0xEF, 0xBF, 0xBD]

/-- How many U+FFFD the bytes hold, as characters. -/
def fffds : Bytes → Nat
  | 0xEF :: 0xBF :: 0xBD :: rest => fffds rest + 1
  | _ :: rest => fffds rest
  | [] => 0

/-- How many U+FFFD the terminal draws on its first row. -/
def drawnFffds (v : Vt) : Nat := ((v.getRow 0).toList.filter (·.base == '\uFFFD')).length

/-- At every split, the bytes are shown as the U+FFFD the terminal draws and as UTF-8 every
decoder reads alike, and the terminal draws as many as clients are shown. -/
def fffdsAtSplit (v : Vt) (seq : Bytes) (i : Nat) : Nat × Nat × Bool :=
  let a := feed v .ground (seq.take i)
  let b := feed a.vt a.scan (seq.drop i)
  let shown := a.visible ++ b.visible
  (fffds shown, drawnFffds b.vt, (String.fromUTF8? ⟨shown.toArray⟩).isSome)

def fffdsAllSplits (v : Vt) (seq : Bytes) (n : Nat) : Bool :=
  (List.range (seq.length + 1)).all fun i => fffdsAtSplit v seq i == (n, n, true)

example :
    seenAllSplits profileVt [0x61, 0x80, 0x62] ([0x61] ++ fffd ++ [0x62], [], .ground) = true ∧
      seenAllSplits profileVt [0xFF] (fffd, [], .ground) = true ∧
      seenAllSplits profileVt [0xC0, 0x41] (fffd ++ [0x41], [], .ground) = true := by
  native_decide

example :
    seenAllSplits (Vt.init 8 1) [0xE2, 0x82, 0x41] (fffd ++ [0x41], [], .ground) = true ∧
      fffdsAllSplits (Vt.init 8 1) [0xE2, 0x82, 0x41] 1 = true := by
  native_decide

/-- `F0 80 80` is three, as the terminal reads them: `F0` takes no `80`. A whole character passes as
written. -/
example :
    fffdsAllSplits (Vt.init 8 1) [0xF0, 0x80, 0x80] 3 = true ∧
      passthroughAllSplits profileVt [0xE2, 0x82, 0xAC] = true := by
  native_decide

/-! ### XTGETTCAP echo cannot inject a command

The reply is written into the child's own input, and the request is untrusted
child output, so a raw echo of a payload carrying a CR let a `cat` of a hostile
file run a command (`feed_replies_noNl` is the invariant; these pin the concrete
behavior). A well-formed hex request is echoed unchanged; a malicious one loses
its line terminator. -/

/-- ESC P + q <hex> ESC \ — a genuine capability request, hex-encoded. -/
def goodXtget : Bytes := [ESC, 0x50, 0x2B, 0x71, 0x35, 0x34, 0x34, 0x65, ESC, STFinal]

/-- ESC P + q 5 4 CR ; i d > x CR ESC \ — the payload smuggles a CR and a
command, as a hostile file would. -/
def evilXtget : Bytes :=
  [ESC, 0x50, 0x2B, 0x71, 0x35, 0x34, 0x0D, 0x3B, 0x69, 0x64, 0x3E, 0x78, 0x0D, ESC, STFinal]

/-- The hex request round-trips: every legal byte is preserved. -/
example :
    (feed profileVt .ground goodXtget).replies =
      [ESC, 0x50, 0x30, 0x2B, 0x72, 0x35, 0x34, 0x34, 0x65, ESC, STFinal] := by
  native_decide

/-- The malicious request cannot commit a line: the CR and the non-hex i, >, x are gone. -/
example :
    (feed profileVt .ground evilXtget).replies =
      [ESC, 0x50, 0x30, 0x2B, 0x72, 0x35, 0x34, 0x3B, 0x64, ESC, STFinal] := by
  native_decide

/-- Non-vacuity: the raw payload really did contain the injected CR. -/
example : evilXtget.contains 0x0D = true := by native_decide

/-! ### A program that asks for someone

What a chunk hears, split at every byte: a bell rings in ground, after ESC, inside a control
sequence and inside a DCS, PM or APC string, and nowhere else, not inside SOS, whose content is
data; the BEL that ends an OSC rings nothing; a notification asks with its
text, ended by BEL or ST; a ConEmu sub-command asks nothing; and a notification past the cap is
heard as it ends, as the scanner releases it whole, its text cut to its first `oscCap` bytes. A
notification still passes through unchanged. -/

/-- Whether the chunk split at `i` asks, and the last notification it posts. -/
def heardAtSplit (v : Vt) (seq : Bytes) (i : Nat) : Bool × Option Bytes :=
  let a := feed v .ground (seq.take i)
  let b := feed a.vt a.scan (seq.drop i)
  (a.asks || b.asks, b.notice.or a.notice)

/-- Whether every split of the chunk hears `expected`. -/
def heardAllSplits (v : Vt) (seq : Bytes) (expected : Bool × Option Bytes) : Bool :=
  (List.range (seq.length + 1)).all fun i => heardAtSplit v seq i == expected

example : heardAllSplits profileVt [0x61, BEL, 0x62] (true, none) = true := by native_decide

example : heardAllSplits profileVt [ESC, BEL] (true, none) = true := by native_decide

example : heardAllSplits profileVt [ESC, 0x5B, 0x31, BEL, 0x6D] (true, none) = true := by
  native_decide

example : heardAllSplits profileVt (osc "2;title" false) (false, none) = true := by native_decide

example :
    heardAllSplits profileVt [ESC, 0x5F, 0x61, BEL, 0x62, ESC, STFinal] (true, none) = true := by
  native_decide

example : heardAllSplits profileVt [ESC, 0x50, 0x71, BEL, ESC, STFinal] (true, none) = true := by
  native_decide

example : heardAllSplits profileVt [ESC, 0x5E, 0x61, BEL, ESC, STFinal] (true, none) = true := by
  native_decide

example :
    heardAllSplits profileVt [ESC, 0x58, 0x61, BEL, 0x62, ESC, STFinal] (false, none) = true := by
  native_decide

/-- `ESC BEL` ends an OSC as ST does, and rings nothing. -/
example : heardAllSplits profileVt [ESC, 0x5D, 0x32, 0x3B, ESC, BEL] (false, none) = true := by
  native_decide

example :
    heardAllSplits profileVt (osc "9;edit src/Foo.lean?" false)
        (true, some "edit src/Foo.lean?".toUTF8.toList) =
      true := by
  native_decide

example :
    heardAllSplits profileVt (osc "9;done" true) (true, some "done".toUTF8.toList) = true := by
  native_decide

example : heardAllSplits profileVt (osc "9;4;1;50" false) (false, none) = true := by native_decide

example : heardAllSplits profileVt (osc "9;10;x" true) (false, none) = true := by native_decide

example : heardAllSplits profileVt (osc "9;5" false) (true, some [0x35]) = true := by native_decide

example :
    heardAllSplits profileVt (osc "777;notify;Claude;needs you; now" true)
        (true, some "Claude: needs you; now".toUTF8.toList) =
      true := by
  native_decide

example :
    heardAllSplits profileVt (osc "777;notify;;body" false) (true, some "body".toUTF8.toList) =
      true := by
  native_decide

example : heardAllSplits profileVt (osc "777;other;x" false) (false, none) = true := by
  native_decide

/-- The last of two notifications in a chunk is the one it posts. -/
example :
    heardAllSplits profileVt (osc "9;first" false ++ [0x78] ++ osc "9;second" true)
        (true, some "second".toUTF8.toList) =
      true := by
  native_decide

/-- A notification passes through to clients unchanged. -/
example : passthroughAllSplits profileVt (osc "9;edit src/Foo.lean?" false) = true := by
  native_decide

/-- A notification longer than the scanner holds: `ESC ] 9 ;` and 300 letters. -/
def longNotice : Bytes := osc ("9;" ++ String.ofList (List.replicate 300 'a')) false

/-- It still asks as it ends, with the letters within its first `oscCap` bytes, `oscCap` bytes less
`ESC ] 9 ;`, and passes through whole. -/
example :
    heardAllSplits profileVt longNotice (true, some (List.replicate (oscCap - 4) 0x61)) = true := by
  native_decide

example : passthroughWhole profileVt longNotice = true := by native_decide

/-! ### A program's progress

What a chunk reports of its program's progress, split at every byte: ConEmu's `9;4` with each
state from 0 to 4, ended by BEL or ST, with or without a percentage and the `;` an agent's hook
writes after the state; nothing from another state, another `9;` sub-command, a notification or
a title; and the last report of two. A report still passes through unchanged, and it asks
nothing. -/

/-- The progress report the chunk split at `i` completes last. -/
def progressAtSplit (v : Vt) (seq : Bytes) (i : Nat) : Option (Option Progress) :=
  let a := feed v .ground (seq.take i)
  (feed a.vt a.scan (seq.drop i)).progress.or a.progress

/-- Whether every split of the chunk reports `expected`. -/
def progressAllSplits (v : Vt) (seq : Bytes) (expected : Option (Option Progress)) : Bool :=
  (List.range (seq.length + 1)).all fun i => progressAtSplit v seq i == expected

example : progressAllSplits profileVt (osc "9;4;3;" false) (some (some .indeterminate)) = true := by
  native_decide

example : progressAllSplits profileVt (osc "9;4;0;" false) (some none) = true := by native_decide

example : progressAllSplits profileVt (osc "9;4;0" true) (some none) = true := by native_decide

example : progressAllSplits profileVt (osc "9;4;1;50" false) (some (some .normal)) = true := by
  native_decide

example : progressAllSplits profileVt (osc "9;4;2" true) (some (some .error)) = true := by
  native_decide

example : progressAllSplits profileVt (osc "9;4;4;10" false) (some (some .paused)) = true := by
  native_decide

example : progressAllSplits profileVt (osc "9;4;5" false) none = true := by native_decide

example : progressAllSplits profileVt (osc "9;4;33" false) none = true := by native_decide

example : progressAllSplits profileVt (osc "9;4" false) none = true := by native_decide

example : progressAllSplits profileVt (osc "9;10;3" false) none = true := by native_decide

example : progressAllSplits profileVt (osc "9;done" false) none = true := by native_decide

example : progressAllSplits profileVt (osc "2;9;4;3" false) none = true := by native_decide

example :
    progressAllSplits profileVt (osc "9;4;3;" false ++ [0x78] ++ osc "9;4;0;" true) (some none) =
      true := by
  native_decide

/-- A progress report passes through to clients unchanged, and asks nothing. -/
example : passthroughAllSplits profileVt (osc "9;4;3;" false) = true := by native_decide

example : heardAllSplits profileVt (osc "9;4;3;" false) (false, none) = true := by native_decide

/-! ### Lines that enter the history

Whether a chunk adds lines to the history, split at every byte: lines past the bottom of the
screen do, and a line rewritten in place with CR, a title, a cursor move and an erase of the
screen do not; nor does anything on the alternate screen, which keeps no history. -/

/-- Whether the chunk split at `i` adds lines to the history. -/
def linesAtSplit (v : Vt) (seq : Bytes) (i : Nat) : Bool :=
  let a := feed v .ground (seq.take i)
  a.lines || (feed a.vt a.scan (seq.drop i)).lines

/-- Whether every split of the chunk adds lines as `expected` says. -/
def linesAllSplits (v : Vt) (seq : Bytes) (expected : Bool) : Bool :=
  (List.range (seq.length + 1)).all fun i => linesAtSplit v seq i == expected

/-- A terminal two rows tall. -/
def shortVt : Vt := Vt.init 4 2

example : linesAllSplits shortVt [0x61, 0x0D, 0x0A, 0x62, 0x0D, 0x0A, 0x63] true = true := by
  native_decide

example : linesAllSplits shortVt [0x61, 0x0D, 0x0A, 0x62] false = true := by native_decide

example :
    linesAllSplits shortVt ([0x0D, 0x61, 0x0D, 0x62, 0x0D, 0x63] ++ osc "0;spin" false) false =
      true := by
  native_decide

example : linesAllSplits shortVt [ESC, 0x5B, 0x32, 0x4A, ESC, 0x5B, 0x48, 0x78] false = true := by
  native_decide

/-- On the alternate screen, lines past its bottom enter no history. -/
example :
    linesAllSplits (shortVt.feed [ESC, 0x5B, 0x3F, 0x31, 0x30, 0x34, 0x39, 0x68])
        [0x0A, 0x0A, 0x0A, 0x0A] false =
      true := by
  native_decide

/-- A full history still tells each new line: it moves its oldest row out. -/
example : (feed (shortVt.feed (List.replicate (sbCap + 4) 0x0A)) .ground [0x0A]).lines = true := by
  native_decide

/-! ### A shell's marks

What a chunk's marks are, split at every byte: each of `A`, `B`, `C` and `D`, ended by BEL or ST,
with or without parameters; a `C`'s command line from `cmdline_url=`, %-decoded, and from
`cmdline=`, unquoted as bash's and zsh's `printf %q` quote it, as each shell here wrote it; a `D`'s
status when its first parameter is a number; nothing from another letter or another OSC. A value
that stops decoding gives what was read before it, not whole, and a mark past the cap is heard as
the scanner releases it, its command line cut to what the scanner held and not whole. A mark still
passes through unchanged. -/

/-- The marks the chunk split at `i` completes. -/
def marksAtSplit (v : Vt) (seq : Bytes) (i : Nat) : List Mark :=
  let a := feed v .ground (seq.take i)
  a.marks ++ (feed a.vt a.scan (seq.drop i)).marks

/-- Whether every split of the chunk completes `expected`. -/
def marksAllSplits (v : Vt) (seq : Bytes) (expected : List Mark) : Bool :=
  (List.range (seq.length + 1)).all fun i => marksAtSplit v seq i == expected

/-- A command line from its text. -/
def line (text : String) (whole : Bool := true) : Cmdline := { bytes := text.toUTF8.toList, whole }

example : marksAllSplits profileVt (osc "133;A" false) [.prompt] = true := by native_decide

example : marksAllSplits profileVt (osc "133;A;click_events=1" true) [.prompt] = true := by
  native_decide

example : marksAllSplits profileVt (osc "133;B" false) [.input] = true := by native_decide

example : marksAllSplits profileVt (osc "133;C" true) [.runs {}] = true := by native_decide

example :
    marksAllSplits profileVt (osc "133;C;cmdline_url=true" false) [.runs (line "true")] = true := by
  native_decide

/-- fish 4.9's `string escape --style=url`, as it encodes a command line here. -/
example :
    marksAllSplits profileVt
        (osc
          "133;C;cmdline_url=make%20test%3B%20echo%20%24HOME%20%C3%A9%20~/x%20a%2Bb%20100%25%20%22q%22%20%28p%29"
          true)
        [.runs (line "make test; echo $HOME é ~/x a+b 100% \"q\" (p)")] =
      true := by
  native_decide

/-- zsh 5.8's `printf %q` of the same line. -/
example :
    marksAllSplits profileVt
        (osc
          "133;C;cmdline=make\\ test\\;\\ echo\\ \\$HOME\\ é\\ ~/x\\ a+b\\ 100%\\ \\\"q\\\"\\ \\(p\\)"
          false)
        [.runs (line "make test; echo $HOME é ~/x a+b 100% \"q\" (p)")] =
      true := by
  native_decide

/-- bash's `printf %q` of a line with controls, one `$'…'` word, and zsh's, one per character. -/
example :
    marksAllSplits profileVt (osc "133;C;cmdline=$'a\\tb\\nc\\Ed'" true)
          [.runs (line "a\tb\nc\x1bd")] =
        true ∧
      marksAllSplits profileVt (osc "133;C;cmdline=a$'\\t'b$'\\n'c$'\\033'd" false)
          [.runs (line "a\tb\nc\x1bd")] =
        true := by
  native_decide

/-- An empty command line, as `%q` quotes it. -/
example : marksAllSplits profileVt (osc "133;C;cmdline=''" false) [.runs (line "")] = true := by
  native_decide

/-- Parameters before and after the command line. -/
example :
    marksAllSplits profileVt (osc "133;C;cmdline_url=ls;aid=1" false) [.runs (line "ls")] = true ∧
      marksAllSplits profileVt (osc "133;C;aid=1;cmdline=ls" true) [.runs (line "ls")] = true := by
  native_decide

/-- A value that stops decoding gives what was read before it, not whole. -/
example :
    marksAllSplits profileVt (osc "133;C;cmdline_url=make%2" false) [.runs (line "make" false)] =
        true ∧
      marksAllSplits profileVt (osc "133;C;cmdline=make test" false) [.runs (line "make" false)] =
        true ∧
      marksAllSplits profileVt (osc "133;C;cmdline='make" true) [.runs (line "make" false)] =
        true := by
  native_decide

example :
    marksAllSplits profileVt (osc "133;D;0" false) [.finished (some 0)] = true ∧
      marksAllSplits profileVt (osc "133;D" true) [.finished none] = true ∧
      marksAllSplits profileVt (osc "133;D;130;aid=7" false) [.finished (some 130)] = true ∧
      marksAllSplits profileVt (osc "133;D;x" false) [.finished none] = true ∧
      marksAllSplits profileVt (osc "133;D;" false) [.finished none] = true := by
  native_decide

/-- Another letter, a letter followed by more than parameters, another OSC and a notification
are no mark. -/
example :
    marksAllSplits profileVt (osc "133;E" false) [] = true ∧
      marksAllSplits profileVt (osc "133;AB" false) [] = true ∧
      marksAllSplits profileVt (osc "1330;A" false) [] = true ∧
      marksAllSplits profileVt (osc "2;133;A" true) [] = true ∧
      marksAllSplits profileVt (osc "9;133;D;0" false) [] = true := by
  native_decide

/-- A command's marks in one chunk, around its output, in order. -/
example :
    marksAllSplits profileVt
        (osc "133;C;cmdline_url=ls" false ++ "out\r\n".toUTF8.toList ++ osc "133;D;0" true ++
          osc "133;A" false)
        [.runs (line "ls"), .finished (some 0), .prompt] =
      true := by
  native_decide

/-- A mark passes through to clients unchanged. -/
example : passthroughAllSplits profileVt (osc "133;C;cmdline_url=true" false) = true := by
  native_decide

/-- A mark longer than the scanner holds: `ESC ] 133;C;cmdline_url=` and 300 letters. -/
def longMark : Bytes := osc ("133;C;cmdline_url=" ++ String.ofList (List.replicate 300 'a')) false

/-- It is still heard as it ends, as the scanner releases it whole, with the letters within its
first `oscCap` bytes, `oscCap` bytes less `ESC ]` and the 18 bytes before the line, not whole; and
passes through whole. -/
example :
    marksAllSplits profileVt longMark
        [.runs { bytes := List.replicate (oscCap - 20) 0x61, whole := false }] =
      true := by
  native_decide

example : passthroughWhole profileVt longMark = true := by native_decide

/-! ### Cancels, strings' ESC and bytes from 0x80

What clients see and the child is answered, split at every byte, as the terminal reads CAN and
SUB, an ESC inside a string and the bytes from 0x80 inside a sequence: a cancelled sequence
reaches clients as the bytes the scanner held and CAN, and SUB as CAN and `␦`; a string's ESC
followed by a byte from 20 to 7E but `\` abandons the string, and a C0 control after it executes;
a byte from A0 to FE inside a sequence is folded to the byte 0x80 below it, a C1 byte is ignored
before a byte from 21 to 7F and otherwise drops the sequence, and FF drops it; clients see a
sequence abandoned or dropped cancelled before what follows when they are inside it
(`Scan.inside`), and nothing of it when they were shown nothing of it: a string or a sequence
withheld, an OSC held whole or a control sequence past `csiCap`; a BEL inside a passed DCS, PM or APC string reaches
clients once the string ends, one inside a withheld string reaches them at once, and one inside
SOS, which is data, reaches none. -/

/-- `ESC [ 6 CAN` is no CPR: clients see it cancelled. -/
example :
    seenAllSplits profileVt [ESC, 0x5B, 0x36, 0x18] ([ESC, 0x5B, 0x36, 0x18], [], .ground) =
      true := by
  native_decide

/-- SUB reaches clients as CAN and `␦`, in ground and in a held notification, which asks
nothing. -/
example :
    seenAllSplits profileVt [ESC, 0x5D, 0x39, 0x3B, 0x68, 0x1A]
        ([ESC, 0x5D, 0x39, 0x3B, 0x68, 0x18, 0xE2, 0x90, 0xA6], [], .ground) =
      true := by
  native_decide

example : heardAllSplits profileVt [ESC, 0x5D, 0x39, 0x3B, 0x68, 0x1A] (false, none) = true := by
  native_decide

/-- CAN in a passed string, in a withheld one, which clients never entered, and after an
intermediate byte as SUB. -/
example :
    seenAllSplits profileVt [ESC, 0x5F, 0x47, 0x61, 0x18, 0x62]
        ([ESC, 0x5F, 0x47, 0x61, 0x18, 0x62], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x61, 0x18, 0x62] ([0x18, 0x62], [], .ground) = true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x28, 0x1A] ([ESC, 0x28, 0x18, 0xE2, 0x90, 0xA6], [], .ground) =
      true := by
  native_decide

/-- A held OSC's ESC followed by `7` abandons the OSC, which clients see cancelled before
`ESC 7`. -/
example :
    seenAllSplits profileVt [ESC, 0x5D, 0x32, 0x3B, 0x78, ESC, 0x37]
        ([ESC, 0x5D, 0x32, 0x3B, 0x78, 0x18, ESC, 0x37], [], .ground) =
      true := by
  native_decide

/-- A sequence abandoned that clients were shown nothing of shows them no CAN, only the escape
that abandons it: a withheld APC, an OSC withheld past `oscCap` and a title held whole past it. -/
example :
    seenAllSplits profileVt [ESC, 0x5F, 0x61, ESC, 0x37] ([ESC, 0x37], [], .ground) = true := by
  native_decide

example :
    seenAllSplits profileVt ([ESC, 0x5D] ++ List.replicate oscCap 0x41 ++ [ESC, 0x37])
        ([ESC, 0x37], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt ([ESC, 0x5D, 0x32, 0x3B] ++ List.replicate oscCap 0x78 ++ [ESC, 0x37])
        ([ESC, 0x37], [], .ground) =
      true := by
  native_decide

/-- FF after a withheld string's ESC drops the string, and a C1 byte after it before a control:
clients see no CAN, only what follows. -/
example :
    seenAllSplits profileVt [ESC, 0x5F, 0x61, ESC, 0xFF, 0x62] ([0x62], [], .ground) = true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x61, ESC, 0x85, 0x0D] ([0x0D], [], .ground) = true := by
  native_decide

/-- So does FF within a control sequence past `csiCap` and after a held title's ESC. -/
example :
    seenAllSplits profileVt ([ESC, 0x5B] ++ List.replicate csiCap 0x30 ++ [0xFF, 0x62])
        ([0x62], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt
        ([ESC, 0x5D, 0x32, 0x3B] ++ List.replicate oscCap 0x78 ++ [ESC, 0xFF, 0x62])
        ([0x62], [], .ground) =
      true := by
  native_decide

/-- A C0 control after a held OSC's ESC reaches clients at once, and the OSC as `\` ends it. -/
example :
    seenAllSplits profileVt [ESC, 0x5D, 0x32, 0x3B, 0x78, ESC, 0x0D, STFinal]
        ([0x0D, ESC, 0x5D, 0x32, 0x3B, 0x78, ESC, STFinal], [], .ground) =
      true := by
  native_decide

/-- `ESC BEL` ends an OSC as ST does: clients see ST, and a colour query is answered. -/
example :
    seenAllSplits profileVt [ESC, 0x5D, 0x32, 0x3B, 0x78, ESC, BEL]
        ([ESC, 0x5D, 0x32, 0x3B, 0x78, ESC, STFinal], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5D, 0x31, 0x30, 0x3B, 0x3F, ESC, BEL]
        ([], Stream.oscReply [0x31, 0x30, 0x3B, 0x3F], .ground) =
      true := by
  native_decide

/-- A passed string's ESC followed by a C0 control: clients see the string cancelled, then the
control, and the `\` that ends the string for the terminal reaches none; in a withheld string they
see the control only. -/
example :
    seenAllSplits profileVt [ESC, 0x5F, 0x47, 0x61, ESC, 0x0D, STFinal]
        ([ESC, 0x5F, 0x47, 0x61, 0x18, 0x0D], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x61, ESC, 0x0D, STFinal] ([0x0D], [], .ground) = true := by
  native_decide

/-- A string abandoned by `ESC [`: the CPR after it is answered. -/
example :
    seenAllSplits profileVt [ESC, 0x5F, 0x47, 0x61, ESC, 0x5B, 0x36, 0x6E]
        ([ESC, 0x5F, 0x47, 0x61, 0x18], csiAnswer profileVt [ESC, 0x5B, 0x36, 0x6E], .ground) =
      true := by
  native_decide

/-- A C0 control after a held ESC reaches clients at once, and the ESC stays held: the CPR after
it reports the column the carriage return left. -/
example :
    seenAllSplits profileVt [ESC, 0x0D, 0x5B, 0x36, 0x6E]
        ([0x0D], csiAnswer (profileVt.feed [0x0D]) [ESC, 0x5B, 0x36, 0x6E], .ground) =
      true := by
  native_decide

/-- Bytes from A0 to FE inside a sequence are folded: `ESC [ B6 EE` is a CPR, and clients see
`ESC B7` as `ESC 7` and `ESC ( B0` as `ESC ( 0`. -/
example :
    seenAllSplits profileVt [ESC, 0x5B, 0xB6, 0xEE]
        ([], csiAnswer profileVt [ESC, 0x5B, 0x36, 0x6E], .ground) =
      true := by
  native_decide

example : seenAllSplits profileVt [ESC, 0xB7] ([ESC, 0x37], [], .ground) = true := by native_decide

example : seenAllSplits profileVt [ESC, 0x28, 0xB0] ([ESC, 0x28, 0x30], [], .ground) = true := by
  native_decide

/-- A C1 byte before a byte from 21 to 7F is ignored; before any other it drops the sequence,
which clients see cancelled, as they do one FF drops. -/
example :
    seenAllSplits profileVt [ESC, 0x5B, 0x36, 0x9B, 0x6E]
        ([], csiAnswer profileVt [ESC, 0x5B, 0x36, 0x6E], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5B, 0x36, 0x9B, 0x20]
        ([ESC, 0x5B, 0x36, 0x18, 0x20], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5B, 0x36, 0x9B, 0x18] ([ESC, 0x5B, 0x36, 0x18], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5B, 0x36, 0xFF, 0x6E]
        ([ESC, 0x5B, 0x36, 0x18, 0x6E], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x47, 0x61, ESC, 0x85, STFinal]
        ([ESC, 0x5F, 0x47, 0x61, ESC, STFinal], [], .ground) =
      true := by
  native_decide

/-- A BEL inside a passed APC reaches clients once the string ends, after its ESC too; one
inside a withheld APC reaches them at once; one inside SOS reaches none; one inside a held DCS
reaches them at once. -/
example :
    seenAllSplits profileVt [ESC, 0x5F, 0x47, 0x61, BEL, 0x62, ESC, STFinal]
        ([ESC, 0x5F, 0x47, 0x61, 0x62, ESC, STFinal, BEL], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x47, 0x61, ESC, BEL, STFinal]
        ([ESC, 0x5F, 0x47, 0x61, ESC, STFinal, BEL], [], .ground) =
      true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x5F, 0x61, BEL, 0x62, ESC, STFinal] ([BEL], [], .ground) = true ∧
      seenAllSplits profileVt [ESC, 0x5F, 0x61, ESC, BEL, STFinal] ([BEL], [], .ground) = true := by
  native_decide

example : withheldAllSplits profileVt [ESC, 0x58, 0x61, BEL, 0x62, ESC, STFinal] = true := by
  native_decide

example :
    seenAllSplits profileVt [ESC, 0x50, BEL, 0x71, ESC, STFinal]
        ([BEL, ESC, 0x50, 0x71, ESC, STFinal], [], .ground) =
      true := by
  native_decide

/-! ### A resize closes an open synchronized update

The copy answers DECRQM for 2026 as the client's terminal does, which closes an open update when
its size changes: after a change of the clamped size the copy answers that none is open
(`Render.syncReset`), and a resize to the same size changes nothing. -/

/-- The DECRPM that answers `syncAsk` with the mode set: an update is open. -/
def syncSet : Bytes := [ESC, 0x5B, 0x3F, 0x32, 0x30, 0x32, 0x36, 0x3B, 0x31, 0x24, 0x79]

/-- What a program that asks whether an update is open hears from the copy `v`. -/
def syncAnswer (v : Vt) : Bytes := (feed v .ground syncAsk).replies

/-- A terminal of two cells in a row with an update open. -/
def syncOpen : Vt := (Vt.init 2 1).feed syncBegin

example :
    syncAnswer syncOpen = syncSet ∧
      syncAnswer (syncOpen.resize 3 1) = syncReset ∧
      syncAnswer (syncOpen.resize 2 2) = syncReset ∧
      syncAnswer (syncOpen.resize 2 1) = syncSet ∧
      syncAnswer (syncOpen.resize 2 0) = syncSet ∧
      syncAnswer ((syncOpen.resize 3 1).feed syncBegin) = syncSet := by
  native_decide

/-! ### xterm's meta mode is permanently reset

DECSET 1034 changes nothing: clients are shown nothing of it, and DECRQM answers that the mode is
permanently reset, DECRPM's 4, before it and after it. -/

/-- DECSET 1034, xterm's meta key's eighth bit. -/
def metaSet : Bytes := [ESC, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68]

/-- DECRQM for 1034. -/
def metaAsk : Bytes := [ESC, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x24, 0x70]

/-- The DECRPM that answers `metaAsk` with the mode permanently reset. -/
def metaReset : Bytes := [ESC, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x3B, 0x34, 0x24, 0x79]

example :
    (feed (Vt.init 2 1) .ground metaSet).visible = [] ∧
      (feed (Vt.init 2 1) .ground metaAsk).replies = metaReset ∧
      (feed (Vt.init 2 1) .ground (metaSet ++ metaAsk)).replies = metaReset := by
  native_decide

end Terminal.Mediation.Tests
