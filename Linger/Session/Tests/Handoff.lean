module

import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Handoff
-- These fixtures run compiled under `native_decide`.
import all Terminal.CoreCode.Vt
import all Linger.Session.CoreCode.Wire
import Linger.Session.Tests.Reads
import Linger.Session.Tests.Checkpoint
meta import Linger.Session.CoreCode
meta import Linger.Session.CoreCode.Handoff
meta import Linger.Session.Tests.Reads
meta import Linger.Session.Tests.Checkpoint

/-! # What a new image takes from a handoff

`Handoff.load` takes the handoff a daemon writes as the session it handed over, and refuses one that
decodes to a session no daemon hands over: an ended one, one with two records under an identifier,
an attached connection ranked at or above the next attach, and one past a bound every state keeps;
it takes an unattached connection that is read-only, which a writer's `detachAll` leaves. `decode`
takes each of them, and refuses a handoff whose record of a connection holds part of a frame or a
failed decoder, which `load` refused before a state held no decoder. A session partway through a
sequence or a character, cut between any two of its bytes, is handed over whole; a handoff an older
linger wrote with its scanner within a sequence loads with this scanner in the state that holds what
that one held, and a sequence or a string that linger released as it came ends for clients with the
CAN it owes them, at its end, at a cancel and when an escape abandons it. A handoff build 257's
daemon wrote as it handed its session over to this build loads, and is written back as it was, byte
for byte but its header, its checkpoint's length, what later formats put beside it, each none, and
the flag that said a connection's last read had a request answered, which this build writes 0, since
every request is answered; one build 321's daemon wrote for a daemon of its own build loads, and is
written back as it was, byte for byte but its header, its checkpoint's length and what later formats
put beside it.

**Friend module**: the fixtures rig connections, fields and scanners directly, and decoders and
scanners in the bytes of a handoff. -/

namespace Linger.Session.Tests.Handoff

open Terminal
open Linger.Session.Wire (Msg encode)

/-- What a daemon kept beside its session, for the fixtures. -/
def world : Handoff.World :=
  { listenFd := 3, ptyFd := 4, childPid := 5, signals := (6, 7), locks := [8], conns := [],
    ptyIn := [], login := false, asker := 0 }

/-- A session with connection 1 attached and writable, and connection 2 open. -/
def attached : State :=
  (Reads.run { vt := Vt.Vt.init 20 5 }
      [.connected 1, .bytes 1 (encode (.attach .writable 20 5)), .connected 2]).1

/-- The handoff of `s`, as the new image takes it, written back: `none` for one it refuses. -/
def taken (s : State) : Option (List UInt8) :=
  (Handoff.load (Handoff.encode s world)).map fun r => Handoff.encode r.1 r.2

/-- Whether `decode` takes the handoff of `s` and `load` refuses it. -/
def refused (s : State) : Bool :=
  (Handoff.decode (Handoff.encode s world)).isSome && (taken s).isNone

/-- A handoff a daemon writes loads as the session and the world it handed over. -/
example : taken attached = some (Handoff.encode attached world) := by native_decide

/-- So does the handoff of a session nobody has connected to. -/
example :
    taken { vt := Vt.Vt.init 20 5 } = some (Handoff.encode { vt := Vt.Vt.init 20 5 } world) := by
  native_decide

/-- An ended session is refused: no daemon hands one over. -/
example : refused (Linger.Session.run attached [.childExited .unknown]).1 = true := by native_decide

/-- What a connection's record ends with: a count of dropped input, its mark of a string it joined
during and a part of a paste, each none. -/
def ends : List UInt8 := Checkpoint.wNat 0 ++ Checkpoint.wBool false ++ Checkpoint.wStr ""

/-- Where the last connection's record ends in the handoff of `s`. -/
def recorded (s : State) : Nat :=
  (Handoff.header Handoff.version ++ Handoff.wTerminal s.vt ++ Handoff.wScan s.scan ++
      Checkpoint.wList Handoff.wClient s.clients).length

/-- The handoff of `s` with a count of dropped input and a part of a paste in its last connection's
record, as a linger that typed what its clients sent wrote them. -/
def withPaste (s : State) : List UInt8 :=
  let e := Handoff.encode s world
  e.take (recorded s - ends.length) ++
    (Checkpoint.wNat 7 ++ Checkpoint.wBool false ++ Checkpoint.wStr "ab") ++
    e.drop (recorded s)

/-- A handoff an older linger wrote with a part of a paste unread loads as the session without it:
its count and its text are read as nothing. -/
example :
    (withPaste attached != Handoff.encode attached world &&
        (Handoff.load (withPaste attached)).map (fun r => Handoff.encode r.1 r.2) ==
          some (Handoff.encode attached world)) =
      true := by
  native_decide

/-- The handoff of `s` with the decoder `d` in place of the empty one its last connection's record
holds before what it ends with (`ends`). -/
def withDecoder (s : State) (d : Wire.Decoder) : List UInt8 :=
  let n := recorded s - ends.length
  let e := Handoff.encode s world
  e.take (n - (Handoff.wDecoder {}).length) ++ Handoff.wDecoder d ++ e.drop n

/-- With the empty decoder in its place, it is the handoff a daemon writes. -/
example : withDecoder attached {} = Handoff.encode attached world := by native_decide

/-- A record of a connection whose decoder holds a byte of a frame is refused, `decode` refusing
it: no daemon hands one over, a connection's framer holding what its reads sent, and no upgrade
starts while one holds part of a frame. -/
example :
    ((Handoff.decode (withDecoder attached { buf := [0] })).isNone &&
        (Handoff.load (withDecoder attached { buf := [0] })).isNone) =
      true := by
  native_decide

/-- Two records under one identifier are refused: no boot's trace holds them. -/
example : refused { attached with clients := attached.clients ++ [{ id := 2 }] } = true := by
  native_decide

/-- An attached connection ranked at the next attach is refused. -/
example :
    refused { attached with clients := attached.clients.map fun c => { c with seq := c.seq + 1 } } =
      true := by
  native_decide

/-- An unattached connection that is read-only loads as handed over: a writer's `detachAll`
detaches every attached connection, a read-only one keeping its mode. -/
example :
    let s := { attached with clients := attached.clients ++ [{ id := 3, mode := .readOnly }] }
    taken s = some (Handoff.encode s world) := by
  native_decide

/-- A connection whose decoder failed is refused, `decode` refusing it: such a connection is
closed, not kept. -/
example :
    ((Handoff.decode (withDecoder attached { errored := true })).isNone &&
        (Handoff.load (withDecoder attached { errored := true })).isNone) =
      true := by
  native_decide

/-- However many connections a session holds, its handoff loads whole: how many it takes is the
daemon's to decide (`Process.admits`). -/
example :
    let s := { attached with clients := (List.range (maxClients + 1)).map fun id => { id } }
    taken s = some (Handoff.encode s world) := by
  native_decide

/-- The value of a lower-case hex digit. -/
def hexDigit (c : Char) : Nat :=
  if c.toNat ≤ '9'.toNat then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

/-- The bytes a run of hex digits spells, two a byte, the high digit first. -/
def hexBytes : List Char → List UInt8
  | hi :: lo :: rest => UInt8.ofNat (hexDigit hi * 16 + hexDigit lo) :: hexBytes rest
  | _ => []

/-- The bytes of `l` from `start`, with a zero byte inserted at each offset of `ends`, in order,
each an offset of `l`. -/
def withZeros (l : List UInt8) (start : Nat) : List Nat → List UInt8
  | [] => l.drop start
  | e :: es => (l.drop start).take (e - start) ++ [0] ++ withZeros l e es

/-- A handoff of format 4, `old`, with what this version writes beside it, each none: three bytes,
0, after its terminal, which ends at the offset `terminal`, for a sequence or a character begun, and
three after each connection's record, each ending at an offset of `ends`, in order, for a count of
dropped input, its mark of a string it joined during and a part of a paste. -/
def withNone (old : List UInt8) (terminal : Nat) (ends : List Nat) : List UInt8 :=
  Handoff.header 5 ++ withZeros old 5 ((terminal :: ends).flatMap (List.replicate 3))

/-- Where `b` differs from `a`, byte by byte: each offset with the byte `a` holds there and the one
`b` holds. -/
def diffs (a b : List UInt8) : List (Nat × UInt8 × UInt8) :=
  ((List.range a.length).zip (a.zip b)).filterMap fun (i, x, y) =>
    if x == y then none else some (i, x, y)

/-- A handoff without when its checkpoint was asked for and the counts of its checkpoint's history,
the four bytes at offsets 12 to 15 that a checkpoint of format 13 holds after its header and one of
format 11 or older does not: the byte of an undated checkpoint, then the three counts. -/
def uncounted (handoff : List UInt8) : List UInt8 := handoff.take 12 ++ handoff.drop 16

/-- A handoff without what its session tells of its saves, the three bytes in front of what its
daemon kept for it, `world`, that a handoff of format 15 or later holds and one of an older format
does not: those of a session that tells none. -/
def untold (handoff : List UInt8) (world : Handoff.World) : List UInt8 :=
  handoff.take (handoff.length - (Handoff.wWorld world).length - 3) ++
    handoff.drop (handoff.length - (Handoff.wWorld world).length)

/-- The handoff build 257's daemon wrote as it handed its session over to this build, as the binary
it ran copied it: the session runs `sh` at 80 by 24; connection 18 attached writable, typed a line,
then asked for `info` in a write of its own, so that build 257's record of it says the connection's
last read had a request answered; and connection 19 asked for the upgrade. -/
def build257 : List UInt8 :=
  hexBytes
    (String.join
        ["4c4e47480488084c4e4752055018181c0173000100000000000000000001680001000000000000000000012d00",
          "0100000000000000000001340001000000000000000000012e0001000000000000000000013200010000000000",
          "000000000124000100000000000000000001200001000000000000000000016500010000000000000000000163",
          "000100000000000000000001680001000000000000000000016f00010000000000000000000120000100000000",
          "000000000001620001000000000000000000016500010000000000000000000166000100000000000000000001",
          "6f00010000000000000000000172000100000000000000000001650001000000000000000000012d0001000000",
          "000000000000012400010000000000000000000228000100000000000000000001340001000000000000000000",
          "01300001000000000000000000012b000100000000000000000001320001000000000000000000022900010000",
          "00000000000000332000010000000000000000000a016200010000000000000000000165000100000000000000",
          "000001660001000000000000000000016f00010000000000000000000172000100000000000000000001650001",
          "000000000000000000012d00010000000000000000000134000100000000000000000001320001000000000000",
          "00000047200001000000000000000000080173000100000000000000000001680001000000000000000000012d",
          "000100000000000000000001340001000000000000000000012e00010000000000000000000132000100000000",
          "000000000001240001000000000000000000492000010000000000000000000150200001000000000000000000",
          "015020000100000000000000000001502000010000000000000000000150200001000000000000000000015020",
          "000100000000000000000001502000010000000000000000000150200001000000000000000000015020000100",
          "000000000000000001502000010000000000000000000150200001000000000000000000015020000100000000",
          "000000000001502000010000000000000000000150200001000000000000000000015020000100000000000000",
          "000001502000010000000000000000000150200001000000000000000000015020000100000000000000000001",
          "502000010000000000000000000150200001000000000000000000015020000100000000000000000001502000",
          "010000000000000000000802000000000000000000000100000100000000000000001750000000000000000001",
          "000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000",
          "000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000",
          "0000000000021250180100000001000013501800000000000000010a737461727465645f627903636c6905046e",
          "616d6504653265310370696405393134313107637265617465640a3137393638383337353003636d64072f6269",
          "6e2f73680973746172745f646972012f0001baa1efc507010909000000000901dba1efc50701dda1efc507a68a",
          "e9d806000193ca0501072f62696e2f7368012f0100000000000d1193ca050f10020b0c02120000130000000013"]).toList

/-- This build takes the handoff build 257 wrote and writes it back as it was, its terminal ending
at offset 1039 and its connections' records at offsets 1051 and 1061 (`withNone`), with one byte
more at its end, 0, for the program's pidfd it holds none of, byte for byte but four, the time of an
undated checkpoint and the counts of a history with none (`uncounted`) and the saves of a session
that tells none (`untold`): the handoff's version byte, at offset 4, which it writes 17, the
checkpoint's length, at offset 5, four more, that of the checkpoint it holds, at offset 11, which it
writes 13, and the flag that said connection 18's last read had a request answered, at offset 1051,
which it writes 0: this build answers every request, and reads the flag as nothing. -/
example :
    ((Handoff.load build257).map fun r =>
        (((withNone build257 1039 [1051, 1061] ++ [0]).length, (Handoff.encode r.1 r.2).length),
          (Handoff.encode r.1 r.2).extract 12 16,
          diffs (withNone build257 1039 [1051, 1061] ++ [0])
            (uncounted (untold (Handoff.encode r.1 r.2) r.2)))) =
      some
        ((1225, 1232), [0, 0, 0, 0], [(4, 5, 17), (5, 136, 140), (11, 5, 13), (1051, 1, 0)]) := by
  native_decide

/-- It takes the connections build 257 handed over: connection 18 attached and writable at 80 by
24, and connection 19, which asked for the upgrade and which the new image answers. -/
example :
    (((Handoff.load build257).map fun r =>
          (r.1.clients.map fun c => (c.id, c.attached, c.mode == .writable, c.cols, c.rows),
            r.2.asker)) ==
        some ([(18, true, true, 80, 24), (19, false, true, 80, 24)], 19)) =
      true := by
  native_decide

/-- The handoff build 321's daemon wrote as it upgraded to its own build, as the binary it probed
copied it: the session runs `/bin/sh` at 80 by 24; connection 18, which attached writable before an
upgrade from build 257 to build 321, stays attached; and connection 20 asked for the upgrade. -/
def build321 : List UInt8 :=
  hexBytes
    (String.join
        ["4c4e474804c20b4c4e4752055018181c0173000100000000000000000001680001000000000000000000012d00",
          "0100000000000000000001340001000000000000000000012e0001000000000000000000013200010000000000",
          "000000000124000100000000000000000001200001000000000000000000016500010000000000000000000163",
          "000100000000000000000001680001000000000000000000016f00010000000000000000000120000100000000",
          "000000000001620001000000000000000000016500010000000000000000000166000100000000000000000001",
          "6f00010000000000000000000172000100000000000000000001650001000000000000000000012d0001000000",
          "000000000000012400010000000000000000000228000100000000000000000001340001000000000000000000",
          "01300001000000000000000000012b000100000000000000000001320001000000000000000000022900010000",
          "00000000000000332000010000000000000000000a016200010000000000000000000165000100000000000000",
          "000001660001000000000000000000016f00010000000000000000000172000100000000000000000001650001",
          "000000000000000000012d00010000000000000000000134000100000000000000000001320001000000000000",
          "000000472000010000000000000000001b0173000100000000000000000001680001000000000000000000012d",
          "000100000000000000000001340001000000000000000000012e00010000000000000000000132000100000000",
          "000000000001240001000000000000000000012000010000000000000000000165000100000000000000000001",
          "63000100000000000000000001680001000000000000000000016f000100000000000000000001200001000000",
          "000000000000016100010000000000000000000166000100000000000000000001740001000000000000000000",
          "0165000100000000000000000001720001000000000000000000012d0001000000000000000000012400010000",
          "000000000000000228000100000000000000000001340001000000000000000000013000010000000000000000",
          "00012b000100000000000000000001320001000000000000000000022900010000000000000000003420000100",
          "000000000000000009016100010000000000000000000166000100000000000000000001740001000000000000",
          "0000000165000100000000000000000001720001000000000000000000012d0001000000000000000000013400",
          "010000000000000000000132000100000000000000000048200001000000000000000000080173000100000000",
          "000000000001680001000000000000000000012d00010000000000000000000134000100000000000000000001",
          "2e0001000000000000000000013200010000000000000000000124000100000000000000000049200001000000",
          "000000000000015020000100000000000000000001502000010000000000000000000150200001000000000000",
          "000000015020000100000000000000000001502000010000000000000000000150200001000000000000000000",
          "015020000100000000000000000001502000010000000000000000000150200001000000000000000000015020",
          "000100000000000000000001502000010000000000000000000150200001000000000000000000015020000100",
          "000000000000000001502000010000000000000000000150200001000000000000000000015020000100000000",
          "000000000001502000010000000000000000000150200001000000000000000000015020000100000000000000",
          "000008040000000000000000000001000001000000000000000017500000000000000000010000000000000001",
          "000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000",
          "000001000000000000000100000000000000000000000000000000000000000000000000000000000000021250",
          "180100000000000014501800000000000000010a737461727465645f627903636c6905046e616d650465326532",
          "0370696405353537353107637265617465640a3137393638383435383903636d64072f62696e2f736809737461",
          "72745f646972012f0001b8baa2c607020f0f000000000f01a1bba2c60701a2bba2c607ed90e9d8060001c7b303",
          "01072f62696e2f7368012f0100000000000d11c7b3030f10020b0c02120000140000000014"]).toList

/-- This build takes the handoff build 321 wrote for its own build and writes it back as it was, its
terminal ending at offset 1481 and its connections' records at offsets 1493 and 1503 (`withNone`),
with one byte more at its end, 0, for the program's pidfd it holds none of, byte for byte but three,
the time of an undated checkpoint and the counts of a history with none (`uncounted`) and the saves
of a session that tells none (`untold`): the handoff's version byte, at offset 4, which it writes
17, the checkpoint's length, at offset 5, four more, and that of the checkpoint it holds, at offset
11, which it writes 13. -/
example :
    ((Handoff.load build321).map fun r =>
        (((withNone build321 1481 [1493, 1503] ++ [0]).length, (Handoff.encode r.1 r.2).length),
          (Handoff.encode r.1 r.2).extract 12 16,
          diffs (withNone build321 1481 [1493, 1503] ++ [0])
            (uncounted (untold (Handoff.encode r.1 r.2) r.2)))) =
      some ((1667, 1674), [0, 0, 0, 0], [(4, 5, 17), (5, 194, 198), (11, 5, 13)]) := by
  native_decide

/-- It takes the connections build 321 handed over: connection 18 attached and writable at 80 by
24, and connection 20, which asked for the upgrade and which the new image answers. -/
example :
    (((Handoff.load build321).map fun r =>
          (r.1.clients.map fun c => (c.id, c.attached, c.mode == .writable, c.cols, c.rows),
            r.2.asker)) ==
        some ([(18, true, true, 80, 24), (20, false, true, 80, 24)], 20)) =
      true := by
  native_decide

/-- A handoff holds its terminal as a checkpoint's record (`Handoff.wTerminal`), so one a writer
before the C1 controls were ignored wrote loads fitted, as a checkpoint does: the record of
`Linger.Session.Checkpoint.Tests.legacyCells`, whose cells U+0085 and a narrow U+200E the
emulator no longer holds, loads as blanks, with no character for REP, since U+200E takes no cell. -/
example :
    ((Handoff.rTerminal 15 (Handoff.wBytes Checkpoint.Tests.legacyCells ++ [0xAA])).map fun r =>
        (r.1.grid == #[Terminal.Vt.blankRow 4 {}] && r.1.last == none && r.1.cursor.x == 2, r.2)) =
      some (true, [0xAA]) := by
  native_decide

/-- More fields than `maxFields` are refused. -/
example :
    refused { attached with fields := (List.range (maxFields + 1)).map fun i => (toString i, "") } =
      true := by
  native_decide

/-- The handoff of `s` with the bytes `k` in place of its scanner's, kind 0, as an older linger
wrote them for a scanner within a sequence. -/
def withScan (s : State) (k : List UInt8) : List UInt8 :=
  let n := (Handoff.header Handoff.version ++ Handoff.wTerminal s.vt).length
  let e := Handoff.encode s world
  e.take n ++ k ++ e.drop (n + (Handoff.wScan s.scan).length)

/-- With kind 0 in its place, it is the handoff a daemon writes. -/
example : withScan attached [0] = Handoff.encode attached world := by native_decide

/-- What a program writes, a sequence or a string of each kind and a character of each length: a
control sequence with parameters, a title ended by BEL and by ST, a request in a DCS, a string of
each kind passed to clients, a C1 byte within a control sequence and as a sequence's start, an
escape sequence with an intermediate byte, and text past ASCII. -/
def written : List UInt8 :=
  "\x1B[1;31mred\x1B[0m\x1B]2;a title\x07\x1B]0;another\x1B\\\x1BP+q544e\x1B\\".toUTF8.toList ++
    "\x1B_Gi=1;AAAA\x1B\\\x1B^private\x1B\\\x1BXstart\x1B\\\x1BPq#0~~\x1B\\".toUTF8.toList ++
    [Mediation.ESC, 0x5B, 0x33, 0x9B, 0x32, 0x6D, 0x9D, 0x32, 0x3B, 0x63, 0x9C] ++
    "\x1B(0lqk\x1B(Bé—😀\r\n".toUTF8.toList

/-- **A daemon hands its session over between any two bytes its program writes**: the new image
holds the session as it stood, its terminal and its scanner within the sequence or the character, so
that it shows clients of the rest, and draws of it, what the old one would. -/
example :
    (List.range (written.length + 1)).all fun n =>
        let s := (Reads.run attached [.ptyOut (written.take n)]).1
        let rest := written.drop n
        ((Handoff.save s world).bind Handoff.load).any fun r =>
          let old := Mediation.feed s.vt s.scan rest
          let new := Mediation.feed r.1.vt r.1.scan rest
          Handoff.encode r.1 r.2 == Handoff.encode s world && new.visible == old.visible &&
          new.replies == old.replies &&
          Handoff.wTerminal new.vt == Handoff.wTerminal old.vt &&
          new.scan == .ground := by
  native_decide

/-- Of the bytes of `written` a daemon stops between, most are within a sequence or a character. -/
example :
    ((List.range (written.length + 1)).filter fun n =>
          (Reads.run attached [.ptyOut (written.take n)]).1.vt.begun != {}).length ≥
      written.length / 2 := by
  native_decide

/-- A control sequence past the scanner's cap, kind 2. -/
def pastCap : List UInt8 := 2 :: Handoff.wBytes (List.replicate (Mediation.csiCap + 1) 0x30)

/-- A scanner past its cap is refused, `decode` taking it. -/
example :
    ((Handoff.decode (withScan attached pastCap)).isSome &&
        (Handoff.load (withScan attached pastCap)).isNone) =
      true := by
  native_decide

/-- The scanner a session loads with from the bytes `k` in place of its scanner's, `none` when the
new image refuses the handoff. -/
def loadedScan (k : List UInt8) : Option Mediation.Scan :=
  (Handoff.load (withScan attached k)).map (·.1.scan)

/-- Each kind an older linger wrote for a scanner within a sequence loads as the state of this
scanner that holds what that one held: an ESC (1), a control sequence (2), an OSC (4), a DCS's head
after `ESC P` (6) and after its `+` (7), a request (8) and a C1 byte held within a sequence (12),
as they were; and a control sequence (3), an OSC (5), a string, of format 6 (9), which told no SOS
apart and owed no bell, or later (11), and an escape sequence's intermediate bytes (10), which an
older linger released as they came, as one this scanner withholds the rest of, owing clients the
CAN that ends it. -/
example :
    ([[1], 2 :: Handoff.wBytes [0x5B, Mediation.ESC], [3],
              4 :: (Handoff.wBytes [0x31, 0x5D, Mediation.ESC] ++ Checkpoint.wBool false),
              5 :: Checkpoint.wBool true, [6], [7, 0x2B],
              8 :: 0x2B :: (Handoff.wBytes [0x41] ++ Checkpoint.wBool false),
              9 :: Checkpoint.wBool true, [10],
              11 :: (Checkpoint.wBool true ++ Checkpoint.wBool false ++ Checkpoint.wBool true),
              [12, 3]].map
          loadedScan ==
        [some .esc, some (.csi [0x5B, Mediation.ESC]), some (.csiDrop true),
          some (.osc [0x31, 0x5D, Mediation.ESC] false), some (.oscDrop true true),
          some (.dcsHead [0x50, Mediation.ESC]), some (.dcsHead [0x2B, 0x50, Mediation.ESC]),
          some (.dcs 0x2B [0x41] false), some (.strDrop false true true false),
          some (.escDrop true), some (.strDrop true false true true), some (.c1 (.csiDrop true))]) =
      true := by
  native_decide

/-- What clients are shown of the bytes `bs` after a session loads from the bytes `k` in place of
its scanner's. -/
def shownAfter (k bs : List UInt8) : Option (List UInt8) :=
  (Handoff.load (withScan attached k)).map fun r => (Mediation.feed r.1.vt r.1.scan bs).visible

/-- A string an older linger released as it came, of format 7 or later, kind 11: no SOS, its ESC
held or not, and a BEL rung within it. -/
def rangString (escSeen : Bool) : List UInt8 :=
  11 :: (Checkpoint.wBool false ++ Checkpoint.wBool escSeen ++ Checkpoint.wBool true)

/-- A control sequence, an OSC, a string and an escape sequence's intermediate bytes, which an
older linger released as they came, end for clients with the CAN they are owed, once, at their
end: a control sequence's final byte (3), an OSC's BEL or ST, its ESC held or not (5), a string's
ST, then the bell rung within it (9, 11), and an escape sequence's final byte (10). -/
example :
    ([shownAfter [3] [0x6D], shownAfter (5 :: Checkpoint.wBool false) [0x07],
          shownAfter (5 :: Checkpoint.wBool true) [0x5C],
          shownAfter (5 :: Checkpoint.wBool false) [Mediation.ESC, 0x5C],
          shownAfter (9 :: Checkpoint.wBool true) [0x5C],
          shownAfter (rangString false) [Mediation.ESC, 0x5C], shownAfter [10] [0x42]] ==
        [some [0x18], some [0x18], some [0x18], some [0x18], some [0x18], some [0x18, 0x07],
          some [0x18]]) =
      true := by
  native_decide

/-- They end for clients with that CAN, once, at a CAN, then the bell a string owes them. -/
example :
    ([shownAfter [3] [0x18], shownAfter (5 :: Checkpoint.wBool false) [0x18],
          shownAfter (9 :: Checkpoint.wBool false) [0x18], shownAfter (rangString false) [0x18],
          shownAfter [10] [0x18]] ==
        [some [0x18], some [0x18], some [0x18], some [0x18, 0x07], some [0x18]]) =
      true := by
  native_decide

/-- What clients are shown of `ESC 7` from ground: what follows the CAN when an ESC and `7`
abandon a sequence clients are inside. -/
def decsc : List UInt8 := (Mediation.feed (Vt.Vt.init 20 5) .ground [Mediation.ESC, 0x37]).visible

/-- They end for clients with that CAN, once, where an escape abandons them, then the bell a string
owes them: at the ESC that abandons a control sequence (3) or an escape sequence (10), and at the
byte after the ESC that abandons an OSC (5) or a string (9, 11), which begins an escape clients are
then shown as from ground. -/
example :
    ([shownAfter [3] [Mediation.ESC],
          shownAfter (5 :: Checkpoint.wBool false) [Mediation.ESC, 0x37],
          shownAfter (9 :: Checkpoint.wBool true) [0x37], shownAfter (rangString true) [0x37],
          shownAfter [10] [Mediation.ESC]] ==
        [some [0x18], some (0x18 :: decsc), some (0x18 :: decsc), some ([0x18, 0x07] ++ decsc),
          some [0x18]]) =
      true := by
  native_decide

end Linger.Session.Tests.Handoff
