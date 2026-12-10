module

import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Handoff
-- These fixtures run compiled under `native_decide`.
import all Terminal.CoreCode.Vt
import all Linger.Session.CoreCode.Wire
import Linger.Session.Tests.Reads
meta import Linger.Session.CoreCode
meta import Linger.Session.CoreCode.Handoff
meta import Linger.Session.Tests.Reads

/-! # What a new image takes from a handoff

`Handoff.load` takes the handoff a daemon writes as the session it handed over, and refuses one that
decodes to a session no daemon hands over: an ended one, one whose record of a connection holds part
of a frame, one with two records under an identifier, an attached connection ranked at or above the
next attach or an unattached one read-only, and one past a bound every state keeps. `decode` takes
each of them. A handoff build 257's daemon wrote as it handed its session over to this build loads,
and is written back byte for byte but the flag that said a connection's last read had a request
answered, which this build writes 0, since every request is answered.

**Friend module**: the fixtures rig rosters, scanners and decoders directly. -/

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

/-- A record of a connection that holds part of a frame is refused: no daemon hands one over, a
connection's framer holding what its reads sent, and no upgrade starts while one holds part of a
frame. -/
example :
    refused
        { attached with
          clients :=
            attached.clients.map fun c =>
              if c.id == 2 then { c with decoder := (c.decoder.feed [0, 0]).1 } else c } =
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

/-- An unattached connection that is read-only is refused: only an attach sets a mode. -/
example :
    refused { attached with clients := attached.clients ++ [{ id := 3, mode := .readOnly }] } =
      true := by
  native_decide

/-- A connection whose decoder failed is refused: such a connection is closed, not kept. -/
example :
    refused
        { attached with
          clients := attached.clients.map fun c => { c with decoder := { errored := true } } } =
      true := by
  native_decide

/-- More connections than `maxClients` are refused. -/
example :
    refused { attached with clients := (List.range (maxClients + 1)).map fun id => { id } } =
      true := by
  native_decide

/-- The value of a lower-case hex digit. -/
def hexDigit (c : Char) : Nat :=
  if c.toNat ≤ '9'.toNat then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

/-- The bytes a run of hex digits spells, two a byte, the high digit first. -/
def hexBytes : List Char → List UInt8
  | hi :: lo :: rest => UInt8.ofNat (hexDigit hi * 16 + hexDigit lo) :: hexBytes rest
  | _ => []

/-- Where `b` differs from `a`, byte by byte: each offset with the byte `a` holds there and the one
`b` holds. -/
def diffs (a b : List UInt8) : List (Nat × UInt8 × UInt8) :=
  ((List.range a.length).zip (a.zip b)).filterMap fun (i, x, y) =>
    if x == y then none else some (i, x, y)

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

/-- This build takes the handoff build 257 wrote and writes it back, at its length, byte for byte
but the flag that said connection 18's last read had a request answered, at offset 1048, which it
writes 0: this build answers every request, and reads the flag as nothing. -/
example :
    ((Handoff.load build257).map fun r =>
        (build257.length, (Handoff.encode r.1 r.2).length,
          diffs build257 (Handoff.encode r.1 r.2))) =
      some (1215, 1215, [(1048, 1, 0)]) := by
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

/-- More fields than `maxFields` are refused. -/
example :
    refused { attached with fields := (List.range (maxFields + 1)).map fun i => (toString i, "") } =
      true := by
  native_decide

/-- A scanner past its cap is refused. -/
example :
    refused { attached with scan := .csi (List.replicate (Mediation.csiCap + 1) 0x30) } = true := by
  native_decide

end Linger.Session.Tests.Handoff
