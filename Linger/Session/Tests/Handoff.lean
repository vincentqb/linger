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
decodes to a session no daemon hands over: an ended one, one with two records under an identifier,
an attached connection ranked at or above the next attach, and one past a bound every state keeps;
it takes an unattached connection that is read-only, which a writer's `detachAll` leaves. `decode`
takes each of them, and refuses a handoff whose record of a connection holds part of a frame or a
failed decoder, or whose scanner is of a kind no state has. A session partway through a sequence or
a character, cut between any two of its bytes, is handed over whole. What the workers of earlier
builds packed loads as `Linger.Session.Handoff.references` says
(`Linger/Session/Proofs/Frozen.lean`).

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

/-- What a connection's record ends with (`Handoff.wClient`): a count, 0, its mark of a string it
joined during, none, and a text, empty. -/
def ends : List UInt8 := Checkpoint.wNat 0 ++ Checkpoint.wBool false ++ Checkpoint.wStr ""

/-- Where the last connection's record ends in the handoff of `s`. -/
def recorded (s : State) : Nat :=
  (Handoff.header Handoff.version ++ Handoff.wTerminal s.vt ++ Handoff.wScan s.scan ++
      Checkpoint.wList Handoff.wClient s.clients).length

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

/-- More fields than `maxFields` are refused. -/
example :
    refused { attached with fields := (List.range (maxFields + 1)).map fun i => (toString i, "") } =
      true := by
  native_decide

/-- The handoff of `s` with the bytes `k` in place of its scanner's, kind 0. -/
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

/-- **A sequence that a worker of build 619 withheld is read as one withheld**, from the bytes that
build wrote of its scanner: an escape sequence, an OSC and a string of each kind, before and after
an ESC within it, a held C1 byte in one, and, last, each with its flags set, which are ignored. -/
example :
    ([([15, 0], .escDrop), ([20, 0, 0], .oscDrop false), ([20, 1, 0], .oscDrop true),
              ([24, 0, 0, 0, 0], .strDrop false false), ([24, 0, 1, 0, 0], .strDrop false true),
              ([24, 1, 0, 0, 0], .strDrop true false), ([24, 1, 1, 0, 0], .strDrop true true),
              ([12, 24, 0, 1, 0, 0], .c1 (.strDrop false true)), ([15, 1], .escDrop),
              ([20, 1, 1], .oscDrop true), ([24, 1, 0, 1, 1], .strDrop true false)] :
            List (List UInt8 × Mediation.Scan)).all
        (fun (bytes, scan) =>
          (Handoff.load (withScan attached bytes)).any fun r =>
            r.1.scan == scan &&
              Handoff.encode r.1 r.2 == Handoff.encode { attached with scan } world) =
      true := by
  native_decide

/-- A scanner of a kind no state has is refused (`Handoff.wScan`), whatever follows it. -/
example :
    ([3, 5, 6, 7, 9, 10, 11, 16, 25] : List UInt8).all
        (fun kind =>
          (List.range 4).all fun zeros =>
            (Handoff.decode (withScan attached (kind :: List.replicate zeros 0))).isNone) =
      true := by
  native_decide

end Linger.Session.Tests.Handoff
