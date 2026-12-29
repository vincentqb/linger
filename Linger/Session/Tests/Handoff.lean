module

import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Handoff
import all Terminal.CoreCode.Vt
import all Linger.Session.CoreCode.Wire
import Linger.Session.Tests.Reads
meta import Linger.Session.CoreCode
meta import Linger.Session.CoreCode.Handoff
meta import Linger.Session.Tests.Reads

namespace Linger.Session.Tests.Handoff

open Terminal
open Linger.Session.Wire (Msg encode)

def world : Handoff.World :=
  { listenFd := 3, ptyFd := 4, childPid := 5, signals := (6, 7), locks := [8], conns := [],
    ptyIn := [], login := false, asker := 0 }

def attached : State :=
  (Reads.run { vt := Vt.Vt.init 20 5 }
      [.connected 1, .bytes 1 (encode (.attach .writable 20 5)), .connected 2]).1

def taken (s : State) : Option (List UInt8) :=
  (Handoff.load (Handoff.encode s world)).map fun r => Handoff.encode r.1 r.2

def refused (s : State) : Bool :=
  (Handoff.decode (Handoff.encode s world)).isSome && (taken s).isNone

example : taken attached = some (Handoff.encode attached world) := by native_decide

example :
    taken { vt := Vt.Vt.init 20 5 } = some (Handoff.encode { vt := Vt.Vt.init 20 5 } world) := by
  native_decide

example : refused (Linger.Session.run attached [.childExited .unknown]).1 = true := by native_decide

def ends : List UInt8 := Checkpoint.wNat 0 ++ Checkpoint.wBool false ++ Checkpoint.wStr ""

def recorded (s : State) : Nat :=
  (Handoff.header Handoff.version ++ Handoff.wTerminal s.vt ++ Handoff.wScan s.scan ++
      Checkpoint.wList Handoff.wClient s.clients).length

def withDecoder (s : State) (d : Wire.Decoder) : List UInt8 :=
  let n := recorded s - ends.length
  let e := Handoff.encode s world
  e.take (n - (Handoff.wDecoder {}).length) ++ Handoff.wDecoder d ++ e.drop n

example : withDecoder attached {} = Handoff.encode attached world := by native_decide

example :
    ((Handoff.decode (withDecoder attached { buf := [0] })).isNone &&
        (Handoff.load (withDecoder attached { buf := [0] })).isNone) =
      true := by
  native_decide

example : refused { attached with clients := attached.clients ++ [{ id := 2 }] } = true := by
  native_decide

example :
    refused { attached with clients := attached.clients.map fun c => { c with seq := c.seq + 1 } } =
      true := by
  native_decide

example :
    let s := { attached with clients := attached.clients ++ [{ id := 3, mode := .readOnly }] }
    taken s = some (Handoff.encode s world) := by
  native_decide

example :
    ((Handoff.decode (withDecoder attached { errored := true })).isNone &&
        (Handoff.load (withDecoder attached { errored := true })).isNone) =
      true := by
  native_decide

example :
    let s := { attached with clients := (List.range (maxClients + 1)).map fun id => { id } }
    taken s = some (Handoff.encode s world) := by
  native_decide

example :
    refused { attached with fields := (List.range (maxFields + 1)).map fun i => (toString i, "") } =
      true := by
  native_decide

def withScan (s : State) (k : List UInt8) : List UInt8 :=
  let n := (Handoff.header Handoff.version ++ Handoff.wTerminal s.vt).length
  let e := Handoff.encode s world
  e.take n ++ k ++ e.drop (n + (Handoff.wScan s.scan).length)

example : withScan attached [0] = Handoff.encode attached world := by native_decide

def written : List UInt8 :=
  "\x1B[1;31mred\x1B[0m\x1B]2;a title\x07\x1B]0;another\x1B\\\x1BP+q544e\x1B\\".toUTF8.toList ++
    "\x1B_Gi=1;AAAA\x1B\\\x1B^private\x1B\\\x1BXstart\x1B\\\x1BPq#0~~\x1B\\".toUTF8.toList ++
    [Mediation.ESC, 0x5B, 0x33, 0x9B, 0x32, 0x6D, 0x9D, 0x32, 0x3B, 0x63, 0x9C] ++
    "\x1B(0lqk\x1B(Bé—😀\r\n".toUTF8.toList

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

example :
    ((List.range (written.length + 1)).filter fun n =>
          (Reads.run attached [.ptyOut (written.take n)]).1.vt.begun != {}).length ≥
      written.length / 2 := by
  native_decide

def pastCap : List UInt8 := 2 :: Handoff.wBytes (List.replicate (Mediation.csiCap + 1) 0x30)

example :
    ((Handoff.decode (withScan attached pastCap)).isSome &&
        (Handoff.load (withScan attached pastCap)).isNone) =
      true := by
  native_decide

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

example :
    ([3, 5, 6, 7, 9, 10, 11, 16, 25] : List UInt8).all
        (fun kind =>
          (List.range 4).all fun zeros =>
            (Handoff.decode (withScan attached (kind :: List.replicate zeros 0))).isNone) =
      true := by
  native_decide

end Linger.Session.Tests.Handoff
