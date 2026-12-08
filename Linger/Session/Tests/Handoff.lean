module

import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Handoff
-- These fixtures run compiled under `native_decide`.
import all Terminal.CoreCode.Vt
import all Linger.Session.CoreCode.Wire
meta import Linger.Session.CoreCode
meta import Linger.Session.CoreCode.Handoff

/-! # What a new image takes from a handoff

`Handoff.load` takes the handoff a daemon writes as the session it handed over, and refuses one
that decodes to a session no daemon hands over: an ended one, one whose connection holds part of
a frame, one with two records under an identifier, an attached connection ranked at or above the
next attach or an unattached one read-only, and one past a bound every state keeps. `decode`
takes each of them.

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
  (Linger.Session.run { vt := Vt.Vt.init 20 5 }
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

/-- A connection holding part of a frame is refused: no daemon hands its session over then. -/
example : refused (Linger.Session.run attached [.bytes 2 [0, 0]]).1 = true := by native_decide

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
