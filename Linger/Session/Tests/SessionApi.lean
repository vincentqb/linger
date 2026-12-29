module

import Linger.Session.CoreCode
import Linger.Session.CoreCode.Buf

open Linger Linger.Session Terminal
open Terminal.Replay (Plan)

example (vt : Vt.Vt) : List (Effect Plan) := (run (State.boot vt [] []) [.connected 0, .tick 0]).2

example (s : State) : List Peer × Mediation.Scan := (s.clients, s.scan)

example (s : State) : Vt.Vt × List Peer × List (String × String) × Mediation.Scan :=
  (s.terminal, s.peers, s.fieldList, s.scanner)

/-- constructor for `StateRec` is marked as private -/
#guard_msgs (error, substring := true) in
example (s : State) : State := { s with clients := [] }

/-- does not contain `Linger.Session.StateRec.setClient` -/
#guard_msgs (error, substring := true) in
example (s : State) : State := s.setClient { id := 0, attached := true }

/-- does not contain `Linger.Session.StateRec.dropClient` -/
#guard_msgs (error, substring := true) in
example (s : State) : State := s.dropClient 0

/-- Unknown identifier `onMsg` -/
#guard_msgs (error, substring := true) in
#check onMsg

/-- Unknown constant `Linger.Session.Buf.BufRec.mk` -/
#guard_msgs (error, substring := true) in
#check Buf.BufRec.mk

/-- Unknown constant `_private.Linger.Session.CoreCode.Buf.0.Linger.Session.Buf.BufRec.bytes` -/
#guard_msgs (error, substring := true) in
#check Buf.Buf.empty.bytes

/-- Unknown constant `Linger.Session.StateRec.mk` -/
#guard_msgs (error, substring := true) in
#check StateRec.mk
