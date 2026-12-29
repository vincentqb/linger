module

public import Linger.App.CoreCode.Codec
import Linger.Os.CoreCode.Answer

public section

namespace Linger.App.Serve.Table

open ExactJSON.RPC (request notification)
open ExactJSON

structure Peer.Ended where
  answer : String
  code : Nat
  said : List String
  deriving DecidableEq, Repr

structure Peer.StateRec where
  readsOnly : Bool
  frames : Nat := 0
  handed : Nat := 0
  opened : Bool := false
  ending : Option Peer.Ended := none
  asked : List (Id × Id) := []
  deriving DecidableEq, Repr

abbrev Peer.State : Type := Peer.StateRec

def Peer.State.readOnly (s : Peer.State) : Bool := s.readsOnly

def Peer.State.version (s : Peer.State) : Nat := s.frames

def Peer.State.ended (s : Peer.State) : Bool := s.ending.isSome

def Peer.client : String := "serve-table"

def Peer.handshake : List Value :=
  [request (.integer 0) "initialize"
      (Initialize.json
        { capabilities? := some {}, clientInfo := { name := Peer.client, version? := none },
          protocolVersion := protocolVersion }),
    notification "initialized" (NoParams.json {})]

def Peer.start (name : String) (readOnly : Bool) : Peer.State × List Peer.Effect :=
  ({ readsOnly := readOnly },
    .write hello :: Peer.handshake.map .ask ++
      [.ask
          (request Peer.table "session/table" (Tabling.json { name, readOnly? := some readOnly }))])

def Peer.integer? (key : String) (params : Value) : Option Int :=
  match member? key params with
  | some (.integer n) => some n
  | _ => none

def Peer.endedOf (result : Value) : Peer.Ended :=
  { answer :=
      match member? "answer" result with
      | some (.string answer) => answer
      | _ => "unknown"
    code := ((Peer.integer? "code" result).getD 1).toNat
    said :=
      match member? "said" result with
      | some (.array lines) =>
        lines.toList.filterMap fun
          | .string line => some line
          | _ => none
      | _ => [] }

def Peer.refused : Peer.Ended :=
  { answer := answerName .usage, code := Os.Answer.usage.code.toNat, said := [] }

def Peer.frame : Value → Value
  | .table members =>
    .tableOf (members.toList.filter fun m => m.1 != "subscription" && m.1 != "closed")
  | other => other

def Peer.answered (s : Peer.State) (key : Id) (r : Except RPC.Error Value) :
    Peer.State × List Peer.Effect :=
  match s.asked.lookup key with
  | some pane =>
    ({ s with asked := s.asked.filter (·.1 != key) },
      [.write (RPC.response pane (r.map fun _ => Peer.answer (Peer.State.version s)))])
  | none => (s, [])

def Peer.told (s : Peer.State) (message : Value) : Peer.State × List Peer.Effect :=
  match ExactJSON.RPC.notification? message with
  | some (method, params) =>
    if method = "session/table/changed" ∧ member? "subscription" params = some Peer.table.value then
      ({ s with
          frames := ((Peer.integer? "version" params).map Int.toNat).getD s.frames
          ending := ((member? "closed" params).map Peer.endedOf).or s.ending },
        [.write (notification "screen/changed" (Peer.frame params))])
    else (s, [])
  | none =>
    match ExactJSON.RPC.response? message with
    | some (key, r) =>
      if key = Peer.table then
        match r with
        | .ok result =>
          if member? "answer" result = some (.string "done") then ({ s with opened := true }, [])
          else ({ s with ending := s.ending.or (some (Peer.endedOf result)) }, [])
        | .error _ => ({ s with ending := s.ending.or (some Peer.refused) }, [])
      else Peer.answered s key r
    | none => (s, [])

def Peer.callError (method : String) (params : Value) (why : String) : RPC.Error :=
  match @FromValue.view Peer.Control Peer.Control.reader (.tableOf [(method, params)]) with
  | .table .nil => RPC.methodNotFound
  | _ => RPC.invalidParams why

def Peer.handing (key : Id) : Peer.Control → Value
  | .«ui/input» text =>
    request key "session/input"
      (Keys.json { data := Base64.encode text.toUTF8.toList, subscription := Peer.table })
  | .«ui/keys» events =>
    request key "session/keys" (Strokes.json { events, subscription := Peer.table })
  | .«ui/resize» cols rows =>
    request key "session/resize" (Sized.json { cols, rows, subscription := Peer.table })

def Peer.control (s : Peer.State) (id : Id) (method : String) (params : Value) :
    Peer.State × List Peer.Effect :=
  match Peer.Control.reader.fromValue? (.tableOf [(method, params)]) with
  | .error why => (s, [.write (RPC.response id (.error (Peer.callError method params why)))])
  | .ok c =>
    if Peer.State.readOnly s then (s, [.write (RPC.response id (.error readOnlyRefused))])
    else
      ({ s with
          handed := s.handed + 1, asked := (.integer (s.handed + 2), id) :: s.asked },
        [.ask (Peer.handing (.integer (s.handed + 2)) c)])

def Peer.heard (s : Peer.State) (read : Except ReadError Value) : Peer.State × List Peer.Effect :=
  match read with
  | .error e => (s, [.write (RPC.response .null (.error (RPC.parseError e)))])
  | .ok v =>
    match RPC.request? v with
    | none => (s, [.write (RPC.response .null (.error RPC.invalidRequest))])
    | some (none, _, _) => (s, [])
    | some (some id, method, params) => Peer.control s id method params

def Peer.step (s : Peer.State) (ev : Peer.Event) : Peer.State × List Peer.Effect :=
  if Peer.State.ended s then (s, [])
  else
    match ev with
    | .pane read => Peer.heard s read
    | .serve message => Peer.told s message

end Linger.App.Serve.Table

namespace Linger.App.Serve

@[expose]
def peer : Table.Peer.Machine where
  State := Table.Peer.State
  start := Table.Peer.start
  readOnly := Table.Peer.State.readOnly
  version := Table.Peer.State.version
  ended := Table.Peer.State.ended
  reader := Table.Peer.Control.reader
  step := Table.Peer.step

end Linger.App.Serve
