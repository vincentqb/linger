module

public import Linger.App.CoreSpec
public import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Base64
import Linger.Os.CoreCode.Answer

public section

/-! # Linger.App.Serve.Table.Peer — serve-table 1's peer, a table's projection

`linger serve-table NAME` speaks serve-table 1 to a pane on standard input and output, and opens
the session's table, `session/table`, on `serve`'s machine, as a client of its own. The peer is a
state machine (`Peer.step`) between them: its first line is the hello (`Table.hello`), then it
asks `serve` for the handshake and the table (`Peer.start`); each update of the table it writes as
serve-table 1's frame, `screen/changed`, the update's members but `subscription` and `closed`,
and holds its number; the pane's controls it reads as `serve` reads its calls
(`Peer.Control.reader`), refusing one that does not read as `serve` refuses such a call, and a
read-only peer refuses `ui/input` and `ui/resize` (`readOnlyRefused`); a writable peer hands
`serve` each as the table's `session/input` or `session/resize`, under an id of its own, and
answers it by the pane's id once `serve` answered it: the number of the last frame written when
`serve` took it, and `serve`'s error when it refused it; any other line of the pane's gets
JSON-RPC 2.0's own error, a notification nothing. When the table's request is answered `done`,
the table is open, and the pane's lines are read from then on; when it is answered with anything
else, or the table's last update says how it ended, the peer holds how it ended (`Peer.Ended`),
which its executor exits with, and does nothing more. -/

namespace Linger.App.Serve.Table

open ExactJSON

/-- How a peer's table ended: the answer its command exits with, by name and code, and the lines
its table said. -/
structure Peer.Ended where
  /-- The answer's name (`answerName`). -/
  answer : String
  /-- The answer's code. -/
  code : Nat
  /-- What the table said, a line each. -/
  said : List String
  deriving DecidableEq, Repr

/-- A peer's state: whether it is read-only, the number of the last frame it wrote, how many
controls it handed `serve`, whether its table opened, how its table ended, once it did, and the
controls `serve` has not answered yet, the latest first, each by the id the peer gave it and the
pane's id. -/
structure Peer.StateRec where
  /-- Whether the peer is read-only. -/
  readsOnly : Bool
  /-- The number of the last frame written, 0 before the first. -/
  frames : Nat := 0
  /-- How many controls the peer handed `serve`: the next one's id is two past it, after the
  handshake's and the table's. -/
  handed : Nat := 0
  /-- Whether the table's request was answered `done`. -/
  opened : Bool := false
  /-- How the table ended, once it did. -/
  ending : Option Peer.Ended := none
  /-- The controls `serve` has not answered yet, the latest first: the id the peer gave each, and
  the pane's. -/
  asked : List (Id × Id) := []
  deriving DecidableEq, Repr

/-- A peer's state. -/
abbrev Peer.State : Type := Peer.StateRec

/-- Whether a peer is read-only. -/
def Peer.State.readOnly (s : Peer.State) : Bool := s.readsOnly

/-- The number of the last frame a peer wrote, 0 before the first. -/
def Peer.State.version (s : Peer.State) : Nat := s.frames

/-- Whether a peer's table ended. -/
def Peer.State.ended (s : Peer.State) : Bool := s.ending.isSome

/-- The name the peer gives `serve` as its client, which a session its table starts records as its
starter. -/
def Peer.client : String := "serve-table"

/-- The handshake the peer hands `serve`: `initialize`, request 0, in the version `serve` speaks,
then `initialized`. -/
def Peer.handshake : List Value :=
  [request (.integer 0) "initialize"
      (Initialize.json
        { capabilities? := some {}, clientInfo := { name := Peer.client, version? := none },
          protocolVersion := protocolVersion }),
    notification "initialized" (NoParams.json {})]

/-- **A peer's start**, for the session `name`, read-only or not: the hello first, then the
handshake and the table's request, `session/table`, read-only as asked, under the id
`Peer.table`, which names the table's subscription. -/
def Peer.start (name : String) (readOnly : Bool) : Peer.State × List Peer.Effect :=
  ({ readsOnly := readOnly },
    .write hello :: Peer.handshake.map .ask ++
      [.ask
          (request Peer.table "session/table" (Tabling.json { name, readOnly? := some readOnly }))])

/-- The integer a member holds, when it holds one. -/
def Peer.integer? (key : String) (params : Value) : Option Int :=
  match member? key params with
  | some (.integer n) => some n
  | _ => none

/-- How a result says a table ended: its answer and its code, and what it said. -/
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

/-- How a request `serve` refused ends a table: as a request with params its command line does not
take, a usage error. -/
def Peer.refused : Peer.Ended :=
  { answer := answerName .usage, code := Os.Answer.usage.code.toNat, said := [] }

/-- An error object as JSON-RPC writes it (`RPC.Error.value`), read back: its code, its message
and its data, when it has one. -/
def Peer.errorOf? (value : Value) : Option RPC.Error :=
  match member? "code" value, member? "message" value with
  | some (.integer code), some (.string message) =>
    some { code, message, data? := member? "data" value }
  | _, _ => none

/-- **A frame of an update of the table**: its members but the subscription and `closed`, which are
the update's, as serve-table 1's `screen/changed` params. -/
def Peer.frame : Value → Value
  | .table members => .table (members.filter fun m => m.1 != "subscription" && m.1 != "closed")
  | other => other

/-- What the peer does with `serve`'s answer of a control it handed it, by the id it gave it:
answer the control by the pane's id, with the number of the last frame written when `serve` took
it and with `serve`'s error when it refused it, and wait for it no more; an answer the peer cannot
read, or of no control it waits for, it does nothing with. -/
def Peer.answered (s : Peer.State) (message : Value) : Peer.State × List Peer.Effect :=
  match (member? "id" message).bind RPC.RequestId.of? with
  | some key =>
    match s.asked.lookup key with
    | some pane =>
      match member? "result" message, (member? "error" message).bind Peer.errorOf? with
      | some _, _ =>
        ({ s with asked := s.asked.filter (·.1 != key) },
          [.write (RPC.response pane (.ok (Peer.answer (Peer.State.version s))))])
      | none, some e =>
        ({ s with asked := s.asked.filter (·.1 != key) }, [.write (RPC.response pane (.error e))])
      | none, none => (s, [])
    | none => (s, [])
  | none => (s, [])

/-- What the peer does with a message `serve`'s machine wrote: an update of its table it writes
as its frame (`Peer.frame`), whose number it then holds, and whose `closed`, on the last, says how
the table ended; the answer of the table's request opens the table when it is `done`, and else
says how the table ended, a refusal a usage error; the answer of a control it handed `serve` it
passes on to the pane (`Peer.answered`); and it writes nothing of any other message. -/
def Peer.told (s : Peer.State) (message : Value) : Peer.State × List Peer.Effect :=
  match member? "method" message, member? "params" message with
  | some (.string "session/table/changed"), some params =>
    if member? "subscription" params = some Peer.table.value then
      ({ s with
          frames := ((Peer.integer? "version" params).map Int.toNat).getD s.frames
          ending := ((member? "closed" params).map Peer.endedOf).or s.ending },
        [.write (notification "screen/changed" (Peer.frame params))])
    else (s, [])
  | _, _ =>
    if member? "id" message = some Peer.table.value then
      match member? "result" message, member? "error" message with
      | some result, _ =>
        if member? "answer" result = some (.string "done") then ({ s with opened := true }, [])
        else ({ s with ending := s.ending.or (some (Peer.endedOf result)) }, [])
      | none, some _ => ({ s with ending := s.ending.or (some Peer.refused) }, [])
      | none, none => (s, [])
    else Peer.answered s message

/-- The error of a control of the pane's that does not read, why it does not, by JSON-RPC's rule
(`RPC.call`): one the reader sees nothing of is no method of the protocol's, and any other has
invalid params. -/
def Peer.callError (method : String) (params : Value) (why : String) : RPC.Error :=
  match @FromValue.view Peer.Control Peer.Control.reader (.table #[(method, params)]) with
  | .table ⟨[]⟩ => RPC.methodNotFound
  | _ => RPC.invalidParams why

/-- The request of `serve`'s a control becomes, under the id `key`: the table's `session/input` of
the text's UTF-8, in base64, or its `session/resize` to the size. -/
def Peer.handing (key : Id) : Peer.Control → Value
  | .«ui/input» text =>
    request key "session/input"
      (Keys.json { data := Base64.encode text.toUTF8.toList, subscription := Peer.table })
  | .«ui/resize» cols rows =>
    request key "session/resize" (Sized.json { cols, rows, subscription := Peer.table })

/-- What the peer does with a request of the pane's, with an id: a control that does not read as
`Peer.Control.reader` reads it is refused as `serve` refuses such a call (`Peer.callError`); a
read-only peer refuses `ui/input` and `ui/resize` (`readOnlyRefused`); and a writable peer hands
`serve` the control's request (`Peer.handing`), under the next id of its own, and waits for its
answer, which it gives the pane by the request's id. -/
def Peer.control (s : Peer.State) (id : Id) (method : String) (params : Value) :
    Peer.State × List Peer.Effect :=
  match Peer.Control.reader.fromValue? (.table #[(method, params)]) with
  | .error why => (s, [.write (RPC.response id (.error (Peer.callError method params why)))])
  | .ok c =>
    if Peer.State.readOnly s then (s, [.write (RPC.response id (.error readOnlyRefused))])
    else
      ({ s with
          handed := s.handed + 1, asked := (.integer (s.handed + 2), id) :: s.asked },
        [.ask (Peer.handing (.integer (s.handed + 2)) c)])

/-- What the peer does with a line of the pane's, read as `read`: a line that is no JSON text gets
a parse error and one that is no request object an invalid request, each with id null; a
notification gets nothing; and a request is a control (`Peer.control`). -/
def Peer.heard (s : Peer.State) (read : Except ReadError Value) : Peer.State × List Peer.Effect :=
  match read with
  | .error e => (s, [.write (RPC.response .null (.error (RPC.parseError e)))])
  | .ok v =>
    match RPC.request? v with
    | none => (s, [.write (RPC.response .null (.error RPC.invalidRequest))])
    | some (none, _, _) => (s, [])
    | some (some id, method, params) => Peer.control s id method params

/-- **What the peer does with what it hears**: once its table ended, nothing; before, a line of the
pane's (`Peer.heard`), or a message `serve`'s machine wrote (`Peer.told`) (`table_controls`). -/
def Peer.step (s : Peer.State) (ev : Peer.Event) : Peer.State × List Peer.Effect :=
  if Peer.State.ended s then (s, [])
  else
    match ev with
    | .pane read => Peer.heard s read
    | .serve message => Peer.told s message

end Linger.App.Serve.Table

namespace Linger.App.Serve

/-- serve-table 1's peer, the bundle `subscriptions_exact` states: its states are `Peer.State`,
and each other field is the function of its name, which the pure code calls by that name and the
`WorldCode` modules through the bundle; exposed, as the queue is, so that a `WorldCode` module
reads a state the bundle gives as a `Peer.State`. -/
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
