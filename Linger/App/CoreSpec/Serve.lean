module

public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec
public import Linger.Display.CoreSpec
public import Linger.App.CoreSpec.Screen
public import Linger.App.CoreSpec.Commands
public import Linger.App.CoreSpec.Remote
public import ExactJSON.Value
public import ExactJSON.Canonical
public import ExactJSON.RPC.Spec

public section

/-! # What `linger serve` reads, writes and shows

The methods `linger serve` answers and the calls they make, the params each reads and why a call's
do not read, and what it reads and writes, a line at a time, as JSON-RPC 2.0: the lines of its
input (`Received.lines`), the sessions table, what a connection watches and a terminal's rows as
JSON, the calls a line holds and their answers, the connection's machine (`Machine`), its events
and effects, a session's terminal as serve-table 2's frames, its terminal as bytes, serve-table 2 on
standard input and output and its peer, and what `serve` shows of a screen, with the predicates of
its frames and counts. `Linger.App.CoreSpec`, which imports this module, states over them that a
call names one request and gets one answer (`OneRequest`), that subscriptions are exact
(`SubscriptionsExact`) and that the writer takes updates in their turn (`UpdatesInTurn`). -/

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value ToValue FromValue toValue)

/-- The name an answer goes by, beside its code: its constructor's. -/
@[expose]
def answerName : Os.Answer → String
  | .done => "done"
  | .notDone => "notDone"
  | .usage => "usage"
  | .timedOut => "timedOut"
  | .failed => "failed"
  | .cannotRun => "cannotRun"
  | .notFound => "notFound"
  | .cancelled => "cancelled"
  | .stopped _ => "stopped"
  | .saved _ => "saved"
  | .program _ => "program"

/-- The shape of what a method answers, one of the four leanvim states its peers in (2026-11-22),
each what a reader can rely on whatever else a peer sends; the fourth, a life, is what methods
name: a session (`Life`). -/
inductive Shape where
  /-- An ask: one request, answered once, by its id. -/
  | ask
  /-- A table: a subscription, named by the id of the request that opened it, whose updates
  replace the record at a key, so that only the latest counts and a reader that sees only the
  last update loses nothing (`View.apply`). -/
  | table
  /-- A log: a subscription whose updates append, of which a reader keeps a bounded tail and a
  count of what it dropped (`Log`). -/
  | log
  deriving Repr, DecidableEq

/-- A life: a start, then an ending, after which asks of it fail and subscriptions to it close. A
session is one: `session/start`, or `session/resume` of a saved one, starts it, and
`session/wait` answers how it ended; after that `session/send`, `session/resize` and
`session/detach` refuse it, and the sessions table keeps its record, which says how it ended,
until `session/kill` discards it and its key goes. -/
inductive Life (ε : Type) where
  /-- Started, and not ended. -/
  | live
  /-- Ended, this way. -/
  | ended (ending : ε)

/-- The methods `serve` answers as operations, each with the operation whose request it is, the
word of that operation's command and its shape: every one is an ask but `sessions/subscribe`, a
table of the sessions' records, keyed by name, the watches of a session's terminal, which
attach to it read-only as `attach --read-only` does: `session/screen`, a table of its screen's
lines, keyed by number, with its cursor and title, and `session/history`, a log of the lines that
leave the top of its screen, and `session/attach`, which attaches to it as `attach` does, a log of
the bytes its daemon sends an attach client, and `session/table`, which attaches to it as `attach`
does with no command, a table of its terminal as serve-table 2's frames (`Table.Frame`). -/
@[expose]
def methods : List (String × Commands.Op × String × Shape) :=
  [("sessions/list", .list, "ls", .ask), ("sessions/subscribe", .list, "ls", .table),
    ("session/screen", .attach, "attach", .table), ("session/history", .attach, "attach", .log),
    ("session/attach", .attach, "attach", .log), ("session/table", .attach, "attach", .table),
    ("session/start", .start, "start", .ask), ("session/resume", .resume, "resume", .ask),
    ("session/send", .send, "send", .ask), ("session/detach", .detach, "detach", .ask),
    ("session/kill", .kill, "kill", .ask), ("session/rename", .rename, "rename", .ask),
    ("session/capture", .capture, "capture", .ask), ("session/resize", .resize, "resize", .ask),
    ("session/wait", .wait, "wait", .ask)]

/-- **The methods `serve` answers**, one constructor each, named by the method, whose named
arguments are its params: the handshake, `initialize` and the `initialized` notification, the
methods `methods` lists, `sessions/unsubscribe`, and the requests of an attach's conversation,
`session/input`, `session/keys`, and `session/resize` and `session/detach` naming the attach by its
subscription, which with a name in its place are the command line's `resize` and `detach`; so each
is `attach`'s, as the conversation of an attach is. -/
inductive Method where
  /-- `initialize`: what the client can do, who it is and the protocol version it speaks. -/
  | initialize (capabilities? : Option NoParams) (clientInfo : Info) (protocolVersion : String)
  /-- `initialized`, the notification that ends the handshake. -/
  | initialized
  /-- `sessions/list`: the names it lists, every session when none. -/
  | «sessions/list» (names? : Option (List String))
  /-- `sessions/subscribe`. -/
  | «sessions/subscribe»
  /-- `sessions/unsubscribe` of the subscription the id of the request that opened it names. -/
  | «sessions/unsubscribe» (subscription : Id)
  /-- `session/screen` of a session. -/
  | «session/screen» (name : String)
  /-- `session/history` of a session. -/
  | «session/history» (name : String)
  /-- `session/attach` of a session: the command a new session under the name runs, the shell when
  none, and whether the attach is read-only. -/
  | «session/attach» (command? : Option (List String)) (name : String) (readOnly? : Option Bool)
  /-- `session/table` of a session, read-only on request. -/
  | «session/table» (name : String) (readOnly? : Option Bool)
  /-- `session/start` of a session: its program's arguments, its name and its program. -/
  | «session/start» (args? : Option (List String)) (name : String) (program : String)
  /-- `session/resume` of a session. -/
  | «session/resume» (name : String)
  /-- `session/send` of bytes in base64 to a session. -/
  | «session/send» (data : String) (name : String)
  /-- `session/input` of keys in base64 to the attach its subscription names. -/
  | «session/input» (data : String) (subscription : Id)
  /-- `session/keys` of key events, in order, to the attach or the table its subscription names,
  which reach its program in one write. -/
  | «session/keys» (events : List Stroke) (subscription : Id)
  /-- `session/detach` of a session by name, or of the attach its subscription names. -/
  | «session/detach» (name? : Option String) (subscription? : Option Id)
  /-- `session/kill` of a session. -/
  | «session/kill» (name : String)
  /-- `session/rename` of a session to its new name. -/
  | «session/rename» (name : String) (new : String)
  /-- `session/capture` of a session, with its history or not. -/
  | «session/capture» (history? : Option Bool) (name : String)
  /-- `session/resize` of a session by name, or of the terminal of the attach its subscription
  names, to its columns and rows. -/
  | «session/resize» (cols : Nat) (name? : Option String) (rows : Nat) (subscription? : Option Id)
  /-- `session/wait` of a session. -/
  | «session/wait» (name : String)
  deriving DecidableEq, Repr

/-- **A call as JSON**: the object of one member, its method, that holds its params, the object
of its named arguments by increasing key, an optional one left out when absent, as JSON-RPC's
`call` reads a method and its params. -/
@[expose]
def Method.json : Method → Value
  | .initialize capabilities? clientInfo protocolVersion =>
    .tableOf [("initialize", Initialize.json { capabilities?, clientInfo, protocolVersion })]
  | .initialized => .tableOf [("initialized", .tableOf [])]
  | .«sessions/list» names? => .tableOf [("sessions/list", Listed.json { names? })]
  | .«sessions/subscribe» => .tableOf [("sessions/subscribe", .tableOf [])]
  | .«sessions/unsubscribe» subscription =>
    .tableOf [("sessions/unsubscribe", Subscription.json { subscription })]
  | .«session/screen» name => .tableOf [("session/screen", Named.json { name })]
  | .«session/history» name => .tableOf [("session/history", Named.json { name })]
  | .«session/attach» command? name readOnly? =>
    .tableOf [("session/attach", Attaching.json { command?, name, readOnly? })]
  | .«session/table» name readOnly? =>
    .tableOf [("session/table", Tabling.json { name, readOnly? })]
  | .«session/start» args? name program =>
    .tableOf [("session/start", Starting.json { args?, name, program })]
  | .«session/resume» name => .tableOf [("session/resume", Named.json { name })]
  | .«session/send» data name => .tableOf [("session/send", Sending.json { data, name })]
  | .«session/input» data subscription =>
    .tableOf [("session/input", Keys.json { data, subscription })]
  | .«session/keys» events subscription =>
    .tableOf [("session/keys", Strokes.json { events, subscription })]
  | .«session/detach» name? subscription? =>
    .tableOf
      [("session/detach",
          .tableOf
            (optional "name" Value.string name? ++
              optional "subscription" ExactJSON.RPC.RequestId.value subscription?))]
  | .«session/kill» name => .tableOf [("session/kill", Named.json { name })]
  | .«session/rename» name new => .tableOf [("session/rename", Renaming.json { name, new })]
  | .«session/capture» history? name =>
    .tableOf [("session/capture", Capturing.json { history?, name })]
  | .«session/resize» cols name? rows subscription? =>
    .tableOf
      [("session/resize",
          .tableOf
            ([("cols", Value.integer cols)] ++ optional "name" Value.string name? ++
              [("rows", Value.integer rows)] ++
              optional "subscription" ExactJSON.RPC.RequestId.value subscription?))]
  | .«session/wait» name => .tableOf [("session/wait", Named.json { name })]

/-- **A member of a call's params**, as `serve` reads it: its key, whether a call may leave it out,
what a call sees of its value and why its value does not read, none when it reads. -/
structure Params.Member where
  /-- The member's key. -/
  key : String
  /-- Whether a call may leave the member out. -/
  optional : Bool
  /-- What a call sees of the member's value. -/
  view : Value → Value
  /-- Why the member's value does not read, none when it reads. -/
  why : Value → Option String

/-- **What a call sees of params of `members`**: of each member, what it sees of its value, and
nothing of a member of no key of theirs. -/
@[expose]
def Params.view (members : List Params.Member) : Value → Value :=
  Value.keepWith (members.map fun m => (m.key, m.view))

/-- The kind of a value, as a reason names it. -/
@[expose]
def Params.kind : Value → String
  | .null => "null"
  | .string _ => "string"
  | .integer _ => "integer"
  | .decimal _ => "decimal"
  | .boolean _ => "boolean"
  | .array _ => "array"
  | .table _ => "table"

open ExactJSON (write) in
/-- **Why a value is not `what` a member holds**: it expected `what` and found null, or the value's
kind and its canonical text. -/
@[expose]
def Params.mismatch (what : String) : Value → String
  | .null => s!"expected {what}, found null"
  | v => s!"expected {what}, found {Params.kind v} {write v}"

/-- **Why params of `members` do not read**, a reason that names them `name`: a value that is no
object is not their table; of an object, the first member a call must give that it lacks, by its
key, and else the first member whose value does not read, by its key, saying why; none when they
read. -/
@[expose]
def Params.why (name : String) (members : List Params.Member) : Value → Option String
  | .table ms =>
    match members.find? fun m => !m.optional && (ms.toList.lookup m.key).isNone with
    | some m => some s!"missing key {ExactJSON.stringText m.key}"
    | none =>
      members.findSome? fun m =>
        (ms.toList.lookup m.key).bind fun v => (m.why v).map fun e => s!"{m.key}: {e}"
  | v => some (Params.mismatch s!"a table ({name})" v)

/-- A text: a string. -/
@[expose]
def Params.text : Value → Option String
  | .string _ => none
  | v => some (Params.mismatch "a string" v)

/-- A flag: a boolean. -/
@[expose]
def Params.flag : Value → Option String
  | .boolean _ => none
  | v => some (Params.mismatch "a boolean" v)

/-- A count: an integer that is not negative. -/
@[expose]
def Params.count : Value → Option String
  | .integer n => if 0 ≤ n then none else some (Params.mismatch "a natural number" (.integer n))
  | v => some (Params.mismatch "a natural number" v)

/-- A request's id: a string, a number or null (`RPC.RequestId.of?`). -/
@[expose]
def Params.requestId (v : Value) : Option String :=
  match ExactJSON.RPC.RequestId.of? v with
  | some _ => none
  | none => some "expected a string, a number or null (an id)"

/-- Why the first of `items` that does not read, as `why` says, does not, by its index, counted
from `i`; none when each reads. -/
@[expose]
def Params.firstItem (why : Value → Option String) : Nat → List Value → Option String
  | _, [] => none
  | i, v :: items =>
    match why v with
    | some e => some s!"[{i}]: {e}"
    | none => Params.firstItem why (i + 1) items

/-- Items, each of which reads as `why` says: an array, the first item that does not read saying
why by its index. -/
@[expose]
def Params.items (why : Value → Option String) : Value → Option String
  | .array ⟨items⟩ => Params.firstItem why 0 items
  | v => some (Params.mismatch "an array" v)

/-- What a call sees of items: of an array, what `view` sees of each item, and of any other value,
all of it. -/
@[expose]
def Params.each (view : Value → Value) : Value → Value
  | .array items => .array (items.map view)
  | v => v

/-- A member a call must give, of key `key`, whose value reads as `why` says and of which a call
sees what `view` sees, all of it unless said. -/
@[expose]
def Params.Member.must (key : String) (why : Value → Option String) (view : Value → Value := id) :
    Params.Member := { key, optional := false, view, why }

/-- A member a call may leave out, of key `key`, whose value reads as `why` says and of which a
call sees what `view` sees, all of it unless said. -/
@[expose]
def Params.Member.may (key : String) (why : Value → Option String) (view : Value → Value := id) :
    Params.Member := { key, optional := true, view, why }

/-- A member of key `key`, which a call may leave out when `optional`, whose value is an object of
`members`, which a reason names by the member's key. -/
@[expose]
def Params.Member.table (key : String) (optional : Bool) (members : List Params.Member) :
    Params.Member := { key, optional, view := Params.view members, why := Params.why key members }

/-- **What a call's object holds of the calls whose params `calls` lists by method**: of a member
that is such a method, what its params' members see, and nothing of any other member. -/
@[expose]
def Params.callView (calls : List (String × List Params.Member)) : Value → Value :=
  Value.keepWith (calls.map fun c => (c.1, Params.view c.2))

/-- **Why a call of `method` with `params` does not read**, as the calls whose params `calls`
lists by method read: why its params do not read, a reason that names them by the method, after
the method; none when they read or `calls` lists no such method. -/
@[expose]
def Params.callWhy (calls : List (String × List Params.Member)) (method : String) (params : Value) :
    Option String :=
  ((calls.lookup method).bind fun members => Params.why method members params).map fun e =>
    s!"{method}: {e}"

/-- **A reader reads the calls whose params `calls` lists**, as `json` writes them: lawfully
(`ExactJSON.LawfulValue`), seeing of a value what their params' members see (`Params.callView`),
and refusing a call of a method `calls` lists saying why as `Params.callWhy` does. -/
@[expose, reducible]
def Params.Reads {α : Type} (json : α → Value) (reader : FromValue α)
    (calls : List (String × List Params.Member)) : Prop :=
  @ExactJSON.LawfulValue α ⟨json⟩ reader ∧
    reader.view = Params.callView calls ∧
    ∀ method params e,
      method ∈ calls.map (·.1) →
        reader.fromValue? (.tableOf [(method, params)]) = .error e →
        Params.callWhy calls method params = some e

/-- **The params of a key event's kinds**, by kind in increasing order, each the list of its members
by increasing key: a key's modifiers, flags a call may leave out, and its name, a text; a mouse
event's action and button, texts, its column and row, counts, its modifiers, and its column and row
in pixels, counts a call may leave out; and a paste's text. -/
@[expose]
def Stroke.params : List (String × List Params.Member) :=
  [("key",
      [.may "alt" Params.flag, .may "ctrl" Params.flag, .must "name" Params.text,
        .may "shift" Params.flag]),
    ("mouse",
      [.must "action" Params.text, .may "alt" Params.flag, .must "button" Params.text,
        .must "col" Params.count, .may "ctrl" Params.flag, .must "row" Params.count,
        .may "shift" Params.flag, .may "x" Params.count, .may "y" Params.count]),
    ("paste", [.must "text" Params.text])]

/-- What a call sees of a key event: of the member that names its kind, what its kind's members see
(`Params.callView`), and nothing of any other member. -/
@[expose]
def Stroke.view : Value → Value := Params.callView Stroke.params

/-- **Why a key event does not read**, as ExactJSON's codecs word it: of an object whose members
name one kind, whatever other members it holds, why that kind's members do not read
(`Params.callWhy`); of an object of one member that names no kind, that it names an unknown
constructor; and of any other value, that it is no table of one key that names a kind. -/
@[expose]
def Stroke.why (v : Value) : Option String :=
  match v with
  | .table members =>
    match members.toList.filter fun m => (Stroke.params.map (·.1)).contains m.1 with
    | [(kind, p)] => Params.callWhy Stroke.params kind p
    | _ =>
      match members.toList with
      | [(kind, _)] => some s!"unknown constructor {ExactJSON.stringText kind}"
      | _ => some (Params.mismatch "a table of one key, a constructor's name" v)
  | _ => some (Params.mismatch "a table of one key, a constructor's name" v)

/-- The members of who a party is (`Info`): its name, and its version, which it may leave out. -/
@[expose]
def Info.members : List Params.Member := [.must "name" Params.text, .may "version" Params.text]

/-- **The params of the methods `serve` answers**, by method in increasing order, each the list of
its members by increasing key: `initialize`'s capabilities, an object of no member it reads,
which a call may leave out, who the client is (`Info.members`) and the protocol version, a text;
the command a session runs, the arguments of a program and the names a listing names, items of
text; a name, a new name, the data of bytes and keys and a program, texts; key events, items each
of one of the kinds `Stroke.params` lists; whether an attach is read-only and a capture holds the
history, flags; columns and rows, counts; and a subscription, the id of the request that opened
it. -/
@[expose]
def Method.params : List (String × List Params.Member) :=
  [("initialize",
      [.table "capabilities" true [], .table "clientInfo" false Info.members,
        .must "protocolVersion" Params.text]),
    ("initialized", []),
    ("session/attach",
      [.may "command" (Params.items Params.text) (Params.each id), .must "name" Params.text,
        .may "readOnly" Params.flag]),
    ("session/capture", [.may "history" Params.flag, .must "name" Params.text]),
    ("session/detach", [.may "name" Params.text, .may "subscription" Params.requestId]),
    ("session/history", [.must "name" Params.text]),
    ("session/input", [.must "data" Params.text, .must "subscription" Params.requestId]),
    ("session/keys",
      [.must "events" (Params.items Stroke.why) (Params.each Stroke.view),
        .must "subscription" Params.requestId]),
    ("session/kill", [.must "name" Params.text]),
    ("session/rename", [.must "name" Params.text, .must "new" Params.text]),
    ("session/resize",
      [.must "cols" Params.count, .may "name" Params.text, .must "rows" Params.count,
        .may "subscription" Params.requestId]),
    ("session/resume", [.must "name" Params.text]), ("session/screen", [.must "name" Params.text]),
    ("session/send", [.must "data" Params.text, .must "name" Params.text]),
    ("session/start",
      [.may "args" (Params.items Params.text) (Params.each id), .must "name" Params.text,
        .must "program" Params.text]),
    ("session/table", [.must "name" Params.text, .may "readOnly" Params.flag]),
    ("session/wait", [.must "name" Params.text]),
    ("sessions/list", [.may "names" (Params.items Params.text) (Params.each id)]),
    ("sessions/subscribe", []), ("sessions/unsubscribe", [.must "subscription" Params.requestId])]

/-- **A request of a method `methods` lists**: the method, as one constructor each, and its typed
params. -/
inductive Call where
  /-- `sessions/list`. -/
  | list (params : Listed)
  /-- `sessions/subscribe`. -/
  | subscribe (params : NoParams)
  /-- `session/screen`. -/
  | screen (params : Named)
  /-- `session/history`. -/
  | history (params : Named)
  /-- `session/attach`. -/
  | attach (params : Attaching)
  /-- `session/table`. -/
  | table (params : Tabling)
  /-- `session/start`. -/
  | start (params : Starting)
  /-- `session/resume`. -/
  | resume (params : Named)
  /-- `session/send`. -/
  | send (params : Sending)
  /-- `session/detach` of a session by name. -/
  | detach (params : Named)
  /-- `session/kill`. -/
  | kill (params : Named)
  /-- `session/rename`. -/
  | rename (params : Renaming)
  /-- `session/capture`. -/
  | capture (params : Capturing)
  /-- `session/resize` of a session by name. -/
  | resize (params : Resizing)
  /-- `session/wait`. -/
  | wait (params : Named)
  deriving DecidableEq, Repr

/-- A call's method. -/
@[expose]
def Call.method : Call → String
  | .list _ => "sessions/list"
  | .subscribe _ => "sessions/subscribe"
  | .screen _ => "session/screen"
  | .history _ => "session/history"
  | .attach _ => "session/attach"
  | .table _ => "session/table"
  | .start _ => "session/start"
  | .resume _ => "session/resume"
  | .send _ => "session/send"
  | .detach _ => "session/detach"
  | .kill _ => "session/kill"
  | .rename _ => "session/rename"
  | .capture _ => "session/capture"
  | .resize _ => "session/resize"
  | .wait _ => "session/wait"

/-- The words of a call's command line after its command's: its options from its params, then `--`,
which every command takes before its operands (`Commands.Line.ended`), so that a name that starts
with `-` stays a name, then its operands. `session/send` is `send -- NAME -`, whose standard input
is `input`'s, a watch is `attach --read-only -- NAME` and an attach `attach -- NAME`, read-only on
request, its command after the name, and a table an attach with no command. -/
@[expose]
def Call.operands : Call → List String
  | .list p => ["--porcelain", "--"] ++ p.names?.getD []
  | .subscribe _ => ["--porcelain", "--"]
  | .screen p | .history p => ["--read-only", "--", p.name]
  | .attach p =>
    (if p.readOnly?.getD false then ["--read-only"] else []) ++ ["--", p.name] ++ p.command?.getD []
  | .table p => (if p.readOnly?.getD false then ["--read-only"] else []) ++ ["--", p.name]
  | .start p => ["--", p.name, p.program] ++ p.args?.getD []
  | .resume p | .detach p | .kill p | .wait p => ["--", p.name]
  | .send p => ["--", p.name, "-"]
  | .rename p => ["--", p.name, p.new]
  | .capture p => (if p.history?.getD false then ["--history"] else []) ++ ["--", p.name]
  | .resize p => ["--", p.name, toString p.cols, toString p.rows]

/-- **The command line a call is**: its method's command word (`methods`), then its operands. -/
@[expose]
def Call.words (call : Call) : List String :=
  ((methods.lookup call.method).map fun (_, word, _) => word).getD "" :: call.operands

/-- The standard input a call's command line reads: the bytes `session/send`'s `data` encodes in
base64 (`Base64.decode`), none for text that is no base64, and nothing for any other method. -/
@[expose]
def Call.input : Call → Option (List UInt8)
  | .send p => Base64.decode p.data.toList
  | _ => some []

/-- **The command line's request a call is**: each method `methods` lists, as its `Call`, with
its typed params, `session/detach` and `session/resize` when they name a session and no
subscription; none for the handshake, `sessions/unsubscribe` and the requests of an attach's
conversation. -/
@[expose]
def Method.call? : Method → Option Call
  | .«sessions/list» names? => some (.list { names? })
  | .«sessions/subscribe» => some (.subscribe {})
  | .«session/screen» name => some (.screen { name })
  | .«session/history» name => some (.history { name })
  | .«session/attach» command? name readOnly? => some (.attach { command?, name, readOnly? })
  | .«session/table» name readOnly? => some (.table { name, readOnly? })
  | .«session/start» args? name program => some (.start { args?, name, program })
  | .«session/resume» name => some (.resume { name })
  | .«session/send» data name => some (.send { data, name })
  | .«session/detach» (some name) none => some (.detach { name })
  | .«session/kill» name => some (.kill { name })
  | .«session/rename» name new => some (.rename { name, new })
  | .«session/capture» history? name => some (.capture { history?, name })
  | .«session/resize» cols (some name) rows none => some (.resize { cols, name, rows })
  | .«session/wait» name => some (.wait { name })
  | _ => none

/-- **Whether a call opens a subscription**: `sessions/subscribe`, the sessions table's, or a
watch's request (`Call.watches`); `serve` performs any other call under a ticket of its line. -/
@[expose]
def Call.subscribes : Call → Bool
  | .subscribe _ | .screen _ | .history _ | .attach _ | .table _ => true
  | _ => false

/-- **Whether a call asks for a watch** of a session's terminal: `session/screen`,
`session/history`, `session/attach` or `session/table`. -/
@[expose]
def Call.watches : Call → Bool
  | .screen _ | .history _ | .attach _ | .table _ => true
  | _ => false

/-! ## The sessions table -/

/-- A record of the sessions table: a session's record, as `ls --porcelain` gives it. -/
abbrev Record : Type := Linger.Display.Listing.Record

/-- The key a record is kept under: its session's name. -/
@[expose]
def Record.key (record : Record) : String := Linger.Display.Listing.Record.key record

/-- A record as an update reads it: without the two fields that read the clock, `idle`, which
changes each second a session is quiet, and `lastout`, the wall clock less `idle`, which two
listings of a quiet session may read a second apart, since the two clocks tick apart. -/
@[expose]
def Record.reading (record : Record) : Record := (record.erase "idle").erase "lastout"

/-- **A record as JSON**: an object of its fields by increasing key, each as its kind writes it, as
ExactJSON writes a dictionary (`codec_extTreeMap`). -/
@[expose]
def Record.json (record : Record) : Value :=
  .tableOf (record.toList.map fun (key, field) => (key, toValue field))

/-- The records of `latest` that `told` holds no record of under their key, or holds otherwise,
read without the clock (`Record.reading`). -/
@[expose]
def changes (told latest : List Record) : List Record :=
  latest.filter fun record =>
    (told.find? (·.key == record.key)).map Record.reading != some record.reading

/-- The keys of `told`'s records that `latest` holds no record under. -/
@[expose]
def removed (told latest : List Record) : List String :=
  (told.map Record.key).filter fun key => !latest.any (·.key == key)

/-- The params of `sessions/changed`: the records that replace those under their keys, the keys
that go, and the subscription it updates, by the id of the request that opened it. -/
structure Changed where
  /-- The records that replace those under their keys. -/
  records : List Record
  /-- The keys that go. -/
  removed : List String
  /-- The subscription, by the id of the request that opened it. -/
  subscription : Id

/-- `sessions/changed`'s params as JSON. -/
@[expose]
def Changed.json (c : Changed) : Value :=
  .tableOf
    [("records", .array (c.records.map Record.json).toArray), ("removed", strings c.removed),
      ("subscription", c.subscription.value)]

/-- **The params of `sessions/changed`**: the records that replace those under their keys, the
keys that go, and the subscription it updates, the request id that opened it. -/
@[expose]
def update (id : Id) (records : List Record) (gone : List String) : Value :=
  Changed.json { records, removed := gone, subscription := id }

/-- A table as a reader holds it, the record under each key: here the first of `records` under
it. -/
@[expose]
def View.of (records : List Record) (key : String) : Option Record := records.find? (·.key == key)

/-- A table after an update, as a reader applies one: none under a key it removes, and under any
other key its record, or else the one held before. -/
@[expose]
def View.apply (view : String → Option Record) (records : List Record) (gone : List String)
    (key : String) : Option Record :=
  if gone.contains key then none else (records.find? (·.key == key)).or (view key)

/-! ## What a connection watches, and a terminal's rows as JSON -/

/-- A control of an attach or a table of a host's session that its host has yet to answer whole:
the id of its request, how many of the requests it became the host has yet to answer, and the
first error the host answered of those it answered. -/
structure Awaiting where
  /-- The id of the control's request. -/
  asker : Id
  /-- How many of the requests the control became the host has yet to answer. -/
  owed : Nat
  /-- The first error the host answered of the control's requests, if any. -/
  first : Option ExactJSON.RPC.Error := none

/-- The bridge of an attach or a table open on a host's session: the host, as its request's target
names it (`targetHost`), and the controls whose answers it awaits, oldest first. -/
structure Far where
  /-- The host. -/
  host : String
  /-- The controls the host has yet to answer whole, oldest first. -/
  awaiting : List Awaiting := []

/-- The bridge of an attach or a table just opened on the session of `host`, which awaits nothing.
-/
@[expose]
def Far.fresh (host : String) : Far := { host }

/-- A control of a writable attach or table of this host's session that its daemon has yet to
confirm: the id of its request, and whether it carries keys (`Wire.Msg.input`, `Wire.Msg.keys`),
which its daemon
drops once the session's program left unread all the input it holds for it, where it drops no
other message, a size included. -/
structure Confirming where
  /-- The id of the control's request. -/
  asker : Id
  /-- Whether the control carries keys. -/
  keys : Bool

/-- The controls of a writable attach or table of this host's session its daemon has yet to
confirm, oldest first: those whose frames went before the `info` in flight on its connection, and
those whose frames went after it; and how many bytes of the connection's keys its daemon told it
dropped (`Wire.Msg.dropped`), as of its last answer to an `info` and since. -/
structure Near where
  /-- Those whose frames went before the `info` in flight; none when none is. -/
  fenced : List Confirming := []
  /-- Those whose frames went after it. -/
  waiting : List Confirming := []
  /-- How many bytes of the connection's keys its daemon told it dropped as of its last answer to
  an `info`. -/
  answered : Nat := 0
  /-- The most bytes of the connection's keys its daemon told it dropped, as of that answer or
  since, while an `info` was in flight. -/
  told : Nat := 0

/-- Who answers an open attach's or table's controls: its daemon, on this host (`Near`), or its
host's `serve`, over a bridge (`Far`). -/
inductive Link where
  /-- The daemon of a session of this host. -/
  | near (near : Near)
  /-- The bridge to a host's `serve`. -/
  | far (far : Far)

/-- The link of an attach or a table just opened, to the host its target names, if any, which
awaits nothing. -/
@[expose]
def Link.fresh : Option String → Link
  | some host => .far (Far.fresh host)
  | none => .near {}

/-- What a connection holds for a watch, a subscription to a session's terminal: asked for and not
answered yet, a screen's or a history's; open on a screen, which its subscriber was last told and
the latest look found; open on a history, with the lines that left the screen since the last
update, a bounded tail and a count of those it dropped; an attach, read-only or not, asked for and
not answered yet, of a host's session or not, or open, with its decoder (`D`) of its connection's
frames, the bytes that wait for its subscriber and its link; or a table, read-only or not, asked
for and not answered yet, of a host's session or not, or open, with how many frames it sent, the
grid its subscriber holds, the grid the latest look found and what passed since its last frame,
and either way with its decoder of its connection's frames, and, open, its link. -/
inductive Watch (D : Type) where
  /-- Asked for, of a history or else of a screen, and not answered yet. -/
  | asked (history : Bool)
  /-- Open on a screen: what its subscriber was last told, and what the latest look found. -/
  | screen (told latest : Screen)
  /-- Open on a history: the lines that left since the last update. -/
  | history (pending : Log Line)
  /-- An attach asked for, read-only or not, and not answered yet, of the session of `host`, when
  its target names one. -/
  | attaching (readOnly : Bool) (host : Option String)
  /-- An attach open, read-only or not: the decoder of its connection's frames, the bytes that
  wait for its subscriber, in order, and its link. -/
  | stream (readOnly : Bool) (decoder : D) (pending : List UInt8) (link : Link)
  /-- A table asked for, read-only or not, and not answered yet, of the session of `host`, when its
  target names one, and the decoder of its connection's frames. -/
  | tabling (readOnly : Bool) (host : Option String) (decoder : D)
  /-- A table open, read-only or not: how many frames it sent, the grid its subscriber holds, none
  before the first frame, the grid the latest look found, what passed since its last frame, the
  decoder of its connection's frames, and its link. -/
  |
  table (readOnly : Bool) (version : Nat) (told : Option Table.Grid) (latest : Table.Grid)
    (pending : Table.Passed) (decoder : D) (link : Link)

/-- The most watches a connection holds at once: a watch past them is refused. -/
@[expose]
def maxWatches : Nat := 16

/-- **The host a target names**: what follows its first `@`, as `parseTarget` splits a target it
takes; none for a target with no `@`, the name of a session of this host. -/
@[expose]
def targetHost (target : String) : Option String :=
  if (target.splitOn "@").tail.isEmpty then none
  else some (String.intercalate "@" (target.splitOn "@").tail)

/-- Whether a request asks to attach read-only: an attach's, as `attach --read-only` does. -/
@[expose]
def readsOnly : Api.Request → Bool
  | .attach readOnly _ _ => readOnly
  | _ => false

/-- **The watch a call opens**, of its command line's request, `request`, and the start of a
connection's decoder, `start`: `session/screen` a screen's asked for and `session/history` a
history's, and `session/attach` an attach and `session/table` a table, each read-only as `request`
is (`readsOnly`) and of the session of the host its target names (`targetHost`), the table with
its decoder at its start; any other call opens none. -/
@[expose]
def Call.watch? {D : Type} (start : D) : Call → Api.Request → Option (Watch D)
  | .screen _, _ => some (.asked false)
  | .history _, _ => some (.asked true)
  | .attach p, request => some (.attaching (readsOnly request) (targetHost p.name))
  | .table p, request => some (.tabling (readsOnly request) (targetHost p.name) start)
  | _, _ => none

/-- The host of the session an attach or a table watches, when its target names one; none for any
other watch. -/
@[expose]
def Watch.host? {D : Type} : Watch D → Option String
  | .attaching _ host | .tabling _ host _ => host
  | .stream _ _ _ (.far far) | .table _ _ _ _ _ _ (.far far) => some far.host
  | _ => none

/-- The link of an attach or a table open; none for any other watch. -/
@[expose]
def Watch.link? {D : Type} : Watch D → Option Link
  | .stream _ _ _ link | .table _ _ _ _ _ _ link => some link
  | _ => none

/-- The bridge of an attach or a table open on a host's session; none for any other watch. -/
@[expose]
def Watch.far? {D : Type} : Watch D → Option Far
  | .stream _ _ _ (.far far) | .table _ _ _ _ _ _ (.far far) => some far
  | _ => none

/-- Whether a watch is a table open: one that took its first look. -/
@[expose]
def Watch.opened {D : Type} : Watch D → Bool
  | .table .. => true
  | _ => false

/-- The controls an attach or a table open on this host's session has yet to have confirmed; none
for any other watch. -/
@[expose]
def Watch.near? {D : Type} : Watch D → Option Near
  | .stream _ _ _ (.near near) | .table _ _ _ _ _ _ (.near near) => some near
  | _ => none

/-- A watch whose link is `link` instead: an attach or a table open with that link, and any other
watch as it is. -/
@[expose]
def Watch.withLink {D : Type} (link : Link) : Watch D → Watch D
  | .stream readOnly decoder pending _ => .stream readOnly decoder pending link
  | .table readOnly version told latest pending decoder _ =>
    .table readOnly version told latest pending decoder link
  | w => w

/-- A watch asked for and not answered yet: a screen's or a history's, an attach's or a table's. -/
@[expose]
def Watch.Unanswered {D : Type} : Watch D → Prop
  | .asked _ | .attaching .. | .tabling .. => True
  | _ => False

/-- A watch open: on a screen or a history, or an attach or a table answered. -/
@[expose]
def Watch.Open {D : Type} : Watch D → Prop
  | .screen .. | .history _ | .stream .. | .table .. => True
  | _ => False

/-- An attach, asked for or open. -/
@[expose]
def Watch.Attach {D : Type} : Watch D → Prop
  | .attaching .. | .stream .. => True
  | _ => False

/-- The two lowercase hexadecimal digits of a byte. -/
@[expose]
def hexByte (b : UInt8) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)]

/-- A colour a pen draws with as its JSON holds it: a palette index, or a 24-bit colour as
`#rrggbb`. -/
inductive Hue where
  /-- A palette index. -/
  | index (value : Nat)
  /-- A 24-bit colour, `#rrggbb`. -/
  | rgb (text : String)
  deriving DecidableEq, Repr

/-- A colour as JSON: a palette index as an integer and a 24-bit colour as a string. -/
@[expose]
def Hue.json : Hue → Value
  | .index value => .integer value
  | .rgb text => .string text

/-- **A colour as JSON**: a palette index an integer, a 24-bit colour its `#rrggbb` string. -/
instance : ToValue Hue := ⟨Hue.json⟩

/-- **A colour read from JSON**: a natural integer a palette index and a string a 24-bit
colour. -/
instance : FromValue Hue where
  fromValue?
    | .integer value =>
      if 0 ≤ value then .ok (.index value.toNat) else .error "a palette index below 0"
    | .string text => .ok (.rgb text)
    | _ => .error "a colour that is neither an index nor a string"

/-- A terminal's colour as its pen's JSON holds it: none for the default. -/
@[expose]
def Hue.of : Terminal.Vt.Color → Option Hue
  | .default => none
  | .idx i => some (.index i.toNat)
  | .rgb r g b => some (.rgb ("#" ++ hexByte r ++ hexByte g ++ hexByte b))

/-- A pen as JSON holds it: its colours, `fg` and `bg`, when not the default, and each attribute
it sets. -/
structure Style where
  /-- The background colour. -/
  bg? : Option Hue := none
  /-- Whether it blinks. -/
  blink? : Option Bool := none
  /-- Whether it is bold. -/
  bold? : Option Bool := none
  /-- Whether it is dim. -/
  dim? : Option Bool := none
  /-- The foreground colour. -/
  fg? : Option Hue := none
  /-- Whether it is italic. -/
  italic? : Option Bool := none
  /-- Whether it is reversed. -/
  reverse? : Option Bool := none
  /-- Whether it strikes its text through. -/
  strike? : Option Bool := none
  /-- Whether it underlines. -/
  underline? : Option Bool := none
  deriving DecidableEq, Repr

/-- A pen's style as JSON. -/
@[expose]
def Style.json (p : Style) : Value :=
  .tableOf
    (optional "bg" Hue.json p.bg? ++ optional "blink" Value.boolean p.blink? ++
      optional "bold" Value.boolean p.bold? ++
      optional "dim" Value.boolean p.dim? ++
      optional "fg" Hue.json p.fg? ++
      optional "italic" Value.boolean p.italic? ++
      optional "reverse" Value.boolean p.reverse? ++
      optional "strike" Value.boolean p.strike? ++
      optional "underline" Value.boolean p.underline?)

/-- An attribute as a style holds it: `true` when set, and left out otherwise. -/
@[expose]
def setFlag (set : Bool) : Option Bool := if set then some true else none

/-- **A pen as JSON holds it**, compactly: `fg` and `bg` when they are not the default, and each of
`bold`, `dim`, `italic`, `underline`, `blink`, `reverse` and `strike` that is set, as `true`; the
default pen is `{}`. -/
@[expose]
def Style.of (p : Terminal.Vt.Pen) : Style :=
  { bg? := Hue.of p.bg, blink? := setFlag p.blink, bold? := setFlag p.bold, dim? := setFlag p.dim,
    fg? := Hue.of p.fg, italic? := setFlag p.italic, reverse? := setFlag p.reverse,
    strike? := setFlag p.strike, underline? := setFlag p.underline }

/-- A run as JSON holds it: its length and its pen's style. -/
@[expose]
def Span.wire (s : Span) : Nat × Style := (s.length, Style.of s.pen)

/-- A run as JSON: `[length, style]`. -/
@[expose]
def spanJson (s : Nat × Style) : Value := .array #[.integer s.1, s.2.json]

/-- A line's text as JSON holds it: its UTF-8, `""` for bytes that are not. -/
@[expose]
def Line.textOf (line : Line) : String :=
  (String.fromUTF8? (ByteArray.mk line.text.toArray)).getD ""

/-- A screen's line as JSON holds it: its number, its runs and its text. -/
structure Numbered where
  /-- The line's number, from 0 at the top. -/
  line : Nat
  /-- Its runs, each `[length, style]`. -/
  spans : List (Nat × Style)
  /-- Its text. -/
  text : String
  deriving DecidableEq, Repr

/-- A screen's line as JSON: `{line, spans, text}`. -/
@[expose]
def Numbered.json (r : Numbered) : Value :=
  .tableOf
    [("line", .integer r.line), ("spans", .array (r.spans.map spanJson).toArray),
      ("text", .string r.text)]

/-- A line under its number as JSON holds it. -/
@[expose]
def Line.row (y : Nat) (line : Line) : Numbered :=
  { line := y, spans := line.spans.map Span.wire, text := line.textOf }

/-- A line that left a screen as JSON holds it: its runs and its text. -/
structure Scrolled where
  /-- Its runs, each `[length, style]`. -/
  spans : List (Nat × Style)
  /-- Its text. -/
  text : String
  deriving DecidableEq, Repr

/-- A line that left a screen as JSON: `{spans, text}`. -/
@[expose]
def Scrolled.json (r : Scrolled) : Value :=
  .tableOf [("spans", .array (r.spans.map spanJson).toArray), ("text", .string r.text)]

/-- A line that left a screen as JSON holds it. -/
@[expose]
def Line.scrolled (line : Line) : Scrolled :=
  { spans := line.spans.map Span.wire, text := line.textOf }

/-- The cursor as JSON: `{visible, x, y}`. -/
@[expose]
def Cursor.json (c : Cursor) : Value :=
  .tableOf [("visible", .boolean c.visible), ("x", .integer c.x), ("y", .integer c.y)]

/-- What a result shows beside its answer, each member only when it shows it: a screen's `cursor`,
`rows` and `title`, a capture's bytes in base64, `data`, how a session ended, `ending`, a listing's
`records`, the last lines a request said, `said`, and how many before them it dropped,
`saidDropped`, and any other text, `text`. -/
structure Shows where
  /-- A screen's cursor. -/
  cursor? : Option Cursor := none
  /-- A capture's bytes, in base64. -/
  data? : Option String := none
  /-- How a session ended, as `ls` gives it. -/
  ending? : Option Record := none
  /-- A listing's records. -/
  records? : Option (List Record) := none
  /-- A screen's lines, top first. -/
  rows? : Option (List Numbered) := none
  /-- The last lines a request said. -/
  said? : Option (List String) := none
  /-- How many lines before them it dropped. -/
  saidDropped? : Option Nat := none
  /-- Any other text. -/
  text? : Option String := none
  /-- A screen's window title. -/
  title? : Option String := none

/-- What a result shows as its members, by increasing key. -/
@[expose]
def Shows.members (s : Shows) : List (String × Value) :=
  optional "cursor" Cursor.json s.cursor? ++ optional "data" Value.string s.data? ++
    optional "ending" Record.json s.ending? ++
    optional "records" (fun records => .array (records.map Record.json).toArray) s.records? ++
    optional "rows" (fun rows => .array (rows.map Numbered.json).toArray) s.rows? ++
    optional "said" strings s.said? ++
    optional "saidDropped" (fun (n : Nat) => Value.integer n) s.saidDropped? ++
    optional "text" Value.string s.text? ++
    optional "title" Value.string s.title?

/-- **What answers a request**: the answer its command line would exit with, by name and code, and
what it shows. -/
structure Result extends Shows where
  /-- The answer's name (`answerName`). -/
  answer : String
  /-- The answer's code. -/
  code : Nat

/-- **A result as JSON**: `answer` and `code`, then what it shows, by increasing key. -/
@[expose]
def Result.json (r : Result) : Value :=
  .tableOf
    ([("answer", Value.string r.answer), ("code", Value.integer r.code)] ++ r.toShows.members)

/-- **What a result shows of what a request said** as it went: its last lines, each character as
`clean` makes it, and how many before them it dropped. -/
@[expose]
def Said.shows (clean : Char → Char) (said : Log String) : Shows :=
  { said? := some (said.tail.map (·.map clean)), saidDropped? := some said.dropped }

/-- **The record of how a session ended that a request found**, when it found that it ended: the
one `records` gives of the ending's fields (`fields`), as `ls` gives it; none for anything else it
found. -/
@[expose]
def endRecord (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String)) : Api.Found → Option Record
  | .ended ending => (records [fields ending]).head?
  | _ => none

/-- **What a call's result shows of what its request found and said**: what it said
(`Said.shows`) and how a session it found ended (`endRecord`). -/
@[expose]
def callShows (clean : Char → Char) (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String)) (found : Api.Found) (said : Log String) :
    Shows := { Said.shows clean said with ending? := endRecord records fields found }

/-- **The result of what a request found**, where `answerOf` gives the answer of what it found and
`code` an answer's code: that answer, by name and code, and what it shows. -/
@[expose]
def Result.of (answerOf : Api.Found → Os.Answer) (code : Os.Answer → UInt32) (found : Api.Found)
    (shows : Shows) : Result :=
  { toShows := shows, answer := answerName (answerOf found), code := (code (answerOf found)).toNat }

/-- **How a watch ended**, which a watch not answered yet answers its request with and an open one
gives as its last update's `closed`: what it found and what its request said, as a call's result
shows them (`callShows`). -/
@[expose]
def endResult (answerOf : Api.Found → Os.Answer) (code : Os.Answer → UInt32) (clean : Char → Char)
    (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String)) (found : Api.Found) (said : Log String) :
    Result := Result.of answerOf code found (callShows clean records fields found said)

/-- **What the result of `session/screen` shows of a screen**: its `rows`, each line under its
number, top first, its `cursor` and its `title`. -/
@[expose]
def Screen.shows (screen : Screen) : Shows :=
  { cursor? := some screen.cursor,
    rows? := some (screen.lines.zipIdx.map fun (line, y) => line.row y),
    title? := some screen.title }

/-- The params of `session/screen/changed`: how the watch ended, on its last update, the cursor and
the title when they changed, the numbers of the lines that went, the lines that changed, each under
its number, and the subscription it updates, by the id of the request that opened it. -/
structure ScreenChanged where
  /-- How the watch ended, on its last update. -/
  closed? : Option Result := none
  /-- The cursor, when it changed. -/
  cursor? : Option Cursor := none
  /-- The numbers of the lines that went. -/
  removed : List Nat
  /-- The lines that changed, each under its number. -/
  rows : List Numbered
  /-- The subscription, by the id of the request that opened it. -/
  subscription : Id
  /-- The window title, when it changed. -/
  title? : Option String := none

/-- `session/screen/changed`'s params as JSON. -/
@[expose]
def ScreenChanged.json (u : ScreenChanged) : Value :=
  .tableOf
    (optional "closed" Result.json u.closed? ++ optional "cursor" Cursor.json u.cursor? ++
      [("removed", .array (u.removed.map fun (y : Nat) => .integer y).toArray),
        ("rows", .array (u.rows.map Numbered.json).toArray),
        ("subscription", u.subscription.value)] ++
      optional "title" Value.string u.title?)

/-- **The params of `session/screen/changed`**: the subscription it updates, the id of the request
that opened it, the `rows` that changed, each under its number, the numbers of the lines that
went, `removed`, the `cursor` and the `title` when they changed, and, on its last update, how the
watch ended, `closed`. -/
@[expose]
def Screen.update (id : Id) (u : Screen.Update) (closed : Option Result := none) : Value :=
  ScreenChanged.json
    { closed? := closed, cursor? := u.cursor, removed := u.removed,
      rows := u.lines.map fun (y, line) => line.row y, subscription := id, title? := u.title }

/-- The params of `session/history/changed`: how the watch ended, on its last update, how many
lines it dropped before those it carries, the lines that left the screen, oldest first, and the
subscription it updates, by the id of the request that opened it. -/
structure HistoryChanged where
  /-- How the watch ended, on its last update. -/
  closed? : Option Result := none
  /-- How many lines it dropped before those it carries. -/
  dropped : Nat
  /-- The lines that left the screen, oldest first. -/
  lines : List Scrolled
  /-- The subscription, by the id of the request that opened it. -/
  subscription : Id

/-- `session/history/changed`'s params as JSON. -/
@[expose]
def HistoryChanged.json (u : HistoryChanged) : Value :=
  .tableOf
    (optional "closed" Result.json u.closed? ++
      [("dropped", .integer u.dropped), ("lines", .array (u.lines.map Scrolled.json).toArray),
        ("subscription", u.subscription.value)])

/-- **The params of `session/history/changed`**: the subscription it updates, the id of the request
that opened it, the `lines` that left the screen since the last update, oldest first, how many
before them it `dropped`, and, on its last update, how the watch ended, `closed`. -/
@[expose]
def Log.update (id : Id) (log : Log Line) (closed : Option Result := none) : Value :=
  HistoryChanged.json
    { closed? := closed, dropped := log.dropped, lines := log.tail.map Line.scrolled,
      subscription := id }

/-- The params of `session/output`: how the attach ended, on its last update, the bytes it carries
in base64, and the subscription it updates, by the id of the request that opened the attach. -/
structure Output where
  /-- How the attach ended, on its last update. -/
  closed? : Option Result := none
  /-- The bytes, in base64. -/
  data : String
  /-- The subscription, by the id of the request that opened the attach. -/
  subscription : Id

/-- `session/output`'s params as JSON. -/
@[expose]
def Output.json (u : Output) : Value :=
  .tableOf
    (optional "closed" Result.json u.closed? ++
      [("data", .string u.data), ("subscription", u.subscription.value)])

/-! ## The lines of `serve`'s input, and of a host's `serve`

`serve` reads its standard input as lines, each up to its newline: a line of at most `lineCap`
bytes is its bytes, and a longer one is no message (`Received.lines`). linger reads what a host's
`serve` writes as lines too, as `serve` reads its own input, a host's cap, `hostLineCap`, in place
of `lineCap` (`Received.linesAt`, `HostLine`). -/

/-- The longest line `serve` reads, in bytes, its newline aside: a longer one is no message, and
its bytes are dropped as they come. -/
@[expose]
def lineCap : Nat := 1048576

/-- The longest line linger reads of a host's `serve`, in bytes, its newline aside, as `lineCap` is
of `serve`'s own input: a longer one is no message, and its bytes are dropped as they come. A
host's answers carry what its sessions show, a screen or a listing, which no line of `serve`'s
input does, so the cap of a host's lines is 64 times that of `serve`'s own. -/
@[expose]
def hostLineCap : Nat := 67108864

/-- A line read up to a cap: its bytes, or a line longer than the cap, `lineCap` for a line of
`serve`'s input and `hostLineCap` for one a host's `serve` wrote. -/
inductive Received where
  /-- The bytes of a line, its newline aside. -/
  | text (bytes : List UInt8)
  /-- A line longer than the cap. -/
  | overlong

/-- The line a reader of lines up to `cap` reads of a line's bytes, its newline aside: the bytes,
when they are at most `cap`, and otherwise a line longer than `cap`. -/
@[expose]
def Received.ofLineAt (cap : Nat) (line : List UInt8) : Received :=
  if line.length ≤ cap then .text line else .overlong

/-- The line `serve` reads of a line's bytes, its newline aside: the bytes, when they are at most
`lineCap`, and otherwise a line longer than `lineCap`. -/
@[expose]
def Received.ofLine (line : List UInt8) : Received := Received.ofLineAt lineCap line

/-- The lines bytes end after `held`, the bytes of a line they continue, read up to `cap`, in
order: each up to its newline, `held` first for the first, read as `Received.ofLineAt` reads its
bytes; the bytes after the last newline end no line. -/
@[expose]
def Received.linesAfter (cap : Nat) : List UInt8 → List UInt8 → List Received
  | _, [] => []
  | held, b :: bytes =>
    if b = 10 then Received.ofLineAt cap held :: Received.linesAfter cap [] bytes
    else Received.linesAfter cap (held ++ [b]) bytes

/-- **The lines of a stream, read up to `cap`**, in order: each up to its newline, read as
`Received.ofLineAt` reads its bytes, a line of at most `cap` bytes as its bytes and a longer one as
overlong; the bytes after the last newline end no line. -/
@[expose]
def Received.linesAt (cap : Nat) (bytes : List UInt8) : List Received :=
  Received.linesAfter cap [] bytes

/-- **The lines of a stream**, as `serve` reads its input, in order: each up to its newline, a line
of at most `lineCap` bytes as its bytes and a longer one as overlong; the bytes after the last
newline end no line. -/
@[expose]
def Received.lines (bytes : List UInt8) : List Received := Received.linesAt lineCap bytes

/-- What a reader of lines up to `cap` holds of the line bytes leave unended after `held`, the
bytes of a line they continue: the bytes after their last newline, after `held` when they hold
none, at most a byte more than `cap`, as many as tell a line of at most `cap` bytes from a
longer one. -/
@[expose]
def Received.heldAfter (cap : Nat) : List UInt8 → List UInt8 → List UInt8
  | held, [] => held.take (cap + 1)
  | held, b :: bytes =>
    if b = 10 then Received.heldAfter cap [] bytes else Received.heldAfter cap (held ++ [b]) bytes

/-- **What a reader of lines up to `cap` holds of a stream**: the bytes of the line it leaves
unended, at most a byte more than `cap`, and nothing of a line a newline ended. -/
@[expose]
def Received.heldAt (cap : Nat) (bytes : List UInt8) : List UInt8 := Received.heldAfter cap [] bytes

/-- **What `serve` holds of its input**: the bytes of the line it leaves unended, at most a byte
more than `lineCap`, and nothing of a line a newline ended. -/
@[expose]
def Received.held (bytes : List UInt8) : List UInt8 := Received.heldAt lineCap bytes

/-- What a line read up to `cap` reads as, with `readLine` reading a line's JSON text: a line
longer than `cap` reads as no JSON, ending where it passed `cap`. -/
@[expose]
def Received.readAt (cap : Nat) (readLine : ByteArray → Except ExactJSON.ReadError Value) :
    Received → Except ExactJSON.ReadError Value
  | .text bytes => readLine (ByteArray.mk bytes.toArray)
  | .overlong => .error { offset := cap, message := s!"the line is longer than {cap} bytes" }

/-- What a line `serve` read reads as, with `readLine` reading a line's JSON text: a line longer
than `lineCap` reads as no JSON, ending where it passed `lineCap`. -/
@[expose]
def Received.read (readLine : ByteArray → Except ExactJSON.ReadError Value) :
    Received → Except ExactJSON.ReadError Value := Received.readAt lineCap readLine

/-- A line linger read of what a host's `serve` writes, read up to `hostLineCap`, as `Received` is
one `serve` read of its own input, its bytes held as a byte array: its bytes, or a line longer than
`hostLineCap`. -/
inductive HostLine where
  /-- The bytes of a line, its newline aside. -/
  | text (bytes : ByteArray)
  /-- A line longer than `hostLineCap`. -/
  | overlong

/-- The line a host's line is, as `serve` reads lines: its bytes, or a line longer than the cap. -/
@[expose]
def HostLine.received : HostLine → Received
  | .text bytes => .text bytes.data.toList
  | .overlong => .overlong

/-- **What a host's line reads as**, with `readLine` reading a line's JSON text, as
`Received.readAt hostLineCap` reads it: a line longer than `hostLineCap` reads as no JSON, ending
where it passed `hostLineCap`. linger reads each line of a host's with `serve`'s own reader of a
line, `Linger.App.Serve.json.readLine`, as `serve` reads each of its own input
(`Received.read`). -/
@[expose]
def HostLine.read (readLine : ByteArray → Except ExactJSON.ReadError Value) :
    HostLine → Except ExactJSON.ReadError Value
  | .text bytes => readLine bytes
  | .overlong =>
    .error { offset := hostLineCap, message := s!"the line is longer than {hostLineCap} bytes" }

/-! ## How `serve` reads its lines, and what it reads and writes as JSON -/

/-- How `serve` reads its lines and what it reads and writes as JSON: how it reads a method's call,
the lines of its input, from what it holds of the line it is reading, a line and a call's request
and input, the result it gives of what a request found and what it shows, and the records it gives
of a listing's rows, which `ls --porcelain` prints. linger's is `Linger.App.Serve.json`. -/
structure Json where
  /-- How `serve` reads a method's call (`Method.reader`). -/
  reader : FromValue Method
  /-- What `serve` holds of the line it is reading (`Lines`). -/
  L : Type
  /-- What `serve` holds before it reads a byte (`{}`). -/
  start : L
  /-- What `serve` holds after it reads bytes, and the lines they end, in order (`Lines.feed`). -/
  feed : L → List UInt8 → L × List Received
  /-- How `serve` reads a line's JSON text (`readLine`). -/
  readLine : ByteArray → Except ExactJSON.ReadError Value
  /-- How `serve` reads a call's request and its standard input, or why it refuses the call
  (`Call.request?`). -/
  request? : Call → Except String (Api.Request × List UInt8)
  /-- The result `serve` gives of what a request found and what it shows (`result`). -/
  result : Api.Found → Shows → Value
  /-- The records `serve` gives of a listing's rows, which `ls --porcelain` prints (`records`). -/
  records : List (List (String × String)) → List Record

/-- The lines `J` reads of chunks of a stream, from what it holds, `l`: what it holds after them,
and the lines they end, in order. -/
@[expose]
def Json.run (J : Json) : J.L → List (List UInt8) → J.L × List Received
  | l, [] => (l, [])
  | l, chunk :: chunks =>
    ((Json.run J (J.feed l chunk).1 chunks).1,
      (J.feed l chunk).2 ++ (Json.run J (J.feed l chunk).1 chunks).2)

/-! ## Lines as JSON-RPC 2.0

`serve` answers each line as ExactJSON's JSON-RPC answers it (`RPC.respond`), so the envelope is
JSON-RPC's as ExactJSON writes it: a text that is no JSON gets the parse error, -32700, whose data
says where reading stopped and why; a value that is no request object, and an empty batch, an
invalid request, -32600; a call `Method`'s codec does not read, of a method it does not know, a
method not found, -32601, and otherwise invalid params, -32602, whose data says why; a request's
response carries the id it gave, a string, null or a number of its value, as ExactJSON writes that
value (`1.50` as `1.5`); a notification gets none; and a batch gets one array of the responses to
its members, in order. What linger answers is each call's answer: an error of its own, a result at
once, or the result of the request it performs, so the response waits for each request it
performs. -/

/-- The error of a request before the handshake ends, -32002, the code LSP gives it. -/
@[expose]
def notInitialized : ExactJSON.RPC.Error := { code := -32002, message := "not initialized" }

/-- **The refusal of a control of a read-only attach or table**, -32001, a code JSON-RPC 2.0 leaves
to servers: `session/input`, `session/keys` or `session/resize` naming one, and serve-table 2's
`ui/input`, `ui/keys` or `ui/resize` of a read-only `serve-table`. It types nothing and sizes
nothing. -/
@[expose]
def readOnlyRefused : ExactJSON.RPC.Error :=
  { code := -32001, message := "read-only: input refused" }

/-- The error of a control that names no attach or table open: one not answered yet, which has no
connection to the session yet, or none at all. -/
@[expose]
def noSuchSubscription : ExactJSON.RPC.Error := ExactJSON.RPC.invalidParams "no such subscription"

/-- Why `session/resize` of a size the emulator does not keep as it is, past 1 to 1000 columns or
rows, is refused. -/
@[expose]
def sizeRange : String := "cols and rows must each be from 1 to 1000"

/-- JSON-RPC's invalid request, -32600, with why `serve` refuses the request as its data. -/
@[expose]
def refused (why : String) : ExactJSON.RPC.Error :=
  { ExactJSON.RPC.invalidRequest with data? := some (.string why) }

/-- Why `serve` refuses the handshake, or a subscription, sent as no message of its own. -/
@[expose]
def alone : String :=
  "the handshake and each subscription are messages of their own, outside any batch, and a \
    subscription is a request, with an id"

/-- Why `serve` refuses a control of an attach or a table in a batch: its daemon or its host
answers it after the batch is answered. -/
@[expose]
def controlAlone : String :=
  "each control of an attach or a table is a message of its own, outside any batch"

/-- **The failure of a request whose host gave no answer**, -32803, LSP's RequestFailed: a request
`serve` took and forwarded to the host's `serve`, which gave no answer linger reads before its
bridge ended, so that it may or may not have reached the session; its message names the host, as
clean text. -/
@[expose]
def noAnswer (host : String) : ExactJSON.RPC.Error :=
  { code := -32803, message := "no answer from linger serve on '" ++ host ++ "'" }

/-- **The failure of a control its daemon did not confirm**, -32803, LSP's RequestFailed: its
frames went on its connection, but the attach, the table or the connection ended before its daemon
answered the `info` after them, so it may or may not have reached the session. -/
@[expose]
def unconfirmed : ExactJSON.RPC.Error :=
  { code := -32803, message := "no answer from the session's daemon" }

/-- **The failure of controls whose keys their daemon dropped**, -32803, LSP's RequestFailed: the
controls with keys an `info`'s answer answers, before which their daemon told that it had dropped
`told` bytes of the connection's keys in all, more than the `answered` it had told as of its last
answer, or as many as it counts (`Peer.droppedCap`), the session's program having left unread all
the input its daemon holds for it; its message says how many it dropped since, as at least that many
once it told the most it counts, and, when it had told that already, that it cannot tell; it speaks
of the keys of every control of keys the answer answers, this request's and those answered with it,
since the count does not say whose keys it dropped. -/
@[expose]
def droppedKeys (answered told : Nat) : ExactJSON.RPC.Error :=
  { code := -32803,
    message :=
      if Session.Peer.droppedCap ≤ answered then
        "the session's daemon dropped " ++ toString Session.Peer.droppedCap ++
          " bytes of keys, as many as it counts, and cannot tell whether it dropped any of this \
            request's or of those answered with it"
      else
        "the session's daemon dropped " ++
          (if told < Session.Peer.droppedCap then "" else "at least ") ++
          toString (told - answered) ++
          " bytes of the keys of this request and of those answered with it: its program left \
            unread all the input its daemon holds for it" }

/-- The most answers an attach or a table awaits: its daemon's of as many controls, or its host's
to as many requests (`nearFull`, `farFull`). -/
@[expose]
def awaitCap : Nat := 64

/-- **The failure of a control past the cap**, -32803, LSP's RequestFailed: one of an attach or a
table of this host's session that awaits its daemon's answers of `awaitCap` controls, of which
`serve` hands its connection nothing. -/
@[expose]
def nearFull : ExactJSON.RPC.Error :=
  { code := -32803,
    message := "64 controls already await an answer from the session's daemon: nothing was typed" }

/-- **The failure of a control past a bridge's cap**, -32803, LSP's RequestFailed: one of an
attach or a table of a host's session whose requests would leave more than `awaitCap` requests for
its host to answer, of which `serve` hands its connection nothing. -/
@[expose]
def farFull (host : String) : ExactJSON.RPC.Error :=
  { code := -32803,
    message :=
      "more than 64 requests would await an answer from linger serve on '" ++ host ++
        "': nothing was typed" }

/-- The handler that answers each call with the next of the answers it holds, in turn: given the
answers of a line's calls, in the order `respond` makes them, it answers each with its own. -/
@[expose]
def inTurn (_ : Method) :
    StateM (List (Except ExactJSON.RPC.Error Value)) (Except ExactJSON.RPC.Error Value) :=
  modifyGet fun answers =>
    match answers with
    | answer :: rest => (answer, rest)
    | [] => (.error ExactJSON.RPC.invalidRequest, [])

/-- **The response JSON-RPC gives a line** read as `read`, whose calls `reader` reads, each
answered in turn with the next of `answers` (`inTurn`): ExactJSON's `RPC.respond`, so a text that
is no JSON gets the parse error, a value that is no request object or an empty batch an invalid
request, a call the reader does not read a method not found or invalid params, a request its call's
answer with its id, a notification none, and a batch the array of its members' responses, in
order, none when there are none. -/
@[expose]
def respondIn (reader : FromValue Method) (read : Except ExactJSON.ReadError Value)
    (answers : List (Except ExactJSON.RPC.Error Value)) : Option Value :=
  (@ExactJSON.RPC.respond (StateM (List (Except ExactJSON.RPC.Error Value))) _ Method reader inTurn
        read).run'
    answers

/-- **The calls `respond` makes for a line** read as `read`, its calls read by `reader`, in the
order it makes them: each request object's and each notification's whose method and params the
reader reads, alone or in a batch, in its order. -/
@[expose]
def Calls (reader : FromValue Method) (read : Except ExactJSON.ReadError Value) : List Method :=
  ((@ExactJSON.RPC.respond (StateM (List Method)) _ Method reader
          (fun call => modifyGet fun calls => (.ok .null, call :: calls)) read).run
      []).2.reverse

/-- The results among the response objects of a response: its own, or each of a batch's. -/
@[expose]
def results : Value → List Value
  | .array items => items.toList.filterMap (member? "result")
  | response => (member? "result" response).toList

/-- Where a connection stands in its handshake: before `initialize`, answered with the version it
chose and waiting for `initialized`, or ready. -/
inductive Phase where
  /-- No `initialize` answered yet. -/
  | fresh
  /-- `initialize` answered with this version; `initialized` not heard yet. -/
  | negotiated (version : String)
  /-- `initialized` heard: the connection speaks this version. -/
  | ready (version : String)
  deriving Repr, DecidableEq

/-- What a performed request answers: the call with this ticket of a line that waits for its
calls' answers, or the subscription with this id, whose request it answers. -/
inductive Asker where
  /-- The call with this ticket. -/
  | call (ticket : Nat)
  /-- The subscription with this id. -/
  | stream (id : Id)
  deriving DecidableEq, Repr

/-- What a connection hears. -/
inductive Event where
  /-- A line from the client, as `serve` read it: the JSON value its text holds, or why it holds
  none. -/
  | received (read : Except ExactJSON.ReadError Value)
  /-- The client's input ended, or could no longer be read, which ends it alike: the connection
  hears no line after it. -/
  | ended
  /-- A request performed for what `asker` names answered: what it found, and what it shows, which
  its result tells (`result`). -/
  | answered (asker : Asker) (found : Api.Found) (shows : Shows)
  /-- The records the listing of the subscription the request with this id opened found, which
  its result tells the subscriber: the table as the subscriber first holds it. -/
  | opened (id : Id) (records : List Record)
  /-- The records a later listing found. -/
  | sampled (records : List Record)
  /-- The writer wrote everything it took, and takes another message. -/
  | writable
  /-- A watch's look at its session's terminal, where the session's daemon confirmed the
  terminal's size: the screen it renders there (`Screen.render`) and the lines that left its top
  since the watch's last look (`Line.of`), as a log keeps them: the last at most `historyCap`, and a
  count of those it dropped before them. The first look answers the request that asked for the
  watch. -/
  | watched (id : Id) (screen : Screen) (left : Log Line)
  /-- A table's look at its session's terminal, where the session's daemon confirmed the terminal's
  size: the grid it renders there (`Table.render`), and what passed since the table's last look
  (`Table.Passed`): what changed of its history (`Screener.history`), the whole history its
  repaint carried at the first look, and the clipboard writes its program asked for, as its
  mediator told them (`Terminal.Mediation.Result.clips`), kept as `Table.clipLog` keeps them, none
  for a write too long to hold. The first look answers the request that asked for the table. -/
  | tabled (id : Id) (look : Table.Look)
  /-- The writer wrote everything it took, and takes the update of the watch with this id. -/
  | flush (id : Id)
  /-- The watch with this id ended: its session ended, its connection was lost, or it never
  opened, as `found` says, with what its request said, which the watch's end shows with what it
  found. -/
  | unwatched (id : Id) (found : Api.Found) (said : Log String)
  /-- The bytes one read took from the connection of the attach with this id: what its daemon
  sent, as an attach client reads them, with what the attach's request had said as of the read,
  which the attach's end shows when the read ends it. -/
  | read (id : Id) (bytes : List UInt8) (said : Log String)
  /-- The connection the attach or the table with this id converses over ended, or it never had
  one, a saved screen shown instead, so nothing reaches its session any more; a table's carries
  the last look its session's program left, as `tabled` does, when there is one. -/
  | parted (id : Id) (last : Option Table.Look)
  /-- The host of the attach or the table with this id answered the oldest of the requests its
  controls became that it had yet to answer, as the host gave it: its result, or its error. -/
  | replied (id : Id) (answer : Except ExactJSON.RPC.Error Value)
  /-- The connection's clock ticked: it wrote nothing for `Machine.noticeMs`, since it began, since
  the last line it wrote or since its clock last ticked. -/
  | ticked

/-- The look an event carries at the table `key`, with whether a parting carries it: a `tabled`
event's, and a `parted` event's when it carries one; none at any other event. -/
@[expose]
def Event.look? (key : Id) : Event → Option (Table.Look × Bool)
  | .tabled id look => if id = key then some (look, false) else none
  | .parted id last => if id = key then last.map fun look => (look, true) else none
  | _ => none

/-- An update the writer sends in its turn, when nothing else waits: the sessions table's, or the
update of the watch with this id. -/
inductive Turn where
  /-- The sessions table's update, which the writer takes at `writable`. -/
  | table
  /-- The update of the watch with this id, which the writer takes at its `flush`. -/
  | watch (id : Id)
  deriving DecidableEq, Repr

/-- The event at which the writer takes a turn's update: `writable` for the sessions table's, and
the watch's `flush` for a watch's. -/
@[expose]
def Turn.event : Turn → Event
  | .table => .writable
  | .watch id => .flush id

/-- Whether the writer takes an update at an event: `writable` and a watch's `flush`. -/
@[expose]
def Event.writer : Event → Bool
  | .writable | .flush _ => true
  | _ => false

/-- What a connection does. -/
inductive Effect where
  /-- Write the response to a line, as `RPC.respond` gives it. -/
  | respond (response : Value)
  /-- Write the response to the request that opened the subscription with this id, its result. -/
  | answer (id : Id) (result : Value)
  /-- Write the notification of this method with these params. -/
  | notify (method : String) (params : Value)
  /-- Perform this request, the command line's (`words`) with this standard input (`input`), as
  the command line does but as the client named `client`, whose name a session the request starts
  records as its starter, and answer what `asker` names from its reply. -/
  |
  perform (asker : Asker) (method : String) (request : Api.Request) (input : List UInt8)
    (client : String)
  /-- Write these messages, in order, on the connection of the attach or the table with this id, as
  an attach client writes its keys and its size, for the control `asker`, whose daemon's
  confirmation answers it (`Link.heard`), or for none. -/
  | relay (id : Id) (asker : Option Id) (messages : List Session.Wire.Msg)
  /-- Write these messages, in order, on the connection of the attach or the table with this id,
  the bridge to its host's `serve`, as the requests of the control with the id `asker`, whose
  answers the host gives (`Event.replied`), or, for a control with no id, as notifications, which
  the host does not answer. -/
  | forward (id : Id) (asker : Option Id) (messages : List Session.Wire.Msg)
  /-- Write the response to the control with this id, which its daemon's confirmation or its host's
  answers gave. -/
  | reply (id : Id) (answer : Except ExactJSON.RPC.Error Value)

/-- **The line an effect writes**: a response, the response to a subscription's request or to a
control its daemon or its host answered, carrying its id, or a notification; none for a perform, a
relay or a forward, which write on no line of the client's. -/
@[expose]
def Effect.line? : Effect → Option Value
  | .respond response => some response
  | .answer id result => some (ExactJSON.RPC.response id (.ok result))
  | .reply id heard => some (ExactJSON.RPC.response id heard)
  | .notify method params => some (notification method params)
  | .perform .. | .relay .. | .forward .. => none

/-- **The notice that a connection still works on its requests**: the notification `serve/pending`,
with empty params, which a connection writes at its clock's tick while it has yet to answer a
request (`awaiting`), so that a client that awaits an answer that may take hours, as
`session/wait`'s, hears from it at least every `Machine.noticeMs`, and tells a live link from a
lost one by its silence. -/
@[expose]
def Effect.pending : Effect := .notify "serve/pending" (.tableOf [])

/-- What a host's answer to one of a control's requests says of the control, `done` the result of
`done`: nothing for `done`, its error for an error, and that the host gave no answer linger reads
(`noAnswer`) for any other result. -/
@[expose]
def Far.fault (host : String) (done : Value) :
    Except ExactJSON.RPC.Error Value → Option ExactJSON.RPC.Error
  | .error e => some e
  | .ok v => if v = done then none else some (noAnswer host)

/-- A control's answer of the first error its host answered, when there is one, else `done`. -/
@[expose]
def Far.answer (done : Value) : Option ExactJSON.RPC.Error → Except ExactJSON.RPC.Error Value
  | some e => .error e
  | none => .ok done

/-- **What a bridge does with its host's answer** to the oldest of the requests its controls became
that the host had yet to answer, `done` the result of `done`: the oldest control owes one answer
fewer, keeping the first error its host answered (`Far.fault`); once it owes none, it awaits no
more and is answered, with that error, or `done` when its host answered `done` to every request it
became (`Far.answer`); a bridge that awaits nothing does nothing. -/
@[expose]
def Far.hear (done : Value) (far : Far) (answer : Except ExactJSON.RPC.Error Value) :
    Far × List Effect :=
  match far.awaiting with
  | [] => (far, [])
  | oldest :: rest =>
    if oldest.owed ≤ 1 then
      ({ far with awaiting := rest },
        [.reply oldest.asker (Far.answer done (oldest.first.or (Far.fault far.host done answer)))])
    else
      ({ far with
          awaiting :=
            { oldest with
                owed := oldest.owed - 1
                first := oldest.first.or (Far.fault far.host done answer) } ::
              rest },
        [])

/-- **What a bridge's end does to the controls it awaits**: each is answered that its host gave no
answer (`noAnswer`), oldest first. -/
@[expose]
def Far.lost (far : Far) : List Effect :=
  far.awaiting.map fun a => .reply a.asker (.error (noAnswer far.host))

/-- **What the end of an open attach or table, or of its connection, writes of the controls its
link awaits**: each is answered that its daemon did not confirm it (`unconfirmed`) or that its host
gave no answer (`Far.lost`), oldest first. -/
@[expose]
def Link.settle : Link → List Effect
  | .near pending =>
    (pending.fenced ++ pending.waiting).map fun control => .reply control.asker (.error unconfirmed)
  | .far bridge => Far.lost bridge

/-- A link that awaits nothing more. -/
@[expose]
def Link.drained : Link → Link
  | .near _ => .near {}
  | .far bridge => .far { bridge with awaiting := [] }

/-- The most bytes of a connection's keys its daemon told it dropped, from `told`, by the messages
`ms` up to the first `done`: what an `info`'s answer tells first (`Wire.Msg.dropped`). -/
@[expose]
def Near.tells (told : Nat) : List Session.Wire.Msg → Nat
  | [] => told
  | .done :: _ => told
  | .dropped bytes :: ms => Near.tells (max told bytes.toNat) ms
  | _ :: ms => Near.tells told ms

/-- **What an `info`'s answer answers each control it confirms**, `done` the result of `done`, of
how many bytes of the connection's keys its daemon had told it dropped as of its last answer,
`answered`, and as of this one, `told`, and of whether the control carries `keys`: `done` to one of
no keys, as a size, which its daemon never drops, and to one of keys when it told no more and still
counts them, below `Peer.droppedCap`, and else that it dropped keys (`droppedKeys`). A `done` with
no drop told before it means that none was dropped only from a daemon of this linger's wire level,
which tells every drop of a connection's keys before an `info`'s answer, and an attach or a table
converses only with such a daemon, as an attach client does (`Wire.admits`). -/
@[expose]
def Near.answer (done : Value) (answered told : Nat) (keys : Bool) :
    Except ExactJSON.RPC.Error Value :=
  if keys = false ∨ (told ≤ answered ∧ told < Session.Peer.droppedCap) then .ok done
  else .error (droppedKeys answered told)

/-- **What a read of an attach's or a table's connection does to its link**, for `key`, of the
messages `ms` it decoded, `done` the result of `done`: when an `info` is in flight to its daemon and
a `done` comes before any message that ends the conversation, the daemon's answer to that `info`,
which it sends only once it stepped every frame before it, having told first how many bytes of the
connection's keys it dropped (`Near.tells`), the controls whose frames went before it are
answered, `done` each of no keys and each of keys when it told no more dropped than at its last
answer, and else that it dropped keys (`Near.answer`), and those whose frames went after it, unless
the conversation ends, are covered by a new `info`; any other read of a link with an `info` in
flight keeps the most dropped it told, and any other read or link does nothing. -/
@[expose]
def Link.heard (done : Value) (key : Id) (ms : List Session.Wire.Msg) : Link → Link × List Effect
  | .near pending =>
    if pending.fenced ≠ [] ∧ Session.Wire.Msg.done ∈ ms.takeWhile (!·.ends) then
      if pending.waiting ≠ [] ∧ ms.any Session.Wire.Msg.ends = false then
        (.near
            { fenced := pending.waiting, answered := Near.tells pending.told ms,
              told := Near.tells pending.told ms },
          pending.fenced.map
              (fun control =>
                .reply control.asker
                  (Near.answer done pending.answered (Near.tells pending.told ms) control.keys)) ++
            [.relay key none [.info]])
      else
        (.near
            { waiting := pending.waiting, answered := Near.tells pending.told ms,
              told := Near.tells pending.told ms },
          pending.fenced.map fun control =>
            .reply control.asker
              (Near.answer done pending.answered (Near.tells pending.told ms) control.keys))
    else
      if pending.fenced ≠ [] then (.near { pending with told := Near.tells pending.told ms }, [])
      else (.near pending, [])
  | link => (link, [])

/-- The tickets of the requests effects perform for the calls of a line, in order. -/
@[expose]
def tickets (effects : List Effect) : List Nat :=
  effects.filterMap fun
    | .perform (.call ticket) .. => some ticket
    | _ => none

/-- The responses to lines among effects, in order. -/
@[expose]
def responses (effects : List Effect) : List Value :=
  effects.filterMap fun
    | .respond response => some response
    | _ => none

/-- **The responses a connection writes to a line**, of the connection whose transition is `step`,
at `s`, reading the line as `read`, each request it performs for the line's calls answering with
what `results` of its ticket found and shows, in the order `order` gives: those of the step that
reads the line, then those of the steps that hear each of the line's performs answer, one at a
time, in that order. -/
@[expose]
def Responses {σ : Type} (step : σ → Event → σ × List Effect) (s : σ)
    (read : Except ExactJSON.ReadError Value) (results : Nat → Api.Found × Shows)
    (order : List Nat) : List Value :=
  (order.foldl
      (fun (acc : σ × List Value) ticket =>
        ((step acc.1 (.answered (.call ticket) (results ticket).1 (results ticket).2)).1,
          acc.2 ++
            responses
              (step acc.1 (.answered (.call ticket) (results ticket).1 (results ticket).2)).2))
      ((step s (.received read)).1, responses (step s (.received read)).2)).2

/-- **The state a connection reaches**: the state it holds after hearing `evs`, in order, from its
first state `init`, given its transition `step`. -/
@[expose]
def reach {σ : Type} (init : σ) (step : σ → Event → σ × List Effect) (evs : List Event) : σ :=
  evs.foldl (fun s ev => (step s ev).1) init

/-- **The responses a connection writes to a line amid other events**, of the connection whose
transition is `step`, at `s`, reading the line as `read`, each request it performs for the line's
calls answering with what `results` of its ticket found and shows, in the order `order` gives, the
events `amid` gives a ticket heard (`reach`) before its answer: those of the step that reads the
line, then those of the steps that hear each of the line's performs answer, one at a time, in that
order, and none that the events amid write. With no events amid, they are its `Responses`. The
input's end (`Event.ended`) may come amid as any other event does: once its input ends, `serve` ends
its watches and writes the response of every line it read, each once its requests answer, and the
end of every watch, then exits, and only a failed or closed output, which is no event, ends it
first. -/
@[expose]
def Responses.amid {σ : Type} (step : σ → Event → σ × List Effect) (s : σ)
    (read : Except ExactJSON.ReadError Value) (results : Nat → Api.Found × Shows) (order : List Nat)
    (amid : Nat → List Event) : List Value :=
  (order.foldl
      (fun (acc : σ × List Value) ticket =>
        ((step (reach acc.1 step (amid ticket))
              (.answered (.call ticket) (results ticket).1 (results ticket).2)).1,
          acc.2 ++
            responses
              (step (reach acc.1 step (amid ticket))
                  (.answered (.call ticket) (results ticket).1 (results ticket).2)).2))
      ((step s (.received read)).1, responses (step s (.received read)).2)).2

/-- **The states a connection holds**: `p` holds of every state it reaches from its first state
`init` (`reach`), whatever it hears, given its transition `step`. `serve` starts in `init` and steps
each event it hears in turn, so every state it holds is one of these. -/
@[expose, reducible]
def Reached {σ : Type} (init : σ) (step : σ → Event → σ × List Effect) (p : σ → Prop) : Prop :=
  ∀ evs, p (reach init step evs)

/-- **`serve`'s connection, a machine**: its states, its first state, how a state reads as where its
handshake stands, the subscription open, the records its subscriber was last told, the latest a
listing found, the watches it holds, the updates its writer takes in turn, the name its client
gave, the tickets its lines wait on and the listings its subscriptions wait on, its transition,
and how often its clock ticks. linger's is `Linger.App.Serve.impl`. An attach decodes its
connection's frames with the codec `W`. -/
structure Machine (W : Session.Wire.Codec) where
  /-- The connection's states (`State`). -/
  State : Type
  /-- A connection before any message (`State.init`). -/
  init : State
  /-- Where a connection stands in its handshake (`State.phase`). -/
  phase : State → Phase
  /-- The open subscription, by the id of the request that opened it (`State.subscription`). -/
  subscription : State → Option Id
  /-- The records the subscriber was last told (`State.told`). -/
  told : State → Option (List Record)
  /-- The records the latest listing found (`State.latest`). -/
  latest : State → Option (List Record)
  /-- What the connection holds for the watch with an id (`State.watching`). -/
  watching : State → Id → Option (Watch W.D)
  /-- The updates the writer sends when nothing else waits, in the order it takes them, the first at
  its next turn (`State.turns`). -/
  turns : State → List Turn
  /-- The name the client gave in `initialize`, as which the connection performs each request
  (`State.client`). -/
  client : State → String
  /-- The lines that wait, the latest first, each as the tickets of the requests performed for its
  calls that have not answered yet (`State.lines`). -/
  lines : State → List (List Nat)
  /-- The subscriptions whose listing, the request `sessions/subscribe` performed, has not answered
  yet, by their id, the oldest first (`State.listings`). -/
  listings : State → List Id
  /-- How a connection steps on an event (`step`). -/
  step : State → Event → State × List Effect
  /-- How long, in milliseconds, the connection writes nothing before its clock ticks
  (`Event.ticked`), at which a connection that has yet to answer a request writes that it still
  works on its requests (`Effect.pending`) (`Patience.noticeMs`). -/
  noticeMs : Nat

/-- What `serve` can do, as `initialize`'s result says: the methods it answers and the
notifications it may send. -/
structure Abilities where
  /-- The methods it answers. -/
  methods : List String
  /-- The notifications it may send. -/
  notifications : List String
  deriving DecidableEq, Repr

/-- What `serve` can do as JSON. -/
@[expose]
def Abilities.json (a : Abilities) : Value :=
  .tableOf [("methods", strings a.methods), ("notifications", strings a.notifications)]

/-- Who the server is: its name, its version and its build, the step of linger's history its
binary was built at. -/
structure Server where
  /-- The build. -/
  build : Nat
  /-- The name. -/
  name : String
  /-- The version. -/
  version : String
  deriving DecidableEq, Repr

/-- Who the server is, as JSON: `{build, name, version}`, the build an integer. -/
@[expose]
def Server.json (p : Server) : Value :=
  .tableOf [("build", .integer p.build), ("name", .string p.name), ("version", .string p.version)]

/-- `initialize`'s result: what `serve` can do, the protocol version chosen, and who the server is.
-/
structure Welcome where
  /-- What `serve` can do. -/
  capabilities : Abilities
  /-- The protocol version chosen. -/
  protocolVersion : String
  /-- Who the server is. -/
  serverInfo : Server
  deriving DecidableEq, Repr

/-- `initialize`'s result as JSON. -/
@[expose]
def Welcome.json (w : Welcome) : Value :=
  .tableOf
    [("capabilities", w.capabilities.json), ("protocolVersion", .string w.protocolVersion),
      ("serverInfo", w.serverInfo.json)]

/-- What `initialize`'s result says: the protocol version chosen, the server, `linger` at its
version and its build, and its capabilities, the methods it answers and the notifications it may
send. -/
@[expose]
def Welcome.of (version linger : String) (build : Nat) : Welcome :=
  { capabilities :=
      { methods :=
          "initialize" :: methods.map (·.1) ++
            ["sessions/unsubscribe", "session/input", "session/keys"]
        notifications :=
          ["sessions/changed", "session/screen/changed", "session/history/changed",
            "session/output", "session/table/changed", "serve/pending"] }
    protocolVersion := version, serverInfo := { build, name := "linger", version := linger } }

/-- **The result of `initialize`**: the protocol version chosen, the server, `linger` at its
version and its build, and its capabilities, the methods it answers and the notifications it may
send. -/
@[expose]
def welcome (version linger : String) (build : Nat) : Value :=
  (Welcome.of version linger build).json

/-- What a connection may write before it is ready: a response whose results are each the result
of `initialize`, and whose other answers are errors. -/
@[expose]
def Effect.Negotiating : Effect → Prop
  | .respond response =>
    ∀ result ∈ results response, ∃ version linger build, result = welcome version linger build
  | _ => False

/-- Whether an effect answers the request with this id: a response to it, or performing a request
for a line's call, whose reply the line's response gives, or for the subscription the id names, or
relaying the control with the id to its session's daemon, whose confirmation answers it, or
forwarding it to its host, whose answers answer it. -/
@[expose]
def Effect.Answers (id : Id) : Effect → Prop
  | .respond response => ∃ answer, response = ExactJSON.RPC.response id answer
  | .perform (.call _) .. => True
  | .perform (.stream opened) .. => opened = id
  | .relay _ asker _ | .forward _ asker _ => asker = some id
  | .answer .. | .notify .. | .reply .. => False

/-- **A connection negotiates before it acts, and notifies only subscriptions open**, of the
connection whose calls `reader` reads, whose first state is `init`, whose states read as `phase`,
`subscription` and `watching` and whose transition is `step`, at `s` hearing `ev`: it starts before
its handshake; until it is ready it writes nothing but responses whose only results are
`initialize`'s, and performs nothing; it is ready only once the client sent `initialized`, a
notification of its own, after `initialize` was answered; `initialize`'s result goes only to
`initialize`, a request of its own, with the version the client asked for, one it speaks; it
answers or performs every request of its own; each notification names a subscription open, of its
kind, but `serve/pending`, which only its clock's tick writes (`Event.ticked`); it relays or
forwards messages only to an attach or a table open and writable, so that a read-only one types
nothing; the sessions table opens only by its `sessions/subscribe`, a request of its own, which
opens it in a ready connection that holds no subscription and no watch under its id, and a watch
only by its request of its own; and `sessions/unsubscribe` closes the subscription it names. -/
@[expose]
def Negotiated {σ D : Type} (reader : FromValue Method) (init : σ) (phase : σ → Phase)
    (subscription : σ → Option Id) (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : Prop :=
  phase init = .fresh ∧
    ((∀ version, phase s ≠ .ready version) → ∀ e ∈ (step s ev).2, e.Negotiating) ∧
    (∀ version,
      phase (step s ev).1 = .ready version →
        phase s = .ready version ∨
          phase s = .negotiated version ∧
            ∃ v params,
              ev = .received (.ok v) ∧
                ExactJSON.RPC.request? v = some (none, "initialized", params)) ∧
    (∀ id version linger build,
      Effect.respond (ExactJSON.RPC.response id (.ok (welcome version linger build))) ∈
          (step s ev).2 →
        version ∈ versions ∧
          ∃ v params capabilities clientInfo,
            ev = .received (.ok v) ∧
              ExactJSON.RPC.request? v = some (some id, "initialize", params) ∧
              reader.fromValue? (.tableOf [("initialize", params)]) =
                .ok (.initialize capabilities clientInfo version)) ∧
    (∀ v id method params,
      ev = .received (.ok v) →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        ∃ e ∈ (step s ev).2, e.Answers id) ∧
    (∀ e ∈ (step s ev).2,
      ∀ method params,
        e = .notify method params →
          method = "serve/pending" ∧ ev = .ticked ∨
            ∃ id,
              member? "subscription" params = some id.value ∧
                (method = "sessions/changed" ∧ subscription s = some id ∨
                  method = "session/screen/changed" ∧
                    (∃ told latest, watching s id = some (.screen told latest)) ∨
                  method = "session/history/changed" ∧
                    (∃ pending, watching s id = some (.history pending)) ∨
                  method = "session/output" ∧
                    ((∃ readOnly host, watching s id = some (.attaching readOnly host)) ∨
                      ∃ readOnly decoder pending link,
                        watching s id = some (.stream readOnly decoder pending link)) ∨
                  method = "session/table/changed" ∧
                    ∃ readOnly version told latest pending decoder link,
                      watching s id =
                        some (.table readOnly version told latest pending decoder link))) ∧
    (∀ e ∈ (step s ev).2,
      ∀ id asker messages,
        (e = .relay id asker messages ∨ e = .forward id asker messages) →
          (∃ decoder pending link, watching s id = some (.stream false decoder pending link)) ∨
            ∃ version told latest pending decoder link,
              watching s id = some (.table false version told latest pending decoder link)) ∧
    (∀ id,
      subscription (step s ev).1 = some id →
        subscription s = some id ∨
          ∃ v params version,
            phase s = .ready version ∧
              ev = .received (.ok v) ∧
              ExactJSON.RPC.request? v = some (some id, "sessions/subscribe", params)) ∧
    (∀ id version,
      phase s = .ready version →
        subscription s = none →
        watching s id = none →
        ev = .received (.ok (request id "sessions/subscribe" (.tableOf []))) →
        subscription (step s ev).1 = some id) ∧
    (∀ id other version,
      phase s = .ready version →
        subscription s = some id →
        ev = .received (.ok (request other "sessions/unsubscribe" (Subscription.json ⟨id⟩))) →
        subscription (step s ev).1 = none) ∧
    (∀ id,
      (watching (step s ev).1 id).isSome →
        (watching s id).isSome ∨
          ∃ v params version,
            phase s = .ready version ∧
              ev = .received (.ok v) ∧
              (ExactJSON.RPC.request? v = some (some id, "session/screen", params) ∨
                ExactJSON.RPC.request? v = some (some id, "session/history", params) ∨
                ExactJSON.RPC.request? v = some (some id, "session/attach", params) ∨
                ExactJSON.RPC.request? v = some (some id, "session/table", params))) ∧
    ∀ id other version,
      phase s = .ready version →
        (watching s id).isSome →
        ev = .received (.ok (request other "sessions/unsubscribe" (Subscription.json ⟨id⟩))) →
        watching (step s ev).1 id = none

/-- The most requests one line performs: a call past them is refused. -/
@[expose]
def maxAsks : Nat := 64

/-- The most requests performed and not answered yet that a connection waits on when it reads a
line: `serve`'s executor reads its next line only while the tickets its lines wait on and the
listings its subscriptions wait on are fewer. -/
@[expose]
def maxInFlight : Nat := 64

/-- **The listings effects perform**, in order: the id of each `sessions/subscribe` performed. -/
@[expose]
def subscribing (effects : List Effect) : List Id :=
  effects.filterMap fun
    | .perform (.stream id) method .. => if method = "sessions/subscribe" then some id else none
    | _ => none

/-- **What a connection waits on**, of the connection whose states read as the tickets its lines
wait on, `lines`, and the listings its subscriptions wait on, `listings`, at `s`: how many tickets
and listings. -/
@[expose]
def awaiting {σ : Type} (lines : σ → List (List Nat)) (listings : σ → List Id) (s : σ) : Nat :=
  (lines s).flatten.length + (listings s).length

/-- **A run with room**, of the connection whose first state is `init`, whose transition is `step`
and whose states read as `lines` and `listings`: it hears each line of `evs` at a state that waits
on fewer than `maxInFlight` (`awaiting`), as `serve`'s executor reads a line only then. -/
@[expose]
def Roomy {σ : Type} (init : σ) (step : σ → Event → σ × List Effect) (lines : σ → List (List Nat))
    (listings : σ → List Id) (evs : List Event) : Prop :=
  ∀ (n : Nat) (read : Except ExactJSON.ReadError Value),
    evs[n]? = some (.received read) →
      awaiting lines listings (reach init step (evs.take n)) < maxInFlight

/-- Why a call past the `maxAsks` requests its line performed is refused. -/
@[expose]
def tooMany : String := "a line performs at most 64 requests"

/-- The error of `initialize` in a version `serve` does not speak. -/
@[expose]
def unsupported : ExactJSON.RPC.Error :=
  ExactJSON.RPC.invalidParams
    s!"unsupported protocol version: serve speaks {String.intercalate ", " versions}"

/-- Why `serve` refuses `initialize` once one was answered. -/
@[expose]
def alreadyInitialized : String := "already initialized"

/-- Why `serve` refuses `session/input` whose `data` is no base64. -/
@[expose]
def notBase64 : String := "data is no base64"

/-- Why `serve` refuses `session/keys` of an event it does not read: a key's name, or a mouse
event's action or button, that names none, or a mouse event that carries one of its position's
pixels alone (`Stroke.event?`), or an event other than a paste that a message cannot carry alone
(`Wire.weight`). -/
@[expose]
def unreadStroke : String :=
  "each event names a key, or a mouse event's action and button, with both of its pixels or \
    neither, and each but a paste fits a message"

/-- Why `serve` refuses `session/keys` over a host's bridge of an event whose line to the host
would take more than the host's `lineCap` bytes (`Far.fits`). -/
@[expose]
def keysTooLong : String := s!"each key event's line to the host takes at most {lineCap} bytes"

/-- Why `serve` refuses a call whose words its command line does not take. -/
@[expose]
def notTaken : String := "params its command line does not take"

/-- **The request of a call**, as a command line reads its words, `parse`: the request `parse`
reads from the words of the command line the call is (`Call.words`), with the standard input it
gives (`Call.input`); for a call whose words the command line does not take, or whose `data` is no
base64, why it is refused. -/
@[expose]
def Call.requestOf (parse : List String → Option Api.Request) (call : Call) :
    Except String (Api.Request × List UInt8) :=
  match parse call.words, call.input with
  | some request, some bytes => .ok (request, bytes)
  | some _, none => .error notBase64
  | none, _ => .error notTaken

/-- How a line holds its call: alone, as a request with this id or a notification (`none`), or not
alone, in a batch (`none`). -/
@[expose]
def single : Except ExactJSON.ReadError ExactJSON.Value → Option (Option Id)
  | .ok v => (ExactJSON.RPC.request? v).map (·.1)
  | .error _ => none

/-- Whether a call is the handshake's: `initialize` or `initialized`. -/
@[expose]
def Method.greets : Method → Bool
  | .initialize .. | .initialized => true
  | _ => false

/-- **The name an `initialize` gives the connection's client**, of the calls `reader` reads, at a
connection in the phase `phase`: the name of its client's info, when the event is a line that holds
it alone, a request with its id, at a fresh connection, in a version `serve` speaks (`versions`),
and the name is clean text (`ClientName`); none of any other event. -/
@[expose]
def Initialize.named? (reader : FromValue Method) (phase : Phase) : Event → Option String
  | .received (.ok v) =>
    match phase, ExactJSON.RPC.request? v with
    | .fresh, some (some _, method, params) =>
      match reader.fromValue? (.tableOf [(method, params)]) with
      | .ok (.initialize _ clientInfo version) =>
        if version ∈ versions ∧ ClientName clientInfo.name then some clientInfo.name else none
      | _ => none
    | _, _ => none
  | _ => none

/-- Why `session/detach` or `session/resize` naming both a session and a subscription, or neither,
is refused. -/
@[expose]
def oneTarget : String := "the params name either a session or a subscription"

/-- **A screen's table is exact**, of the connection whose states read as `watching`, whose
transition is `step`, whose results are `result` and whose updates are `changes`, at `s` for the
watch `id`, where `answerOf` gives the answer of what a watch found, `code` an answer's code,
`clean` a character of what a request said as a result shows it, `records` the records of rows and
`fields` an ending's fields: a screen's first look answers its request with the whole screen, which
its subscriber then holds; a later look sends nothing and replaces the latest screen, keeping what
the subscriber was told; a free writer sends exactly the changes, when the latest screen differs
from what the subscriber was told, and has then told it; when the watch ends, having found `found`
and its request having said `said`, one not answered yet answers its request with them, as a call's
result shows them (`callShows`), and an open one sends one last update, the changes from what the
subscriber was told to the latest screen with `closed`, how the watch ended (`endResult`), and the
connection holds it no more; and the changes from `told` to `latest` are exact (`Screen.Exact`). -/
@[expose]
def ScreenTable {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (result : Api.Found → Shows → Value)
    (answerOf : Api.Found → Os.Answer) (code : Os.Answer → UInt32) (clean : Char → Char)
    (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String)) (changes : Screen → Screen → Screen.Update)
    (s : σ) (id : Id) (told latest screen : Screen) (left : Log Line) (found : Api.Found)
    (said : Log String) : Prop :=
  (watching s id = some (.asked false) →
      (step s (.watched id screen left)).2 = [.answer id (result .done screen.shows)] ∧
        watching (step s (.watched id screen left)).1 id = some (.screen screen screen) ∧
        (step s (.unwatched id found said)).2 =
          [.answer id (result found (callShows clean records fields found said))] ∧
        watching (step s (.unwatched id found said)).1 id = none) ∧
    (watching s id = some (.screen told latest) →
      (step s (.watched id screen left)).2 = [] ∧
        watching (step s (.watched id screen left)).1 id = some (.screen told screen) ∧
        (step s (.flush id)).2 =
          (if told = latest then []
          else [.notify "session/screen/changed" (Screen.update id (changes told latest))]) ∧
        watching (step s (.flush id)).1 id = some (.screen latest latest) ∧
        (step s (.unwatched id found said)).2 =
          [.notify "session/screen/changed"
              (Screen.update id (changes told latest)
                (some (endResult answerOf code clean records fields found said)))] ∧
        watching (step s (.unwatched id found said)).1 id = none) ∧
    Screen.Exact told latest (changes told latest)

/-- **A history's log counts what it drops**, of the connection whose states read as `watching`,
whose transition is `step` and whose results are `result`, at `s` for the watch `id`, where
`answerOf` gives the answer of what a watch found, `code` an answer's code, `clean` a character of
what a request said as a result shows it, `records` the records of rows and `fields` an ending's
fields: a history's first look answers its request, and it and each later look, which sends
nothing, leave a log whose reading masks what the log read before, then what the look's log of the
lines that left reads (`Log.Masks`), so every line dropped on the way is a counted gap; a free
writer sends the log when it holds a line or a drop, and then holds none; and when the watch ends,
having found `found` and its request having said `said`, one not answered yet answers its request
with them, as a call's result shows them (`callShows`), and an open one sends one last update, the
log it holds with `closed`, how the watch ended (`endResult`), and the connection holds it no
more. -/
@[expose]
def HistoryLog {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (result : Api.Found → Shows → Value)
    (answerOf : Api.Found → Os.Answer) (code : Os.Answer → UInt32) (clean : Char → Char)
    (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String)) (s : σ) (id : Id) (pending : Log Line)
    (screen : Screen) (left : Log Line) (found : Api.Found) (said : Log String) : Prop :=
  (watching s id = some (.asked true) →
      (step s (.watched id screen left)).2 = [.answer id (result .done {})] ∧
        (∃ kept,
          watching (step s (.watched id screen left)).1 id = some (.history kept) ∧
            Log.Masks kept.reads left.reads) ∧
        (step s (.unwatched id found said)).2 =
          [.answer id (result found (callShows clean records fields found said))] ∧
        watching (step s (.unwatched id found said)).1 id = none) ∧
    (watching s id = some (.history pending) →
      (step s (.watched id screen left)).2 = [] ∧
        (∃ kept,
          watching (step s (.watched id screen left)).1 id = some (.history kept) ∧
            Log.Masks kept.reads (pending.reads ++ left.reads)) ∧
        (step s (.flush id)).2 =
          (if pending.tail = [] ∧ pending.dropped = 0 then []
          else [.notify "session/history/changed" (Log.update id pending)]) ∧
        watching (step s (.flush id)).1 id = some (.history {}) ∧
        (step s (.unwatched id found said)).2 =
          [.notify "session/history/changed"
              (Log.update id pending
                (some (endResult answerOf code clean records fields found said)))] ∧
        watching (step s (.unwatched id found said)).1 id = none)

/-! ## A session's terminal as serve-table 2's frames

A client that draws grids follows a session's terminal as serve-table 2's table: `session/table`
attaches to it as `attach` does with no command, writable unless asked to be read-only, and each
update of the table, `session/table/changed`, is a frame, its params serve-table 2's with the
subscription it updates, by the id of the request that opened it, and, on its last, `closed`, how
the table ended. The k-th frame carries k, the rows of the grid that changed, its cursor, its title
and its modes, and what passed since the frame before: the rows that left the top of the screen and
the clipboard writes its program asked for. A reader that does not read gets the latest frame when
it reads, never a backlog: the writer sends a frame only when it is free, and what passed is kept
to its bounds, with a count of what was dropped. `session/input`, `session/keys` and
`session/resize` naming a writable table by its subscription carry its keys, its key events and its
size to the session's daemon, as an attach client's terminal does; a read-only table, as a read-only
attach, refuses them (`readOnlyRefused`). -/

namespace Table

/-- A colour as JSON: `null` for the pane's own, an index, or `[R, G, B]`. -/
@[expose]
def Color.json : Color → Value
  | .own => .null
  | .index i => .integer i.toNat
  | .rgb r g b => .array #[.integer r.toNat, .integer g.toNat, .integer b.toNat]

/-- A pen as JSON: `[FG, BG, ATTRS]`. -/
@[expose]
def Pen.json (p : Pen) : Value := .array #[p.fg.json, p.bg.json, .integer p.attrs]

/-- A cell as JSON: `[WIDTH, SCALAR, ...]`. -/
@[expose]
def Cell.json (c : Cell) : Value :=
  .array (Value.integer c.width :: c.scalars.map fun ch => Value.integer ch.toNat).toArray

/-- A run as JSON: `[PEN, [CELL, ...]]`. -/
@[expose]
def Span.json (s : Span) : Value := .array #[s.pen.json, .array (s.cells.map Cell.json).toArray]

/-- A row a frame carries as JSON: `[INDEX, [SPAN, ...]]`. -/
@[expose]
def rowJson (row : Nat × List Span) : Value :=
  .array #[.integer row.1, .array (row.2.map Span.json).toArray]

/-- A clipboard write as JSON: `[SELECTION, DATA]`. -/
@[expose]
def Clip.json (c : Terminal.Mediation.Clip) : Value := .array #[.string c.selection, .string c.data]

/-- The modes as JSON: an object of each, by increasing key. -/
@[expose]
def Modes.json (m : Modes) : Value :=
  .tableOf
    [("appCursor", .boolean m.appCursor), ("appKeypad", .boolean m.appKeypad),
      ("bracketedPaste", .boolean m.bracketedPaste), ("cursorBlink", .boolean m.cursorBlink),
      ("cursorShape", .integer m.cursorShape), ("focus", .boolean m.focus),
      ("mouse", .integer m.mouse), ("mouseEncoding", .integer m.mouseEncoding),
      ("reverseVideo", .boolean m.reverseVideo)]

/-- A frame's member before `closed`: the clipboard writes since the frame before,
`{"dropped": N, "writes": [WRITE, ...]}`, `null` for a write too long to hold. -/
@[expose]
def Frame.lead (f : Frame) : List (String × Value) :=
  [("clipboard",
      .tableOf
        [("dropped", .integer f.passed.clips.dropped),
          ("writes", .array (f.passed.clips.tail.map fun c => c.elim .null Clip.json).toArray)])]

/-- A frame's members after `closed` and before `subscription`, by increasing key: the cursor,
`[Y, X, SHOWN]`, what changed of the history since the frame before (`Edit`),
`{"back": N, "dropped": N, "erase": B, "length": N, "rows": [[SPAN, ...], ...]}`, the modes, the
rows it carries and its size, `[ROWS, COLS]`. -/
@[expose]
def Frame.head (f : Frame) : List (String × Value) :=
  [("cursor", .array #[.integer f.cursor.y, .integer f.cursor.x, .boolean f.cursor.visible]),
    ("history",
      .tableOf
        [("back", .integer f.passed.history.back),
          ("dropped", .integer f.passed.history.rows.dropped),
          ("erase", .boolean f.passed.history.erase), ("length", .integer f.passed.history.length),
          ("rows",
            .array
              (f.passed.history.rows.tail.map fun spans =>
                  Value.array (spans.map Span.json).toArray).toArray)]),
    ("modes", f.modes.json), ("rows", .array (f.changed.map rowJson).toArray),
    ("size", .array #[.integer f.rows, .integer f.cols])]

/-- A frame's members after `subscription`: the title, its scalars, and the frame's number. -/
@[expose]
def Frame.tail (f : Frame) : List (String × Value) :=
  [("title", .array (f.title.toList.map fun ch => Value.integer ch.toNat).toArray),
    ("version", .integer f.version)]

/-- **A frame as JSON**: serve-table 2's `screen/changed` params, by increasing key. -/
@[expose]
def Frame.json (f : Frame) : Value := .tableOf (f.lead ++ f.head ++ f.tail)

/-- **A frame written in params**: each of its members, as `Frame.json` writes them, is one of the
params', by its key, whatever other members they hold. -/
@[expose]
def Frame.WrittenIn (f : Frame) (params : Value) : Prop :=
  ∀ m ∈ f.lead ++ f.head ++ f.tail, member? m.1 params = some m.2

/-- **The params of `session/table/changed`**: the frame's members, the subscription it updates, by
the id of the request that opened it, and, on its last update, how the table ended. -/
@[expose]
def update (id : Id) (f : Frame) (closed : Option Result) : Value :=
  .tableOf
    (f.lead ++ optional "closed" Result.json closed ++ f.head ++ [("subscription", id.value)] ++
      f.tail)

/-- **The frames effects send of the table `key`**: the params of each notification
`session/table/changed` of the subscription `key`, in order. -/
@[expose]
def changed (key : Id) (effects : List Effect) : List Value :=
  effects.filterMap fun e =>
    match e with
    | .notify method params =>
      if method = "session/table/changed" ∧ member? "subscription" params = some key.value then
        some params
      else none
    | _ => none

/-- **The looks an executor tells a table**, `key`, of the terminals `live` admits, which `feed`,
`resize` and `quiesce` step, whose grid `grid` gives, whose history's edit since the look before
`history` gives, none at the first, and whose clipboard writes `clips` keeps, at a connection whose
states read as `watching` and whose transition is `step`, from `s`, the look before at the
terminal `prev`, at the events `evs`: each look at the table (`Event.look?`) is at the live
terminal `states` gives in turn, with its grid and with what passed since the look before: the
edit since `prev`, which the terminal stepped from (`Terminal.Vt.Steps`), or none at the table's
first look and at a parting's, and the writes its mediator told, which `told` gives in turn, each
one serve-table 2 admits (`Clip.Admitted`). -/
@[expose]
def Told {S σ D : Type} (live : S → Prop) (feed : S → List UInt8 → S) (resize : S → Nat → Nat → S)
    (quiesce : S → S) (grid : S → Grid) (history : Option S → S → Edit)
    (clips : List (Option Terminal.Mediation.Clip) → Log (Option Terminal.Mediation.Clip))
    (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect) (key : Id) :
    Option S → σ → List Event → List S → List (List (Option Terminal.Mediation.Clip)) → Prop
  | _, _, [], _, _ => True
  | prev, s, ev :: evs, states, told =>
    match ev.look? key, states, told with
    | none, _, _ =>
      Told live feed resize quiesce grid history clips watching step key prev (step s ev).1 evs
        states told
    | some (look, parted), v :: vs, c :: cs =>
      let before := if parted || !(watching s key).any Watch.opened then none else prev
      live v ∧
        look.grid = grid v ∧
        look.passed = { history := history before v, clips := clips c } ∧
        (∀ u, before = some u → Terminal.Vt.Steps feed resize quiesce u v) ∧
        (∀ clip, some clip ∈ c → Clip.Admitted clip) ∧
        Told live feed resize quiesce grid history clips watching step key (some v) (step s ev).1
          evs vs cs
    | some _, _, _ => False

/-- **A table sends what passed, exactly, in frames serve-table 2 admits**, of the terminals whose
history `scrollback` holds and whose counts `pushes`, `takes` and `erases` keep, each row as `runs`
draws it, at a connection whose states read as `watching` and whose transition is `step`, from
`s`, at the events `evs`, its looks at the table `key` at the terminals `states` gives in turn with
the writes `told` gives, the look before at the terminal `prev`, with what passed since the table's
last frame, `pending`, the history a pane holds, `copy`, the writes it read, `read`, and those
told, `said`: at each event the connection sends at most one frame of the table (`changed`), one
serve-table 2 admits (`Admits`) that carries what passed, after which only the history's length
passes (`Passed.flushed`), and a pane that applies its history (`Edit.apply`) holds the history of
the look before, row for row or a gap where one was dropped (`Log.Masks`), and has read each write
told, in order, or a gap where one was dropped; and at each look (`Event.look?`) what passed joins
the look's edit (`Edit.of`), none at the table's first look and at a parting's, and its writes
(`clipLog`), the table's first look after nothing. -/
@[expose]
def Sent {S σ D : Type} (scrollback : S → List Terminal.Vt.Row) (pushes takes erases : S → Nat)
    (runs : Terminal.Vt.Row → List Span) (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (key : Id) :
    Option S →
      Passed →
      List (Option (List Span)) →
      List (Option (Option Terminal.Mediation.Clip)) →
      List (Option Terminal.Mediation.Clip) →
      σ → List Event → List S → List (List (Option Terminal.Mediation.Clip)) → Prop
  | _, _, _, _, _, _, [], _, _ => True
  | prev, pending, copy, read, said, s, ev :: evs, states, told =>
    let sent := changed key (step s ev).2
    let shown := Edit.apply copy pending.history
    let seen := read ++ pending.clips.reads
    let pending' := if sent.isEmpty then pending else pending.flushed
    let copy' := if sent.isEmpty then copy else shown
    let read' := if sent.isEmpty then read else seen
    (sent = [] ∨
        ∃ (f : Frame) (closed : Option Result),
          sent = [update key f closed] ∧ Admits f ∧ f.passed = pending) ∧
      (sent ≠ [] →
          Log.Masks shown ((prev.elim [] scrollback).map fun row => some (runs row)) ∧
            Log.Masks seen (said.map some)) ∧
        match ev.look? key, states, told with
        | none, _, _ =>
          Sent scrollback pushes takes erases runs watching step key prev pending' copy' read' said
            (step s ev).1 evs states told
        | some (_, parted), v :: vs, c :: cs =>
          let opened := (watching s key).any Watch.opened
          Sent scrollback pushes takes erases runs watching step key (some v)
            ((if opened then pending' else {}).join
              {
                history :=
                  Edit.of runs scrollback pushes takes erases
                    (if parted || !opened then none else prev) v,
                clips := clipLog c })
            (if opened then copy' else []) (if opened then read' else [])
            (if opened then said ++ c else c) (step s ev).1 evs vs cs
        | some _, _, _ => True

/-- **The looks an executor tells a remote table**, `key`, of what linger takes of a line a host's
`serve` writes for a table, `tableRelay`, at a connection whose transition is `step`, from `s`, at
the events `evs`: each look at the table (`Event.look?`) is the one `tableRelay` takes of the host's
update of the frame `frames` gives in turn, of the subscription `2` its bridge opens, for a
subscriber that holds the grid of the look before, none at the first. -/
@[expose]
def Relayed {σ : Type} (tableRelay : Id → Option Grid → Value → Option Look × List Session.Wire.Msg)
    (step : σ → Event → σ × List Effect) (key : Id) :
    Option Grid → σ → List Event → List Frame → Prop
  | _, _, [], _ => True
  | grid, s, ev :: evs, frames =>
    match ev.look? key, frames with
    | none, _ => Relayed tableRelay step key grid (step s ev).1 evs frames
    | some (look, _), f :: fs =>
      (tableRelay (.integer 2) grid
              (notification "session/table/changed" (update (.integer 2) f none))).1 =
          some look ∧
        Relayed tableRelay step key (some look.grid) (step s ev).1 evs fs
    | some _, [] => False

/-- **A remote table sends its host's frames, joined**, at a connection whose states read as
`watching` and whose transition is `step`, from `s`, at the events `evs`, its looks at the table
`key` those of the host's frames `frames` gives in turn, with what passed since the table's last
frame, `pending`: at each event the connection sends at most one frame of the table (`changed`),
which carries what passed, after which only the history's length passes (`Passed.flushed`); and at
each look what passed joins what passed at its host's frame (`Passed.join`), the table's first look
after nothing. It states no `Admits` of a frame sent: the connection builds it as it builds a local
table's, of what passed at admitted frames, so it is admitted by construction. -/
@[expose]
def Joined {σ D : Type} (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect)
    (key : Id) : Passed → σ → List Event → List Frame → Prop
  | _, _, [], _ => True
  | pending, s, ev :: evs, frames =>
    let sent := changed key (step s ev).2
    let pending' := if sent.isEmpty then pending else pending.flushed
    (sent = [] ∨
        ∃ (f : Frame) (closed : Option Result), sent = [update key f closed] ∧ f.passed = pending) ∧
      match ev.look? key, frames with
      | none, _ => Joined watching step key pending' (step s ev).1 evs frames
      | some _, f :: fs =>
        Joined watching step key
          ((if (watching s key).any Watch.opened then pending' else {}).join f.passed) (step s ev).1
          evs fs
      | some _, [] => True

end Table

/-- **A table follows its screen exactly, in numbered frames**, of the connection whose states read
as `watching`, whose transition is `step`, whose results are `result` and whose frames are
`changes`, where `answerOf` gives the answer of what a table found and `code` an answer's code,
and `feed` decodes what a daemon sends from `start`, `failed` once the framing broke, at `s`, for
every table `id`, read-only or not: a table asked for holds a decoder that read nothing, which each
read of its connection feeds; a table's first look answers its request, and its subscriber holds no
grid yet, what passed at it waiting for the first frame; a later look sends nothing, replaces the
latest grid and joins what passed at it after what waits (`Table.Passed.join`), keeping what the
subscriber holds; a free writer sends, when the latest grid is not what the subscriber holds or
something passed, the next frame, numbered one past the last, which carries what passed, after
which the subscriber holds the latest grid and only the history's length waits
(`Table.Passed.flushed`); a read of an open
table's connection answers its controls as its link says (`Link.heard`), or, once the framing
broke, answers every control its link awaits that it was not confirmed or answered
(`Link.settle`), its link awaiting nothing more; when its connection to the session ends, its
parting, the table is read-only from then on, and the last look the session's program left, when
the parting carries it, is its latest look, which answers the request of one not yet opened, so
that its end is a frame of that look, and every control its link awaits is answered so; a table
opens with a link that awaits nothing, to the host its target names, if any; when the table ends,
one not yet opened answers its request with what it found and what its request said, as a call's
result shows them (`callShows`), and an open one answers every control its link awaits so, then
sends the next frame as its last update, with what waits, whose `closed` says how the table ended
(`endResult`), and the connection holds it no more; and the frame `changes` gives is numbered as
asked and exact from what the subscriber holds to the latest grid (`Table.Exact`), each grid with as
many rows as it says, so that a subscriber that applies every frame it was sent by serve-table 2's
rule (`Table.Grid.apply`), from no grid, holds the latest grid sent, its modes included, and one
that applies the history of every frame by serve-table 2's rule (`Table.Edit.apply`) holds the
history, as `Table.Sent` states. -/
@[expose]
def TableFollows {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (result : Api.Found → Shows → Value)
    (answerOf : Api.Found → Os.Answer) (code : Os.Answer → UInt32) (clean : Char → Char)
    (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String))
    (changes : Nat → Option Table.Grid → Table.Grid → Table.Frame)
    (feed : D → List UInt8 → D × List Session.Wire.Msg) (start : D) (failed : D → Bool) (s : σ) :
    Prop :=
  ∀ (id : Id) (readOnly : Bool) (version : Nat) (told : Option Table.Grid) (latest : Table.Grid)
    (pending : Table.Passed) (look : Table.Look) (found : Api.Found) (said : Log String)
    (host : Option String) (dec : D) (link : Link) (bytes : List UInt8) (tabling : Tabling),
    (∀ w,
        watching s id = none →
          watching (step s (.received (.ok (request id "session/table" tabling.json)))).1 id =
            some w →
          ∃ readOnly host, w = .tabling readOnly host start) ∧
      (watching s id = some (.tabling readOnly host dec) →
        (step s (.tabled id look)).2 = [.answer id (result .done {})] ∧
          watching (step s (.tabled id look)).1 id =
            some
              (.table readOnly 0 none look.grid (Table.Passed.join {} look.passed) dec
                (Link.fresh host)) ∧
          (step s (.read id bytes said)).2 = [] ∧
          watching (step s (.read id bytes said)).1 id =
            some (.tabling readOnly host (feed dec bytes).1) ∧
          (step s (.parted id (some look))).2 = [.answer id (result .done {})] ∧
          watching (step s (.parted id (some look))).1 id =
            some
              (.table true 0 none look.grid (Table.Passed.join {} look.passed) dec
                (Link.fresh host)) ∧
          (step s (.parted id none)).2 = [] ∧
          watching (step s (.parted id none)).1 id = some (.tabling true host dec) ∧
          (step s (.unwatched id found said)).2 =
            [.answer id (result found (callShows clean records fields found said))] ∧
          watching (step s (.unwatched id found said)).1 id = none) ∧
      (watching s id = some (.table readOnly version told latest pending dec link) →
        (step s (.tabled id look)).2 = [] ∧
          watching (step s (.tabled id look)).1 id =
            some (.table readOnly version told look.grid (pending.join look.passed) dec link) ∧
          (if failed (feed dec bytes).1 then
            (step s (.read id bytes said)).2 = link.settle ∧
              watching (step s (.read id bytes said)).1 id =
                some (.table readOnly version told latest pending (feed dec bytes).1 link.drained)
          else
            (step s (.read id bytes said)).2 =
                (link.heard (result .done {}) id (feed dec bytes).2).2 ∧
              watching (step s (.read id bytes said)).1 id =
                some
                  (.table readOnly version told latest pending (feed dec bytes).1
                    (link.heard (result .done {}) id (feed dec bytes).2).1)) ∧
          (step s (.parted id (some look))).2 = link.settle ∧
          watching (step s (.parted id (some look))).1 id =
            some (.table true version told look.grid (pending.join look.passed) dec link.drained) ∧
          (step s (.parted id none)).2 = link.settle ∧
          watching (step s (.parted id none)).1 id =
            some (.table true version told latest pending dec link.drained) ∧
          (step s (.flush id)).2 =
            (if told = some latest ∧ pending.isEmpty = true then []
            else
              [.notify "session/table/changed"
                  (Table.update id { changes (version + 1) told latest with passed := pending }
                    none)]) ∧
          watching (step s (.flush id)).1 id =
            (if told = some latest ∧ pending.isEmpty = true then
              some (.table readOnly version told latest pending dec link)
            else
              some (.table readOnly (version + 1) (some latest) latest pending.flushed dec link)) ∧
          (step s (.unwatched id found said)).2 =
            link.settle ++
              [.notify "session/table/changed"
                  (Table.update id { changes (version + 1) told latest with passed := pending }
                    (some (endResult answerOf code clean records fields found said)))] ∧
          watching (step s (.unwatched id found said)).1 id = none) ∧
      (changes (version + 1) told latest).version = version + 1 ∧
      (latest.lines.length = latest.rows →
        (∀ g, told = some g → g.lines.length = g.rows) →
        Table.Exact told latest (changes (version + 1) told latest))

/-- `session/input` of the keys `data` encodes in base64, for the attach or the table `key` names,
as the request `n`, alone on its line. -/
@[expose]
def typing (n key : Id) (data : String) : Event :=
  .received (.ok (request n "session/input" (Keys.json { data, subscription := key })))

/-- `session/resize` of the attach or the table `key` names to `cols` columns and `rows` rows, as
the request `n`, alone on its line. -/
@[expose]
def sizing (n key : Id) (cols rows : Nat) : Event :=
  .received (.ok (request n "session/resize" (Sized.json { cols, rows, subscription := key })))

/-- `session/detach` of the attach or the table `key` names, as the request `n`, alone on its
line. -/
@[expose]
def detaching (n key : Id) : Event :=
  .received (.ok (request n "session/detach" (Subscription.json { subscription := key })))

/-- `session/input` of the keys `data` encodes in base64, for the attach or the table `key` names,
as a notification, alone on its line. -/
@[expose]
def typingNote (key : Id) (data : String) : Event :=
  .received (.ok (notification "session/input" (Keys.json { data, subscription := key })))

/-- `session/resize` of the attach or the table `key` names to `cols` columns and `rows` rows, as a
notification, alone on its line. -/
@[expose]
def sizingNote (key : Id) (cols rows : Nat) : Event :=
  .received (.ok (notification "session/resize" (Sized.json { cols, rows, subscription := key })))

/-- `session/keys` of the key events `events`, for the attach or the table `key` names, as the
request `n`, alone on its line. -/
@[expose]
def keying (n key : Id) (events : List Stroke) : Event :=
  .received (.ok (request n "session/keys" (Strokes.json { events, subscription := key })))

/-- `session/keys` of the key events `events`, for the attach or the table `key` names, as a
notification, alone on its line. -/
@[expose]
def keyingNote (key : Id) (events : List Stroke) : Event :=
  .received (.ok (notification "session/keys" (Strokes.json { events, subscription := key })))

/-- **The events key events name**, when each names one (`Stroke.event?`) that is a paste or fits
a message alone (`Wire.weight`); none when one does not. -/
@[expose]
def Stroke.events? (strokes : List Stroke) : Option (List Input.Event) :=
  (strokes.mapM Stroke.event?).bind fun events =>
    if
        events.all fun
          | .paste _ => true
          | e => decide (Session.Wire.weight e ≤ Session.Wire.maxPayload) then
      some events
    else none

open ExactJSON (write) in
/-- The bytes of the `session/keys` notification of the events `events`, as linger writes it a
host's `serve` for the attach or the table a bridge holds, the subscription `2`
(`Remote.notification`), in ExactJSON's canonical text (`ExactJSON.write`). -/
@[expose]
def Far.keysLine (events : List Input.Event) : Nat :=
  (Remote.notification write "session/keys"
      (Strokes.json { events := events.map Stroke.of, subscription := .integer 2 })).utf8ByteSize

/-- Whether a line to a host's `serve` that takes `bytes` bytes as a notification fits the host's
`lineCap`, as a request (`asks`) with room for an id of at most 20 digits and its member, 26 bytes,
and as a notification as it is. -/
@[expose]
def Far.fits (asks : Bool) (bytes : Nat) : Bool :=
  decide (bytes + (if asks then 26 else 0) ≤ lineCap)

/-- `sessions/unsubscribe` of the watch or the subscription `key` names, as the request `n`, alone
on its line. -/
@[expose]
def unsubscribingFrom (n key : Id) : Event :=
  .received (.ok (request n "sessions/unsubscribe" (Subscription.json { subscription := key })))

/-- A size `session/resize` takes, one the emulator keeps as it is: from 1 to 1000 columns and
rows, as serve-table 2 bounds a screen's. -/
@[expose]
def Sizable (cols rows : Nat) : Prop := 1 ≤ cols ∧ cols ≤ 1000 ∧ 1 ≤ rows ∧ rows ≤ 1000

/-- Whether a watch converses with its session's daemon, an attach's stream or a table once its
request is answered, and then whether it is read-only; none for any other watch, one not answered
yet included. -/
@[expose]
def Watch.converses {D : Type} : Watch D → Option Bool
  | .stream readOnly _ _ _ => some readOnly
  | .table readOnly _ _ _ _ _ _ => some readOnly
  | _ => none

/-- What follows a control's frames on its connection: an `info`, whose answer confirms them, when
none is in flight, and else nothing, the next covering them (`Link.heard`). -/
@[expose]
def Near.fence (near : Near) : List Session.Wire.Msg := if near.fenced = [] then [.info] else []

/-- Whether a control's messages carry keys: an input frame or a keys message among them
(`Wire.Msg.input`, `Wire.Msg.keys`). -/
@[expose]
def Near.keyed (messages : List Session.Wire.Msg) : Bool :=
  messages.any fun
    | .input _ | .keys _ => true
    | _ => false

/-- The controls to confirm once the control of the request `n`, which carries `keys` or not, went
on its connection: the one the `info` after it confirms, when none was in flight, and else waiting
for the next. -/
@[expose]
def Near.took (near : Near) (n : Id) (keys : Bool) : Near :=
  if near.fenced = [] then { near with fenced := [{ asker := n, keys }] }
  else { near with waiting := near.waiting ++ [{ asker := n, keys }] }

/-- **What a control of a writable attach or table of this host's session does once it carries a
message**, of the connection whose states read as `watching`, for the request `n` of the attach or
the table `key`, the watch `w`, the controls `near` its daemon has yet to confirm, the control's
messages and the step that took it, `after`: one of a message, while fewer than `awaitCap` controls
await, goes on its connection, followed by an `info` when none is in flight (`Near.fence`), and
awaits its daemon's answer, as one of keys exactly when an input frame or a keys message is among
its messages (`Near.took`, `Near.keyed`, `Link.heard`): one of no keys, a size, is answered `done`
once its daemon stepped it, and one of keys once its daemon stepped it and told no key dropped since
its last answer, and else that it dropped keys past what its program's terminal holds
(`queue_exact`), its own or those of the other controls of keys the answer answers (`Near.answer`);
at the cap it is refused (`nearFull`), handing its connection nothing. -/
@[expose]
def Fenced.Sent {σ D : Type} (watching : σ → Id → Option (Watch D)) (key n : Id) (w : Watch D)
    (near : Near) (messages : List Session.Wire.Msg) (after : σ × List Effect) : Prop :=
  (messages ≠ [] →
      (near.fenced ++ near.waiting).length < awaitCap →
      after.2 = [.relay key (some n) (messages ++ near.fence)] ∧
        watching after.1 key = some (w.withLink (.near (near.took n (Near.keyed messages))))) ∧
    (messages ≠ [] →
      awaitCap ≤ (near.fenced ++ near.waiting).length →
      after.2 = [.respond (ExactJSON.RPC.response n (.error nearFull))])

/-- **What a control of a writable attach or table of this host's session does**, of the connection
whose states read as `watching` and whose results are `result`, for the request `n` of the attach
or the table `key`, the watch `w`, the controls `near` its daemon has yet to confirm, the control's
messages and the step that took it, `after`: one of no message is answered `done` at once, and any
other does as `Fenced.Sent` says. -/
@[expose]
def Fenced {σ D : Type} (watching : σ → Id → Option (Watch D)) (result : Api.Found → Shows → Value)
    (key n : Id) (w : Watch D) (near : Near) (messages : List Session.Wire.Msg)
    (after : σ × List Effect) : Prop :=
  (messages = [] → after.2 = [.respond (ExactJSON.RPC.response n (.ok (result .done {})))]) ∧
    Fenced.Sent watching key n w near messages after

/-- **What a control of a writable attach or table over a host's bridge does once it carries a
message**, of the connection whose states read as `watching`, for the request `n` of the attach or
the table `key`, the watch `w` with the bridge `far`, the control's messages and the step that took
it, `after`: one of a message, when the requests the bridge awaits and its own number at most
`awaitCap`, is forwarded, written on the bridge as requests, and awaits the host's answer to each,
last, so that the host, whose cap is as many, answers each in turn; past that it is refused
(`farFull`), handing its connection nothing. -/
@[expose]
def Forwards.Sent {σ D : Type} (watching : σ → Id → Option (Watch D)) (key n : Id) (w : Watch D)
    (far : Far) (messages : List Session.Wire.Msg) (after : σ × List Effect) : Prop :=
  (messages ≠ [] →
      (far.awaiting.map (·.owed)).sum + messages.length ≤ awaitCap →
      after.2 = [.forward key (some n) messages] ∧
        watching after.1 key =
          some
            (w.withLink
              (.far
                { far with
                  awaiting := far.awaiting ++ [{ asker := n, owed := messages.length }] }))) ∧
    (messages ≠ [] →
      awaitCap < (far.awaiting.map (·.owed)).sum + messages.length →
      after.2 = [.respond (ExactJSON.RPC.response n (.error (farFull far.host)))])

/-- **What a control of a writable attach or table over a host's bridge does**, of the connection
whose states read as `watching` and whose results are `result`, for the request `n` of the attach
or the table `key`, the watch `w` with the bridge `far`, the control's messages and the step that
took it, `after`: one of no message is answered `done` at once, as a local one is, and any other
does as `Forwards.Sent` says. -/
@[expose]
def Forwards {σ D : Type} (watching : σ → Id → Option (Watch D))
    (result : Api.Found → Shows → Value) (key n : Id) (w : Watch D) (far : Far)
    (messages : List Session.Wire.Msg) (after : σ × List Effect) : Prop :=
  (messages = [] → after.2 = [.respond (ExactJSON.RPC.response n (.ok (result .done {})))]) ∧
    Forwards.Sent watching key n w far messages after

/-- **A control's answer means what happened**, of the connection whose states read as `watching`,
whose transition is `step` and whose results are `result`, at `s`, for every attach or table `key`
names and every request `n` alone on its line: `session/input` of base64 that decodes to `bytes`,
and `session/resize` of a size from 1 to 1000 each way, of an attach or a table that converses
writable (`Watch.converses`) with this host's session, are handed to the connection it converses
over, the keys exactly, in input frames, and the size, and answered `done` once its daemon confirmed
them, the size whatever it told of keys and the keys when it told none dropped, and else that it
dropped keys (`Fenced`, of a size, always a message, `Fenced.Sent`); of one with a bridge to a host,
they are forwarded, the keys exactly, in input frames, or the size, and answered once the host
answered every request they became (`Forwards`, of a size `Forwards.Sent`), with their host's
answers (`Far.hear`): `done` only when it answered `done` to every one, and else the first error it
answered; a read-only one refuses them (`readOnlyRefused`), and one that does not converse, not
answered yet or none, refuses them as naming no subscription (`noSuchSubscription`), each handing
its connection nothing; a size past 1 to 1000 is refused as no size `serve` takes (`sizeRange`);
the same keys and size as notifications of their own (`typingNote`, `sizingNote`), which get no
response, are handed so too, each as it is, awaiting nothing and changing nothing, and any other
such notification, of a key that names no watch, of a watch that does not converse writable, of
data that is no base64 or of a size past 1 to 1000, changes nothing and writes nothing; once the
connection it converses over parted, it converses read-only, so nothing is answered `done` that
cannot reach its session, and every control its link awaits is answered that its daemon did not
confirm it or that its host gave no answer (`Link.settle`), its link awaiting nothing more;
`session/detach` (`detaching`) of an attach or a table open ends it, every control its link awaits
answered so, then the detach `done`, and of one asked for and not answered yet ends it too, its
request answered `done`, then the detach, so that the connection holds no watch under its key;
`sessions/unsubscribe` (`unsubscribingFrom`) of a watch ends it too, so that the connection holds no
watch under its key: of an attach or a table open, every control its link awaits answered so, then
the unsubscribe `done`; of a watch asked for and not answered yet, its request answered `done`, then
the unsubscribe; and of a screen or a history open, the unsubscribe `done` alone; an answer of a
host for a watch with no bridge writes nothing; and `session/table` or `session/attach`
of a target that names a host opens a watch of that host's session, and one of a target that names
none a watch of a session of this host (`targetHost`). -/
@[expose]
def ControlsReach {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (result : Api.Found → Shows → Value) (s : σ) : Prop :=
  ∀ (key n : Id) (data : String) (bytes : List UInt8) (cols rows : Nat)
    (answer : Except ExactJSON.RPC.Error Value) (tabling : Tabling) (attaching : Attaching),
    (Base64.decode data.toList = some bytes →
        (∀ w near,
            watching s key = some w →
              w.converses = some false →
              w.near? = some near →
              ∃ chunks : List (List UInt8),
                chunks.flatten = bytes ∧
                  Fenced watching result key n w near (chunks.map Session.Wire.Msg.input)
                    (step s (typing n key data))) ∧
          (∀ w far,
            watching s key = some w →
              w.converses = some false →
              w.far? = some far →
              ∃ chunks : List (List UInt8),
                chunks.flatten = bytes ∧
                  Forwards watching result key n w far (chunks.map Session.Wire.Msg.input)
                    (step s (typing n key data))) ∧
          ((watching s key).bind Watch.converses = some true →
            (step s (typing n key data)).2 =
              [.respond (ExactJSON.RPC.response n (.error readOnlyRefused))]) ∧
          ((watching s key).bind Watch.converses = none →
            (step s (typing n key data)).2 =
              [.respond (ExactJSON.RPC.response n (.error noSuchSubscription))])) ∧
      (Sizable cols rows →
        (∀ w near,
            watching s key = some w →
              w.converses = some false →
              w.near? = some near →
              Fenced.Sent watching key n w near [.resize cols.toUInt32 rows.toUInt32]
                (step s (sizing n key cols rows))) ∧
          (∀ w far,
            watching s key = some w →
              w.converses = some false →
              w.far? = some far →
              Forwards.Sent watching key n w far [.resize cols.toUInt32 rows.toUInt32]
                (step s (sizing n key cols rows))) ∧
          ((watching s key).bind Watch.converses = some true →
            (step s (sizing n key cols rows)).2 =
              [.respond (ExactJSON.RPC.response n (.error readOnlyRefused))]) ∧
          ((watching s key).bind Watch.converses = none →
            (step s (sizing n key cols rows)).2 =
              [.respond (ExactJSON.RPC.response n (.error noSuchSubscription))])) ∧
      (¬Sizable cols rows →
        (step s (sizing n key cols rows)).2 =
          [.respond (ExactJSON.RPC.response n (.error (ExactJSON.RPC.invalidParams sizeRange)))]) ∧
      (∀ w near,
        watching s key = some w →
          w.converses = some false →
          w.near? = some near →
          (Base64.decode data.toList = some bytes →
              ∃ chunks : List (List UInt8),
                chunks.flatten = bytes ∧
                  step s (typingNote key data) =
                    (s, [.relay key none (chunks.map Session.Wire.Msg.input)])) ∧
            (Sizable cols rows →
              step s (sizingNote key cols rows) =
                (s, [.relay key none [.resize cols.toUInt32 rows.toUInt32]]))) ∧
      (∀ w far,
        watching s key = some w →
          w.converses = some false →
          w.far? = some far →
          (Base64.decode data.toList = some bytes →
              ∃ chunks : List (List UInt8),
                chunks.flatten = bytes ∧
                  step s (typingNote key data) =
                    (s, [.forward key none (chunks.map Session.Wire.Msg.input)])) ∧
            (Sizable cols rows →
              step s (sizingNote key cols rows) =
                (s, [.forward key none [.resize cols.toUInt32 rows.toUInt32]]))) ∧
      (watching s key = none →
        step s (typingNote key data) = (s, []) ∧ step s (sizingNote key cols rows) = (s, [])) ∧
      (∀ w,
        watching s key = some w →
          w.converses ≠ some false →
          step s (typingNote key data) = (s, []) ∧ step s (sizingNote key cols rows) = (s, [])) ∧
      (Base64.decode data.toList = none → step s (typingNote key data) = (s, [])) ∧
      (¬Sizable cols rows → step s (sizingNote key cols rows) = (s, [])) ∧
      (∀ w link,
        watching s key = some w →
          w.link? = some link →
          (step s (.parted key none)).2 = link.settle ∧
            (watching (step s (.parted key none)).1 key).bind Watch.converses = some true ∧
            (watching (step s (.parted key none)).1 key).bind Watch.link? = some link.drained) ∧
      (∀ w link,
        watching s key = some w →
          w.link? = some link →
          (step s (detaching n key)).2 =
              link.settle ++ [.respond (ExactJSON.RPC.response n (.ok (result .done {})))] ∧
            watching (step s (detaching n key)).1 key = none) ∧
      (∀ w,
        watching s key = some w →
          ((∃ readOnly host, w = .attaching readOnly host) ∨
            ∃ readOnly host decoder, w = .tabling readOnly host decoder) →
          (step s (detaching n key)).2 =
              [.answer key (result .done {}),
                .respond (ExactJSON.RPC.response n (.ok (result .done {})))] ∧
            watching (step s (detaching n key)).1 key = none) ∧
      (∀ w link,
        watching s key = some w →
          w.link? = some link →
          (step s (unsubscribingFrom n key)).2 =
              link.settle ++ [.respond (ExactJSON.RPC.response n (.ok (result .done {})))] ∧
            watching (step s (unsubscribingFrom n key)).1 key = none) ∧
      (∀ w,
        watching s key = some w →
          ((∃ history, w = .asked history) ∨
            (∃ readOnly host, w = .attaching readOnly host) ∨
            ∃ readOnly host decoder, w = .tabling readOnly host decoder) →
          (step s (unsubscribingFrom n key)).2 =
              [.answer key (result .done {}),
                .respond (ExactJSON.RPC.response n (.ok (result .done {})))] ∧
            watching (step s (unsubscribingFrom n key)).1 key = none) ∧
      (∀ w,
        watching s key = some w →
          ((∃ told latest, w = .screen told latest) ∨ ∃ pending, w = .history pending) →
          (step s (unsubscribingFrom n key)).2 =
              [.respond (ExactJSON.RPC.response n (.ok (result .done {})))] ∧
            watching (step s (unsubscribingFrom n key)).1 key = none) ∧
      (∀ w far,
        watching s key = some w →
          w.far? = some far →
          (step s (.replied key answer)).2 = (Far.hear (result .done {}) far answer).2 ∧
            watching (step s (.replied key answer)).1 key =
              some (w.withLink (.far (Far.hear (result .done {}) far answer).1))) ∧
      ((watching s key).bind Watch.far? = none → (step s (.replied key answer)).2 = []) ∧
      (∀ w,
        watching s n = none →
          watching (step s (.received (.ok (request n "session/table" tabling.json)))).1 n =
            some w →
          w.host? = targetHost tabling.name) ∧
      ∀ w,
        watching s n = none →
          watching (step s (.received (.ok (request n "session/attach" attaching.json)))).1 n =
            some w →
          w.host? = targetHost attaching.name

/-- **Key events reach their session's program as its terminal asks for them**, of the connection
whose states read as `watching`, whose transition is `step` and whose results are `result`, at `s`:
`session/keys` (`keying`) of the events `Stroke.events?` reads, of a writable attach or table, goes
to its session's daemon in keys messages that each fit a frame, whose keys mean the events
(`Session.Wire.Key.joinFrom`) and end in no piece of a paste (`Session.Wire.Key.isPiece`), or to
its host in keys messages of the events, each of whose lines fits the host's `lineCap`
(`Far.fits`), and is answered as a control of keys is (`Fenced`, `Forwards`); to a host, it is
refused as invalid params when the line of one of its events alone would not fit
(`keysTooLong`); it is refused when the attach or table is read-only or not open, and as invalid
params when `Stroke.events?` reads none (`unreadStroke`); a notification (`keyingNote`) is handed
on so too, awaiting nothing, and else changes nothing and writes nothing. Its daemon writes each
event as the modes its terminal holds then encode it (`Session.HearsExactly`): under pixel reports
(private mode 1016), a mouse event with no position in pixels writes nothing. -/
@[expose]
def KeysReach {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (result : Api.Found → Shows → Value) (s : σ) : Prop :=
  ∀ (key n : Id) (strokes : List Stroke),
    (∀ events : List Input.Event,
        Stroke.events? strokes = some events →
          (∀ w near,
              watching s key = some w →
                w.converses = some false →
                w.near? = some near →
                ∃ groups : List (List Session.Wire.Key),
                  Session.Wire.Key.joinFrom "" groups.flatten = events ∧
                    groups.flatten.getLast?.all (!·.isPiece) = true ∧
                    (∀ g ∈ groups, (Session.Wire.Msg.keys g).Fits) ∧
                    Fenced watching result key n w near (groups.map Session.Wire.Msg.keys)
                      (step s (keying n key strokes)) ∧
                    step s (keyingNote key strokes) =
                      (s, [.relay key none (groups.map Session.Wire.Msg.keys)])) ∧
            (∀ w far,
              watching s key = some w →
                w.converses = some false →
                w.far? = some far →
                ((events.all fun e => Far.fits true (Far.keysLine [e])) = true →
                    ∃ groups : List (List Input.Event),
                      groups.flatten = events ∧
                        (∀ g ∈ groups, Far.fits true (Far.keysLine g) = true) ∧
                        Forwards watching result key n w far
                          (groups.map fun g => Session.Wire.Msg.keys (g.map .event))
                          (step s (keying n key strokes))) ∧
                  ((events.all fun e => Far.fits true (Far.keysLine [e])) = false →
                    (step s (keying n key strokes)).2 =
                      [.respond
                          (ExactJSON.RPC.response n
                            (.error (ExactJSON.RPC.invalidParams keysTooLong)))]) ∧
                  ((events.all fun e => Far.fits false (Far.keysLine [e])) = true →
                    ∃ groups : List (List Input.Event),
                      groups.flatten = events ∧
                        (∀ g ∈ groups, Far.fits false (Far.keysLine g) = true) ∧
                        step s (keyingNote key strokes) =
                          (s,
                            [.forward key none
                                (groups.map fun g => Session.Wire.Msg.keys (g.map .event))])) ∧
                  ((events.all fun e => Far.fits false (Far.keysLine [e])) = false →
                    step s (keyingNote key strokes) = (s, []))) ∧
            ((watching s key).bind Watch.converses = some true →
              (step s (keying n key strokes)).2 =
                  [.respond (ExactJSON.RPC.response n (.error readOnlyRefused))] ∧
                step s (keyingNote key strokes) = (s, [])) ∧
            ((watching s key).bind Watch.converses = none →
              (step s (keying n key strokes)).2 =
                  [.respond (ExactJSON.RPC.response n (.error noSuchSubscription))] ∧
                step s (keyingNote key strokes) = (s, []))) ∧
      (Stroke.events? strokes = none →
        (step s (keying n key strokes)).2 =
            [.respond
                (ExactJSON.RPC.response n (.error (ExactJSON.RPC.invalidParams unreadStroke)))] ∧
          step s (keyingNote key strokes) = (s, []))

/-! ## A session's terminal as bytes

A client that is a terminal follows a session as an attach client does: `session/attach` attaches
to it writable, as `attach` does, and each update of its stream, `session/output`, carries in base64
bytes its daemon sent the attach, its repaint, then its output as it comes, in order, every one,
with nothing else. `session/input`, `session/resize` and `session/detach`, each naming the attach
by its subscription, carry its keys, its terminal's size and its leaving to the daemon, as an
attach client's terminal does. A reader that does not read falls behind as an attach client does,
and is never cut: `serve` reads the attach's connection no further while what waits for its
subscriber passes a bound, so the daemon, which holds a client no more output than its cap, drops
the output it has not written and repaints the session as it stands (`Session.Outbox.Exact`), and
the stream carries that repaint once its subscriber reads again. -/

/-- **An update of an attach's stream carries `bytes`**: its params name the subscription `id`, and
their `data` is text that decodes as base64 (`Base64.decode`) to exactly those bytes. -/
@[expose]
def Carries (id : Id) (bytes : List UInt8) (params : Value) : Prop :=
  member? "subscription" params = some id.value ∧
    ∃ text, member? "data" params = some (.string text) ∧ Base64.decode text.toList = some bytes

/-- **What an attach found when the first of `messages` that ends it did** (`Wire.Msg.ends`), as an
attach client reads it: how the session's program ended, the status of an older daemon's report,
that a signal saved the session, or, for a refusal or none, `refused`. -/
@[expose]
def Stop.found (messages : List Session.Wire.Msg) : Api.Found :=
  match messages.find? Session.Wire.Msg.ends with
  | some (.ended outcome) => .ended (.program outcome)
  | some (.exited status) => .status status
  | some (.saved signal) => .ended (.saved signal)
  | _ => .refused

/-- **What one read of an attach's connection does**, for the attach `id`, read-only or not, whose
connection's frames `dec` has read so far, whose subscriber `pending` waits for and whose link is
`link`, when it took `bytes`, of which `feed` decodes messages as an attach client decodes them,
`done` the result of `done` and `closedOf` how the attach ended, of what it found: when the framing
breaks (`failed`), where an attach client writes nothing of the read and loses its connection, it
answers every control its link awaits that its daemon did not confirm it or that its host gave no
answer (`Link.settle`), then sends one last update, which carries what waited and `closed`, how the
attach ended having found `refused`, and holds the attach no more; otherwise it answers the
controls the messages confirm, as its link says (`Link.heard`), and, when one of them ends the
attach (`Wire.Msg.ends`), every other so, then sends one last update, which carries what waited and
the bytes an attach client writes of the messages (`Wire.shown`), and `closed`, how the attach
ended having found what the first that ends it says (`Stop.found`), and holds the attach no more,
and else holds it open, read-only as it was, its decoder past them, those bytes waiting after what
waited, and its link as they leave it. -/
@[expose]
def Streamed {D : Type} (readOnly : Bool) (link : Link)
    (feed : D → List UInt8 → D × List Session.Wire.Msg) (failed : D → Bool) (done : Value)
    (closedOf : Api.Found → Result) (id : Id) (dec : D) (pending bytes : List UInt8)
    (sent : List Effect) (after : Option (Watch D)) : Prop :=
  if failed (feed dec bytes).1 then
    after = none ∧
      ∃ params,
        sent = link.settle ++ [.notify "session/output" params] ∧
          Carries id pending params ∧ member? "closed" params = some (closedOf .refused).json
  else
    if (feed dec bytes).2.any Session.Wire.Msg.ends then
      after = none ∧
        ∃ params,
          sent =
              (link.heard done id (feed dec bytes).2).2 ++
                (link.heard done id (feed dec bytes).2).1.settle ++
                [.notify "session/output" params] ∧
            Carries id (pending ++ Session.Wire.shown (feed dec bytes).2) params ∧
            member? "closed" params = some (closedOf (Stop.found (feed dec bytes).2)).json
    else
      sent = (link.heard done id (feed dec bytes).2).2 ∧
        after =
          some
            (.stream readOnly (feed dec bytes).1 (pending ++ Session.Wire.shown (feed dec bytes).2)
              (link.heard done id (feed dec bytes).2).1)

/-- **An attach's stream is exact, for every session an attach reaches**, of the connection whose
states read as `watching`, whose transition is `step` and whose results are `result`, at `s` for
the attach `id`, where `feed` decodes what a daemon sends as an attach client decodes it, `paint`
frames a screen an attach shows, `answerOf` gives the answer of what an attach found, `code` an
answer's code, `clean` a character of what a request said as a result shows it, `records` the
records of rows and `fields` an ending's fields. A live session's reads are its daemon's, a saved
one's those of the daemon that resumes it, as `attach` resumes it (`Recovery.visit`), and a remote
one's the frames its host's stream is relayed as (`Remote.Relays`); an ended one shows its final
screen as one read, and then ends, having found how its program ended. The first read of the
attach's connection answers its request, and every read is `Streamed`, so its subscriber gets the
bytes an attach client writes of what the daemon sent, the repaint and the output after it, in
order, every one and nothing else, and its controls the answers their daemon's confirmations give;
a read that ends the attach closes it as it ended (`endResult`) with what its request had said as
of the read, `said`, which holds none of the line an attach client says of how the session ended,
since the read comes first, but `ending` tells that in its place; an attach opens with a link that
awaits nothing, to the host its target names, if any; a shown screen's read answers the request and
leaves exactly the screen's bytes waiting; a free writer sends what waits, as one update without
`closed`, when anything waits, and then nothing waits; and when the attach ends, having found
`found` and its request having said `said`, one not yet opened answers its request with them, as a
call's result shows them (`callShows`), and an open one answers every control its link awaits that
its daemon did not confirm it or that its host gave no answer (`Link.settle`), then sends one last
update, which carries what waits and `closed`, how the attach ended (`endResult`), and the
connection holds it no more. An attach's decoder starts as `start`, and `failed` says that its
connection's framing broke. -/
@[expose]
def AttachStream {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (result : Api.Found → Shows → Value)
    (answerOf : Api.Found → Os.Answer) (code : Os.Answer → UInt32) (clean : Char → Char)
    (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String)) (paint : List UInt8 → List UInt8)
    (feed : D → List UInt8 → D × List Session.Wire.Msg) (start : D) (failed : D → Bool) (s : σ)
    (id : Id) (dec : D) (pending bytes screen : List UInt8) (found : Api.Found)
    (said : Log String) : Prop :=
  ∀ readOnly host link,
    (watching s id = some (.attaching readOnly host) →
        (∃ rest,
            (step s (.read id bytes said)).2 = .answer id (result .done {}) :: rest ∧
              Streamed readOnly (Link.fresh host) feed failed (result .done {})
                (fun f => endResult answerOf code clean records fields f said) id start [] bytes
                rest (watching (step s (.read id bytes said)).1 id)) ∧
          (step s (.read id (paint screen) said)).2 = [.answer id (result .done {})] ∧
          watching (step s (.read id (paint screen) said)).1 id =
            some (.stream readOnly start screen (Link.fresh host)) ∧
          (step s (.unwatched id found said)).2 =
            [.answer id (result found (callShows clean records fields found said))] ∧
          watching (step s (.unwatched id found said)).1 id = none) ∧
      (watching s id = some (.stream readOnly dec pending link) →
        Streamed readOnly link feed failed (result .done {})
            (fun f => endResult answerOf code clean records fields f said) id dec pending bytes
            (step s (.read id bytes said)).2 (watching (step s (.read id bytes said)).1 id) ∧
          (pending = [] → (step s (.flush id)).2 = []) ∧
          (pending ≠ [] →
            ∃ params,
              (step s (.flush id)).2 = [.notify "session/output" params] ∧
                Carries id pending params ∧ member? "closed" params = none) ∧
          watching (step s (.flush id)).1 id = some (.stream readOnly dec [] link) ∧
          (∃ params : Value,
            (step s (.unwatched id found said)).2 =
                link.settle ++ [.notify "session/output" params] ∧
              Carries id pending params ∧
              member? "closed" params =
                some (endResult answerOf code clean records fields found said).json) ∧
          watching (step s (.unwatched id found said)).1 id = none)

/-! ## serve-table 2 on standard input and output

`linger serve-table NAME` is a table's projection on standard input and output, serve-table 2's
peer: its first line is the hello, and it opens `session/table` of the session on `serve`'s machine,
as a client of its own, and writes each update of the table as serve-table 2's frame,
`screen/changed`, numbered as the table numbers it. The pane's controls, `ui/input`, `ui/keys`
and `ui/resize`, are read as `serve` reads its own calls (`Peer.Control`, `Peer.refusal`): a
writable peer hands `serve` each as the table's `session/input`, carrying exactly the bytes of its
text's UTF-8, the table's `session/keys`, carrying exactly its key events, so that the session's
daemon encodes them in the modes its terminal holds, or the table's `session/resize`, and answers
it by its id once `serve` answered it,
with the number of the last frame written when `serve` took it and with `serve`'s error when it
refused it, so that a success answer means its control reached the session. A read-only peer
refuses each (`readOnlyRefused`) and hands `serve` nothing. Any other line of the pane's gets
JSON-RPC 2.0's own error, and a notification nothing: each line gets at most one answer. Of
`serve`'s messages, the peer reads an update of its table, a notification, and an answer of a
request it handed `serve`, a response, each as JSON-RPC 2.0 states it
(`ExactJSON.RPC.notification?`, `ExactJSON.RPC.response?`), and does nothing with any other. Once
its table ended, the peer writes nothing more. -/

namespace Table

/-- **serve-table 2's hello**, the peer's first line: the protocol and its version, whose frames and
controls these statements are. -/
@[expose]
def hello : Value :=
  notification "serve/hello"
    (.tableOf [("protocol", .string "serve-table"), ("version", .integer 2)])

/-- What the peer hears: a line of the pane's, as read, or a message `serve`'s machine wrote. -/
inductive Peer.Event where
  /-- A line of the pane's: the JSON value its text holds, or why it holds none. -/
  | pane (read : Except ExactJSON.ReadError Value)
  /-- A message `serve`'s machine wrote. -/
  | serve (message : Value)

/-- What the peer does: write a line to the pane, or hand `serve`'s machine a line, as its client
would write it. -/
inductive Peer.Effect where
  /-- Write this line to the pane. -/
  | write (line : Value)
  /-- Hand `serve`'s machine this line. -/
  | ask (line : Value)

/-- The lines effects write to the pane, in order. -/
@[expose]
def Peer.writes (effects : List Peer.Effect) : List Value :=
  effects.filterMap fun
    | .write line => some line
    | .ask _ => none

/-- The lines effects hand `serve`'s machine, in order. -/
@[expose]
def Peer.asks (effects : List Peer.Effect) : List Value :=
  effects.filterMap fun
    | .ask line => some line
    | .write _ => none

/-- The id of the request with which the peer opens its table, which names the table's
subscription. -/
@[expose]
def Peer.table : Id := .integer 1

/-- **A control of the pane's**, serve-table 2's requests, each a call of the method it names with
its params by name, as `serve`'s calls are (`Method`): `ui/input`, the text whose UTF-8 is the
keys, `ui/keys`, key events, in order, and `ui/resize`, the screen's new columns and rows. -/
inductive Peer.Control where
  /-- `ui/input`: the text whose UTF-8 is the keys. -/
  | «ui/input» (bytes : String)
  /-- `ui/keys`: key events, in order, as `session/keys` carries them. -/
  | «ui/keys» (events : List Stroke)
  /-- `ui/resize`: the screen's new columns and rows. -/
  | «ui/resize» (cols rows : Nat)
  deriving DecidableEq, Repr

/-- **A control as JSON**: the object of one member, its method, that holds its params, by
increasing key, as `serve`'s calls are written (`Method.json`). -/
@[expose]
def Peer.Control.json : Peer.Control → Value
  | .«ui/input» bytes => .tableOf [("ui/input", .tableOf [("bytes", .string bytes)])]
  | .«ui/keys» events =>
    .tableOf [("ui/keys", .tableOf [("events", .array (events.map Stroke.json).toArray)])]
  | .«ui/resize» cols rows =>
    .tableOf [("ui/resize", .tableOf [("cols", .integer cols), ("rows", .integer rows)])]

/-- **The params of serve-table 2's controls**, by method in increasing order, each the list of its
members by increasing key: `ui/input`'s bytes, a text, `ui/keys`'s events, items each of one of the
kinds `Stroke.params` lists, and `ui/resize`'s columns and rows, counts. -/
@[expose]
def Peer.Control.params : List (String × List Params.Member) :=
  [("ui/input", [.must "bytes" Params.text]),
    ("ui/keys", [.must "events" (Params.items Stroke.why) (Params.each Stroke.view)]),
    ("ui/resize", [.must "cols" Params.count, .must "rows" Params.count])]

/-- **How a request whose control `reader` does not read is refused**, by JSON-RPC's rule, as
`serve` refuses a call it does not read (`RPC.call`): a method the reader sees nothing of is not
found (-32601), and otherwise its params are invalid (-32602), saying why; none when the reader
reads the control. -/
@[expose]
def Peer.refusal (reader : FromValue Peer.Control) (method : String) (params : Value) :
    Option ExactJSON.RPC.Error :=
  match
    @ExactJSON.RPC.call _root_.Id _ Peer.Control reader (fun _ => pure (.ok .null)) method
      params with
  | .error e => some e
  | .ok _ => none

/-- **A control's answer**: the number of the last frame written. -/
@[expose]
def Peer.answer (version : Nat) : Value := .tableOf [("version", .integer version)]

/-- **The state a peer reaches** from `s` by the events `evs`, in order, as `step` steps. -/
@[expose]
def Peer.run {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ)
    (evs : List Peer.Event) : σ := evs.foldl (fun x ev => (step x ev).1) s

/-- **An update of the peer's table**, a message of `serve`'s: a notification
(`ExactJSON.RPC.notification?`) of `session/table/changed` whose params name the table's
subscription. -/
@[expose]
def Peer.Updates (m : Value) : Prop :=
  ∃ params,
    ExactJSON.RPC.notification? m = some ("session/table/changed", params) ∧
      member? "subscription" params = some Peer.table.value

/-- **An answer of the request `k`**, a message of `serve`'s: a response by its id
(`ExactJSON.RPC.response?`), with a result or an error. -/
@[expose]
def Peer.Answers (m : Value) (k : Id) : Prop := ∃ r, ExactJSON.RPC.response? m = some (k, r)

/-- **A peer awaits an answer of `k`** after the events `evs` from `s`, as `step` steps: one of them
handed `serve` a line by the id `k`, and no message of `serve`'s among those after it answered
`k`. -/
@[expose]
def Peer.Awaits {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ)
    (evs : List Peer.Event) (k : Id) : Prop :=
  ∃ a ev b,
    evs = a ++ ev :: b ∧
      (∃ line ∈ Peer.asks (step (Peer.run step s a) ev).2, member? "id" line = some k.value) ∧
      ∀ m, Peer.Event.serve m ∈ b → ¬Peer.Answers m k

/-- **A table's projection is serve-table 2's peer**, of the peer whose start for a session's name,
read-only or not, is `start`, whose states read as `readOnly`, `version` and `ended`, which reads
the pane's controls as `reader` reads them and whose transition is `step`: its first effect writes
the hello, it asks `serve` for the session's table, read-only as asked, and it starts having
written no frame, its table not ended; it stays read-only or not; it reads controls as `serve` reads
its calls, as `Peer.Control.params` states them (`Params.Reads`): by a lawful codec of
`Peer.Control.json` that sees of a value what the controls' params see, by name, and refuses a
control of valid params saying why as `Params.callWhy` does; once its table ended, it does nothing
more, and its table ends with the table's last update, with an answer of the table's request that
is no `done`, and with a refusal of it; each line of the pane's gets at most one answer; before the
end, a line that is no JSON text gets JSON-RPC's parse error and one that is no request object its
invalid request, each with id null, a notification nothing, and a request whose control the reader
does not read the error `serve` gives such a call (`Peer.refusal`), by its id; a read-only peer
refuses each control, by its id, and does nothing else; a writable peer answers no control at once
but hands `serve` the table's `session/input`, carrying exactly the bytes of the text's UTF-8, the
table's `session/keys` of the key events, or the table's `session/resize` of the size, as `serve`
reads a size, and answers the control by its
id as `serve` answers that request, whatever came before that answer that answered the request
not, while its table is open: its error when `serve` refused it and else the number of the last
frame written; what a message of `serve`'s writes is a frame or an answer, and one that is neither
an update of its table (`Peer.Updates`) nor an answer (`Peer.Answers`) of a request it awaits
(`Peer.Awaits`) does nothing, a response (`ExactJSON.RPC.response?`) and a notification
(`ExactJSON.RPC.notification?`) being read as JSON-RPC 2.0 states them; its table ends only with an
update of it or an answer of its request, and a message by its request's id that is no answer of it
changes nothing; and before the end, each update of its table is written as its frame alone, whose
number it then holds, and leaves its table open unless it is the last. -/
@[expose]
def Peer.Projects {σ : Type} (start : String → Bool → σ × List Peer.Effect) (readOnly : σ → Bool)
    (version : σ → Nat) (ended : σ → Bool) (reader : FromValue Peer.Control)
    (step : σ → Peer.Event → σ × List Peer.Effect) : Prop :=
  (∀ name ro,
      (start name ro).2.head? = some (.write hello) ∧
        request Peer.table "session/table" (Tabling.json { name, readOnly? := some ro }) ∈
          Peer.asks (start name ro).2 ∧
        readOnly (start name ro).1 = ro ∧
        version (start name ro).1 = 0 ∧ ended (start name ro).1 = false) ∧
    (∀ s ev, readOnly (step s ev).1 = readOnly s) ∧
    Params.Reads Peer.Control.json reader Peer.Control.params ∧
    (∀ s ev, ended s = true → (step s ev).2 = [] ∧ ended (step s ev).1 = true) ∧
    (∀ s f closed,
      ended
          (step s
              (.serve
                (notification "session/table/changed" (update Peer.table f (some closed))))).1 =
        true) ∧
    (∀ s r,
      member? "answer" r ≠ some (.string "done") →
        ended (step s (.serve (ExactJSON.RPC.response Peer.table (.ok r)))).1 = true) ∧
    (∀ s e, ended (step s (.serve (ExactJSON.RPC.response Peer.table (.error e)))).1 = true) ∧
    (∀ s read, (Peer.writes (step s (.pane read)).2).length ≤ 1) ∧
    (∀ s why,
      ended s = false →
        (step s (.pane (.error why))).2 =
          [.write (ExactJSON.RPC.response .null (.error (ExactJSON.RPC.parseError why)))]) ∧
    (∀ s v,
      ended s = false →
        ExactJSON.RPC.request? v = none →
        (step s (.pane (.ok v))).2 =
          [.write (ExactJSON.RPC.response .null (.error ExactJSON.RPC.invalidRequest))]) ∧
    (∀ s v method params,
      ExactJSON.RPC.request? v = some (none, method, params) → (step s (.pane (.ok v))).2 = []) ∧
    (∀ s v id method params e,
      ended s = false →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        Peer.refusal reader method params = some e →
        (step s (.pane (.ok v))).2 = [.write (ExactJSON.RPC.response id (.error e))]) ∧
    (∀ s v id method params c,
      ended s = false →
        readOnly s = true →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        reader.fromValue? (.tableOf [(method, params)]) = .ok c →
        (step s (.pane (.ok v))).2 =
          [.write (ExactJSON.RPC.response id (.error readOnlyRefused))]) ∧
    (∀ s v id method params text t,
      ended s = false →
        readOnly s = false →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        reader.fromValue? (.tableOf [(method, params)]) = .ok (.«ui/input» text) →
        t = step s (.pane (.ok v)) →
        Peer.writes t.2 = [] ∧
          ∃ k data,
            Peer.asks t.2 =
                [request k "session/input" (Keys.json { data, subscription := Peer.table })] ∧
              Base64.decode data.toList = some text.toUTF8.toList ∧
              ∀ evs r,
                (∀ m, Peer.Event.serve m ∈ evs → ¬Peer.Answers m k) →
                  ended (Peer.run step t.1 evs) = false →
                  (step (Peer.run step t.1 evs) (.serve (ExactJSON.RPC.response k r))).2 =
                    [.write
                        (ExactJSON.RPC.response id
                          (r.map fun _ => Peer.answer (version (Peer.run step t.1 evs))))]) ∧
    (∀ s v id method params events t,
      ended s = false →
        readOnly s = false →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        reader.fromValue? (.tableOf [(method, params)]) = .ok (.«ui/keys» events) →
        t = step s (.pane (.ok v)) →
        Peer.writes t.2 = [] ∧
          ∃ k,
            Peer.asks t.2 =
                [request k "session/keys" (Strokes.json { events, subscription := Peer.table })] ∧
              ∀ evs r,
                (∀ m, Peer.Event.serve m ∈ evs → ¬Peer.Answers m k) →
                  ended (Peer.run step t.1 evs) = false →
                  (step (Peer.run step t.1 evs) (.serve (ExactJSON.RPC.response k r))).2 =
                    [.write
                        (ExactJSON.RPC.response id
                          (r.map fun _ => Peer.answer (version (Peer.run step t.1 evs))))]) ∧
    (∀ s v id method params cols rows t,
      ended s = false →
        readOnly s = false →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        reader.fromValue? (.tableOf [(method, params)]) = .ok (.«ui/resize» cols rows) →
        t = step s (.pane (.ok v)) →
        Peer.writes t.2 = [] ∧
          ∃ k,
            Peer.asks t.2 =
                [request k "session/resize"
                    (Sized.json { cols, rows, subscription := Peer.table })] ∧
              ∀ evs r,
                (∀ m, Peer.Event.serve m ∈ evs → ¬Peer.Answers m k) →
                  ended (Peer.run step t.1 evs) = false →
                  (step (Peer.run step t.1 evs) (.serve (ExactJSON.RPC.response k r))).2 =
                    [.write
                        (ExactJSON.RPC.response id
                          (r.map fun _ => Peer.answer (version (Peer.run step t.1 evs))))]) ∧
    (∀ s message,
      ∀ line ∈ Peer.writes (step s (.serve message)).2,
        (∃ params, line = notification "screen/changed" params) ∨
          ∃ id r, line = ExactJSON.RPC.response id r) ∧
    (∀ name ro evs m,
      ¬Peer.Updates m →
        (∀ k, Peer.Answers m k → ¬Peer.Awaits step (start name ro).1 evs k) →
        (step (Peer.run step (start name ro).1 evs) (.serve m)).2 = []) ∧
    (∀ s ev,
      ended s = false →
        ended (step s ev).1 = true →
        ∃ m, ev = .serve m ∧ (Peer.Updates m ∨ Peer.Answers m Peer.table)) ∧
    (∀ s m,
      member? "id" m = some Peer.table.value →
        ¬Peer.Answers m Peer.table → step s (.serve m) = (s, [])) ∧
    ∀ s f closed,
      ended s = false →
        (step s (.serve (notification "session/table/changed" (update Peer.table f closed)))).2 =
            [.write (notification "screen/changed" f.json)] ∧
          version
              (step s
                  (.serve (notification "session/table/changed" (update Peer.table f closed)))).1 =
            f.version ∧
          (closed = none →
            ended
                (step s
                    (.serve
                      (notification "session/table/changed" (update Peer.table f closed)))).1 =
              false)

/-! ## serve-table 2's peer -/

/-- serve-table 2's peer, a table's projection: its states, the state it starts in and what it
does first for a session's name and whether it is read-only, whether a state is read-only, the
number of the last frame it wrote and whether its table ended, how it reads the pane's controls,
and its transition. linger's is `Linger.App.Serve.peer`. -/
structure Peer.Machine where
  /-- The peer's states (`Peer.State`). -/
  State : Type
  /-- The state a peer starts in and what it does first, for a session's name and whether it is
  read-only (`Peer.start`). -/
  start : String → Bool → State × List Peer.Effect
  /-- Whether a peer is read-only (`Peer.State.readOnly`). -/
  readOnly : State → Bool
  /-- The number of the last frame a peer wrote, 0 before the first (`Peer.State.version`). -/
  version : State → Nat
  /-- Whether a peer's table ended (`Peer.State.ended`). -/
  ended : State → Bool
  /-- How a peer reads the pane's controls (`Peer.Control.reader`). -/
  reader : FromValue Peer.Control
  /-- How a peer steps on a message of `serve`'s or a line of the pane's (`Peer.step`). -/
  step : State → Peer.Event → State × List Peer.Effect

end Table

/-! ## What serve shows of a screen -/

/-- What `serve` shows of a terminal of type `V` and of what a request says: the screen it renders
and the line it gives of each row, the updates it sends of a screen, the log it keeps, the frames
of a screen an attach shows, a table's runs, grids, frames, history and clipboard writes, and the
lines a history's watch keeps of a restart. linger's is `Linger.App.Serve.screen`. -/
structure Screener (V : Type) where
  /-- The screen `serve` renders of a terminal (`Screen.render`). -/
  render : V → Screen
  /-- The line `serve` gives of a row (`Line.of`). -/
  line : Terminal.Vt.Row → Line
  /-- The update `serve` sends of a screen it told and the latest one (`Screen.changes`). -/
  changes : Screen → Screen → Screen.Update
  /-- The log `serve` keeps of entries, at most its cap of them (`Log.push`). -/
  push : {α : Type} → Nat → Log α → α → Log α
  /-- The frames of a screen an attach shows (`paint`). -/
  paint : List UInt8 → List UInt8
  /-- The runs `serve` draws of a row of a table (`Table.row`). -/
  runs : Terminal.Vt.Row → List Table.Span
  /-- The grid of a terminal's table (`Table.render`). -/
  grid : V → Table.Grid
  /-- The frame `serve` sends of a table's version, the grid it told and the latest one
  (`Table.changes`). -/
  frames : Nat → Option Table.Grid → Table.Grid → Table.Frame
  /-- What a table's look tells of its terminal's history since the look before, none at the
  first (`Table.Edit.of`). -/
  history : Option V → V → Table.Edit
  /-- The clipboard writes a table's look keeps of what its mediator told, none for one too long
  to hold (`Table.clipLog`). -/
  clips : List (Option Terminal.Mediation.Clip) → Log (Option Terminal.Mediation.Clip)
  /-- The lines a history's watch keeps once its session's daemon told it that it missed output,
  that a number of rows entered the history since and that the repaint it then read holds the
  newest of them, of its mirror, the repaint, the two counts and the lines it kept before
  (`Log.resumed`). -/
  resumed : V → List UInt8 → Nat → Nat → Log Line → Log Line

/-- **What a history's watch keeps of a restart**: once the daemon told it, after the output it
missed (`Session.Wire.Msg.missed`), that `entered` rows entered its session's history since the
terminal it was shown and that the repaint `paint` that follows holds the newest `kept` of them,
the lines it kept before, `left`, then, after a gap of the rows it cannot read, the newest rows of
the history its mirror `m` holds once `feed` gives it the repaint (`scrollback`), as many as
`kept` and `entered` at most, each as `line` gives it, as the log `push` keeps them: each row that
entered the history while it fell behind is kept once, or counted, and the log, which can count no
gap among its lines, counts with the gap the lines it kept before it. -/
@[expose]
def Log.resumed {V : Type} (feed : V → List UInt8 → V) (scrollback : V → List Terminal.Vt.Row)
    (line : Terminal.Vt.Row → Line) (push : Log Line → Line → Log Line) (m : V) (paint : List UInt8)
    (entered kept : Nat) (left : Log Line) : Log Line :=
  (((scrollback (feed m paint)).drop ((scrollback (feed m paint)).length - min kept entered)).map
        line).foldl
    push
    (if entered ≤ min (min kept entered) (scrollback (feed m paint)).length then left
    else
      { tail := [],
        dropped :=
          left.dropped + left.tail.length +
            (entered - min (min kept entered) (scrollback (feed m paint)).length) })

/-- **A history's watch keeps what a restart missed** (`history_resumes`), of what `serve` shows of
a terminal, `Sc` (`Screener`), over terminals that `feed` feeds and whose history `scrollback`
gives: the lines a history's watch keeps once its daemon told it what it missed and it read the
repaint that follows are the newest rows of the history the repaint holds, as many as the daemon
said are new, each as `Sc.line` gives it, after a gap of the rest, as a log of at most `historyCap`
lines `Sc.push` keeps (`Log.resumed`): it reports no line twice and counts every one it does not
report. -/
@[expose, reducible]
def Resumes {V : Type} (feed : V → List UInt8 → V) (scrollback : V → List Terminal.Vt.Row)
    (Sc : Screener V) : Prop :=
  ∀ (m : V) (paint : List UInt8) (entered kept : Nat) (left : Log Line),
    Sc.resumed m paint entered kept left =
      Log.resumed feed scrollback Sc.line (Sc.push historyCap) m paint entered kept left

/-- **The sessions table's frame**, of the connection whose calls `reader` reads, whose states read
as `phase`, `subscription`, the records it last told its subscriber, `told`, and the latest records
a listing found, `latest`, and whose transition is `step`, at `s` hearing `ev`: the subscription,
the records told and the latest stay as they were; or nothing is told and nothing latest after a
`sessions/subscribe`, a request of its own in a ready connection, which opens the subscription
under its id, or after a line in a ready connection that calls `sessions/unsubscribe` of the
subscription open, which closes it; or, in a ready connection with a subscription open, `ev` is the
opening of its listing, or, once it told records and holds the latest, the writer's being free or a
later listing's records, whose changes `SubscriptionsExact` states. -/
@[expose]
def TableKept {σ : Type} (reader : FromValue Method) (phase : σ → Phase)
    (subscription : σ → Option Id) (told latest : σ → Option (List Record))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : Prop :=
  subscription (step s ev).1 = subscription s ∧
      told (step s ev).1 = told s ∧ latest (step s ev).1 = latest s ∨
    told (step s ev).1 = none ∧
      latest (step s ev).1 = none ∧
      ((∃ v id params version,
          phase s = .ready version ∧
            ev = .received (.ok v) ∧
            ExactJSON.RPC.request? v = some (some id, "sessions/subscribe", params) ∧
            subscription (step s ev).1 = some id) ∨
        ∃ id read version,
          phase s = .ready version ∧
            subscription s = some id ∧
            ev = .received read ∧
            Method.«sessions/unsubscribe» id ∈ Calls reader read ∧
            subscription (step s ev).1 = none) ∨
    ∃ id version,
      phase s = .ready version ∧
        subscription s = some id ∧
        ((∃ rows, ev = .opened id rows) ∨
          (told s).isSome ∧ (latest s).isSome ∧ (ev = .writable ∨ ∃ rows, ev = .sampled rows))

/-- **The subscription a call ends**: `sessions/unsubscribe`'s, and `session/detach`'s when it
names the attach by its subscription and no session by name; none for any other call. -/
@[expose]
def Method.ends? : Method → Option Id
  | .«sessions/unsubscribe» key => some key
  | .«session/detach» none key => key
  | _ => none

/-- **The attach or the table a call is a control of**: `session/input`'s, `session/keys`'s, and
`session/resize`'s when it names the attach by its subscription and no session by name; none for any
other call. -/
@[expose]
def Method.control? : Method → Option Id
  | .«session/input» _ key => some key
  | .«session/keys» _ key => some key
  | .«session/resize» _ none _ key => key
  | _ => none

/-- **The controls a link awaits**, by the ids of their requests, oldest first: those its daemon
has yet to confirm, or those its host has yet to answer whole. -/
@[expose]
def Link.awaits : Link → List Id
  | .near pending => (pending.fenced ++ pending.waiting).map (·.asker)
  | .far bridge => bridge.awaiting.map (·.asker)

/-- **What a link awaits is bounded**: its daemon has yet to confirm at most `awaitCap` controls,
or its host to answer at most `awaitCap` of the requests its controls became. -/
@[expose]
def Link.Bounded : Link → Prop
  | .near pending => (pending.fenced ++ pending.waiting).length ≤ awaitCap
  | .far bridge => (bridge.awaiting.map (·.owed)).sum ≤ awaitCap

/-- **The watches an event names**, of a connection whose calls `reader` reads: a line names the
watch a request of its own asks for under its id, `session/screen`, `session/history`,
`session/attach` or `session/table`, and the one each of its calls ends (`Method.ends?`) or is a
control of (`Method.control?`); a watch's look, flush, end, read, parting and host's answer name
that watch; the input's end, a request's answer, a listing's opening, a later listing, the
writer's being free and the clock's tick name none. -/
@[expose]
def Event.Names (reader : FromValue Method) (id : Id) : Event → Prop
  | .received heard =>
    (∃ v params,
        heard = .ok v ∧
          (ExactJSON.RPC.request? v = some (some id, "session/screen", params) ∨
            ExactJSON.RPC.request? v = some (some id, "session/history", params) ∨
            ExactJSON.RPC.request? v = some (some id, "session/attach", params) ∨
            ExactJSON.RPC.request? v = some (some id, "session/table", params))) ∨
      ∃ m ∈ Calls reader heard, m.ends? = some id ∨ m.control? = some id
  | .watched key _ _ | .tabled key _ | .flush key | .unwatched key _ _ | .read key _ _ |
    .parted key _ | .replied key _ => key = id
  | .ended | .answered .. | .opened .. | .sampled _ | .writable | .ticked => False

/-- **The effects an event owns**, of a connection whose calls `reader` reads, which told its
subscriber `told`, holds `latest` as the latest records and holds `watching`, hearing `ev`: a
response, of a line or of a performed request's answer; an answer to a subscription's request, of
that request's answer, or, of a watch it holds not answered yet (`Watch.Unanswered`), of a line that
calls `sessions/unsubscribe` of it, or `session/detach` of it when it is an attach's or a table's,
of a screen's or a history's look, a table's look, its end, a read of an attach's connection or a
table's parting; `sessions/changed` only when the writer is free, once it told records and holds the
latest, `serve/pending` only at the clock's tick, and any other notification only of the watch its
params name, an open one (`Watch.Open`) at its flush or its end, or an attach (`Watch.Attach`) at a
read of its connection; a request performed for a line's call only at a line, and a subscription's
only at a request of its own with its id;
messages relayed or forwarded to an attach or a table only at a line that is a control of it
(`Method.control?`) or at a read of its connection; and the answer of a control only of one a
watch's link awaits (`Link.awaits`), at a line that ends the watch, a read, a parting, the watch's
end or its host's answer. -/
@[expose]
def Event.Owns {D : Type} (reader : FromValue Method) (told latest : Option (List Record))
    (watching : Id → Option (Watch D)) (ev : Event) : Effect → Prop
  | .respond _ =>
    (∃ read, ev = .received read) ∨ ∃ ticket found shows, ev = .answered (.call ticket) found shows
  | .answer id _ =>
    (∃ found shows, ev = .answered (.stream id) found shows) ∨
      (∃ read,
        ev = .received read ∧
          ((Method.«sessions/unsubscribe» id ∈ Calls reader read ∧
              ∃ w, watching id = some w ∧ w.Unanswered) ∨
            Method.«session/detach» none (some id) ∈ Calls reader read ∧
              ((∃ readOnly host, watching id = some (.attaching readOnly host)) ∨
                ∃ readOnly host decoder, watching id = some (.tabling readOnly host decoder)))) ∨
      (∃ screen left,
        ev = .watched id screen left ∧ ∃ history, watching id = some (.asked history)) ∨
      (∃ grid,
        ev = .tabled id grid ∧
          ∃ readOnly host decoder, watching id = some (.tabling readOnly host decoder)) ∨
      ((∃ found said, ev = .unwatched id found said) ∧ ∃ w, watching id = some w ∧ w.Unanswered) ∨
      (∃ bytes said,
        ev = .read id bytes said ∧ ∃ readOnly host, watching id = some (.attaching readOnly host)) ∨
      ∃ last,
        ev = .parted id last ∧
          ∃ readOnly host decoder, watching id = some (.tabling readOnly host decoder)
  | .notify method params =>
    (method = "sessions/changed" → ev = .writable ∧ told.isSome ∧ latest.isSome) ∧
      (method = "serve/pending" → ev = .ticked) ∧
      (method ≠ "sessions/changed" →
        method ≠ "serve/pending" →
        ∃ id,
          member? "subscription" params = some id.value ∧
            (((ev = .flush id ∨ ∃ found said, ev = .unwatched id found said) ∧
                ∃ w, watching id = some w ∧ w.Open) ∨
              (∃ bytes said, ev = .read id bytes said) ∧ ∃ w, watching id = some w ∧ w.Attach))
  | .perform (.call _) .. => ∃ read, ev = .received read
  | .perform (.stream id) .. =>
    ∃ v method params,
      ev = .received (.ok v) ∧ ExactJSON.RPC.request? v = some (some id, method, params)
  | .relay id .. | .forward id .. =>
    (∃ read, ev = .received read ∧ ∃ m ∈ Calls reader read, m.control? = some id) ∨
      ∃ bytes said, ev = .read id bytes said
  | .reply n _ =>
    ∃ id w link,
      watching id = some w ∧
        w.link? = some link ∧
        n ∈ link.awaits ∧
        ((∃ read, ev = .received read ∧ ∃ m ∈ Calls reader read, m.ends? = some id) ∨
          (∃ bytes said, ev = .read id bytes said) ∨
          (∃ last, ev = .parted id last) ∨
          (∃ found said, ev = .unwatched id found said) ∨ ∃ answer, ev = .replied id answer)

/-- **The watches' frame**, of the connection whose calls `reader` reads, whose states read as
`watching` and whose transition is `step`, at `s` hearing `ev`: every watch is as it was, but those
`ev` names (`Event.Names`). -/
@[expose]
def WatchesKept {σ D : Type} (reader : FromValue Method) (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : Prop :=
  ∀ id, watching (step s ev).1 id = watching s id ∨ ev.Names reader id

/-- **The effects' frame**, of the connection whose calls `reader` reads, whose states read as the
records it told its subscriber, `told`, the latest records, `latest`, and `watching`, and whose
transition is `step`, at `s` hearing `ev`: each effect it writes is one `ev` owns (`Event.Owns`) at
`s`. -/
@[expose]
def EffectsNamed {σ D : Type} (reader : FromValue Method) (told latest : σ → Option (List Record))
    (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : Prop := ∀ e ∈ (step s ev).2, ev.Owns reader (told s) (latest s) (watching s) e

/-- **What an effect is of**, which an event writes at most once (`EffectsCounted`): the line's
response, the answer of a subscription's request, a notification of a subscription, or messages
written on an attach's or a table's connection. -/
inductive Effect.Subject where
  /-- The line's response. -/
  | response
  /-- The answer of the request with this id that opened a subscription. -/
  | answer (id : Id)
  /-- A notification of the subscription its params name, or of none. -/
  | notification (subscription : Option Value)
  /-- Messages written on the connection of the attach or the table with this id. -/
  | write (id : Id)
  deriving DecidableEq, Repr

/-- **The subject of an effect** (`Effect.Subject`): a response's is the line's response, an
answer's the request it answers, a notification's the subscription its params name, and a relay's
and a forward's the attach or the table it writes to; a performance and a control's answer have
none, `performed` and `replies` counting them. -/
@[expose]
def Effect.subject? : Effect → Option Effect.Subject
  | .respond _ => some .response
  | .answer id _ => some (.answer id)
  | .notify _ params => some (.notification (member? "subscription" params))
  | .relay id .. | .forward id .. => some (.write id)
  | .perform .. | .reply .. => none

/-- **The requests effects perform**, in order: each performance's method, command line's request
and standard input. -/
@[expose]
def performed (effects : List Effect) : List (String × Api.Request × List UInt8) :=
  effects.filterMap fun
    | .perform _ method request input _ => some (method, request, input)
    | _ => none

/-- **The controls effects answer**, in order: the id of each control's answer. -/
@[expose]
def replies (effects : List Effect) : List Id :=
  effects.filterMap fun
    | .reply id _ => some id
    | _ => none

/-- **The requests an event asks to perform**, of a connection whose calls `reader` reads and
whose calls' requests `request?` gives: a line's, the method, the command line's request and the
standard input of each of its calls whose request `request?` reads, in its calls' order; any
other event's none. -/
@[expose]
def Event.requests (reader : FromValue Method)
    (request? : Call → Except String (Api.Request × List UInt8)) :
    Event → List (String × Api.Request × List UInt8)
  | .received heard =>
    (Calls reader heard).filterMap fun m =>
      m.call?.bind fun call => (request? call).toOption.map fun r => (call.method, r.1, r.2)
  | _ => []

/-- **The effects' counts**, of the connection whose calls `reader` reads, whose calls' requests
`request?` gives, whose states read as `watching` and whose transition is `step`, at `s` hearing
`ev`: it writes each subject at most once (`Effect.subject?`); it performs only requests its calls
ask for (`Event.requests`), each at most once and in their order; and it answers only controls the
links of distinct watches `ev` names await (`Link.awaits`), each at most once and oldest first. -/
@[expose]
def EffectsCounted {σ D : Type} (reader : FromValue Method)
    (request? : Call → Except String (Api.Request × List UInt8))
    (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : Prop :=
  ((step s ev).2.filterMap Effect.subject?).Nodup ∧
    (performed (step s ev).2).Sublist (ev.requests reader request?) ∧
    ∃ ids : List Id,
      ids.Nodup ∧
        (∀ id ∈ ids, ev.Names reader id) ∧
        (replies (step s ev).2).Sublist
          (ids.flatMap fun id => (((watching s id).bind Watch.link?).map Link.awaits).getD [])

end Linger.App.Serve
