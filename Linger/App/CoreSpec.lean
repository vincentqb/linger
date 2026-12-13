module

public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec
public import Linger.Display.CoreSpec
public import Linger.Import.CoreSpec
public import Linger.Selector.CoreSpec
public import Linger.App.CoreSpec.Screen
public import Linger.App.CoreSpec.Commands
public import ExactJSON.Value
public import ExactJSONRPC.Spec

public section

/-! # What command-line headlines are stated in

What `linger serve` reads, writes and shows, for its own sessions and as a remote host's client,
what a resume restores and what a crash costs a session, what a status declares, what an upgrade
carries over, and what each listing and view shows, over the command line that
`Linger.App.CoreSpec.Commands` states, which this module imports. It also states what every exit
status and variable linger reads means, and that what linger writes to a terminal is clean
text. -/

namespace Linger.App.Serve

open ExactJSON (Value ToValue FromValue toValue)

/-! ## Base64

`serve` carries bytes, an attach's stream, a capture's screen and `send`'s input, as padded base64
text (RFC 4648, section 4), which `Base64.decode` reads back. -/

/-- The value of a base64 digit, in RFC 4648's alphabet: `A`–`Z`, `a`–`z`, `0`–`9`, `+` and `/`. -/
@[expose]
def Base64.digit (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else
    if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
    else
      if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat + 52)
      else if c = '+' then some 62 else if c = '/' then some 63 else none

/-- The bytes padded base64 text encodes (RFC 4648, section 4): three bytes for each four digits,
and two or one for a last group padded with one or two `=`; none for any other text. -/
@[expose]
def Base64.decode : List Char → Option (List UInt8)
  | [] => some []
  | [a, b, '=', '='] => do
    let w ← digit a
    let x ← digit b
    pure [UInt8.ofNat (w * 4 + x / 16)]
  | [a, b, c, '='] => do
    let w ← digit a
    let x ← digit b
    let y ← digit c
    pure [UInt8.ofNat (w * 4 + x / 16), UInt8.ofNat (x % 16 * 16 + y / 4)]
  | a :: b :: c :: d :: rest => do
    let w ← digit a
    let x ← digit b
    let y ← digit c
    let z ← digit d
    let tail ← decode rest
    pure
        (UInt8.ofNat (w * 4 + x / 16) ::
          UInt8.ofNat (x % 16 * 16 + y / 4) :: UInt8.ofNat (y % 4 * 64 + z) :: tail)
  | _ => none

/-- The base64 digit of a value below 64 (RFC 4648, section 4). -/
@[expose]
def Base64.char (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n)
  else
    if n < 52 then Char.ofNat (71 + n)
    else if n < 62 then Char.ofNat (n - 4) else if n = 62 then '+' else '/'

/-- `out` and the padded base64 of `bytes`. -/
@[expose]
def Base64.encodeTo (out : String) : List UInt8 → String
  | a :: b :: c :: rest =>
    Base64.encodeTo
      ((((out.push (Base64.char (a.toNat / 4))).push
                (Base64.char (a.toNat % 4 * 16 + b.toNat / 16))).push
            (Base64.char (b.toNat % 16 * 4 + c.toNat / 64))).push
        (Base64.char (c.toNat % 64)))
      rest
  | [a, b] =>
    (((out.push (Base64.char (a.toNat / 4))).push
              (Base64.char (a.toNat % 4 * 16 + b.toNat / 16))).push
          (Base64.char (b.toNat % 16 * 4))).push
      '='
  | [a] =>
    (((out.push (Base64.char (a.toNat / 4))).push (Base64.char (a.toNat % 4 * 16))).push '=').push
      '='
  | [] => out

/-- The padded base64 of `bytes` (RFC 4648, section 4), which `Base64.decode` reads back. -/
@[expose]
def Base64.encode (bytes : List UInt8) : String := Base64.encodeTo "" bytes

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
does with no command, a table of its screen as serve-table 1's frames (`Table.Frame`). -/
@[expose]
def methods : List (String × Commands.Op × String × Shape) :=
  [("sessions/list", .list, "ls", .ask), ("sessions/subscribe", .list, "ls", .table),
    ("session/screen", .attach, "attach", .table), ("session/history", .attach, "attach", .log),
    ("session/attach", .attach, "attach", .log), ("session/table", .attach, "attach", .table),
    ("session/start", .start, "start", .ask), ("session/resume", .resume, "resume", .ask),
    ("session/send", .send, "send", .ask), ("session/detach", .detach, "detach", .ask),
    ("session/kill", .kill, "kill", .ask), ("session/rename", .rename, "rename", .ask),
    ("session/capture", .capture, "capture", .ask), ("session/resize", .resize, "resize", .ask),
    ("session/wait", .wait, "wait", .ask), ("session/upgrade", .upgrade, "upgrade", .ask)]

/-! ## JSON

Every value `serve` writes or reads is ExactJSON's (`Value`): it reads any JSON text, nested at
most `Listing.depth` deep (`Value.read`), and writes the canonical text (`Value.render`). A
method's params, a result, a session's record and each update are typed values, whose JSON is the
object of their members by increasing key, each of its type, an optional member left out when
absent, as ExactJSON's derived codecs write them; this section states each such object. -/

/-- The member `key` of an object, the first under it, and none of any other value. -/
@[expose]
def member? (key : String) : Value → Option Value
  | .table members => members.toList.lookup key
  | _ => none

/-- Strings as a JSON array. -/
@[expose]
def strings (texts : List String) : Value := .array (texts.map Value.string).toArray

/-- A member `key` that is present with this value, and none when it is absent: an optional member
as JSON writes it. -/
@[expose]
def optional {α : Type} (key : String) (json : α → Value) (o : Option α) : List (String × Value) :=
  (o.map fun a => (key, json a)).toList

/-- The protocol version `serve` speaks, which `linger --version` names as `serve`'s
(`Commands.versionLine`). -/
@[expose]
def protocolVersion : String := "1"

/-- The protocol versions `serve` speaks: its one, `protocolVersion`. -/
@[expose]
def versions : List String := [protocolVersion]

/-- A request's id, as JSON-RPC 2.0 has it (`RPC.RequestId`): a string, a number, an integer or a
decimal of the value the request gave, however it spelled it, or null. A subscription is named by
the id of the request that opened it. -/
abbrev Id : Type := ExactJSON.RPC.RequestId

/-! ## A method's params

Each method `serve` answers is one constructor of `Method`, named by the method, whose named
arguments are its params, so that ExactJSON's codec of `Method` reads a call, `{method: params}`,
as JSON-RPC's `call` reads it: the members of a method's params by name, each of its type, an
optional one left out when absent, and no other member seen. Each method `methods` lists is a
command's request (`Call`), with its own typed params, which the method's are. -/

/-- The params of a method that takes none: `{}`. -/
structure NoParams where
  deriving DecidableEq, Repr

/-- The params of a method that names a session: its name. -/
structure Named where
  /-- The session's name. -/
  name : String
  deriving DecidableEq, Repr

/-- `sessions/list`'s params: the names it lists, every session when none. -/
structure Listed where
  /-- The names, in order. -/
  names? : Option (List String)
  deriving DecidableEq, Repr

/-- `session/attach`'s params: the session, the command a new session under the name runs, the
shell when none, and whether the attach is read-only. -/
structure Attaching where
  /-- The command's words. -/
  command? : Option (List String)
  /-- The session's name. -/
  name : String
  /-- Whether the attach is read-only. -/
  readOnly? : Option Bool
  deriving DecidableEq, Repr

/-- `session/table`'s params: the session, and whether the table's attach is read-only. -/
structure Tabling where
  /-- The session's name. -/
  name : String
  /-- Whether the attach is read-only. -/
  readOnly? : Option Bool
  deriving DecidableEq, Repr

/-- `session/start`'s params: the session's name, its program and the program's arguments. -/
structure Starting where
  /-- The program's arguments. -/
  args? : Option (List String)
  /-- The session's name. -/
  name : String
  /-- The program. -/
  program : String
  deriving DecidableEq, Repr

/-- `session/send`'s params: the bytes in base64, and the session. -/
structure Sending where
  /-- The bytes, in base64. -/
  data : String
  /-- The session's name. -/
  name : String
  deriving DecidableEq, Repr

/-- `session/rename`'s params: the session's name, and its new one. -/
structure Renaming where
  /-- The session's name. -/
  name : String
  /-- Its new name. -/
  new : String
  deriving DecidableEq, Repr

/-- `session/capture`'s params: whether with the history, and the session. -/
structure Capturing where
  /-- Whether the capture holds the history. -/
  history? : Option Bool
  /-- The session's name. -/
  name : String
  deriving DecidableEq, Repr

/-- `session/resize`'s params of a session by name: its columns, its name and its rows. -/
structure Resizing where
  /-- The columns. -/
  cols : Nat
  /-- The session's name. -/
  name : String
  /-- The rows. -/
  rows : Nat
  deriving DecidableEq, Repr

/-- The params that name a subscription: `sessions/unsubscribe`'s, and `session/detach`'s of an
attach. -/
structure Subscription where
  /-- The id of the request that opened the subscription. -/
  subscription : Id
  deriving DecidableEq, Repr

/-- `session/input`'s params: the keys in base64, and the attach they go to. -/
structure Keys where
  /-- The keys, in base64. -/
  data : String
  /-- The attach, by the id of the request that opened it. -/
  subscription : Id
  deriving DecidableEq, Repr

/-- `session/resize`'s params of an attach: its terminal's columns and rows, and the attach. -/
structure Sized where
  /-- The columns. -/
  cols : Nat
  /-- The rows. -/
  rows : Nat
  /-- The attach, by the id of the request that opened it. -/
  subscription : Id
  deriving DecidableEq, Repr

/-- Who a client is: its name, and its version when it gives one. -/
structure Info where
  /-- The name. -/
  name : String
  /-- The version. -/
  version? : Option String
  deriving DecidableEq, Repr

/-- `initialize`'s params: what the client can do, none of which `serve` reads, who it is, whose
name a session it starts records as its starter, and the protocol version it speaks. -/
structure Initialize where
  /-- What the client can do: `{}`. -/
  capabilities? : Option NoParams
  /-- Who the client is. -/
  clientInfo : Info
  /-- The protocol version the client speaks. -/
  protocolVersion : String
  deriving DecidableEq, Repr

/-- The most bytes a client's name takes in UTF-8. -/
@[expose]
def clientNameBytes : Nat := 255

/-- **A name a client of `serve` may give**: clean text, each of its characters one a terminal
prints (`Display.Printable`), so that a record shows it as the client gave it (`records_clean`),
of at most `clientNameBytes` bytes. -/
@[expose]
def ClientName (name : String) : Prop :=
  name.toUTF8.size ≤ clientNameBytes ∧ ∀ c ∈ name.toList, Display.Printable c

/-- Why `initialize` refuses a client's name that is no `ClientName`. -/
@[expose]
def unclean : String :=
  "the client's name must be clean text: no control character, and at most 255 bytes"

/-- `{}`. -/
@[expose]
def NoParams.json (_ : NoParams) : Value := .table #[]

/-- A name as params: `{"name"}`. -/
@[expose]
def Named.json (p : Named) : Value := .table #[("name", .string p.name)]

/-- `sessions/list`'s params as JSON. -/
@[expose]
def Listed.json (p : Listed) : Value := .table (optional "names" strings p.names?).toArray

/-- `session/attach`'s params as JSON. -/
@[expose]
def Attaching.json (p : Attaching) : Value :=
  .table
    (optional "command" strings p.command? ++ [("name", Value.string p.name)] ++
        optional "readOnly" Value.boolean p.readOnly?).toArray

/-- `session/table`'s params as JSON. -/
@[expose]
def Tabling.json (p : Tabling) : Value :=
  .table ([("name", Value.string p.name)] ++ optional "readOnly" Value.boolean p.readOnly?).toArray

/-- `session/start`'s params as JSON. -/
@[expose]
def Starting.json (p : Starting) : Value :=
  .table
    (optional "args" strings p.args? ++
        [("name", Value.string p.name), ("program", Value.string p.program)]).toArray

/-- `session/send`'s params as JSON. -/
@[expose]
def Sending.json (p : Sending) : Value :=
  .table #[("data", .string p.data), ("name", .string p.name)]

/-- `session/rename`'s params as JSON. -/
@[expose]
def Renaming.json (p : Renaming) : Value :=
  .table #[("name", .string p.name), ("new", .string p.new)]

/-- `session/capture`'s params as JSON. -/
@[expose]
def Capturing.json (p : Capturing) : Value :=
  .table (optional "history" Value.boolean p.history? ++ [("name", Value.string p.name)]).toArray

/-- `session/resize`'s params of a session by name as JSON. -/
@[expose]
def Resizing.json (p : Resizing) : Value :=
  .table #[("cols", .integer p.cols), ("name", .string p.name), ("rows", .integer p.rows)]

/-- The params that name a subscription as JSON. -/
@[expose]
def Subscription.json (p : Subscription) : Value := .table #[("subscription", p.subscription.value)]

/-- `session/input`'s params as JSON. -/
@[expose]
def Keys.json (p : Keys) : Value :=
  .table #[("data", .string p.data), ("subscription", p.subscription.value)]

/-- `session/resize`'s params of an attach as JSON. -/
@[expose]
def Sized.json (p : Sized) : Value :=
  .table
    #[("cols", .integer p.cols), ("rows", .integer p.rows), ("subscription", p.subscription.value)]

/-- Who a client is, as JSON. -/
@[expose]
def Info.json (p : Info) : Value :=
  .table ([("name", Value.string p.name)] ++ optional "version" Value.string p.version?).toArray

/-- `initialize`'s params as JSON. -/
@[expose]
def Initialize.json (p : Initialize) : Value :=
  .table
    (optional "capabilities" NoParams.json p.capabilities? ++
        [("clientInfo", p.clientInfo.json),
          ("protocolVersion", Value.string p.protocolVersion)]).toArray

/-- **The methods `serve` answers**, one constructor each, named by the method, whose named
arguments are its params: the handshake, `initialize` and the `initialized` notification, the
methods `methods` lists, `sessions/unsubscribe`, and the requests of an attach's conversation,
`session/input`, and `session/resize` and `session/detach` naming the attach by its subscription,
which with a name in its place are the command line's `resize` and `detach`. -/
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
  /-- `session/upgrade` of a session. -/
  | «session/upgrade» (name : String)
  deriving DecidableEq, Repr

/-- **A call as JSON**: the object of one member, its method, that holds its params, the object
of its named arguments by increasing key, an optional one left out when absent, as JSON-RPC's
`call` reads a method and its params. -/
@[expose]
def Method.json : Method → Value
  | .initialize capabilities? clientInfo protocolVersion =>
    .table #[("initialize", Initialize.json { capabilities?, clientInfo, protocolVersion })]
  | .initialized => .table #[("initialized", .table #[])]
  | .«sessions/list» names? => .table #[("sessions/list", Listed.json { names? })]
  | .«sessions/subscribe» => .table #[("sessions/subscribe", .table #[])]
  | .«sessions/unsubscribe» subscription =>
    .table #[("sessions/unsubscribe", Subscription.json { subscription })]
  | .«session/screen» name => .table #[("session/screen", Named.json { name })]
  | .«session/history» name => .table #[("session/history", Named.json { name })]
  | .«session/attach» command? name readOnly? =>
    .table #[("session/attach", Attaching.json { command?, name, readOnly? })]
  | .«session/table» name readOnly? => .table #[("session/table", Tabling.json { name, readOnly? })]
  | .«session/start» args? name program =>
    .table #[("session/start", Starting.json { args?, name, program })]
  | .«session/resume» name => .table #[("session/resume", Named.json { name })]
  | .«session/send» data name => .table #[("session/send", Sending.json { data, name })]
  | .«session/input» data subscription =>
    .table #[("session/input", Keys.json { data, subscription })]
  | .«session/detach» name? subscription? =>
    .table
      #[("session/detach",
          .table
            (optional "name" Value.string name? ++
                optional "subscription" ExactJSON.RPC.RequestId.value subscription?).toArray)]
  | .«session/kill» name => .table #[("session/kill", Named.json { name })]
  | .«session/rename» name new => .table #[("session/rename", Renaming.json { name, new })]
  | .«session/capture» history? name =>
    .table #[("session/capture", Capturing.json { history?, name })]
  | .«session/resize» cols name? rows subscription? =>
    .table
      #[("session/resize",
          .table
            ([("cols", Value.integer cols)] ++ optional "name" Value.string name? ++
                [("rows", Value.integer rows)] ++
                optional "subscription" ExactJSON.RPC.RequestId.value subscription?).toArray)]
  | .«session/wait» name => .table #[("session/wait", Named.json { name })]
  | .«session/upgrade» name => .table #[("session/upgrade", Named.json { name })]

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
  /-- `session/upgrade`. -/
  | upgrade (params : Named)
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
  | .upgrade _ => "session/upgrade"

/-- The words of a call's command line after its command's: its options from its params and its
target last, after `--` where the command reads one, so that a name that starts with `-` stays a
name. `session/send` is `send NAME -`, whose standard input is `input`'s, a watch is
`attach --read-only -- NAME` and an attach `attach -- NAME`, read-only on request, its command after
the name, and a table an attach with no command. -/
@[expose]
def Call.operands : Call → List String
  | .list p => ["--porcelain", "--"] ++ p.names?.getD []
  | .subscribe _ => ["--porcelain"]
  | .screen p | .history p => ["--read-only", "--", p.name]
  | .attach p =>
    (if p.readOnly?.getD false then ["--read-only"] else []) ++ ["--", p.name] ++ p.command?.getD []
  | .table p => (if p.readOnly?.getD false then ["--read-only"] else []) ++ ["--", p.name]
  | .start p => [p.name, p.program] ++ p.args?.getD []
  | .resume p | .detach p | .kill p | .wait p | .upgrade p => [p.name]
  | .send p => [p.name, "-"]
  | .rename p => [p.name, p.new]
  | .capture p => (if p.history?.getD false then ["--history"] else []) ++ ["--", p.name]
  | .resize p => [p.name, toString p.cols, toString p.rows]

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
  | .«session/upgrade» name => some (.upgrade { name })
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
  .table (record.toList.map fun (key, field) => (key, toValue field)).toArray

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
  .table
    #[("records", .array (c.records.map Record.json).toArray), ("removed", strings c.removed),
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
confirm: the id of its request, and whether it carries keys (`Wire.Msg.input`), which its daemon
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
grid its subscriber holds and the grid the latest look found, and either way with its decoder of
its connection's frames, and, open, its link. -/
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
  before the first frame, the grid the latest look found, the decoder of its connection's frames,
  and its link. -/
  |
  table (readOnly : Bool) (version : Nat) (told : Option Table.Grid) (latest : Table.Grid)
    (decoder : D) (link : Link)

/-- The most watches a connection holds at once: a watch past them is refused. -/
@[expose]
def maxWatches : Nat := 16

/-- **The host a target names**: what follows its first `@`, as `parseTarget` splits a target it
takes; none for a target with no `@`, the name of a session of this host. -/
@[expose]
def targetHost (target : String) : Option String :=
  if (target.splitOn "@").tail.isEmpty then none
  else some (String.intercalate "@" (target.splitOn "@").tail)

/-- The host of the session an attach or a table watches, when its target names one; none for any
other watch. -/
@[expose]
def Watch.host? {D : Type} : Watch D → Option String
  | .attaching _ host | .tabling _ host _ => host
  | .stream _ _ _ (.far far) | .table _ _ _ _ _ (.far far) => some far.host
  | _ => none

/-- The link of an attach or a table open; none for any other watch. -/
@[expose]
def Watch.link? {D : Type} : Watch D → Option Link
  | .stream _ _ _ link | .table _ _ _ _ _ link => some link
  | _ => none

/-- The bridge of an attach or a table open on a host's session; none for any other watch. -/
@[expose]
def Watch.far? {D : Type} : Watch D → Option Far
  | .stream _ _ _ (.far far) | .table _ _ _ _ _ (.far far) => some far
  | _ => none

/-- The controls an attach or a table open on this host's session has yet to have confirmed; none
for any other watch. -/
@[expose]
def Watch.near? {D : Type} : Watch D → Option Near
  | .stream _ _ _ (.near near) | .table _ _ _ _ _ (.near near) => some near
  | _ => none

/-- A watch whose link is `link` instead: an attach or a table open with that link, and any other
watch as it is. -/
@[expose]
def Watch.withLink {D : Type} (link : Link) : Watch D → Watch D
  | .stream readOnly decoder pending _ => .stream readOnly decoder pending link
  | .table readOnly version told latest decoder _ =>
    .table readOnly version told latest decoder link
  | w => w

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
  .table
    (optional "bg" Hue.json p.bg? ++ optional "blink" Value.boolean p.blink? ++
        optional "bold" Value.boolean p.bold? ++
        optional "dim" Value.boolean p.dim? ++
        optional "fg" Hue.json p.fg? ++
        optional "italic" Value.boolean p.italic? ++
        optional "reverse" Value.boolean p.reverse? ++
        optional "strike" Value.boolean p.strike? ++
        optional "underline" Value.boolean p.underline?).toArray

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
  .table
    #[("line", .integer r.line), ("spans", .array (r.spans.map spanJson).toArray),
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
  .table #[("spans", .array (r.spans.map spanJson).toArray), ("text", .string r.text)]

/-- A line that left a screen as JSON holds it. -/
@[expose]
def Line.scrolled (line : Line) : Scrolled :=
  { spans := line.spans.map Span.wire, text := line.textOf }

/-- The cursor as JSON: `{visible, x, y}`. -/
@[expose]
def Cursor.json (c : Cursor) : Value :=
  .table #[("visible", .boolean c.visible), ("x", .integer c.x), ("y", .integer c.y)]

/-- What a result shows beside its answer, each member only when it shows it: a screen's `cursor`,
`rows` and `title`, a capture's bytes in base64, `data`, how a session ended, `ending`, a listing's
`records`, the last lines a request said, `said`, and how many before them it dropped,
`saidDropped`, any other text, `text`, and the sessions an upgrade carried over, `upgraded`. -/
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
  /-- The sessions an upgrade carried over. -/
  upgraded? : Option (List String) := none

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
    optional "title" Value.string s.title? ++
    optional "upgraded" strings s.upgraded?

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
  .table
    ([("answer", Value.string r.answer), ("code", Value.integer r.code)] ++
        r.toShows.members).toArray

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
  .table
    (optional "closed" Result.json u.closed? ++ optional "cursor" Cursor.json u.cursor? ++
        [("removed", .array (u.removed.map fun (y : Nat) => .integer y).toArray),
          ("rows", .array (u.rows.map Numbered.json).toArray),
          ("subscription", u.subscription.value)] ++
        optional "title" Value.string u.title?).toArray

/-- **The params of `session/screen/changed`**: the subscription it updates, the id of the request
that opened it, the `rows` that changed, each under its number, the numbers of the lines that
went, `removed`, and the `cursor` and the `title` when they changed. -/
@[expose]
def Screen.update (id : Id) (u : Screen.Update) : Value :=
  ScreenChanged.json
    { cursor? := u.cursor, removed := u.removed, rows := u.lines.map fun (y, line) => line.row y,
      subscription := id, title? := u.title }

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
  .table
    (optional "closed" Result.json u.closed? ++
        [("dropped", .integer u.dropped), ("lines", .array (u.lines.map Scrolled.json).toArray),
          ("subscription", u.subscription.value)]).toArray

/-- **The params of `session/history/changed`**: the subscription it updates, the id of the request
that opened it, the `lines` that left the screen since the last update, oldest first, and how many
before them it `dropped`. -/
@[expose]
def Log.update (id : Id) (log : Log Line) : Value :=
  HistoryChanged.json
    { dropped := log.dropped, lines := log.tail.map Line.scrolled, subscription := id }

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
  .table
    (optional "closed" Result.json u.closed? ++
        [("data", .string u.data), ("subscription", u.subscription.value)]).toArray

/-! ## What `serve` reads and writes as JSON -/

/-- What `serve` reads and writes as JSON: how it reads a method's call, a line and a call's
request and input, the result it gives of what a request found and what it shows, and the records
it gives of a listing's rows, which `ls --porcelain` prints. linger's is `Linger.App.Serve.json`. -/
structure Json where
  /-- How `serve` reads a method's call (`Method.reader`). -/
  reader : FromValue Method
  /-- How `serve` reads a line's JSON text (`readLine`). -/
  readLine : ByteArray → Except ExactJSON.ReadError Value
  /-- How `serve` reads a call's request and its standard input, or why it refuses the call
  (`Call.request?`). -/
  request? : Call → Except String (Api.Request × List UInt8)
  /-- The result `serve` gives of what a request found and what it shows (`result`). -/
  result : Api.Found → Shows → Value
  /-- The records `serve` gives of a listing's rows, which `ls --porcelain` prints (`records`). -/
  records : List (List (String × String)) → List Record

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

/-- A request object, as JSON-RPC writes it: its id, `jsonrpc` `"2.0"`, its method and its params,
its members by increasing key. -/
@[expose]
def request (id : Id) (method : String) (params : Value) : Value :=
  .table
    #[("id", id.value), ("jsonrpc", .string "2.0"), ("method", .string method), ("params", params)]

/-- A notification `serve` sends: `jsonrpc` `"2.0"`, its method and its params, its members by
increasing key. -/
@[expose]
def notification (method : String) (params : Value) : Value :=
  .table #[("jsonrpc", .string "2.0"), ("method", .string method), ("params", params)]

/-- The error of a request before the handshake ends, -32002, the code LSP gives it. -/
@[expose]
def notInitialized : ExactJSON.RPC.Error := { code := -32002, message := "not initialized" }

/-- **The refusal of a control of a read-only attach or table**, -32001, a code JSON-RPC 2.0 leaves
to servers: `session/input` or `session/resize` naming one, and serve-table 1's `ui/input` or
`ui/resize` of a read-only `serve-table`. It types nothing and sizes nothing. -/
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
  size: the grid it renders there (`Table.render`). The first look answers the request that asked
  for the table. -/
  | tabled (id : Id) (grid : Table.Grid)
  /-- The writer wrote everything it took, and takes the update of the watch with this id. -/
  | flush (id : Id)
  /-- The watch with this id ended: its session ended, its connection was lost, or it never
  opened, as `found` says, with what it said, which answers the request that asked for it when it
  never opened. -/
  | unwatched (id : Id) (found : Api.Found) (said : Log String)
  /-- The bytes one read took from the connection of the attach with this id: what its daemon
  sent, as an attach client reads them. -/
  | read (id : Id) (bytes : List UInt8)
  /-- The connection the attach or the table with this id converses over ended, or it never had
  one, a saved screen shown instead, so nothing reaches its session any more; a table's carries
  the last grid its session's program left (`Table.render`), when there is one. -/
  | parted (id : Id) (last : Option Table.Grid)
  /-- The host of the attach or the table with this id answered the oldest of the requests its
  controls became that it had yet to answer, as the host gave it: its result, or its error. -/
  | replied (id : Id) (answer : Except ExactJSON.RPC.Error Value)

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

/-- **The states a connection holds**: `p` holds of every state it reaches from its first state
`init` (`reach`), whatever it hears, given its transition `step`. `serve` starts in `init` and steps
each event it hears in turn, so every state it holds is one of these. -/
@[expose, reducible]
def Reached {σ : Type} (init : σ) (step : σ → Event → σ × List Effect) (p : σ → Prop) : Prop :=
  ∀ evs, p (reach init step evs)

/-- **`serve`'s connection, a machine**: its states, its first state, how a state reads as where its
handshake stands, the subscription open, the records its subscriber was last told, the latest a
listing found, the watches it holds and the name its client gave, and its transition. linger's is
`Linger.App.Serve.impl`. An attach decodes its connection's frames with the codec `W`. -/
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
  /-- The name the client gave in `initialize`, as which the connection performs each request
  (`State.client`). -/
  client : State → String
  /-- How a connection steps on an event (`step`). -/
  step : State → Event → State × List Effect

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
  .table #[("methods", strings a.methods), ("notifications", strings a.notifications)]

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
  .table #[("build", .integer p.build), ("name", .string p.name), ("version", .string p.version)]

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
  .table
    #[("capabilities", w.capabilities.json), ("protocolVersion", .string w.protocolVersion),
      ("serverInfo", w.serverInfo.json)]

/-- What `initialize`'s result says: the protocol version chosen, the server, `linger` at its
version and its build, and its capabilities, the methods it answers and the notifications it may
send. -/
@[expose]
def Welcome.of (version linger : String) (build : Nat) : Welcome :=
  { capabilities :=
      { methods := "initialize" :: methods.map (·.1) ++ ["sessions/unsubscribe", "session/input"]
        notifications :=
          ["sessions/changed", "session/screen/changed", "session/history/changed",
            "session/output", "session/table/changed"] }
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
kind; it relays or forwards messages only to an attach or a table open and writable, so that a
read-only one types nothing; the sessions table opens only by its
`sessions/subscribe`, a request of its own, which opens it in a ready connection, and a watch only
by its request of its own; and `sessions/unsubscribe` closes the subscription it names. -/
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
              reader.fromValue? (.table #[("initialize", params)]) =
                .ok (.initialize capabilities clientInfo version)) ∧
    (∀ v id method params,
      ev = .received (.ok v) →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        ∃ e ∈ (step s ev).2, e.Answers id) ∧
    (∀ e ∈ (step s ev).2,
      ∀ method params,
        e = .notify method params →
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
                  ∃ readOnly version told latest decoder link,
                    watching s id = some (.table readOnly version told latest decoder link))) ∧
    (∀ e ∈ (step s ev).2,
      ∀ id asker messages,
        (e = .relay id asker messages ∨ e = .forward id asker messages) →
          (∃ decoder pending link, watching s id = some (.stream false decoder pending link)) ∨
            ∃ version told latest decoder link,
              watching s id = some (.table false version told latest decoder link)) ∧
    (∀ id,
      subscription (step s ev).1 = some id →
        subscription s = some id ∨
          ∃ v params version,
            phase s = .ready version ∧
              ev = .received (.ok v) ∧
              ExactJSON.RPC.request? v = some (some id, "sessions/subscribe", params)) ∧
    (∀ id version,
      phase s = .ready version →
        ev = .received (.ok (request id "sessions/subscribe" (.table #[]))) →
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

/-- **`serve` speaks JSON-RPC 2.0**, given what it reads and writes as JSON, `J`, whose `reader`
reads a method's call, whose `readLine` reads a line and whose `result` gives its results, JSON's
reader of any spelling, nested at most a depth deep, its connection, `M` (`Machine`), its first
state, how its states read as a phase, a subscription and watches, and its transition, linger's
version and the command line `C`, whose build is this binary's: it reads methods lawfully
(`ExactJSON.LawfulValue`); it reads a line's JSON text in any spelling, nested at most
`Listing.depth` deep; and at every state it holds (`Reached`), a line that holds no call it reads
gets the response JSON-RPC gives it (`respondIn`) and changes nothing; a line that opens no
subscription and relays no control to await its daemon's confirmation, nor forwards one to a host,
gets, once the requests it performs answered, one
at a time in any order, the response JSON-RPC gives it with an answer for each of its calls, the
results of those requests among them, in order; it negotiates before it acts and notifies only
subscriptions open (`Negotiated`); before its handshake, `initialize`, a request of its own
with a version it speaks and a clean client name, gets the welcome that names that version,
linger's version and this build; once it negotiated a version, `initialized`, a notification of its
own that its reader reads, makes it ready in that version; and once it is ready, the reply of a
request performed for a subscription answers the request that opened it, with its results
(`J.result`), and nothing else. -/
@[expose, reducible]
def IsJsonRpc {W : Session.Wire.Codec} (J : Json)
    (valueRead : Nat → ByteArray → Except ExactJSON.ReadError Value) (M : Machine W)
    (versionNumber : String) (C : Cli) : Prop :=
  @ExactJSON.LawfulValue Method ⟨Method.json⟩ J.reader ∧
    J.readLine = valueRead Linger.Display.Listing.depth ∧
    Reached M.init M.step
      (fun s =>
        ∀ read,
          Calls J.reader read = [] →
            M.step s (.received read) =
              (s, (respondIn J.reader read []).toList.map Effect.respond)) ∧
    Reached M.init M.step
      (fun s =>
        ∀ read (results : Nat → Api.Found × Shows) (order : List Nat),
          (∀ id method request input client,
              Effect.perform (.stream id) method request input client ∉
                (M.step s (.received read)).2) →
            (∀ key asker messages,
              Effect.relay key (some asker) messages ∉ (M.step s (.received read)).2 ∧
                Effect.forward key (some asker) messages ∉ (M.step s (.received read)).2) →
            order.Perm (tickets (M.step s (.received read)).2) →
            ∃ answers : List (Except ExactJSON.RPC.Error Value),
              answers.length = (Calls J.reader read).length ∧
                ((tickets (M.step s (.received read)).2).map fun ticket =>
                      (.ok (J.result (results ticket).1 (results ticket).2) :
                        Except ExactJSON.RPC.Error Value)).Sublist
                  answers ∧
                Responses M.step s read results order = (respondIn J.reader read answers).toList) ∧
    Reached M.init M.step
      (fun s => ∀ ev, Negotiated J.reader M.init M.phase M.subscription M.watching M.step s ev) ∧
    Reached M.init M.step
      (fun s =>
        ∀ id (asked : Initialize),
          M.phase s = .fresh →
            asked.protocolVersion ∈ versions →
            ClientName asked.clientInfo.name →
            (M.step s (.received (.ok (request id "initialize" asked.json)))).2 =
              [.respond
                  (ExactJSON.RPC.response id
                    (.ok (welcome asked.protocolVersion versionNumber C.build)))]) ∧
    Reached M.init M.step
      (fun s =>
        ∀ (version : String) (v : Value) (params : Value),
          M.phase s = .negotiated version →
            ExactJSON.RPC.request? v = some (none, "initialized", params) →
            J.reader.fromValue? (.table #[("initialized", params)]) = .ok .initialized →
            M.phase (M.step s (.received (.ok v))).1 = .ready version) ∧
    Reached M.init M.step
      (fun s =>
        ∀ (version : String) (id : Id) (found : Api.Found) (shows : Shows),
          M.phase s = .ready version →
            (M.step s (.answered (.stream id) found shows)).2 = [.answer id (J.result found shows)])

/-- **A screen's table is exact**, of the connection whose states read as `watching`, whose
transition is `step`, whose results are `result` and whose updates are `changes`, at `s` for the
watch `id`: a screen's first look answers its request with the whole screen, which its subscriber
then holds; a later look sends nothing and replaces the latest screen, keeping what the subscriber
was told; a free writer sends exactly the changes, when the latest screen differs from what the
subscriber was told, and has then told it; and the changes from `told` to `latest` are exact
(`Screen.Exact`). -/
@[expose]
def ScreenTable {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (result : Api.Found → Shows → Value)
    (changes : Screen → Screen → Screen.Update) (s : σ) (id : Id) (told latest screen : Screen)
    (left : Log Line) : Prop :=
  (watching s id = some (.asked false) →
      (step s (.watched id screen left)).2 = [.answer id (result .done screen.shows)] ∧
        watching (step s (.watched id screen left)).1 id = some (.screen screen screen)) ∧
    (watching s id = some (.screen told latest) →
      (step s (.watched id screen left)).2 = [] ∧
        watching (step s (.watched id screen left)).1 id = some (.screen told screen) ∧
        (step s (.flush id)).2 =
          (if told = latest then []
          else [.notify "session/screen/changed" (Screen.update id (changes told latest))]) ∧
        watching (step s (.flush id)).1 id = some (.screen latest latest)) ∧
    Screen.Exact told latest (changes told latest)

/-- **A history's log counts what it drops**, of the connection whose states read as `watching`,
whose transition is `step` and whose results are `result`, at `s` for the watch `id`: a history's
first look answers its request, and it and each later look, which sends nothing, leave a log whose
reading masks what the log read before, then what the look's log of the lines that left reads
(`Log.Masks`), so every line dropped on the way is a counted gap; and a free writer sends the log
when it holds a line or a drop, and then holds none. -/
@[expose]
def HistoryLog {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (result : Api.Found → Shows → Value) (s : σ) (id : Id)
    (pending : Log Line) (screen : Screen) (left : Log Line) : Prop :=
  (watching s id = some (.asked true) →
      (step s (.watched id screen left)).2 = [.answer id (result .done {})] ∧
        ∃ kept,
          watching (step s (.watched id screen left)).1 id = some (.history kept) ∧
            Log.Masks kept.reads left.reads) ∧
    (watching s id = some (.history pending) →
      (step s (.watched id screen left)).2 = [] ∧
        (∃ kept,
          watching (step s (.watched id screen left)).1 id = some (.history kept) ∧
            Log.Masks kept.reads (pending.reads ++ left.reads)) ∧
        (step s (.flush id)).2 =
          (if pending.tail = [] ∧ pending.dropped = 0 then []
          else [.notify "session/history/changed" (Log.update id pending)]) ∧
        watching (step s (.flush id)).1 id = some (.history {}))

/-! ## A session's screen as serve-table 1's frames

A client that draws grids follows a session's screen as serve-table 1's table: `session/table`
attaches to it as `attach` does with no command, writable unless asked to be read-only, and each
update of the table, `session/table/changed`, is a frame, its params serve-table 1's with the
subscription it updates, by the id of the request that opened it, and, on its last, `closed`, how
the table ended. The k-th frame carries k. A reader that does not read gets the latest frame when it
reads, never a backlog: the writer sends a frame only when it is free. `session/input` and
`session/resize` naming a writable table by its subscription carry its keys and its size to the
session's daemon, as an attach client's terminal does; a read-only table, as a read-only attach,
refuses them (`readOnlyRefused`). -/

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

/-- A frame's members before `subscription`, by increasing key: the cursor, `[Y, X, SHOWN]`, the
rows it carries and its size, `[ROWS, COLS]`. -/
@[expose]
def Frame.head (f : Frame) : List (String × Value) :=
  [("cursor", .array #[.integer f.cursor.y, .integer f.cursor.x, .boolean f.cursor.visible]),
    ("rows", .array (f.changed.map rowJson).toArray),
    ("size", .array #[.integer f.rows, .integer f.cols])]

/-- A frame's members after `subscription`: the title, its scalars, and the frame's number. -/
@[expose]
def Frame.tail (f : Frame) : List (String × Value) :=
  [("title", .array (f.title.toList.map fun ch => Value.integer ch.toNat).toArray),
    ("version", .integer f.version)]

/-- **A frame as JSON**: serve-table 1's `screen/changed` params, by increasing key. -/
@[expose]
def Frame.json (f : Frame) : Value := .table (f.head ++ f.tail).toArray

/-- **The params of `session/table/changed`**: the frame's members, the subscription it updates, by
the id of the request that opened it, and, on its last update, how the table ended. -/
@[expose]
def update (id : Id) (f : Frame) (closed : Option Result) : Value :=
  .table
    (optional "closed" Result.json closed ++ f.head ++ [("subscription", id.value)] ++
        f.tail).toArray

end Table

/-- **A table follows its screen exactly, in numbered frames**, of the connection whose states read
as `watching`, whose transition is `step`, whose results are `result` and whose frames are
`changes`, where `answerOf` gives the answer of what a table found and `code` an answer's code,
and `feed` decodes what a daemon sends from `start`, `failed` once the framing broke, at `s`, for
every table `id`, read-only or not: a table asked for holds a decoder that read nothing, which each
read of its connection feeds; a table's first look answers its request, and its subscriber holds no
grid yet; a later look sends nothing and replaces the latest grid, keeping what the subscriber
holds; a free writer sends, when the latest grid is not what the subscriber holds, the next frame,
numbered one past the last, after which the subscriber holds the latest grid; a read of an open
table's connection answers its controls as its link says (`Link.heard`), or, once the framing
broke, answers every control its link awaits that it was not confirmed or answered
(`Link.settle`), its link awaiting nothing more; when its connection to the session ends, its
parting, the table is read-only from then on, and the last grid the session's program left, when
the parting carries it, is its latest look, which answers the request of one not yet opened, so
that its end is a frame of that grid, and every control its link awaits is answered so; a table
opens with a link that awaits nothing, to the host its target names, if any; when the table ends,
one not yet opened answers its request with what it found, and an open one answers every control
its link awaits so, then sends the next frame as its last update, whose `closed` gives the answer
and the code of what it found, and the connection holds it no more; and the frame
`changes` gives is numbered as asked and exact from what the subscriber holds to the latest grid
(`Table.Exact`), each grid with as many rows as it says, so that a subscriber that applies every
frame it was sent by serve-table 1's rule (`Table.Grid.apply`), from no grid, holds the latest grid
sent. -/
@[expose]
def TableFollows {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (result : Api.Found → Shows → Value)
    (answerOf : Api.Found → Os.Answer) (code : Os.Answer → UInt32)
    (changes : Nat → Option Table.Grid → Table.Grid → Table.Frame)
    (feed : D → List UInt8 → D × List Session.Wire.Msg) (start : D) (failed : D → Bool) (s : σ) :
    Prop :=
  ∀ (id : Id) (readOnly : Bool) (version : Nat) (told : Option Table.Grid)
    (latest grid : Table.Grid) (found : Api.Found) (said : Log String) (host : Option String)
    (dec : D) (link : Link) (bytes : List UInt8) (tabling : Tabling),
    (∀ w,
        watching s id = none →
          watching (step s (.received (.ok (request id "session/table" tabling.json)))).1 id =
            some w →
          ∃ readOnly host, w = .tabling readOnly host start) ∧
      (watching s id = some (.tabling readOnly host dec) →
        (step s (.tabled id grid)).2 = [.answer id (result .done {})] ∧
          watching (step s (.tabled id grid)).1 id =
            some (.table readOnly 0 none grid dec (Link.fresh host)) ∧
          (step s (.read id bytes)).2 = [] ∧
          watching (step s (.read id bytes)).1 id =
            some (.tabling readOnly host (feed dec bytes).1) ∧
          (step s (.parted id (some grid))).2 = [.answer id (result .done {})] ∧
          watching (step s (.parted id (some grid))).1 id =
            some (.table true 0 none grid dec (Link.fresh host)) ∧
          (step s (.parted id none)).2 = [] ∧
          watching (step s (.parted id none)).1 id = some (.tabling true host dec) ∧
          (∃ shows, (step s (.unwatched id found said)).2 = [.answer id (result found shows)]) ∧
          watching (step s (.unwatched id found said)).1 id = none) ∧
      (watching s id = some (.table readOnly version told latest dec link) →
        (step s (.tabled id grid)).2 = [] ∧
          watching (step s (.tabled id grid)).1 id =
            some (.table readOnly version told grid dec link) ∧
          (if failed (feed dec bytes).1 then
            (step s (.read id bytes)).2 = link.settle ∧
              watching (step s (.read id bytes)).1 id =
                some (.table readOnly version told latest (feed dec bytes).1 link.drained)
          else
            (step s (.read id bytes)).2 = (link.heard (result .done {}) id (feed dec bytes).2).2 ∧
              watching (step s (.read id bytes)).1 id =
                some
                  (.table readOnly version told latest (feed dec bytes).1
                    (link.heard (result .done {}) id (feed dec bytes).2).1)) ∧
          (step s (.parted id (some grid))).2 = link.settle ∧
          watching (step s (.parted id (some grid))).1 id =
            some (.table true version told grid dec link.drained) ∧
          (step s (.parted id none)).2 = link.settle ∧
          watching (step s (.parted id none)).1 id =
            some (.table true version told latest dec link.drained) ∧
          (step s (.flush id)).2 =
            (if told = some latest then []
            else
              [.notify "session/table/changed"
                  (Table.update id (changes (version + 1) told latest) none)]) ∧
          watching (step s (.flush id)).1 id =
            (if told = some latest then some (.table readOnly version told latest dec link)
            else some (.table readOnly (version + 1) (some latest) latest dec link)) ∧
          (∃ closed : Result,
            (step s (.unwatched id found said)).2 =
                link.settle ++
                  [.notify "session/table/changed"
                      (Table.update id (changes (version + 1) told latest) (some closed))] ∧
              closed.answer = answerName (answerOf found) ∧
              closed.code = (code (answerOf found)).toNat) ∧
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

/-- A size `session/resize` takes, one the emulator keeps as it is: from 1 to 1000 columns and
rows, as serve-table 1 bounds a screen's. -/
@[expose]
def Sizable (cols rows : Nat) : Prop := 1 ≤ cols ∧ cols ≤ 1000 ∧ 1 ≤ rows ∧ rows ≤ 1000

/-- Whether a watch converses with its session's daemon, an attach's stream or a table once its
request is answered, and then whether it is read-only; none for any other watch, one not answered
yet included. -/
@[expose]
def Watch.converses {D : Type} : Watch D → Option Bool
  | .stream readOnly _ _ _ => some readOnly
  | .table readOnly _ _ _ _ _ => some readOnly
  | _ => none

/-- What follows a control's frames on its connection: an `info`, whose answer confirms them, when
none is in flight, and else nothing, the next covering them (`Link.heard`). -/
@[expose]
def Near.fence (near : Near) : List Session.Wire.Msg := if near.fenced = [] then [.info] else []

/-- Whether a control's messages carry keys: an input frame among them (`Wire.Msg.input`). -/
@[expose]
def Near.keyed (messages : List Session.Wire.Msg) : Bool :=
  messages.any fun
    | .input _ => true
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
awaits its daemon's answer, as one of keys exactly when an input frame is among its messages
(`Near.took`, `Near.keyed`, `Link.heard`): one of no keys, a size, is answered `done` once its
daemon stepped it, and one of keys once its daemon stepped it and told no key dropped since its last
answer, and else that it dropped keys past what its program's terminal holds (`queue_exact`), its
own or those of the other controls of keys the answer answers (`Near.answer`); at the cap it is
refused (`nearFull`), handing its connection nothing. -/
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
once the connection it converses over parted, it converses read-only, so nothing is answered `done`
that cannot reach its session, and every control its link awaits is answered that its daemon did not
confirm it or that its host gave no answer (`Link.settle`), its link awaiting nothing more;
`session/detach` (`detaching`) of an attach or a table open ends it, every control its link awaits
answered so, then the detach `done`, and of one asked for and not answered yet ends it too, its
request answered `done`, then the detach, so that the connection holds no watch under its key; an
answer of a host for a watch with no bridge writes nothing; and `session/table` or `session/attach`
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

/-! ## A session's terminal as bytes

A client that is a terminal follows a session as an attach client does: `session/attach` attaches
to it writable, as `attach` does, and each update of its stream, `session/output`, carries in base64
bytes its daemon sent the attach, its repaint, then its output as it comes, in order, every one,
with nothing else. `session/input`, `session/resize` and `session/detach`, each naming the attach
by its subscription, carry its keys, its terminal's size and its leaving to the daemon, as an
attach client's terminal does. A reader that does not read is cut off as an attach client is:
`serve` reads the attach's connection no further while what waits for its subscriber passes a
bound, so the daemon, which owes a client no more than its cap, cuts the connection, and the
stream's last update says so. -/

/-- **An update of an attach's stream carries `bytes`**: its params name the subscription `id`, and
their `data` is text that decodes as base64 (`Base64.decode`) to exactly those bytes. -/
@[expose]
def Carries (id : Id) (bytes : List UInt8) (params : Value) : Prop :=
  member? "subscription" params = some id.value ∧
    ∃ text, member? "data" params = some (.string text) ∧ Base64.decode text.toList = some bytes

/-- **What one read of an attach's connection does**, for the attach `id`, read-only or not, whose
connection's frames `dec` has read so far, whose subscriber `pending` waits for and whose link is
`link`, when it took `bytes`, of which `feed` decodes messages as an attach client decodes them,
`done` the result of `done`: when the framing breaks (`failed`), where an attach client writes
nothing of the read and loses its connection, it answers every control its link awaits that its
daemon did not confirm it or that its host gave no answer (`Link.settle`), then sends one last
update, which carries what waited and `closed`, and holds the attach no more; otherwise it answers
the controls the messages confirm, as its link says (`Link.heard`), and, when one of them ends the
attach (`Wire.Msg.ends`), every other so, then sends one last update, which carries what waited and
the bytes an attach client writes of the messages (`Wire.shown`), and `closed`, and holds the
attach no more, and else holds it open, read-only as it was, its decoder past them, those bytes
waiting after what waited, and its link as they leave it. -/
@[expose]
def Streamed {D : Type} (readOnly : Bool) (link : Link)
    (feed : D → List UInt8 → D × List Session.Wire.Msg) (failed : D → Bool) (done : Value) (id : Id)
    (dec : D) (pending bytes : List UInt8) (sent : List Effect) (after : Option (Watch D)) : Prop :=
  if failed (feed dec bytes).1 then
    after = none ∧
      ∃ params,
        sent = link.settle ++ [.notify "session/output" params] ∧
          Carries id pending params ∧ (member? "closed" params).isSome
  else
    if (feed dec bytes).2.any Session.Wire.Msg.ends then
      after = none ∧
        ∃ params,
          sent =
              (link.heard done id (feed dec bytes).2).2 ++
                (link.heard done id (feed dec bytes).2).1.settle ++
                [.notify "session/output" params] ∧
            Carries id (pending ++ Session.Wire.shown (feed dec bytes).2) params ∧
            (member? "closed" params).isSome
    else
      sent = (link.heard done id (feed dec bytes).2).2 ∧
        after =
          some
            (.stream readOnly (feed dec bytes).1 (pending ++ Session.Wire.shown (feed dec bytes).2)
              (link.heard done id (feed dec bytes).2).1)

/-- **An attach's stream is exact, for every session an attach reaches**, of the connection whose
states read as `watching`, whose transition is `step` and whose results are `result`, at `s` for
the attach `id`, where `feed` decodes what a daemon sends as an attach client decodes it, `paint`
frames a screen an attach shows, `answerOf` gives the answer of what an attach found and `code` an
answer's code. A live session's reads are its daemon's, a saved one's those of the daemon that
resumes it, as `attach` resumes it (`Recovery.visit`), and a remote one's the frames its host's
stream is relayed as (`Remote.Relays`); an ended one shows its final screen as one read, and then
ends, having found how its program ended. The first read of the attach's connection answers its
request, and every read is `Streamed`, so its subscriber gets the bytes an attach client writes of
what the daemon sent, the repaint and the output after it, in order, every one and nothing else,
and its controls the answers their daemon's confirmations give; an attach opens with a link that
awaits nothing, to the host its target names, if any; a shown screen's read answers
the request and leaves exactly the screen's bytes waiting; a free writer sends what waits, as one
update without `closed`, when anything waits, and then nothing waits; and when the attach ends,
having found `found`, one not yet opened answers its request with what it found, and an open one
answers every control its link awaits that its daemon did not confirm it or that its host gave no
answer (`Link.settle`), then sends one last update, which carries what waits and `closed`, whose
answer and code are those of what it found, and the connection holds it no more. An attach's
decoder starts as `start`, and `failed` says that its connection's framing broke. -/
@[expose]
def AttachStream {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (result : Api.Found → Shows → Value)
    (answerOf : Api.Found → Os.Answer) (code : Os.Answer → UInt32) (paint : List UInt8 → List UInt8)
    (feed : D → List UInt8 → D × List Session.Wire.Msg) (start : D) (failed : D → Bool) (s : σ)
    (id : Id) (dec : D) (pending bytes screen : List UInt8) (found : Api.Found)
    (said : Log String) : Prop :=
  ∀ readOnly host link,
    (watching s id = some (.attaching readOnly host) →
        (∃ rest,
            (step s (.read id bytes)).2 = .answer id (result .done {}) :: rest ∧
              Streamed readOnly (Link.fresh host) feed failed (result .done {}) id start [] bytes
                rest (watching (step s (.read id bytes)).1 id)) ∧
          (step s (.read id (paint screen))).2 = [.answer id (result .done {})] ∧
          watching (step s (.read id (paint screen))).1 id =
            some (.stream readOnly start screen (Link.fresh host)) ∧
          (∃ shows, (step s (.unwatched id found said)).2 = [.answer id (result found shows)]) ∧
          watching (step s (.unwatched id found said)).1 id = none) ∧
      (watching s id = some (.stream readOnly dec pending link) →
        Streamed readOnly link feed failed (result .done {}) id dec pending bytes
            (step s (.read id bytes)).2 (watching (step s (.read id bytes)).1 id) ∧
          (pending = [] → (step s (.flush id)).2 = []) ∧
          (pending ≠ [] →
            ∃ params,
              (step s (.flush id)).2 = [.notify "session/output" params] ∧
                Carries id pending params ∧ member? "closed" params = none) ∧
          watching (step s (.flush id)).1 id = some (.stream readOnly dec [] link) ∧
          (∃ (params : Value) (closed : Result),
            (step s (.unwatched id found said)).2 =
                link.settle ++ [.notify "session/output" params] ∧
              Carries id pending params ∧
              member? "closed" params = some closed.json ∧
              closed.answer = answerName (answerOf found) ∧
              closed.code = (code (answerOf found)).toNat) ∧
          watching (step s (.unwatched id found said)).1 id = none)

/-! ## Remote hosts through `serve`

A command reaches a remote session as any client reaches linger: it runs `serve` on the session's
host, through the host's transport, shakes hands with it, and calls the method of the request the
host performs there (`Remote.asked`), so a remote session is a session, the host's linger doing what
the command line does there, and the command finds what the host answered (`Remote.Answered`), and
says what the host said as its host's. A host whose `serve` does not shake hands, as a linger from
before `serve` answers a command line it does not take, with a usage answer (`Remote.Usage`), is
refused, saying so, and `ls -r`, which calls `sessions/list` of each host, lists it as a host that
does not answer, saying why. A remote attach is an attach client's conversation with the host's
`session/attach`: linger relays each update of its stream to the client as the frames of the bytes
it carries (`Remote.Relays`), and each key the client types as one `session/input`. -/

/-- **The request a host performs for one of a request's targets**, the session `name` there, with
the standard input the command line has, `input`: the same request, its target `name` alone, a
listing's as records (`--porcelain`), and `send`'s input as the bytes it delivers, which
`session/send` carries; none for a request no method performs on one session, `ls` of every
session, its counts or a save, `serve`, and `serve-table`, whose table reaches a host's session
through the host's `session/table`, and for one no command line is: a read-only attach with
a command, a size `resize` does not take and a `wait` of a name that starts with `-`. -/
@[expose]
def Remote.asked (request : Api.Request) (name : String) (input : List UInt8) :
    Option (Api.Request × List UInt8) :=
  match request with
  | .attach readOnly _ command =>
    if readOnly = true ∧ command ≠ [] then none else some (.attach readOnly name command, [])
  | .list (.named _ _) => some (.list (.named true [name]), [])
  | .list _ => none
  | .start _ program args => some (.start name program args, [])
  | .resume _ => some (.resume name, [])
  | .send _ (.text words) => some (.send name .stdin, (String.intercalate " " words).toUTF8.toList)
  | .send _ .stdin => some (.send name .stdin, input)
  | .detach _ => some (.detach name, [])
  | .kill _ => some (.kill name, [])
  | .rename _ new => some (.rename name new, [])
  | .capture history _ => some (.capture history name, [])
  | .resize _ cols rows =>
    if Terminal.Vt.clampDim cols = cols ∧ Terminal.Vt.clampDim rows = rows then
      some (.resize name cols rows, [])
    else none
  | .wait _ => if name.startsWith "-" = true then none else some (.wait [name], [])
  | .upgrade _ => some (.upgrade [name], [])
  | .serve | .serveTable .. => none

/-- The member `key` of the first message among `messages` whose `id` is the integer `n`, and that
has one. -/
@[expose]
def Remote.answerOf (messages : List Value) (n : Int) (key : String) : Option Value :=
  (messages.find? fun message =>
        (member? "id" message).bind ExactJSON.RPC.RequestId.of? == some (.integer n) &&
          (member? key message).isSome).bind
    (member? key)

/-- **A host's `serve` shook hands**: it answered `initialize`, request 1, with its result, exactly
a `Welcome` of a version this linger speaks. -/
@[expose]
def Remote.Shook (messages : List Value) : Prop :=
  ∃ welcome : Welcome,
    Remote.answerOf messages 1 "result" = some welcome.json ∧ welcome.protocolVersion ∈ versions

/-- The first build whose `serve` answers a control of an attach or a table `done` only once the
session's daemon stepped it, and refuses one past the controls that may await it (`awaitCap`): the
step that brought that, which `scripts/gates.sh` reads in the commit that first wrote this. -/
@[expose]
def Remote.fencedBuild : Nat := 335

/-- **A host's `serve` is of the build `build`, one before `Remote.fencedBuild`**: it shook hands
as that build, whose `serve` answers a control `done` once it wrote it. -/
@[expose]
def Remote.Stale (messages : List Value) (build : Nat) : Prop :=
  ∃ welcome : Welcome,
    Remote.answerOf messages 1 "result" = some welcome.json ∧
      welcome.protocolVersion ∈ versions ∧
      welcome.serverInfo.build = build ∧ build < Remote.fencedBuild

/-- The first build whose `send` answers `done` only once the session's daemon told it that it
dropped none of what it sent, and not done once it told it dropped some (`Send.Heard`): the step
that brought that, which `scripts/gates.sh` reads in the commit that first wrote `Send.Heard`'s
count. -/
@[expose]
def Remote.sendCountBuild : Nat := 396

/-- The first build whose `serve` answers a control of keys `done` only once the session's daemon
told it that it dropped none of the connection's keys since its last answer, and else that it
dropped keys (`Near.answer`): the step that brought that, which `scripts/gates.sh` reads in the
commit that first wrote `Near.answer`. -/
@[expose]
def Remote.keyCountBuild : Nat := 398

/-- **A host's `serve` is of the build `build`, one before `threshold`**: it shook hands as that
build. -/
@[expose]
def Remote.Before (messages : List Value) (build threshold : Nat) : Prop :=
  ∃ welcome : Welcome,
    Remote.answerOf messages 1 "result" = some welcome.json ∧
      welcome.protocolVersion ∈ versions ∧ welcome.serverInfo.build = build ∧ build < threshold

/-- **What a host answered the call**, request 2, of the answers whose codes `code` gives: its
result, exactly a `Result` whose `answer` and `code` are the answer's name and code, and which shows
`shows`; or, where no result answered it and an error did, as a method a `serve` does not answer or
params it does not take get, the usage answer, showing nothing. -/
@[expose]
def Remote.Answered (code : Os.Answer → UInt32) (messages : List Value) (answer : Os.Answer)
    (shows : Shows) : Prop :=
  (∃ result : Result,
      Remote.answerOf messages 2 "result" = some result.json ∧
        result.answer = answerName answer ∧
        result.code = (code answer).toNat ∧ result.toShows = shows) ∨
    Remote.answerOf messages 2 "result" = none ∧
      (Remote.answerOf messages 2 "error").isSome ∧ answer = .usage ∧ shows = {}

/-- **The records a host's `sessions/list` returned**: it answered the call `done`, showing these
records. -/
@[expose]
def Remote.Lists (code : Os.Answer → UInt32) (messages : List Value) (records : List Record) :
    Prop := ∃ shows, Remote.Answered code messages .done shows ∧ shows.records? = some records

/-- **A host refused `serve` with a usage answer**: it did not shake hands, and its command exited
with the usage answer's status, 2, as the command line of a linger from before `serve` answers a
word it does not take, or its `serve` answered `initialize` with an error, as one that speaks no
version this linger does. -/
@[expose]
def Remote.Usage (messages : List Value) (status : UInt32) : Prop :=
  ¬Remote.Shook messages ∧ (status = 2 ∨ (Remote.answerOf messages 1 "error").isSome)

/-- What a host's `serve` told linger of its call. -/
inductive Remote.Heard where
  /-- It shook hands, and answered the call with this answer, showing this. -/
  | answered (answer : Os.Answer) (shows : Shows)
  /-- It refused `serve` with a usage answer: a linger without `serve`, which linger refuses. -/
  | refused
  /-- It answered nothing linger reads. -/
  | silent

/-- **A remote request is its host's, and its answer the host's, attributed**, of the call linger
makes for a request at the session `name` with the standard input `input`, `call`, how a host's
`serve` reads a method and its params as a call, `reader`, the request it performs of a command
line's call, `perform`, how linger reads what a host's `serve` wrote and its command's exit status,
`heard`, the answers' codes, `code`, what a command finds of a host's answer and what its result
shows, `found`, the answer of what a command finds, `answerOf`, the lines a command says of what the
host `host` said, `said`, and how a name or a line is made clean text, `clean`: the host reads the
call as exactly the request it performs for that session (`Remote.asked`), the request of the
command line's call (`Method.call?`) it reads, none when there is none; linger reads an answer
exactly when the host shook hands and answered the call with it, and a refusal exactly when the host
refused `serve` with a usage answer; what the command finds answers exactly as the host answered;
and the command says each line the host said, in order, as the host's: its name, then the line. -/
@[expose]
def Remote.Exact (call : Api.Request → String → List UInt8 → Option (String × Value))
    (reader : FromValue Method) (perform : Call → Except String (Api.Request × List UInt8))
    (heard : List Value → UInt32 → Remote.Heard) (code : Os.Answer → UInt32)
    (found : Os.Answer → Shows → Api.Found) (answerOf : Api.Found → Os.Answer)
    (said : String → Shows → List String) (clean : String → String) (request : Api.Request)
    (name : String) (input : List UInt8) (messages : List Value) (status : UInt32)
    (answer : Os.Answer) (shows : Shows) (host : String) : Prop :=
  (call request name input).bind
        (fun called =>
          ((reader.fromValue? (.table #[called])).toOption.bind Method.call?).bind fun read =>
            (perform read).toOption) =
      Remote.asked request name input ∧
    (heard messages status = .answered answer shows ↔
      Remote.Shook messages ∧ Remote.Answered code messages answer shows) ∧
    (heard messages status = .refused ↔ Remote.Usage messages status) ∧
    answerOf (found answer shows) = answer ∧
    said host shows = (shows.said?.getD []).map fun text => clean host ++ ": " ++ clean text

/-- **A host's row of a record its `sessions/list` returned**, of the statuses `S`, which read a
peer's words (`Statuses.ofRow`) and give a state's and an attention's porcelain words, and of
`scrub`, which makes a line clean text: named `name@host`, its command made clean, its state live
when the record says it is live or says nothing of it and resumable otherwise, and the status and
the attention that `S` reads of a remote row of that liveness and of the record's attention and
status. -/
@[expose]
def Remote.hostRow (S : Linger.Display.Statuses) (scrub : String → String) (host : String)
    (record : Record) : Record :=
  let live := (record.text? "state").getD "live" == "live"
  let status :=
    S.ofRow (.remote live ((record.text? "attention").getD "") ((record.text? "status").getD ""))
  Linger.Display.Listing.Record.ofRow
    [("name", record.key ++ "@" ++ host), ("cmd", scrub ((record.text? "cmd").getD "")),
      ("state", if live then "live" else "resumable"), ("status", S.name status.state),
      ("attention", S.attentionName status.attention)]

/-- **A remote host's rows are exactly what its `sessions/list` returns, named `name@host`**, of
how `heard` reads what a host's `serve` wrote and its command's exit status, how `rows` makes a
host's rows of the records it listed, which names `accept` takes, the answers' codes, `code`, the
statuses `S` and how `scrub` makes a line clean text: linger reads records of a host's answer
exactly when the host shook hands and its `sessions/list` returned them (`Remote.Lists`), and the
host's rows are its records whose names `accept` takes, in order, each the host's row of its record
(`Remote.hostRow`), so named `name@host`. -/
@[expose]
def Remote.Rows (heard : List Value → UInt32 → Remote.Heard)
    (rows : String → List Record → List Record) (accept : String → Option String)
    (code : Os.Answer → UInt32) (S : Linger.Display.Statuses) (scrub : String → String)
    (host : String) (messages : List Value) (status : UInt32) (records : List Record) : Prop :=
  ((∃ shows, heard messages status = .answered .done shows ∧ shows.records? = some records) ↔
      Remote.Shook messages ∧ Remote.Lists code messages records) ∧
    rows host records =
      (records.filter fun record => accept record.key == some record.key).map
        (Remote.hostRow S scrub host) ∧
    (rows host records).map Record.key =
      (records.filter fun record => accept record.key == some record.key).map fun record =>
        record.key ++ "@" ++ host

/-! ## What linger does as a remote host's client -/

/-- What linger does as the client of a remote host's `serve`: how it writes a remote call, reads
what the host wrote and its command's exit status, finds and says what the host answered and
makes the host's rows of the records it listed, how it relays the host's attach and writes the keys
typed into it, and on which hosts it opens no writable attach or table. linger's is
`Linger.App.Serve.remote`. -/
structure RemoteClient where
  /-- The method and params of the call that asks a host a request, of the session it names and
  the input it carries, or none when the request takes no remote call (`Remote.call`). -/
  call : Api.Request → String → List UInt8 → Option (String × Value)
  /-- How linger reads what a host's `serve` wrote and its command's exit status
  (`Remote.heard`). -/
  heard : List Value → UInt32 → Remote.Heard
  /-- What a command finds of a host's answer and what it shows (`Remote.found`). -/
  found : Os.Answer → Shows → Api.Found
  /-- The lines a command says of what a host said, each led by the host's name
  (`Remote.said`). -/
  said : String → Shows → List String
  /-- A host's rows, made of the records its `sessions/list` returned (`Remote.rows`). -/
  rows : String → List Record → List Record
  /-- What linger relays to its attach client of a line a host's `serve` writes for an attach
  (`Remote.relay`). -/
  relay : Id → Value → List Session.Wire.Msg
  /-- The params of the `session/input` linger writes of keys typed into an attach
  (`Remote.keys`). -/
  keys : Id → List UInt8 → Value
  /-- The build of a host's `serve` on which linger refuses an attach or a table of `serve`'s, of
  whether it is read-only and what the host wrote, or none (`Remote.refusing`). -/
  refusing : Bool → List Value → Option Nat
  /-- The build of a host's `serve` whose answer of a request linger takes as no confirmation, of
  the request, what the host wrote and its answer, or none (`Remote.sendUncounted`). -/
  sendUncounted : Api.Request → List Value → Os.Answer → Option Nat
  /-- The build of a host's `serve` whose answers of the requests a control of `serve`'s became
  linger takes as no confirmation, of whether they carry keys and what the host wrote, or none
  (`Remote.keysUncounted`). -/
  keysUncounted : Bool → List Value → Option Nat

/-- **A call names one request and gets one answer**, of what `serve` reads and writes as JSON,
`J`, whose `request?` reads a call's request and input, whose `result` is the result `serve` gives
of what a request found and what it shows and whose `reader` reads methods, the command line `C`,
whose `parse` reads its words, whose `answer` gives the answer of what a request finds and whose
`code` gives the answers' codes, a connection, `M` (`Machine`), its start, `M.init`, phase,
`M.phase`, client, `M.client`, and step, `M.step`, what linger does as a remote host's client, `R`
(`RemoteClient`), whose `call` writes a remote call, whose `heard` reads what a host's `serve` wrote
and its command's exit status, whose `found` gives what a command finds of a host's answer, whose
`said` the lines a command says of what a host said, whose `rows` makes a host's rows of the
records it listed, whose `refusing` names the build of a host it opens no attach or table on and
whose `sendUncounted` and `keysUncounted` name the build of a host whose answers of a send and of
a control's keys it takes as no confirmation, and linger's targets, `T`, whose `scrub` makes a name
or a line clean text, whose `checkHosts` checks a list of hosts, whose `config` reads the remotes
file, whose `transportFor` gives the transport that reaches a host, whose
`accept` says which names a command takes and whose `argv` gives the words a transport runs, and
linger's statuses, `S`, which read a remote row's status and give its porcelain words: a call
reads as the request its words parse as, with its input, exactly when it carries that input, and its
method names the request's operation; a result says the answer's name and code and what the request
shows (`Result.json`); at every state a connection holds (`Reached`), it performs each request as
its client, whose name only an `initialize` in a fresh connection that takes its clean name changes,
and an `initialize` with a name that is not clean is refused with invalid params and changes
nothing; a remote call is exact (`Remote.Exact`) and a host's rows are what its `sessions/list`
returns, each the host's row of its record (`Remote.Rows`); a writable attach or table is refused on
exactly a host whose `serve` is of a build before `Remote.fencedBuild`, naming that build
(`Remote.Stale`), and a read-only one on none; the answer `done` or not done of a send is taken as
no confirmation of exactly a host whose `serve` is of a build before `Remote.sendCountBuild`, naming
that build (`Remote.Before`), whose `send` answers `done` whatever its session's daemon dropped, and
no other answer or request of any host; the answers of a control's requests of keys are taken so of
exactly a host whose `serve` is of a build before `Remote.keyCountBuild`, naming that build, whose
`serve` answers keys `done` whatever its session's daemon dropped, and those of a size, which a
daemon never drops, of none; a transport runs `linger serve` after its command; and at every state a
ready connection holds, a request alone on its line, of a call it reads as a request with its input,
is performed as that request, as its only effect: under a ticket, when the call opens no
subscription (`Call.subscribes`), and under the request's id, opening its watch, when the call asks
for a watch (`Call.watches`) and the connection holds no subscription and no watch under that id and
fewer than `maxWatches` watches; and linger's targets make text clean by dropping its control
characters (`Target.Remote.dropControls`), check a list of hosts as `Target.Remote.exactHosts` does,
naming the first mistake, read the remotes file as `Target.Remote.configOf` reads it with that check
and that cleaning, and give a host the transport the file gives it, or ssh
(`Target.Remote.transportIn`). -/
@[expose, reducible]
def OneRequest {W : Session.Wire.Codec} (J : Json) (C : Cli) (M : Machine W) (R : RemoteClient)
    (T : Linger.Target.Targets) (S : Linger.Display.Statuses) : Prop :=
  (∀ (c : Call) (request : Api.Request) (bytes : List UInt8),
      J.request? c = .ok (request, bytes) ↔ C.parse c.words = some request ∧ c.input = some bytes) ∧
    (∀ (c : Call) (request : Api.Request) (bytes : List UInt8),
      J.request? c = .ok (request, bytes) → (methods.lookup c.method).map (·.1) = some request.op) ∧
    (∀ (f : Api.Found) (shows : Shows),
      J.result f shows =
        Result.json
          { toShows := shows, answer := answerName (C.answer f),
            code := (C.code (C.answer f)).toNat }) ∧
    Reached M.init M.step
      (fun s =>
        ∀ ev,
          (∀ (asker : Asker) (method : String) (request : Api.Request) (input : List UInt8)
              (who : String),
              Effect.perform asker method request input who ∈ (M.step s ev).2 → who = M.client s) ∧
            (M.client (M.step s ev).1 = M.client s ∨
              ∃ (v : Value) (id : Id) (params : Value) (capabilities : Option NoParams) (clientInfo
                : Info) (version : String),
                M.phase s = .fresh ∧
                  ev = .received (.ok v) ∧
                  ExactJSON.RPC.request? v = some (some id, "initialize", params) ∧
                  J.reader.fromValue? (.table #[("initialize", params)]) =
                    .ok (.initialize capabilities clientInfo version) ∧
                  ClientName clientInfo.name ∧ M.client (M.step s ev).1 = clientInfo.name) ∧
            ∀ (v : Value) (id : Id) (params : Value) (capabilities : Option NoParams)
              (clientInfo : Info) (version : String),
              M.phase s = .fresh →
                ev = .received (.ok v) →
                ExactJSON.RPC.request? v = some (some id, "initialize", params) →
                J.reader.fromValue? (.table #[("initialize", params)]) =
                  .ok (.initialize capabilities clientInfo version) →
                ¬ClientName clientInfo.name →
                M.step s ev =
                  (s,
                    [.respond
                        (ExactJSON.RPC.response id
                          (.error (ExactJSON.RPC.invalidParams unclean)))])) ∧
    (∀ (request : Api.Request) (name : String) (input : List UInt8) (messages : List Value)
      (status : UInt32) (replied : Os.Answer) (shows : Shows) (host : String),
      Remote.Exact R.call J.reader J.request? R.heard C.code R.found C.answer R.said T.scrub request
        name input messages status replied shows host) ∧
    (∀ (host : String) (messages : List Value) (status : UInt32) (records : List Record),
      Remote.Rows R.heard R.rows T.accept C.code S T.scrub host messages status records) ∧
    (∀ (readOnly : Bool) (messages : List Value) (build : Nat),
      R.refusing readOnly messages = some build ↔ readOnly = false ∧ Remote.Stale messages build) ∧
    (∀ (request : Api.Request) (messages : List Value) (answer : Os.Answer) (build : Nat),
      R.sendUncounted request messages answer = some build ↔
        request.op = .send ∧
          (answer = .done ∨ answer = .notDone) ∧
          Remote.Before messages build Remote.sendCountBuild) ∧
    (∀ (keys : Bool) (messages : List Value) (build : Nat),
      R.keysUncounted keys messages = some build ↔
        keys = true ∧ Remote.Before messages build Remote.keyCountBuild) ∧
    (∀ t : Linger.Target.Remote.Transport, T.argv t = t.command ++ ["linger", "serve"]) ∧
    Reached M.init M.step
      (fun s =>
        ∀ (version : String) (v : Value) (id : Id) (params : Value) (m : Method) (c : Call)
          (request : Api.Request) (bytes : List UInt8),
          M.phase s = .ready version →
            ExactJSON.RPC.request? v = some (some id, c.method, params) →
            J.reader.fromValue? (.table #[(c.method, params)]) = .ok m →
            m.call? = some c →
            J.request? c = .ok (request, bytes) →
            (c.subscribes = false →
                ∃ ticket,
                  (M.step s (.received (.ok v))).2 =
                    [.perform (.call ticket) c.method request bytes (M.client s)]) ∧
              (c.watches = true →
                M.subscription s ≠ some id →
                M.watching s id = none →
                (∀ ids : List Id,
                  ids.Nodup → (∀ i ∈ ids, (M.watching s i).isSome) → ids.length < maxWatches) →
                (M.step s (.received (.ok v))).2 =
                    [.perform (.stream id) c.method request bytes (M.client s)] ∧
                  (M.watching (M.step s (.received (.ok v))).1 id).isSome)) ∧
    (∀ s, T.scrub s = Linger.Target.Remote.dropControls s) ∧
    (∀ hosts, T.checkHosts hosts = Linger.Target.Remote.exactHosts hosts) ∧
    (∀ lines, T.config lines = Linger.Target.Remote.configOf T.checkHosts T.scrub lines) ∧
    ∀ config host, T.transportFor config host = Linger.Target.Remote.transportIn config host

/-- The notification that carries an update of an attach's stream, `session/output`, with these
params. -/
@[expose]
def Remote.output (params : Value) : Value :=
  .table #[("jsonrpc", .string "2.0"), ("method", .string "session/output"), ("params", params)]

/-- **The params of the `session/input` that carries keys** to the attach `id`: the keys in
base64, and its subscription. -/
@[expose]
def Remote.keys (id : Id) (bytes : List UInt8) : Value :=
  Keys.json { data := Base64.encode bytes, subscription := id }

/-- **A remote attach shows exactly the bytes the host's `session/attach` sends, and sends it
exactly the keys typed**, of what linger relays to its attach client of each line a host's `serve`
writes for the attach `id`, `relay`, and the params of the `session/input` linger writes for keys,
`keys`: of a stream of updates, each with the bytes it carries (`Carries`), none but the last
`closed`, the messages linger relays each fit a frame, and an attach client writes of them exactly
those bytes, in order (`Wire.shown`); an update that carries `closed` is relayed with a message that
ends the attach (`Wire.Msg.ends`) when it names the attach; and the keys an attach client types
reach the host as one `session/input` that carries exactly them. -/
@[expose]
def Remote.Relays (relay : Id → Value → List Session.Wire.Msg) (keys : Id → List UInt8 → Value)
    (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8) : Prop :=
  ((∀ update ∈ stream, Carries id update.2 update.1) →
      (∀ update ∈ stream.dropLast, member? "closed" update.1 = none) →
      (∀ m ∈ stream.flatMap (fun update => relay id (Remote.output update.1)), m.Fits) ∧
        Session.Wire.shown (stream.flatMap fun update => relay id (Remote.output update.1)) =
          (stream.map (·.2)).flatten) ∧
    (∀ params,
      member? "subscription" params = some id.value →
        (member? "closed" params).isSome → ∃ m ∈ relay id (Remote.output params), m.ends = true) ∧
    Carries id typed (keys id typed)

/-! ## serve-table 1 on standard input and output

`linger serve-table NAME` is a table's projection on standard input and output, serve-table 1's
peer: its first line is the hello, and it opens `session/table` of the session on `serve`'s machine,
as a client of its own, and writes each update of the table as serve-table 1's frame,
`screen/changed`, numbered as the table numbers it. The pane's controls, `ui/input` and
`ui/resize`, are read as `serve` reads its own calls (`Peer.Control`, `Peer.refusal`): a
writable peer hands `serve` each as the table's `session/input`, carrying exactly the bytes of its
text's UTF-8, or the table's `session/resize`, and answers it by its id once `serve` answered it,
with the number of the last frame written when `serve` took it and with `serve`'s error when it
refused it, so that a success answer means its control reached the session. A read-only peer
refuses both (`readOnlyRefused`) and hands `serve` nothing. Any other line of the pane's gets
JSON-RPC 2.0's own error, and a notification nothing: each line gets at most one answer. Once
its table ended, the peer writes nothing more. -/

namespace Table

/-- serve-table 1's digest: `sha256:` and the SHA-256 of its text, which linger holds as
`protocol/serve-table-1.txt`. -/
@[expose]
def digest : String := "sha256:fb0f9677a1f87d5e0116c71ce0de0e223a78b49b7dc703a747bdaa04b88ec8ca"

/-- **serve-table 1's hello**, the peer's first line: the protocol, its version and its digest. -/
@[expose]
def hello : Value :=
  notification "serve/hello"
    (.table
      #[("digest", .string digest), ("protocol", .string "serve-table"), ("version", .integer 1)])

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

/-- **A control of the pane's**, serve-table 1's requests, each a call of the method it names with
its params by name, as `serve`'s calls are (`Method`): `ui/input`, the text whose UTF-8 is the
keys, and `ui/resize`, the screen's new columns and rows. -/
inductive Peer.Control where
  /-- `ui/input`: the text whose UTF-8 is the keys. -/
  | «ui/input» (bytes : String)
  /-- `ui/resize`: the screen's new columns and rows. -/
  | «ui/resize» (cols rows : Nat)
  deriving DecidableEq, Repr

/-- **A control as JSON**: the object of one member, its method, that holds its params, by
increasing key, as `serve`'s calls are written (`Method.json`). -/
@[expose]
def Peer.Control.json : Peer.Control → Value
  | .«ui/input» bytes => .table #[("ui/input", .table #[("bytes", .string bytes)])]
  | .«ui/resize» cols rows =>
    .table #[("ui/resize", .table #[("cols", .integer cols), ("rows", .integer rows)])]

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
def Peer.answer (version : Nat) : Value := .table #[("version", .integer version)]

/-- **A table's projection is serve-table 1's peer**, of the peer whose start for a session's name,
read-only or not, is `start`, whose states read as `readOnly`, `version` and `ended`, which reads
the pane's controls as `reader` reads them and whose transition is `step`: its first effect writes
the hello, it asks `serve` for the session's table, read-only as asked, and it starts having
written no frame, its table not ended; it stays read-only or not; it reads controls as `serve` reads
its calls, by a lawful codec of `Peer.Control.json`; once its table ended, it does nothing more,
and its table ends with the table's last update, with an answer of the table's request that is no
`done`, and with a refusal of it; each line of the pane's gets at most one answer; before the
end, a line that is no JSON text gets JSON-RPC's parse error and one that is no request object its
invalid request, each with id null, a notification nothing, and a request whose control the reader
does not read the error `serve` gives such a call (`Peer.refusal`), by its id; a read-only peer
refuses each control, by its id, and does nothing else; a writable peer answers no control at once
but hands `serve` the table's `session/input`, carrying exactly the bytes of the text's UTF-8, or
the table's `session/resize` of the size, as `serve` reads a size, and answers the control by its
id as `serve` answers that request, its error when `serve` refused it and else the number of the
last frame written; what a message of `serve`'s writes is a frame or an answer; and before the end,
each update of its table is written as its frame, whose number it then holds. -/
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
    @ExactJSON.LawfulValue Peer.Control ⟨Peer.Control.json⟩ reader ∧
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
        reader.fromValue? (.table #[(method, params)]) = .ok c →
        (step s (.pane (.ok v))).2 =
          [.write (ExactJSON.RPC.response id (.error readOnlyRefused))]) ∧
    (∀ s v id method params text t,
      ended s = false →
        readOnly s = false →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        reader.fromValue? (.table #[(method, params)]) = .ok (.«ui/input» text) →
        t = step s (.pane (.ok v)) →
        Peer.writes t.2 = [] ∧
          ∃ k data,
            Peer.asks t.2 =
                [request k "session/input" (Keys.json { data, subscription := Peer.table })] ∧
              Base64.decode data.toList = some text.toUTF8.toList ∧
              ∀ r,
                (step t.1 (.serve (ExactJSON.RPC.response k r))).2 =
                  [.write (ExactJSON.RPC.response id (r.map fun _ => Peer.answer (version t.1)))]) ∧
    (∀ s v id method params cols rows t,
      ended s = false →
        readOnly s = false →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        reader.fromValue? (.table #[(method, params)]) = .ok (.«ui/resize» cols rows) →
        t = step s (.pane (.ok v)) →
        Peer.writes t.2 = [] ∧
          ∃ k,
            Peer.asks t.2 =
                [request k "session/resize"
                    (Sized.json { cols, rows, subscription := Peer.table })] ∧
              ∀ r,
                (step t.1 (.serve (ExactJSON.RPC.response k r))).2 =
                  [.write (ExactJSON.RPC.response id (r.map fun _ => Peer.answer (version t.1)))]) ∧
    (∀ s message,
      ∀ line ∈ Peer.writes (step s (.serve message)).2,
        (∃ params, line = notification "screen/changed" params) ∨
          ∃ id r, line = ExactJSON.RPC.response id r) ∧
    ∀ s f closed,
      ended s = false →
        Peer.writes
              (step s
                  (.serve (notification "session/table/changed" (update Peer.table f closed)))).2 =
            [notification "screen/changed" f.json] ∧
          version
              (step s
                  (.serve (notification "session/table/changed" (update Peer.table f closed)))).1 =
            f.version

/-! ## serve-table 1's peer -/

/-- serve-table 1's peer, a table's projection: its states, the state it starts in and what it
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
of a screen an attach shows, and a table's runs, grids and frames. linger's is
`Linger.App.Serve.screen`. -/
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

/-- **The attach or the table a call is a control of**: `session/input`'s, and `session/resize`'s
when it names the attach by its subscription and no session by name; none for any other call. -/
@[expose]
def Method.control? : Method → Option Id
  | .«session/input» _ key => some key
  | .«session/resize» _ none _ key => key
  | _ => none

/-- **The controls a link awaits**, by the ids of their requests, oldest first: those its daemon
has yet to confirm, or those its host has yet to answer whole. -/
@[expose]
def Link.awaits : Link → List Id
  | .near pending => (pending.fenced ++ pending.waiting).map (·.asker)
  | .far bridge => bridge.awaiting.map (·.asker)

/-- **The watches an event names**, of a connection whose calls `reader` reads: a line names the
watch a request of its own asks for under its id, `session/screen`, `session/history`,
`session/attach` or `session/table`, and the one each of its calls ends (`Method.ends?`) or is a
control of (`Method.control?`); a watch's look, flush, end, read, parting and host's answer name
that watch; a request's answer, a listing's opening, a later listing and the writer's being free
name none. -/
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
  | .watched key _ _ | .tabled key _ | .flush key | .unwatched key _ _ | .read key _ |
    .parted key _ | .replied key _ => key = id
  | .answered .. | .opened .. | .sampled _ | .writable => False

/-- **The effects an event owns**, of a connection whose calls `reader` reads, which told its
subscriber `told`, holds `latest` as the latest records and holds `watching`, hearing `ev`: a
response, of a line or of a performed request's answer; an answer to a subscription's request, of
that request's answer, or, of a watch it holds, of a line that ends the watch (`Method.ends?`), the
watch's look, its end, a read or a parting; `sessions/changed` only when the writer is free, once
it told records and holds the latest, and any other notification only of the watch its params name,
at its flush, its end or a read; a request performed for a line's call only at a line, and a
subscription's only at a request of its own with its id; messages relayed or forwarded to an
attach or a table only at a line that is a control of it (`Method.control?`) or at a read of its
connection; and the answer of a control only of one a watch's link awaits (`Link.awaits`), at a
line that ends the watch, a read, a parting, the watch's end or its host's answer. -/
@[expose]
def Event.Owns {D : Type} (reader : FromValue Method) (told latest : Option (List Record))
    (watching : Id → Option (Watch D)) (ev : Event) : Effect → Prop
  | .respond _ =>
    (∃ read, ev = .received read) ∨ ∃ ticket found shows, ev = .answered (.call ticket) found shows
  | .answer id _ =>
    (∃ found shows, ev = .answered (.stream id) found shows) ∨
      (watching id).isSome ∧
        ((∃ read, ev = .received read ∧ ∃ m ∈ Calls reader read, m.ends? = some id) ∨
          (∃ screen left, ev = .watched id screen left) ∨
          (∃ grid, ev = .tabled id grid) ∨
          (∃ found said, ev = .unwatched id found said) ∨
          (∃ bytes, ev = .read id bytes) ∨ ∃ last, ev = .parted id last)
  | .notify method params =>
    (method = "sessions/changed" → ev = .writable ∧ told.isSome ∧ latest.isSome) ∧
      (method ≠ "sessions/changed" →
        ∃ id,
          member? "subscription" params = some id.value ∧
            (ev = .flush id ∨
              (∃ found said, ev = .unwatched id found said) ∨ ∃ bytes, ev = .read id bytes))
  | .perform (.call _) .. => ∃ read, ev = .received read
  | .perform (.stream id) .. =>
    ∃ v method params,
      ev = .received (.ok v) ∧ ExactJSON.RPC.request? v = some (some id, method, params)
  | .relay id .. | .forward id .. =>
    (∃ read, ev = .received read ∧ ∃ m ∈ Calls reader read, m.control? = some id) ∨
      ∃ bytes, ev = .read id bytes
  | .reply n _ =>
    ∃ id w link,
      watching id = some w ∧
        w.link? = some link ∧
        n ∈ link.awaits ∧
        ((∃ read, ev = .received read ∧ ∃ m ∈ Calls reader read, m.ends? = some id) ∨
          (∃ bytes, ev = .read id bytes) ∨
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

/-- **Subscriptions are exact**, of what `serve` shows of a terminal, `Sc` (`Screener`), whose
`render` gives the screens of the terminals `live` admits, as `capture` prints them
(`screenText`), whose rows `rowCount` counts and `getRow` gives, whose cursor `cursorPos` places
and their modes (`getModes`) show or hide, and whose title is `windowTitle`, which `textChar` makes
clean, with the lines its `line` gives of rows as `capture` prints them (`rowText`); of the
connection `M` (`Machine W`), which starts in `M.init`, whose states read as `M.phase`,
`M.subscription`, the records it last told its subscriber, `M.told`, the latest records, `M.latest`,
and `M.watching`, whose transition is `M.step` and whose results are what `serve` gives as JSON,
`J.result` (`Serve.Json`), where the command line `C` gives the answer of what an attach found and
an answer's code, `Sc.paint` frames a screen an attach shows, `W` decodes what a daemon sends as
an attach client decodes it and `Sc.changes` gives a screen's updates; of the logs `Sc.push` keeps;
of what linger, as a remote host's client, `R` (`RemoteClient`), relays of a host's attach
(`R.relay`) and the params it writes for keys (`R.keys`); of a table's grids, which `Sc.grid` gives
of terminals whose columns `colCount` counts, of the runs `Sc.runs` draws of a row, where `utf8s`
writes scalars in UTF-8 and `trim` drops trailing blanks, and of the frames `Sc.frames` gives; and
of serve-table 1's peer, `P` (`Table.Peer.Machine`), whose start for a session's name is `P.start`,
whose states read as `P.readOnly`, `P.version` and `P.ended`, which reads the pane's controls as
`P.reader` reads them and whose transition is `P.step`. A live terminal's screen is a line per row,
each with the row's text as `capture` prints it and compact spans that expand to its pens, then its
cursor and its clean title, so that its lines' text is what `capture` prints, and one renderer draws
its table's grids (`Table.OneRenderer`). At every state a connection holds (`Reached`) once its
handshake made it ready, a history's log counts what it drops (`HistoryLog`), an attach's stream is
exact (`AttachStream`), a screen's table is exact (`ScreenTable`), a table follows its screen
exactly, in numbered frames (`TableFollows`), and a control's answer means what happened
(`ControlsReach`); and of its subscription's sessions table, its opening, whatever was told before,
sends nothing, keeps the subscription, tells its records and holds them as the latest, and once it
told records a free writer sends exactly the records that changed and the keys that went, when any
did, after which it has told the latest records, so that what it sends brings what the subscriber
reads to the latest records, their keys distinct, while a listing sends nothing and holds its
records as the latest: a subscriber that stops reading costs no queue. At every state it holds,
an event keeps the subscription, the records it told and the latest, but for a `sessions/subscribe`
that opens the subscription and a `sessions/unsubscribe` of the open one that closes it, each
leaving nothing told and nothing latest, the opening of the open subscription's listing, and, once
it told records and holds the latest, the writer's being free and a later listing (`TableKept`). Its
first state holds no subscription, has told nothing, holds no latest records and holds no watch;
and at every state it holds, an event keeps every watch but those it names (`WatchesKept`), and
each effect it writes is one the event owns (`EffectsNamed`): a response, of a line or a performed
request's answer; an answer to a subscription's request, of that request's answer, or of a watch
it holds, at a line that ends the watch or at the watch's own event; `sessions/changed` only when
the writer is free once it told records and holds the latest, and any other notification of the
watch it names, at the watch's flush, end or read; a performance only at a line, and a
subscription's only at its own request; a relay or a forward only at a line that is a control of
the attach or the table, or at a read of its connection; and a control's answer only of one a
watch's link awaits. At every state it holds, an event also writes each subject at most once,
performs only requests its calls ask for, each at most once and in their order, and answers only
controls the links of distinct watches it names await, each at most once and oldest first
(`EffectsCounted`). A remote attach is relayed exactly (`Remote.Relays`); a table's projection is
serve-table 1's peer
(`Table.Peer.Projects`); a log keeps its last entries, at most its cap, and counts the ones
before them that it dropped; and the params of the `session/input` linger writes of keys typed
into a remote attach are the spec's (`Remote.keys`): the keys in base64, then the attach's
subscription, and no other member. -/
@[expose]
def SubscriptionsExact {V : Type} {W : Session.Wire.Codec} (live : V → Prop)
    (screenText : V → List UInt8) (rowCount : V → Nat) (getRow : V → Nat → Terminal.Vt.Row)
    (cursorPos : V → Nat × Nat) (getModes : V → Terminal.Vt.Modes) (windowTitle : V → String)
    (textChar : Char → Char) (rowText : Terminal.Vt.Row → List UInt8) (M : Machine W) (J : Json)
    (C : Cli) (Sc : Screener V) (R : RemoteClient) (colCount : V → Nat)
    (utf8s : List Char → List UInt8) (trim : List Char → List Char) (P : Table.Peer.Machine) :
    Prop :=
  (∀ (v : V) (row : Terminal.Vt.Row),
      live v →
        ((Sc.render v).lines.map fun line => line.text ++ [0x0A]).flatten = screenText v ∧
          (Sc.render v).lines = (List.range (rowCount v)).map (fun y => Sc.line (getRow v y)) ∧
          (Sc.line row).text = rowText row ∧
          Span.expand (Sc.line row).spans = Line.pens row ∧
          Span.Compact (Sc.line row).spans ∧
          (Sc.render v).cursor =
            { x := (cursorPos v).1, y := (cursorPos v).2, visible := (getModes v).cursorVisible } ∧
          (Sc.render v).title = (windowTitle v).map textChar) ∧
    Table.OneRenderer live rowCount colCount getRow utf8s trim rowText Sc.render Sc.runs Sc.grid
      Sc.frames ∧
    Reached M.init M.step
      (fun s =>
        ∀ version,
          M.phase s = .ready version →
            (∀ id pending screen left,
                HistoryLog M.watching M.step J.result s id pending screen left) ∧
              (∀ id dec pending bytes screen found said,
                AttachStream M.watching M.step J.result C.answer C.code Sc.paint W.feed W.start
                  W.failed s id dec pending bytes screen found said) ∧
              (∀ id was now screen left,
                ScreenTable M.watching M.step J.result Sc.changes s id was now screen left) ∧
              TableFollows M.watching M.step J.result C.answer C.code Sc.frames W.feed W.start
                W.failed s ∧
              ControlsReach M.watching M.step J.result s ∧
              (∀ id rows,
                M.subscription s = some id →
                  (M.step s (.opened id rows)).2 = [] ∧
                    M.subscription (M.step s (.opened id rows)).1 = some id ∧
                    M.told (M.step s (.opened id rows)).1 = some rows ∧
                    M.latest (M.step s (.opened id rows)).1 = some rows) ∧
              ∀ id was now,
                M.subscription s = some id →
                  M.told s = some was →
                  M.latest s = some now →
                  (M.step s .writable).2 =
                      (if changes was now = [] ∧ removed was now = [] then []
                      else
                        [.notify "sessions/changed"
                            (update id (changes was now) (removed was now))]) ∧
                    M.subscription (M.step s .writable).1 = some id ∧
                    M.told (M.step s .writable).1 = some now ∧
                    M.latest (M.step s .writable).1 = some now ∧
                    ((now.map Record.key).Nodup →
                      ∀ params,
                        Effect.notify "sessions/changed" params ∈ (M.step s .writable).2 →
                          ∃ records gone,
                            params = update id records gone ∧
                              ∀ key,
                                (View.apply (View.of was) records gone key).map Record.reading =
                                  (View.of now key).map Record.reading) ∧
                    ∀ rows,
                      (M.step s (.opened id rows)).2 = [] ∧
                        M.told (M.step s (.opened id rows)).1 = some rows ∧
                        M.latest (M.step s (.opened id rows)).1 = some rows ∧
                        (M.step s (.sampled rows)).2 = [] ∧
                        M.subscription (M.step s (.sampled rows)).1 = some id ∧
                        M.told (M.step s (.sampled rows)).1 = some was ∧
                        M.latest (M.step s (.sampled rows)).1 = some rows) ∧
    Reached M.init M.step
      (fun s => ∀ ev, TableKept J.reader M.phase M.subscription M.told M.latest M.step s ev) ∧
    (M.subscription M.init = none ∧
      M.told M.init = none ∧
      M.latest M.init = none ∧
      (∀ id, M.watching M.init id = none) ∧
      Reached M.init M.step
        (fun s =>
          ∀ ev,
            WatchesKept J.reader M.watching M.step s ev ∧
              EffectsNamed J.reader M.told M.latest M.watching M.step s ev ∧
              EffectsCounted J.reader J.request? M.watching M.step s ev)) ∧
    (∀ id stream typed, Remote.Relays R.relay R.keys id stream typed) ∧
    Table.Peer.Projects P.start P.readOnly P.version P.ended P.reader P.step ∧
    (∀ {α : Type} (cap : Nat) (entries : List α),
      (entries.foldl (Sc.push cap) {}).tail = entries.drop (entries.length - cap) ∧
        (entries.foldl (Sc.push cap) {}).dropped = entries.length - cap ∧
        (entries.foldl (Sc.push cap) {}).tail.length + (entries.foldl (Sc.push cap) {}).dropped =
          entries.length) ∧
    R.keys = Remote.keys

end Linger.App.Serve

namespace Linger.App

/-! ## What a resume restores -/

/-- **A saved checkpoint resumes to its screen and the fields it may keep**, given linger's client
(`K`), whose `recover` decides what a command does with the bytes at a name's checkpoint path and
whose `shows` what a capture shows of the files it read, how linger writes a checkpoint and reads it
(`store`), the terminal's operations and the states its decoder's door admits (`decodable`), how a
session boots and steps, the terminal a boot starts from of what loads (`bootVt`), the terminal,
the record fields and the directory a session's checkpoint holds (`cwd`), and linger's import
(`I`), whose checkpoint of a tmux pane an adopted pane resumes: a checkpoint saved of a terminal a
session can hold resumes, through the terminal `bootVt` chooses of what loads, to that terminal
with its parser state forgotten and to the record fields it may keep, whatever metadata the resume
gives it; a command resumes the checkpoint at the name's path whenever one loads there, refuses
bytes that do not load as not done, and with no file starts a new session when it may and answers
that there is none when it may not; an adopted tmux pane resumes in its directory, its record
naming its command, its saved command and whether its screen was saved; a capture of a name no
live session holds shows the terminal of its checkpoint whenever one loads, and with no checkpoint
the terminal of the final screen its program left, a file there that does not load showing that it
is damaged, never passed over for the other, and a name with neither showing that no session holds
it; a boot starts from the terminal that loads, and with none from an 80-column, 24-row one, the
size tmux gives a session started detached, until a client sizes it; at every state a boot's
trace reaches, the directory its checkpoint saves, which a resumed session's program starts in, is
the one the session started in, its metadata's `"start_dir"`; an adopted tmux pane resumes on the
screen its capture draws on a fresh terminal of the pane's size, then the notice of its saved
command (`Import.Resurrect.commandNotice`), each quiesced; a capture, as terminal input, is its
first `I.captureLimit` bytes, the archive's final newline dropped and each other newline a carriage
return and a line feed (`Import.Resurrect.captureInput`); and an adopted pane's record holds the
fields that record it (`Import.Resurrect.paneLabels`), its source identity, title, commands, window
title and whether its screen was saved, then the description its window's name gives it
(`Session.Checkpoint.importDescription`), which `ls` shows as its caption. -/
@[expose, reducible]
def ResumeRestores {V S P : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V)
    (init : Nat → Nat → V) (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (quiesce : V → V) (decodable : V → Prop)
    (boot : V → List (String × String) → List (String × String) → S)
    (step : S → Session.Event → S × List (Session.Effect P)) (bootVt : Option V → V)
    (terminal : S → V) (fieldList : S → List (String × String)) (cwd : S → String)
    (I : Import.Importer V) : Prop :=
  (∀ (c : Session.Checkpoint.Ckpt V),
      Terminal.Vt.Live init feed resize quiesce decodable c.vt →
        ∀ (metaKv : List (String × String)),
          terminal
                (boot (bootVt ((store.load (store.save c)).map (·.vt)))
                  (((store.load (store.save c)).map (·.fields)).getD []) metaKv) =
              quiesce c.vt ∧
            fieldList
                (boot (bootVt ((store.load (store.save c)).map (·.vt)))
                  (((store.load (store.save c)).map (·.fields)).getD []) metaKv) =
              (c.fields.filter (Session.recordField ·.1)).take Session.maxFields) ∧
    (∀ (create : Bool) (file : Option ByteArray),
      K.recover create file =
        (file.map fun bytes =>
              ((store.load bytes).map Recovery.resume).getD (.refuse .notDone)).getD
          (if create then .fresh else .refuse .notFound)) ∧
    (∀ (pane : Import.Resurrect.Pane) (contents : Option String),
      (I.checkpoint pane contents).cwd = pane.dir ∧
        (I.checkpoint pane contents).fields.lookup "tmux.command" = some pane.details.command ∧
        (I.checkpoint pane contents).fields.lookup "tmux.saved-command" =
          some pane.details.savedCommand ∧
        (I.checkpoint pane contents).fields.lookup "tmux.capture" =
          some (if contents.isSome then "saved" else "none")) ∧
    (∀ (saved final : Option ByteArray),
      K.shows saved final =
        (saved.map fun bytes =>
              ((store.load bytes).map fun c => Capture.Shown.screen c.vt).getD
                (.damaged .checkpoint)).getD
          ((final.map fun bytes =>
                ((store.load bytes).map fun c => Capture.Shown.screen c.vt).getD
                  (.damaged .finalScreen)).getD
            .missing)) ∧
    (∀ (restored : Option V), bootVt restored = restored.getD (init 80 24)) ∧
    (∀ (vt : V) (fields metadata : List (String × String)) (evs : List Session.Event),
      cwd (Session.trace step (boot vt fields metadata) evs).1 =
        (metadata.lookup "start_dir").getD "") ∧
    (∀ (pane : Import.Resurrect.Pane) (contents : Option String),
      (I.checkpoint pane contents).vt =
        quiesce
          (feed
            (quiesce
              (feed (init pane.details.cols pane.details.rows) (I.captureBytes (contents.getD ""))))
            (Import.Resurrect.commandNotice pane.details).toUTF8.toList)) ∧
    (∀ (contents : String),
      I.captureBytes contents = Import.Resurrect.captureInput I.captureLimit contents) ∧
    ∀ (pane : Import.Resurrect.Pane) (contents : Option String),
      (I.checkpoint pane contents).fields =
        Import.Resurrect.paneLabels pane contents ++
          Session.Checkpoint.importDescription (Import.Resurrect.paneLabels pane contents)

/-! ## What a crash costs -/

/-- **A crash costs its session back to its last save**, given linger's client (`K`), whose
`recover` decides what a command does with the bytes at a name's checkpoint path, how linger writes
a checkpoint (`store`), the
terminal's operations and the states its decoder's door admits (`decodable`), how a session steps
and boots, the terminal and the record fields it holds and when it asks to be woken
(`nextTick`), where `afterCrash` is what a crash leaves at a checkpoint's path, as
`Session.Disk.Durable` speaks of it: resuming after a crash while linger replaced a checkpoint of a
terminal a session can hold with another gives back the new one, or, when the crash came before
its flushes returned, the old one, each with its parser state forgotten, never a fresh session;
a booted session that no save holds yet, its boot counting as unsaved work, is saved by every tick
from a due time on, at most `ckptIntervalMs` after the time no event tells, 0 (`Session.clock`),
and asks to be woken by then, so that one whose program never writes is saved too; and a booted
session's change to its terminal or its record that no save after it holds is saved by every tick
from a due time on, at most `ckptIntervalMs` after the time the events before the change tell,
and the session asks to be woken by then; and a booted session's save that failed, which no save
after it holds, is retried by every tick from a due time on, at most `ckptIntervalMs` after the time
the events before the failure tell, and the session asks to be woken by then, so that a session
whose save failed is saved again within the interval though nothing in it changes again. -/
@[expose, reducible]
def CrashCostsLastSave {V S P : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V)
    (init : Nat → Nat → V) (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (quiesce : V → V) (decodable : V → Prop)
    (step : S → Session.Event → S × List (Session.Effect P))
    (boot : V → List (String × String) → List (String × String) → S) (terminal : S → V)
    (fieldList : S → List (String × String)) (nextTick : S → Option Nat)
    (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray) : Prop :=
  (∀ (create synced : Bool) (old new : Session.Checkpoint.Ckpt V),
      Terminal.Vt.Live init feed resize quiesce decodable old.vt →
        Terminal.Vt.Live init feed resize quiesce decodable new.vt →
        ∃ c,
          K.recover create (afterCrash (some (store.save old)) (store.save new) synced) =
              .resume c ∧
            (c = { new with vt := quiesce new.vt } ∨
              synced = false ∧ c = { old with vt := quiesce old.vt })) ∧
    (∀ (vt : V) (fields metaKv : List (String × String)) (post : List Session.Event),
      Session.Effect.checkpoint ∉ (Session.trace step (boot vt fields metaKv) post).2 →
        ∃ due,
          due ≤ Session.clock [] + Session.ckptIntervalMs ∧
            (∃ wake,
              nextTick (Session.trace step (boot vt fields metaKv) post).1 = some wake ∧
                wake ≤ due) ∧
            ∀ now,
              due ≤ now →
                Session.Effect.checkpoint ∈
                  (step (Session.trace step (boot vt fields metaKv) post).1 (.tick now)).2) ∧
    (∀ (vt : V) (fields metaKv : List (String × String)) (pre post : List Session.Event)
      (ev : Session.Event),
      terminal (step (Session.trace step (boot vt fields metaKv) pre).1 ev).1 ≠
            terminal (Session.trace step (boot vt fields metaKv) pre).1 ∨
          fieldList (step (Session.trace step (boot vt fields metaKv) pre).1 ev).1 ≠
            fieldList (Session.trace step (boot vt fields metaKv) pre).1 →
        Session.Effect.checkpoint ∉
          (Session.trace step (Session.trace step (boot vt fields metaKv) pre).1 (ev :: post)).2 →
        ∃ due,
          due ≤ Session.clock pre + Session.ckptIntervalMs ∧
            (∃ wake,
              nextTick
                    (Session.trace step (Session.trace step (boot vt fields metaKv) pre).1
                        (ev :: post)).1 =
                  some wake ∧
                wake ≤ due) ∧
            ∀ now,
              due ≤ now →
                Session.Effect.checkpoint ∈
                  (step
                      (Session.trace step (Session.trace step (boot vt fields metaKv) pre).1
                          (ev :: post)).1
                      (.tick now)).2) ∧
    ∀ (vt : V) (fields metaKv : List (String × String)) (pre post : List Session.Event),
      Session.Effect.checkpoint ∉
          (Session.trace step (Session.trace step (boot vt fields metaKv) pre).1
              (.checkpointFailed :: post)).2 →
        ∃ due,
          due ≤ Session.clock pre + Session.ckptIntervalMs ∧
            (∃ wake,
              nextTick
                    (Session.trace step (Session.trace step (boot vt fields metaKv) pre).1
                        (.checkpointFailed :: post)).1 =
                  some wake ∧
                wake ≤ due) ∧
            ∀ now,
              due ≤ now →
                Session.Effect.checkpoint ∈
                  (step
                      (Session.trace step (Session.trace step (boot vt fields metaKv) pre).1
                          (.checkpointFailed :: post)).1
                      (.tick now)).2

/-! ## What linger says of an ending, and of a send -/

/-- **What linger says of an ending, and of a send, is what happened**, given how linger writes a
name's end record and reads the file at its path (`store`), linger's import (`I`), whose dismissal
of a saved pane leaves its name an end record (`I.dismissal`), linger's client (`K`): how `wait`
decides after a look and how long it lets a name stay held with no daemon answering
(`K.heldNameMs`), how `kill` decides after a look, what `send` answers and says of what it heard
and what a visit does with the bytes at a name's record path; the session's process (`P`), which
tells how long a daemon drains its connections as its session ends and the signals its ending
sends; and the fields `info` and `ls` show of a program's outcome (`outcomeFields`) and of an ending
(`endingFields`), where `afterSave` is what a reader finds once linger saved a record, as
`Session.Record.Kept` speaks of it: a dismissal's record reads back as one, and a wait that reads it
answers that no session has the name; a wait answers an ending it hears or reads as that ending,
fails exactly on an ending linger did not see or on a name held with no daemon answering for
`K.heldNameMs`, looks again on a held name while it may, never fails while the whole stop sequence
could still be ending, and, until its deadline, looks again with no held time to keep at a name a
daemon of another runtime directory holds, which it holds for as long as its session runs there
(`Wait.Heard.elsewhere`); a kill answers done exactly when the session it asked gave the name up,
not done or failed only once `K.heldNameMs` passed since its request was taken, looks again until
then, and answers nothing else while the stop sequence could still be ending; a send answers done
exactly when its daemon confirmed all it wrote, answering with `done` each `info` request it wrote
after its frames, which a daemon does only once it stepped them all, and told it that it dropped
none of their bytes (`Send.Heard`); not done when the daemon told it that it dropped some, or it
knows that not all it was to send was sent; late when the daemon answered nothing in time, so that
nothing was sent; and that it could not find out when it wrote what its daemon did not confirm,
with no drop told; and what it says of each is `Send.says`; a visit shows, tells and discards an
ended session's record, and resumes, or shows when read-only, a saved or running session, or a
name with no record; and the fields of a program's ending are its outcome's, distinct endings
showing distinct fields. A wait decides after each look as the spec's does (`Wait.decide`), giving
up on a held name once the whole stop sequence could be over, `P`'s drain and its ending's waits,
and a visit does with a record's bytes what the spec's does (`Recovery.visit`), reading them as
the spec reads them (`Session.Record.decode`), bytes no record has among them, as a damaged
record's or a newer linger's. -/
@[expose, reducible]
def AnswersTrue {V W : Type} (store : Session.Checkpoint.Store V) (I : Import.Importer W)
    (K : Client.Policy V) (P : Session.Process)
    (outcomeFields : Session.Outcome → List (String × String))
    (endingFields : Session.Ending → List (String × String))
    (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  (∀ (deadline heldSince : Option Nat) (now : Nat),
      store.readRecord (afterSave (store.writeRecord I.dismissal)) = some .dismissed ∧
        Wait.Next.told
            (K.wait deadline heldSince now
              (.recorded (store.readRecord (afterSave (store.writeRecord I.dismissal))))) =
          some .notFound) ∧
    (∀ (readOnly : Bool) (o : Session.Outcome) (n : UInt8) (seen : Option Session.Seen),
      K.visit readOnly (afterSave (store.writeRecord (.ended o))) = [.show, .tell o, .discard] ∧
        K.visit readOnly (afterSave (store.writeRecord (.saved n))) =
          (if readOnly then [.show] else [.resume]) ∧
        K.visit readOnly (afterSave (store.writeRecord (.running seen))) =
          (if readOnly then [.show] else [.resume]) ∧
        K.visit readOnly none = (if readOnly then [.show] else [.resume])) ∧
    (∀ (deadline heldSince : Option Nat) (now : Nat) (e : Session.Ending),
      K.wait deadline heldSince now (.ended e) = .answer (.ended e) ∧
        K.wait deadline heldSince now (.recorded (some e)) = .answer (.ended e)) ∧
    (∀ (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard),
      (Wait.Next.told (K.wait deadline heldSince now heard) = some .failed ↔
          heard = .ended (.program .unknown) ∨
            heard = .recorded (some (.program .unknown)) ∨
            heard = .held ∧ ∃ since, heldSince = some since ∧ since + K.heldNameMs ≤ now) ∧
        (heard = .held →
          (∀ due, deadline = some due → now < due) →
          (∀ since, heldSince = some since → now < since + K.heldNameMs) →
          K.wait deadline heldSince now heard = .again (some (heldSince.getD now))) ∧
        (heard = .held →
          ∀ since,
            heldSince = some since →
              now < since + (P.drainTimeoutMs + (P.ending.map (·.wait)).sum) →
              Wait.Next.told (K.wait deadline heldSince now heard) ≠ some .failed) ∧
        (heard = .elsewhere →
          (∀ due, deadline = some due → now < due) →
          K.wait deadline heldSince now heard = .again none)) ∧
    (∀ (taken now : Nat) (heard : Kill.Heard),
      (Kill.Next.told (K.kill taken now heard) = some .done ↔ heard = .free ∨ heard = .newer) ∧
        (Kill.Next.told (K.kill taken now heard) = some .notDone ↔
          heard = .asked ∧ taken + K.heldNameMs ≤ now) ∧
        (Kill.Next.told (K.kill taken now heard) = some .failed ↔
          heard = .held ∧ taken + K.heldNameMs ≤ now) ∧
        (Kill.Next.told (K.kill taken now heard) = none ↔
          (heard = .asked ∨ heard = .held) ∧ now < taken + K.heldNameMs) ∧
        (now < taken + (P.drainTimeoutMs + (P.ending.map (·.wait)).sum) →
          Kill.Next.told (K.kill taken now heard) = some .done ∨
            Kill.Next.told (K.kill taken now heard) = none)) ∧
    ((∀ dropped, K.send (.confirmed dropped) = if dropped = 0 then .done else .refused) ∧
      K.send .unanswered = .late ∧
      (∀ dropped why, K.send (.cut dropped why) = .refused) ∧
      (∀ dropped why,
        K.send (.unconfirmed dropped why) = if dropped = 0 then .unknown else .refused) ∧
      ∀ name total heard, K.sendSays name total heard = Send.says name total heard) ∧
    (∀ o, endingFields (.program o) = outcomeFields o) ∧
    (∀ e₁ e₂, endingFields e₁ = endingFields e₂ → e₁ = e₂) ∧
    (∀ (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard),
      K.wait deadline heldSince now heard =
        Wait.decide (P.drainTimeoutMs + (P.ending.map (·.wait)).sum) deadline heldSince now heard) ∧
    ∀ (readOnly : Bool) (record : Option (List UInt8)),
      K.visit readOnly record = Recovery.visit readOnly record

/-! ## An attach begins one daemon at most -/

/-- **An attach begins one daemon at most** (`starts_once`), of linger's client `K`: a writable
attach that finds no session at its name, no daemon answering and no ended session to show, begins
a daemon for it, which creates or resumes the session, and none again however often it looks at the
name again, as it does when a daemon hangs up before it says what it is, as one whose program
cannot start does: over any looks, it begins one daemon when a look found no session, and none
otherwise (`Attach.begun`, `K.starts`). -/
@[expose, reducible]
def StartsOnce {V : Type} (K : Client.Policy V) : Prop :=
  ∀ looks : List Bool, Attach.begun K.starts looks false = if looks.contains true then 1 else 0

/-! ## Names and sessions -/

/-- **Names and sessions are one to one** (`names_one_to_one`), given how the operating system
places a name (`placed`, which the world claim `Os.Place.NoReplace` constrains), a names directory
(`Session.Names.Directory`), which tells how a name leads to an ID through the names table
(`resolve`) and an ID to its name (`nameOf`), how a start claims a name and a rename moves one,
`rename`'s plan, the call that places an entry, and a name's entry file and the name it holds, and
linger's targets (`Target.Targets`): how a name is checked and accepted, the one target grammar, how
a command's target is read from its words, how a list of hosts is checked and how a target
splits: in a table linger
keeps (`Session.Names.Wf`), two names that lead to one ID are one, and a name leads to an ID exactly
when the ID shows as that name; with no entries every name leads to its check; a rename of a name to
a free one keeps the table one linger keeps, leads the new name to the session's ID and the old one
elsewhere, and leaves every other name; a start's claim of an unnamed name for a fresh ID unused in
the table does too, the name then leading to the ID; a name an ID shows as is its entry's, or the ID
itself, checked; a rename plans as `Session.Names.Rename.planOf` says; of two placements of a name,
once the first places a file the second fails; a name is accepted exactly as itself, clean text or a
key, a usable name reads back from a command's target words and from its entry file, and clean text
with spaces and symbols is a name; a name checks exactly as itself, when it is a key; a list of
hosts checks exactly as itself, when no host repeats and each is clean; a target is valid exactly by
the one target grammar (`Target.Remote.validOf`); and a target splits at its first `@` as
`Target.Remote.targetOf` splits one of that grammar, its name exact and its host verbatim. -/
@[expose, reducible]
def NamesOneToOne
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat))
    (N : Session.Names.Directory) (T : Target.Targets) : Prop :=
  (∀ t,
      Session.Names.Wf t →
        ∀ a b id,
          (N.resolve t a = some id → N.resolve t b = some id → a = b) ∧
            (N.resolve t a = some id ↔ N.nameOf t id = some a)) ∧
    (∀ a, N.resolve [] a = T.check a) ∧
    (∀ t,
      Session.Names.Wf t →
        ∀ old new id,
          N.resolve t old = some id →
            t.lookup new = none →
            old ≠ new →
            Session.Names.Wf (N.rename t old new id) ∧
              N.resolve (N.rename t old new id) new = some id ∧
              N.resolve (N.rename t old new id) old ≠ some id ∧
              ∀ n, n ≠ old → n ≠ new → N.resolve (N.rename t old new id) n = N.resolve t n) ∧
    (∀ t,
      Session.Names.Wf t →
        ∀ name id,
          N.resolve t name = none →
            Session.Names.Fresh id →
            id ∉ t.map (·.2) →
            Session.Names.Wf (N.claim t name id) ∧
              N.resolve (N.claim t name id) name = some id ∧
              ∀ n, n ≠ name → N.resolve (N.claim t name id) n = N.resolve t n) ∧
    (∀ t id name, N.nameOf t id = some name → (name, id) ∈ t ∨ T.check id = some name) ∧
    (∀ valid oldHeld older newHeld,
      N.renamePlan valid oldHeld older newHeld =
        Session.Names.Rename.planOf valid oldHeld older newHeld) ∧
    (∀ first second names src src' dst file after,
      names src = some file →
        (N.call first).run placed names src dst = some after →
        (N.call second).run placed after src' dst = none) ∧
    (∀ s name,
      (T.accept s = some name ↔ name = s ∧ Target.Name.Accepted s) ∧
        (Target.Name.Usable name →
          T.targetArgs ["--", name] = some (name, []) ∧
            N.entryName (N.entryFile name) = some name)) ∧
    T.accept "build · ✓ tests" = some "build · ✓ tests" ∧
    (∀ s result, T.check s = some result ↔ result = s ∧ Target.Name.Valid s) ∧
    (∀ hosts result,
      T.checkHosts hosts = .ok result ↔
        result = hosts ∧ hosts.Nodup ∧ ∀ x ∈ hosts, Target.Remote.hostClean x = true) ∧
    (∀ target, T.targetValid target = Target.Remote.validOf T.accept target) ∧
    ∀ target, T.parseTarget target = Target.Remote.targetOf T.targetValid target

/-! ## Who owns a session -/

/-- **A session has at most one owner** (`one_owner`), given which lock attempts the operating
system grants, a names directory (`Session.Names.Directory`), which tells how a process decides to
enter a session's lease from the locks it holds and what it leaves of the lock files as it lets a
name's locks go, the session's process (`P`), which tells what a start of a name comes to, how a
daemon decides to run a request's program and to begin it and what the command that asked answers,
and linger's import (`I`), which tells which panes of a tmux-resurrect save it offers, what an
attach or a resume of a saved pane writes and the checkpoint it gives a pane: at every state the
leases reach no two processes have entered leases that share a resource; a start of a name comes to
what `Session.Start.expected` says, a session that holds the name keeping it, a live one before a
saved one (`Session.Start.planOf`), so a program starts only under a name no session holds; a
command says the program started exactly when it runs, and only once a save on disk holds its
session, at every state a request reaches, and at every state where the daemon holds the request's
ticket undecided, its decision with a save on disk and a program that could start runs the program,
so that linger starts what it is asked for; an import offers exactly the panes no record holds, in
their order, and writes a pane's checkpoint only when no record holds its name; a release keeps
every other name's locks and each of the name's that a record still holds
(`Session.Locks.releaseOf`); and a process acts as a session's owner exactly when it holds both its
locks (`Session.Claim.entersOf`), so that a start and an offline read go on once they hold them. -/
@[expose, reducible]
def OneOwner {V : Type} (grant : Session.Claim.State → Nat → Nat → Bool)
    (N : Session.Names.Directory) (P : Session.Process) (I : Import.Importer V) : Prop :=
  (∀ s,
      Session.Claim.Reachable grant N.enters s →
        ∀ (a b resource : Nat) (left right : Session.Claim.Lease),
          s.active a = some left →
            s.active b = some right → left.Uses resource → right.Uses resource → a = b) ∧
    (∀ live saved fails, P.result live saved fails = Session.Start.expected live saved fails) ∧
    (∀ r,
      Session.Start.Reachable P.runs P.begins P.answer r →
        (r.answer = some .started → r.runs = true) ∧
          (r.answer = some .started → r.saved = true) ∧
          (r.answer = some .notStarted → r.runs = false) ∧
          (r.taker = some .daemon →
            r.settled = false →
            ∃ s,
              Session.Start.Step P.runs P.begins P.answer r s ∧ s.saved = true ∧ s.runs = true)) ∧
    (∀ records panes, I.listed records panes = panes.filter fun pane => !records.holds pane.name) ∧
    (∀ records pane contents,
      I.adopt records pane contents =
        if records.holds pane.name then none else some (I.checkpoint pane contents)) ∧
    (∀ records name, N.release records name = Session.Locks.releaseOf records name) ∧
    ∀ socket checkpoint, N.enters socket checkpoint = Session.Claim.entersOf socket checkpoint

/-! ## What linger bounds -/

/-- **What linger bounds**, given how a session boots, loads a handoff and steps, its observations,
the session's process (`Q`), which tells how its daemon polls and decides its off-loop writes,
linger's client (`K`), whose `capture` and `phases` say how a capture of a saved session runs, and
linger's import (`I`), which captures a tmux pane: every state a daemon runs keeps the session's
bounds (`Session.Bounds`); the daemon's off-loop writes coalesce (`Session.Offloop.Coalesces`),
and a write it asks for starts at once while none runs, and otherwise waits in place of any that
waited (`Session.Offloop.askOf`), so that a checkpoint and an end record reach the disk; a capture
holds the name's locks only to read (`Capture.LocksToRead`); the daemon's poll waits until its
earliest deadline (`Session.Poll.timeoutOf`); a pane's capture is at most
`2 * I.captureLimit` bytes, a newline becoming two; and the most of a pane's capture an import
keeps is `Import.Resurrect.captureLimit`, 8 MiB. -/
@[expose, reducible]
def Bounded {V S H P : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × H)) (step : S → Session.Event → S × List (Session.Effect P))
    (peers : S → List Session.Peer) (fields : S → List (String × String))
    (nextTick : S → Option Nat) (Q : Session.Process) (K : Client.Policy V)
    (I : Import.Importer V) : Prop :=
  Session.Bounds boot load step peers fields nextTick ∧
    Session.Offloop.Coalesces Q.ask Q.done ∧
    (∀ (R W : Type) (o : Session.Offloop R W) (w : W), Q.ask o w = Session.Offloop.askOf o w) ∧
    Capture.LocksToRead K.phases K.capture ∧
    (∀ now deadlines, Q.pollTimeout now deadlines = Session.Poll.timeoutOf now deadlines) ∧
    (∀ contents, (I.captureBytes contents).length ≤ 2 * I.captureLimit) ∧
    I.captureLimit = Import.Resurrect.captureLimit

/-! ## What linger waits for -/

/-- **No verdict linger gives rests on a wait shorter than the hang bound, and no wait waits for a
daemon** (`patient`), given the session's process (`P`), which tells how long a starting daemon
waits for its name's locks, a daemon for each probe of the binary an upgrade names, a command for
a daemon's reply, a daemon for a connection it closes to take what it is owed, and an ending for
the session's processes after each of its signals, the names directory (`N`), which tells how
long a rename waits for the names lock another rename holds and what a process does about a
session's lock it tried, from who holds it, linger's client (`K`), which tells how long
`ls --summary` waits for the daemons it asks, `start` for its daemon's report and for the socket
of a daemon it spawned, `upgrade` for its daemon's answer, and a command for a name another
process holds, as an offline reader holds it while it reads, linger's import (`I`), which tells
how long `ls --resurrect` waits for each live daemon and how long each command an import runs may
take, and listings (`L`), which tell what an attached client's sample counts: each of those waits
is at least the hang bound, `Os.hangMs`, past which a silent peer is taken as hung, since a
loaded host slows an answer and never changes it; a process that finds a session's lock held
tries it again only while a process that lets it go holds it, as an offline reader does once it
has read, until the deadline of the read that waits, and gives up at once on a lock a daemon
holds, in whichever runtime directory, since a daemon holds its name for its life and no wait
would end (`Claim.moveOf`); and a sample, whose window is shorter, is a provisional view: a live
row whose daemon gave no answer within it, whose status is unknown, counts what the sample before
counted for its name, so that a late daemon changes no count and is told no second time. -/
@[expose, reducible]
def Patient {V : Type} (P : Session.Process) (N : Session.Names.Directory) (K : Client.Policy V)
    (I : Import.Importer V) (L : Display.Listings) : Prop :=
  Os.hangMs ≤ P.claimWaitMs ∧
    Os.hangMs ≤ P.probeMs ∧
    Os.hangMs ≤ P.replyMs ∧
    Os.hangMs ≤ N.lockWaitMs ∧
    Os.hangMs ≤ K.summaryMs ∧
    Os.hangMs ≤ K.startWaitMs ∧
    Os.hangMs ≤ K.socketWaitCapMs ∧
    Os.hangMs ≤ K.upgradeWaitMs ∧
    Os.hangMs ≤ K.heldNameMs ∧
    Os.hangMs ≤ I.exportMs ∧
    Os.hangMs ≤ I.commandMs ∧
    Os.hangMs ≤ P.drainTimeoutMs ∧
    (∀ send ∈ P.ending, Os.hangMs ≤ send.wait) ∧
    (∀ holder expired, N.onLock holder expired = Session.Claim.moveOf holder expired) ∧
    ∀ (status : List (String × String) → Display.Status.Status)
      (previous : Option (List (String × Display.Status.Attention)))
      (rows : List (List (String × String))),
      L.held status previous rows =
        rows.map fun row =>
          ((row.lookup "name").getD "",
            if row.lookup "state" = some "live" ∧ (status row).state = .unknown then
              (previous.bind fun before => before.lookup ((row.lookup "name").getD "")).getD
                (status row).attention
            else (status row).attention)

/-! ## What a status declares -/

/-- **A status is what its legend declares** (`status_declared`), given statuses
(`Display.Statuses`), which classify a row's status from what it observes and hold the marks and
icons of its two columns, the legend, the summary and the words porcelain gives each attention and
state and reads back, and listings (`Display.Listings`), whose `rowStatus` reads a row's status: a
status is the classification the legend's predicates state
(`Display.Status.Is`), so its attention depends only on asks and unseen lines and its state only
on the lifecycle; each attention has one mark and each state one icon, the one a convention gives
it where one does (`Display.Status.State.conventional`: a check mark for a program that exited 0,
a ballot X for one that failed), no mark is an icon, and no attention marks a blank; each state's
and each attention's word reads back as it; the legend gives each glyph one line, the glyph and
what it means (`Display.Status.legendLine`), under its column's heading; the summary counts
the asks and the unread with their marks; a saved session reads as its ending, and a remote row
through its peer's words, as saved once the peer says its program ended; and a daemon that does
not answer, a live socket that sent nothing, reads `?` with no attention. -/
@[expose, reducible]
def StatusDeclared (S : Display.Statuses) (L : Display.Listings) : Prop :=
  (∀ (o : Display.Status.Obs) (st : Display.Status.Status),
      S.classify o = st ↔ Display.Status.Is st o) ∧
    (∀ a b, S.mark a = S.mark b ↔ a = b) ∧
    (∀ x y, S.icon x = S.icon y ↔ x = y) ∧
    (∀ x c, (x, c) ∈ Display.Status.State.conventional → S.icon x = c) ∧
    (∀ a x, S.mark a ≠ S.icon x) ∧
    S.mark .none = ' ' ∧
    (∀ x, S.ofName (S.name x) = x) ∧
    (∀ a, S.ofAttentionName (S.attentionName a) = a) ∧
    (∃ marks states,
      S.legend = "Attention" :: marks ++ "State" :: states ∧
        (∀ a : Display.Status.Attention,
          a ≠ .none → marks.count (Display.Status.legendLine (S.mark a) a.meaning) = 1) ∧
        (∀ line ∈ marks,
          ∃ a : Display.Status.Attention,
            a ≠ .none ∧ line = Display.Status.legendLine (S.mark a) a.meaning) ∧
        (∀ x, states.count (Display.Status.legendLine (S.icon x) x.meaning) = 1) ∧
        ∀ line ∈ states, ∃ x, line = Display.Status.legendLine (S.icon x) x.meaning) ∧
    (∀ attentions : List Display.Status.Attention,
      S.summary attentions =
        String.intercalate " "
          ((if attentions.count .asked = 0 then []
            else [(toString (attentions.count .asked)).push (S.mark .asked)]) ++
            (if attentions.count .unread = 0 then []
            else [(toString (attentions.count .unread)).push (S.mark .unread)]))) ∧
    (∀ (status : Nat) (st : Display.Status.Status),
      Display.Status.Is (L.rowStatus (.ended status))
          { daemonUp := false, exit := some status, unseen := true } ∧
        (∃ o : Display.Status.Obs,
          o.known = true ∧
            o.daemonUp = false ∧
            Display.Status.Is
              (L.rowStatus (.remote false (S.attentionName st.attention) (S.name st.state))) o) ∧
        (st.state = .exitedOk ∨ st.state = .exitedBad →
          L.rowStatus (.remote false (S.attentionName st.attention) (S.name st.state)) = st)) ∧
    L.rowStatus (.live []) = ⟨.none, .unknown⟩

end Linger.App

namespace Linger.App

/-! ## What the command line means -/

/-- **The command line means one thing**, of the command line `C`, linger's targets `T` and
linger's version: every command line goes where `Entry.Route.of` says; the request of a command
line that reaches the session CLI is its first word's operation; a request takes its operation's
transition (`Api.Request.act`); a command answers what is true of what it found
(`Api.Found.answer`); what a command says is `linger: ` and the text on a line of its own, which
starts a line on a terminal it has just handed back; each operation has one word, and no other
word names it; the table lists each operation once, in order; help lists each command's line, in
table order; each word of the table names its own command, and its line begins with it and a
space; the version line names linger's version, this build and the protocol version `serve`
speaks; each command line `Api.Request.argv` writes, of a request it writes as it is
(`Api.Request.Spelled`), parses as that request, so that what a user types as help spells it
makes the request it names; the table is the spec's (`Commands.table`), and so is each command's
line in help (`Commands.helpLine`): its word and its arguments, then its summary from
`Commands.summaryColumn` on, at least two spaces after them; and so are the usage error a command
prints when its words make no request (`Commands.usageLine`), its word and its arguments, and why
it says they make none when that line alone does not (`Api.complaint`, of the operands `T` reads,
`Target.Targets.targetArgs`): that a read-only attach takes no command, or that a size is outside
1 to 1000. -/
@[expose, reducible]
def CliOneMeaning (C : Cli) (T : Target.Targets) (versionNumber : String) : Prop :=
  C.route = Entry.Route.of ∧
    (∀ args argv request,
      Entry.Route.of args = .session argv →
        C.parse argv = some request → (C.lookup (argv.headD "")).map (·.op) = some request.op) ∧
    C.plan = Api.Request.act ∧
    C.answer = Api.Found.answer ∧
    (∀ said : Api.Said,
      C.render said = (if said.fresh then "\r\n" else "") ++ "linger: " ++ said.text ++ "\n") ∧
    (∀ op : Commands.Op,
      ∃ word,
        (C.lookup word).map (·.op) = some op ∧
          ∀ other, (C.lookup other).map (·.op) = some op → other = word) ∧
    C.table.map (·.op) = Commands.Op.all ∧
    C.helpLines = C.table.map C.helpLine ∧
    (∀ command ∈ C.table,
      C.lookup command.word = some command ∧
        ∃ rest, C.helpLine command = command.word ++ " " ++ rest) ∧
    C.versionLine =
      "linger " ++ versionNumber ++ " build " ++ toString C.build ++ " serve " ++
        Serve.protocolVersion ∧
    (∀ request, Api.Request.Spelled request → C.parse request.argv = some request) ∧
    C.table = Commands.table ∧
    C.helpLine = Commands.helpLine ∧
    C.usageLine = Commands.usageLine ∧ C.complaint = Api.complaint T.targetArgs

end Linger.App

namespace Linger.App.Signals

/-- The status a program that could not start gives, as a shell or `env -C` reports it: 125 when
its directory cannot be entered, 127 when no program of its name is found, and 126 when the
program cannot be run. -/
@[expose]
def startStatus : Session.Spawn.Failure → UInt8
  | .directory _ => 125
  | .notFound _ => 127
  | .notRunnable _ => 126

/-- Every exit status and every environment variable linger reads means what its standard says:
each answer's code on the command line `C` (`Os.Answer.standard`), the status of a program that
could not start in the session's process `P` (`startStatus`), and in the environment policy `E`,
NO_COLOR and TERM (`Os.Env.colorOf`), SHELL (`Os.Env.shellPolicy`), LINGER_NO_DETACH_KEY
(`Os.Env.detachPolicy`), and HOME, for the remote hosts file (`Os.Env.remotesOf`) and for where a
resume runs (`Os.Env.resumeOf`). -/
@[expose, reducible]
def Standard (C : Cli) (P : Session.Process) (E : Os.Env.Policy) : Prop :=
  C.code = Os.Answer.standard ∧
    P.failureStatus = startStatus ∧
    E.withColor = Os.Env.colorOf ∧
    E.shellOf = Os.Env.shellPolicy ∧
    E.detachEnabled = Os.Env.detachPolicy ∧
    E.remotesFile = Os.Env.remotesOf ∧ E.resumeDir = Os.Env.resumeOf

end Linger.App.Signals

namespace Linger.App

/-! ## What linger writes to a terminal -/

/-- **Everything linger writes to a terminal is clean text** (`Display.Clean`), given listings
(`Display.Listings`), which lay out a row, print rows and write a notification, and what `serve`
reads and writes as JSON (`Serve.Json`), whose records `serve` and `ls --porcelain` give; how a
session boots, loads a handoff and steps, and what its
`info` replies say; a chooser (`Selector.Machine`), which steps on a key, enters with its first
listing, lists its rows again, paints them and takes the terminal and gives it back with its two
sequences; and how the terminal toolkit writes a title, a title's update, a screen's text, its
history and the sequence that leaves it: a row's text is printable (`Display.Printable`), and a
listing and a notification are clean; each key and field of a record is printable, so of the
characters JSON escapes it holds only the line and paragraph separators; at every state a daemon
runs, its `info` reply is the UTF-8 of tabs, newlines and printable characters; at every state a
chooser holds (`Selector.Picker.Reached`), each frame and each of its rows is clean, and so is an
update to clean rows; and so are the chooser's two sequences, titles and their updates, a screen's
text, its history and the leave sequence. -/
@[expose, reducible]
def WritesClean {V S W F : Type} (L : Display.Listings) (J : Serve.Json)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Session.Event → S × List F)
    (infoText : S → List UInt8) (Sel : Selector.Machine) (titleAnsi : String → List UInt8)
    (titleUpdate : V → String → List UInt8) (screenText history : V → List UInt8)
    (leaveAnsi : List UInt8) : Prop :=
  (∀ width layout info, ∀ c ∈ L.rowText width layout info, Display.Printable c) ∧
    (∀ withColor width rows, Display.Clean (L.terminalListing withColor width rows)) ∧
    (∀ rows record (key : String) (field : Display.Listing.Field),
      record ∈ J.records rows →
        record[key]? = some field → ∀ c ∈ key.toList ++ field.render.toList, Display.Printable c) ∧
    (∀ name notice, Display.Clean (L.notification name notice)) ∧
    (∀ (o : Session.Origin V) pre s,
      Session.reach boot load step o pre = some s →
        ∃ cs : List Char,
          infoText s = cs.flatMap String.utf8EncodeChar ∧
            ∀ c ∈ cs, c = '\t' ∨ c = '\n' ∨ Display.Printable c) ∧
    Selector.Picker.Reached Sel.step Sel.enter Sel.relist
      (fun s =>
        ∀ snapshot statusOf loaded withColor savedTmux remoteAge cols rows,
          Display.Clean
              (Sel.frame s snapshot statusOf loaded withColor savedTmux remoteAge cols rows) ∧
            ∀
              row ∈
                Sel.frameRows s snapshot statusOf loaded withColor savedTmux remoteAge cols rows,
              Display.Clean row) ∧
    (∀ before after, (∀ row ∈ after, Display.Clean row) → Display.Clean (Sel.update before after)) ∧
    Display.Clean Sel.enterAnsi ∧
    Display.Clean Sel.exitAnsi ∧
    (∀ title, Display.Clean (titleAnsi title)) ∧
    (∀ v title, Display.Clean (titleUpdate v title)) ∧
    (∀ v, Display.Clean (screenText v)) ∧ (∀ v, Display.Clean (history v)) ∧ Display.Clean leaveAnsi

/-! ## What an upgrade carries over -/

/-- **An attach hands a daemon over exactly when it may**, as `plan` decides it of an attach's
mode, the attaching binary's build `b` and the daemon's `info` answer: it plans the handover
exactly when it is writable and the daemon can hand its session to this binary and is of an older
build; and after a writable attach of a daemon that can hand over, the daemon is of this build or
a later one, or the attach planned the handover and the daemon did not take it, which leaves its
build as it was. -/
@[expose, reducible]
def Handover.Exact (plan : Session.Mode → Nat → List (String × String) → Handover.Plan) : Prop :=
  ∀ (mode : Session.Mode) (b : Nat) (info : List (String × String)) (took : Bool),
    (plan mode b info = .handOver ↔
        mode = .writable ∧
          (Handover.Daemon.ofInfo info).hands = true ∧
          (Handover.Daemon.ofInfo info).older b = true) ∧
      (mode = .writable →
        (Handover.Daemon.ofInfo info).hands = true →
        (∃ n,
            Handover.after (plan mode b info) took (Handover.Daemon.ofInfo info) b = some n ∧
              b ≤ n) ∨
          plan mode b info = .handOver ∧
            took = false ∧
            Handover.after (plan mode b info) took (Handover.Daemon.ofInfo info) b =
              (Handover.Daemon.ofInfo info).build)

/-- **An upgrade carries the session over, and its new image goes on as the old one would**,
given the terminal's operations, the states its decoder's door admits (`decodable`) and whether
its parser holds no partial sequence (`quiet`), how a session boots, loads a handoff, steps and
saves a handoff, what a session shows (its terminal, its record fields, its `info` answer, the
status it has seen, its connections, when it asks to be woken and its scanner), the session's
process (`P`), which tells whether a binary takes a handoff, whether an upgrade proceeds and the
descriptors an upgrade's exec keeps, linger's client (`K`), whose `handover` plans what an attach
does with a daemon, and how an exec treats the descriptors it keeps (`exec`): a daemon saves a
handoff exactly when the handoff loses nothing, the session unended, its terminal quiet and no
input owed to its program; from a boot whose terminal a live session can hold, or from a handoff,
the bytes it saves load back to the world it saved, and the new image then asks for the effects
the old one would ask for on every later trace of events and shows after it what the old one would
show; a binary takes a handoff exactly when its own load resumes a session from it; an upgrade
proceeds exactly when the binary names the format this version writes and answers that it takes
the handoff; the exec keeps every descriptor the handoff names; and an attach hands a daemon over
exactly when it may (`Handover.Exact`). -/
@[expose, reducible]
def UpgradeContinues {V S F : Type} (init : Nat → Nat → V) (feed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V) (quiesce : V → V) (decodable : V → Prop) (quiet : V → Bool)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × Session.Handoff.World)) (step : S → Session.Event → S × List F)
    (save : S → Session.Handoff.World → Option (List UInt8)) (terminal : S → V)
    (fieldList infoFields : S → List (String × String)) (seen : S → Session.Seen)
    (peers : S → List Session.Peer) (nextTick : S → Option Nat)
    (scanner : S → Terminal.Mediation.Scan) (P : Session.Process) (K : Client.Policy V)
    (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat) : Prop :=
  (∀ (o : Session.Origin V) (pre : List Session.Event) (w : Session.Handoff.World),
      (Session.saveAt boot load step save o pre w).isSome =
        ((Session.reach boot load step o pre).any
            (fun s => quiet (terminal s) && Session.Trace.unended pre) &&
          w.ptyIn.isEmpty)) ∧
    (∀ (o : Session.Origin V),
      o.holds (Terminal.Vt.Live init feed resize quiesce decodable) →
        ∀ (pre rest : List Session.Event) (w : Session.Handoff.World),
          (Session.saveAt boot load step save o pre w).map (fun b => (load b).map Prod.snd) =
              (Session.saveAt boot load step save o pre w).map (fun _ => some w) ∧
            (Session.saveAt boot load step save o pre w).map
                (fun b => Session.traceAfter boot load step (.handed b) [] rest) =
              (Session.saveAt boot load step save o pre w).map
                (fun _ => Session.traceAfter boot load step o pre rest) ∧
            (Session.saveAt boot load step save o pre w).map
                (fun b =>
                  (Session.reach boot load step (.handed b) rest).map fun s =>
                    (terminal s, fieldList s, infoFields s, seen s, peers s, nextTick s,
                      scanner s)) =
              (Session.saveAt boot load step save o pre w).map
                (fun _ =>
                  (Session.reach boot load step o (pre ++ rest)).map fun s =>
                    (terminal s, fieldList s, infoFields s, seen s, peers s, nextTick s,
                      scanner s))) ∧
    (∀ (bytes : List UInt8), P.takes bytes = (load bytes).isSome) ∧
    (∀ (reported : Option (List Nat)) (taken : Option Bool),
      P.proceeds reported taken = true ↔
        (∃ formats, reported = some formats ∧ Session.Handoff.version ∈ formats) ∧
          taken = some true) ∧
    (∀ (pid : Nat) (w : Session.Handoff.World),
      w.fds.all (exec pid [w.childPid] (P.kept w)).2.2.contains = true) ∧
    Handover.Exact K.handover

/-! ## What each listing shows -/

/-- **Each listing shows exactly its records' fields**, given listings (`Display.Listings`), which
give a row's fields of a session's `info` answer and its socket's name, a row's status, a terminal
listing, a row's text, its caption, its program, its columns and its cells, and `ls --porcelain`'s
text; statuses (`Display.Statuses`), which hold the attention marks, the status icons and the names
they read back from, and classify an observation; the character a listing shows for one it may not
print and each character's width; what `serve` reads and writes as JSON (`Serve.Json`), whose
records it gives of a listing's rows, and the JSON lines that hold them; a chooser
(`Selector.Machine`), which reads that text and shows the fields of a target; linger's targets,
whose `targetValid` says which words are targets; and linger's import (`I`), which tells what a
pane's dismissal leaves and the panes a listing shows: a row's fields are its socket's name, under
`name`, and then every field of its session's answer but a `name`, in order; a row's text reads only
the keys a listing shows (`Display.Listing.sources`), begins with its attention mark, its status
icon and its name, and is no wider than its width, or the four columns before its name and the name;
its columns lay out its text, padded with blanks, each as wide as the layout's span when the name
fits its column, the first two its mark and its icon, each with a blank; a cell reads only its
sources (`Display.Listing.cellSources`); the caption is the one the specification gives
(`Display.Listing.caption`), the title, else the status text, else the description, and never holds
its program's command; `serve`'s records are the rows' fields, each character as a listing shows it,
and porcelain is those records, one JSON line each; the chooser reads from porcelain the targets of
the records and each one's fields, when each record's key is a target and no two are the same; a
pane's dismissal records the pane's end and touches no socket, checkpoint, entry or notification
socket, so that a later listing that keeps that end does not show the pane; each attention and state
is the status of some observation; a row's status is the one its statuses give it, by where it came
from (`Display.Statuses.ofRow`); a terminal listing prints each row's text in the view's layout
(`Display.Listing.Layout.of`), within the terminal's width when it is known, on a line of its own,
or `no sessions` when there is no row (`Display.Listing.printed`), and, when it colors, those bytes
with styles among them (`Display.unstyled`); a row's program is the one the specification gives
(`Display.Listing.program`), its foreground program, unless the caption holds that program's
command; a row's text within a width is its text, its four columns before its name and the name
whole, and then what follows them cut to the room the width leaves (`Display.Listing.clip`); the
columns after a row's name are its cells, each cut to its column's width and padded to it
(`Display.Listing.padTo`), between two blanks, each character as a listing shows it, and nothing for
a column of width zero; a row's cells are, each of its own fields (`Display.Listing.only`), its
caption cell, of its caption (`Display.Listing.captionCell`), its program, its directory cell, of
its caption (`Display.Listing.dirCell`), its age cell (`Display.Listing.ageCell`) and its watchers
cell (`Display.Listing.watchCell`), each state and attention as its statuses read it; its name
column is its name, padded to the column's width, each character as a listing shows it; a row's
text without a width is its columns, the four before its name and the name as they are, then what
follows them without its trailing blanks; and a terminal listing in color is the plain one with
each row's attention mark in its attention's style and its state icon in its state's
(`Display.Listing.badges`), each between the sequence that selects the style and the one that
resets every attribute, and no other character styled (`Display.Listing.styled`). -/
@[expose, reducible]
def ListingExact {V : Type} (L : Display.Listings) (S : Display.Statuses) (textChar : Char → Char)
    (charWidth : Char → Nat) (J : Serve.Json) (encodeLines : Array Serve.Record → String)
    (Sel : Selector.Machine) (T : Target.Targets) (I : Import.Importer V) : Prop :=
  (∀ socketName info,
      L.rowFields socketName info = ("name", socketName) :: info.filter (·.1 != "name")) ∧
    (∀ width layout info info',
      (∀ key ∈ Display.Listing.sources, info.lookup key = info'.lookup key) →
        L.rowText width layout info = L.rowText width layout info') ∧
    (∀ info : List (String × String),
      L.caption info = Display.Listing.caption info ∧
        (L.program info = "" ∨
          ¬(Display.Listing.command (L.program info)).toList <:+: (L.caption info).toList)) ∧
    (∀ width layout (info : List (String × String)),
      (S.mark (S.ofAttentionName ((info.lookup "attention").getD "")) ::
            ' ' ::
            S.icon (S.ofName ((info.lookup "status").getD "")) ::
            ' ' :: ((info.lookup "name").getD "").toList.map textChar <+:
          L.rowText width layout info) ∧
        ∀ w,
          width = some w →
            ((L.rowText width layout info).map charWidth).sum ≤
              max w (4 + (((info.lookup "name").getD "").toList.map charWidth).sum)) ∧
    (∀ (layout : Display.Listing.Layout) (info : List (String × String)),
      (∃ blanks : List Char,
          (∀ c ∈ blanks, c = ' ') ∧
            (L.columns layout info).flatten = L.rowText none layout info ++ blanks) ∧
        ((((info.lookup "name").getD "").toList.map charWidth).sum ≤ layout.nameCol →
          (L.columns layout info).map (fun part => (part.map charWidth).sum) = layout.spans)) ∧
    (∀ i (info info' : List (String × String)),
      (∀ key ∈ Display.Listing.cellSources.getD i [], info.lookup key = info'.lookup key) →
        (L.cells info)[i]? = (L.cells info')[i]?) ∧
    (∀ rows,
      J.records rows =
          rows.map
            (fun row =>
              Display.Listing.Record.ofRow
                (row.map fun field => (field.1.map textChar, field.2.map textChar))) ∧
        L.porcelain rows = encodeLines (J.records rows).toArray) ∧
    (∀ rows,
      (∀ record ∈ J.records rows, T.targetValid (Serve.Record.key record) = true) →
        ((J.records rows).map Serve.Record.key).Nodup →
        ∃ snapshot,
          Sel.parseSnapshot (L.porcelain rows) = .ok snapshot ∧
            snapshot.candidates = (J.records rows).map Serve.Record.key ∧
            ∀ record ∈ J.records rows,
              Sel.row snapshot (Serve.Record.key record) = Display.Listing.Record.fields record) ∧
    (∀ (saved later : Session.Records) (pane : Import.Resurrect.Pane)
      (panes : List Import.Resurrect.Pane),
      (∀ name ∈ (I.dismiss saved pane.name).endings, name ∈ later.endings) →
        (I.dismiss saved pane.name).sockets = saved.sockets ∧
          (I.dismiss saved pane.name).checkpoints = saved.checkpoints ∧
          (I.dismiss saved pane.name).entries = saved.entries ∧
          (I.dismiss saved pane.name).notifies = saved.notifies ∧
          (∀ name,
            name ∈ (I.dismiss saved pane.name).endings ↔ name = pane.name ∨ name ∈ saved.endings) ∧
          pane ∉ I.listed later panes) ∧
    (∀ a s, ∃ o, S.classify o = { attention := a, state := s }) ∧
    (∀ (layout : Display.Listing.Layout) (info : List (String × String)),
      (L.columns layout info).take 2 =
        [[S.mark (S.ofAttentionName ((info.lookup "attention").getD "")), ' '],
          [S.icon (S.ofName ((info.lookup "status").getD "")), ' ']]) ∧
    (∀ row, L.rowStatus row = S.ofRow row) ∧
    (∀ width rows,
      L.terminalListing false width rows =
          Display.Listing.printed
            (L.rowText width (Display.Listing.Layout.of charWidth L.cells rows width.isSome)) rows ∧
        Display.unstyled (L.terminalListing true width rows) = L.terminalListing false width rows) ∧
    (∀ info : List (String × String), L.program info = Display.Listing.program info) ∧
    (∀ w layout (info : List (String × String)),
      L.rowText (some w) layout info =
        (L.rowText none layout info).take (4 + ((info.lookup "name").getD "").length) ++
          Display.Listing.clip charWidth
            (w - 4 - (((info.lookup "name").getD "").toList.map charWidth).sum)
            ((L.rowText none layout info).drop (4 + ((info.lookup "name").getD "").length))) ∧
    (∀ (layout : Display.Listing.Layout) (info : List (String × String)),
      (L.columns layout info).drop 3 =
        layout.widths.zipIdx.map fun wi =>
          (if wi.1 = 0 then []
              else
                ' ' ::
                    Display.Listing.padTo charWidth wi.1
                      (Display.Listing.clip charWidth wi.1 ((L.cells info).getD wi.2 "").toList) ++
                  [' ']).map
            textChar) ∧
    (∀ info : List (String × String),
      L.cells info =
        [Display.Listing.captionCell S.ofName S.ofAttentionName
            (L.caption (Display.Listing.only (Display.Listing.cellSources.getD 0 []) info))
            (Display.Listing.only (Display.Listing.cellSources.getD 0 []) info),
          L.program (Display.Listing.only (Display.Listing.cellSources.getD 1 []) info),
          Display.Listing.dirCell
            (L.caption (Display.Listing.only (Display.Listing.cellSources.getD 2 []) info))
            (Display.Listing.only (Display.Listing.cellSources.getD 2 []) info),
          Display.Listing.ageCell S.ofName
            (Display.Listing.only (Display.Listing.cellSources.getD 3 []) info),
          Display.Listing.watchCell
            (Display.Listing.only (Display.Listing.cellSources.getD 4 []) info)]) ∧
    (∀ (layout : Display.Listing.Layout) (info : List (String × String)),
      (L.columns layout info)[2]? =
        some
          ((Display.Listing.padTo charWidth layout.nameCol
                ((info.lookup "name").getD "").toList).map
            textChar)) ∧
    (∀ (layout : Display.Listing.Layout) (info : List (String × String)),
      L.rowText none layout info =
        (L.columns layout info).flatten.take (4 + ((info.lookup "name").getD "").length) ++
          (((L.columns layout info).flatten.drop
                  (4 + ((info.lookup "name").getD "").length)).reverse.dropWhile
              (· == ' ')).reverse) ∧
    ∀ width rows,
      L.terminalListing true width rows =
        Display.Listing.styled (Display.Listing.badges S.ofAttentionName S.ofName)
          (L.rowText width (Display.Listing.Layout.of charWidth L.cells rows width.isSome)) rows

/-! ## Views that change only when their meaning does -/

/-- **Each view changes only when its meaning does**, given a chooser (`Selector.Machine`), which
steps, enters with a first listing and lists again, paints frames, their rows and the update between
two of them, says when its listings query remote hosts and keeps the rows a listing found no answer
for, the terminals it draws on (`ready`), how such a terminal takes bytes and shows a row and its
size, a session's step and the status it has seen, and listings (`Display.Listings`), which compose
a title, give the alerts of a listing and the notification of each, sort its rows and order names:
at every state a chooser holds, a relisting keeps the order of the rows still listed and adds the
new ones after them, unless it resorts, and keeps the query and whether it offers creation, taking
the descriptions it is given, and the cursor on the row of the target it was on while the rows the
state shows (`Selector.Picker.rows`) still hold it, and otherwise where it was, within those rows,
and entering keeps the order shown, adds the new rows after it and keeps the query and whether it
offers creation, taking the descriptions it is given, with the cursor on the focus when the query
is empty and the focus is listed, and on the first row otherwise; at every two states
a chooser holds, the update between their frames brings a ready terminal from the first frame to the
second, leaves each row the two frames share as it was, and costs no more than a cursor move and the
row for each row that changed; a listing queries remote hosts exactly when every event before it was
a key, so before the first listing, or a refresh key came since the last one; ticks leave the status
a session has seen alone, at every state; a title keeps its end for the attention summary; an alert
names each session, other than one's own, whose ask began after the client attached and after every
ask of it the client knew of, once when the listing names each session once; a sort keeps the rows,
puts those that need attention first, keeps each row's place when no row's attention changed and
every live row stays live, puts no ended row above a live one of its attention, and orders the rows
by attention, then lifecycle, then as they were listed; names compare as a strict total order that
reads numbers by value; a later listing shows each live target it found no answer for (`live`,
`unknown`), which the snapshot shown before it listed, with that snapshot's row, so that a late
daemon's row keeps what it last answered and its place in a sort, and every other row as it was
listed; an alert's notification is one OSC 9 of the session's name and its notice, or `bell`, as a
title shows text (`Display.noticeText`); a title is the session's name as a title shows it, then
as much of the application's title as leaves room for the summary, then the summary
(`Display.Title.composed`); and names compare as people read them (`Display.View.before`). -/
@[expose, reducible]
def ViewsStable {T Row S F : Type} (Sel : Selector.Machine) (ready : T → Prop)
    (feed : T → List UInt8 → T) (getRow : T → Nat → Row) (colCount rowCount : T → Nat)
    (sessionStep : S → Session.Event → S × List F) (seen : S → Session.Seen)
    (L : Display.Listings) : Prop :=
  Selector.Picker.Reached Sel.step Sel.enter Sel.relist
      (fun s =>
        ∀ resort ordered descriptions,
          (Sel.relist s resort ordered descriptions).candidates =
              (if resort then ordered
              else
                s.candidates.filter (fun t => ordered.contains t) ++
                  ordered.filter fun t => !s.candidates.contains t) ∧
            (Sel.relist s resort ordered descriptions).query = s.query ∧
            (Sel.relist s resort ordered descriptions).descriptions = descriptions ∧
            (Sel.relist s resort ordered descriptions).allowCreate = s.allowCreate ∧
            (Sel.relist s resort ordered descriptions).cursor =
              ((Selector.Picker.rows (Sel.relist s resort ordered descriptions)).findIdx?
                    fun item =>
                    some item.target ==
                      ((Selector.Picker.rows s)[s.cursor]?).map Selector.Picker.Item.target).getD
                (min s.cursor
                  ((Selector.Picker.rows (Sel.relist s resort ordered descriptions)).length - 1))) ∧
    Selector.Picker.Reached Sel.step Sel.enter Sel.relist
      (fun s =>
        ∀ shown focus ordered descriptions,
          (Sel.enter s shown focus ordered descriptions).candidates =
              shown.filter (fun t => ordered.contains t) ++
                ordered.filter (fun t => !shown.contains t) ∧
            (Sel.enter s shown focus ordered descriptions).query = s.query ∧
            (Sel.enter s shown focus ordered descriptions).descriptions = descriptions ∧
            (Sel.enter s shown focus ordered descriptions).allowCreate = s.allowCreate ∧
            (∀ t,
              focus = some t →
                s.query = "" →
                t ∈ ordered →
                (Sel.enter s shown focus ordered
                        descriptions).candidates[(Sel.enter s shown focus ordered
                        descriptions).cursor]? =
                  some t) ∧
            ((∀ t, focus = some t → s.query = "" → t ∉ ordered) →
              (Sel.enter s shown focus ordered descriptions).cursor = 0)) ∧
    Selector.Picker.Reached Sel.step Sel.enter Sel.relist
      (fun sa =>
        Selector.Picker.Reached Sel.step Sel.enter Sel.relist fun sb =>
          ∀ (na nb : Selector.Picker.Snapshot) (fa fb : String → Display.Status.Status)
            (la ca ta lb cb tb : Bool) (aa ab : Option Nat) (v : T),
            ready v →
              (∀ y < rowCount v,
                  getRow
                      (feed (feed v (Sel.frame sa na fa la ca ta aa (colCount v) (rowCount v)))
                        (Sel.update (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))
                          (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))))
                      y =
                    getRow (feed v (Sel.frame sb nb fb lb cb tb ab (colCount v) (rowCount v))) y) ∧
                (∀ y < rowCount v,
                  (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))[y]? =
                      (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))[y]? →
                    getRow
                        (feed v
                          (Sel.update (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))
                            (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))))
                        y =
                      getRow v y) ∧
                (Sel.update (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))
                      (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))).length ≤
                  ((List.range
                          (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v)).length).map
                      fun y =>
                      if
                          (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))[y]? =
                            (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))[y]? then
                        0
                      else
                        (Display.digits (y + 1)).length + 5 +
                          ((Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))[y]?.getD
                              []).length).sum) ∧
    (∀ events : List Selector.Picker.Event,
      Selector.Picker.due Sel.fetch events = true ↔
        (∀ e ∈ events, e.isKey = true) ∨
          Selector.Picker.Event.key .refresh ∈
            events.reverse.takeWhile Selector.Picker.Event.isKey) ∧
    (∀ (s : S) (times : List Nat),
      seen (Session.trace sessionStep s (times.map Session.Event.tick)).1 = seen s) ∧
    (∀ (session application summary : String) (capacity : Nat),
      L.compose session application summary capacity =
        L.compose session application ""
            (capacity - (if summary.isEmpty then "" else " · " ++ summary).length) ++
          (if summary.isEmpty then "" else " · " ++ summary)) ∧
    (∀ (since : Nat) (known : List (String × Nat)) (current : List (String × Option Nat))
      (own name : String),
      (name ∈ L.announce since known current own ↔
          name ≠ own ∧
            ∃ start,
              (name, some start) ∈ current ∧
                since < start ∧ ∀ before, (name, before) ∈ known → before < start) ∧
        ((current.map (·.1)).Nodup → (L.announce since known current own).Nodup)) ∧
    (∀ {α : Type} (status : α → Display.Status.Status) (rows : List α),
      (L.sort status rows).Perm rows ∧
        ∃ first rest,
          L.sort status rows = first ++ rest ∧
            (∀ x ∈ first, (status x).attention ≠ .none) ∧
            ∀ x ∈ rest, (status x).attention = .none) ∧
    (∀ {α : Type} (status status' : α → Display.Status.Status) (rows : List α),
      (∀ x ∈ rows,
          status x = status' x ∨
            (status x).attention = (status' x).attention ∧
              ((status x).state = .working ∨
                (status x).state = .paused ∨
                (status x).state = .errored ∨ (status x).state = .idle) ∧
              ((status' x).state = .working ∨
                (status' x).state = .paused ∨
                (status' x).state = .errored ∨ (status' x).state = .idle)) →
        L.sort status rows = L.sort status' rows) ∧
    (∀ {α : Type} (status : α → Display.Status.Status) (rows first rest : List α),
      L.sort status rows = first ++ rest →
        ∀ x ∈ first,
          ((status x).state = .exitedOk ∨
              (status x).state = .exitedBad ∨ (status x).state = .resumable) →
            ∀ y ∈ rest,
              (status y).attention = (status x).attention →
                ¬((status y).state = .errored ∨
                    (status y).state = .working ∨
                    (status y).state = .paused ∨ (status y).state = .idle)) ∧
    (∀ {α : Type} (status : α → Display.Status.Status) (earlier : α → α → Prop) (rows : List α),
      rows.Pairwise earlier →
        (L.sort status rows).Perm rows ∧
          (L.sort status rows).Pairwise fun a b =>
            Display.View.needs (status a).attention < Display.View.needs (status b).attention ∨
              Display.View.needs (status a).attention = Display.View.needs (status b).attention ∧
                (Display.View.lifecycle (status a).state < Display.View.lifecycle (status b).state ∨
                  Display.View.lifecycle (status a).state =
                      Display.View.lifecycle (status b).state ∧
                    earlier a b)) ∧
    (∀ a b c : String,
      L.before a a = false ∧
        (L.before a b = true → L.before b c = true → L.before a c = true) ∧
        (a ≠ b → L.before a b = true ∨ L.before b a = true)) ∧
    (∀ (p q : String) (n m : Nat),
      n < m →
        (∀ c, p.toList.getLast? = some c → c.isDigit = false) →
        (∀ c, q.toList.head? = some c → c.isDigit = false) →
        L.before (p ++ toString n ++ q) (p ++ toString m ++ q) = true) ∧
    (∀ (previous incoming : Selector.Picker.Snapshot) (status : String → Display.Status.Status),
      Sel.hold previous incoming status =
        { incoming with
          records :=
            incoming.records.map fun record =>
              (record.lookup "name").elim record fun target =>
                if
                    record.lookup "state" = some "live" ∧
                      (status target).state = .unknown ∧ target ∈ previous.candidates then
                  Sel.row previous target
                else record }) ∧
    (∀ name notice : String,
      L.notification name notice = (Display.Piece.notify (Display.noticeText name notice)).bytes) ∧
    (∀ (session application summary : String) (capacity : Nat),
      L.compose session application summary capacity =
        Display.Title.composed session application summary capacity) ∧
    L.before = Display.View.before

end Linger.App
