module

public import Linger.Display.CoreSpec
public import Linger.App.CoreSpec.Commands
public import ExactJSON.Value
public import ExactJSONRPC.Spec

public section

/-! # What linger writes a host's `serve`

The base64 `serve` carries bytes in, the JSON of a method's params, JSON-RPC's request and
notification, how linger reads a response and a notification of `serve`'s, and the lines linger
writes a remote host's `serve` of them, each with the writer it is given: a call's handshake and
the call, an attach's and a table's conversation, a control forwarded to the host and an attach's
leaving. `Linger.App.CoreSpec`, which imports this module, states that linger's remote client
writes them with ExactJSON's canonical text (`OneRequest`). -/

namespace Linger.App.Serve

open ExactJSON (Value)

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

/-- A key event as `session/keys` carries it, an object of one member that names its kind: a key,
by its name (`Stroke.nameOf`), with the modifiers held; a mouse event, by its action and its button
(`Stroke.actionOf`, `Stroke.buttonOf`), with its cell's column and row, from 0, as a frame's cursor
counts them, the modifiers held and, when the client knows it, its position in pixels; or a paste
of text. A modifier left out is not held. -/
inductive Stroke where
  /-- A key: whether Alt and Ctrl are held, its name and whether Shift is held. -/
  | key (alt? : Option Bool) (ctrl? : Option Bool) (name : String) (shift? : Option Bool)
  /-- A mouse event: its action, whether Alt is held, its button, its cell's column, whether Ctrl
  is held, its cell's row, whether Shift is held, and its column and row in pixels, from 0 at the
  top left of the terminal's text area, both or neither. -/
  |
  mouse (action : String) (alt? : Option Bool) (button : String) (col : Nat) (ctrl? : Option Bool)
    (row : Nat) (shift? : Option Bool) (x? : Option Nat) (y? : Option Nat)
  /-- A paste of text. -/
  | paste (text : String)
  deriving DecidableEq, Repr

/-- `session/keys`'s params: the key events, in order, and the attach or the table they go to. -/
structure Strokes where
  /-- The key events, in order. -/
  events : List Stroke
  /-- The attach or the table, by the id of the request that opened it. -/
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

/-- Whether a name is one a client may give is decided: its size, and each of its characters. -/
instance ClientName.decidable (name : String) : Decidable (ClientName name) :=
  inferInstanceAs
    (Decidable (name.toUTF8.size ≤ clientNameBytes ∧ ∀ c ∈ name.toList, Display.Printable c))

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

/-- A key event as JSON: `{"key": {...}}`, `{"mouse": {...}}` or `{"paste": {"text"}}`, the
object of its kind's members by increasing key, a modifier left out when absent. -/
@[expose]
def Stroke.json : Stroke → Value
  | .key alt? ctrl? name shift? =>
    .table
      #[("key",
          .table
            (optional "alt" Value.boolean alt? ++ optional "ctrl" Value.boolean ctrl? ++
                [("name", Value.string name)] ++
                optional "shift" Value.boolean shift?).toArray)]
  | .mouse action alt? button col ctrl? row shift? x? y? =>
    .table
      #[("mouse",
          .table
            ([("action", Value.string action)] ++ optional "alt" Value.boolean alt? ++
                [("button", Value.string button), ("col", Value.integer col)] ++
                optional "ctrl" Value.boolean ctrl? ++
                [("row", Value.integer row)] ++
                optional "shift" Value.boolean shift? ++
                optional "x" (fun x : Nat => Value.integer x) x? ++
                optional "y" (fun y : Nat => Value.integer y) y?).toArray)]
  | .paste text => .table #[("paste", .table #[("text", .string text)])]

/-- `session/keys`'s params as JSON. -/
@[expose]
def Strokes.json (p : Strokes) : Value :=
  .table
    #[("events", .array (p.events.map Stroke.json).toArray), ("subscription", p.subscription.value)]

/-- The name `session/keys` gives a key: the character a key types, alone, and else its own. -/
@[expose]
def Stroke.nameOf : Input.Named → String
  | .char c => String.singleton c
  | .enter => "enter"
  | .tab => "tab"
  | .backspace => "backspace"
  | .escape => "escape"
  | .up => "up"
  | .down => "down"
  | .right => "right"
  | .left => "left"
  | .home => "home"
  | .end_ => "end"
  | .pageUp => "pageUp"
  | .pageDown => "pageDown"
  | .insert => "insert"
  | .delete => "delete"
  | .f n => "f" ++ toString (n.val + 1)

/-- The keys that type no character: Enter, Tab, Backspace, Escape, the cursor keys, Home, End,
Page Up, Page Down, Insert, Delete and F1 to F12. -/
@[expose]
def Stroke.functions : List Input.Named :=
  [.enter, .tab, .backspace, .escape, .up, .down, .right, .left, .home, .end_, .pageUp, .pageDown,
    .insert, .delete, .f 0, .f 1, .f 2, .f 3, .f 4, .f 5, .f 6, .f 7, .f 8, .f 9, .f 10, .f 11]

/-- **The key a name names** (`Stroke.nameOf`): a key that types no character, by its name, or the
printing character a name of one character holds; none of any other name. -/
@[expose]
def Stroke.named? (name : String) : Option Input.Named :=
  match Stroke.functions.find? fun k => Stroke.nameOf k == name with
  | some k => some k
  | none =>
    match name.toList with
    | [c] => if Input.printing c then some (.char c) else none
    | _ => none

/-- The name `session/keys` gives a mouse event's action. -/
@[expose]
def Stroke.actionOf : Input.Action → String
  | .press => "press"
  | .release => "release"
  | .motion => "motion"

/-- The name `session/keys` gives a mouse button. -/
@[expose]
def Stroke.buttonOf : Input.Button → String
  | .left => "left"
  | .middle => "middle"
  | .right => "right"
  | .none => "none"
  | .wheelUp => "wheelUp"
  | .wheelDown => "wheelDown"

/-- The action a name names (`Stroke.actionOf`), none of any other name. -/
@[expose]
def Stroke.action? (name : String) : Option Input.Action :=
  [Input.Action.press, .release, .motion].find? fun a => Stroke.actionOf a == name

/-- The button a name names (`Stroke.buttonOf`), none of any other name. -/
@[expose]
def Stroke.button? (name : String) : Option Input.Button :=
  [Input.Button.left, .middle, .right, .none, .wheelUp, .wheelDown].find? fun b =>
    Stroke.buttonOf b == name

/-- The modifiers a key event holds, each one left out not held. -/
@[expose]
def Stroke.mods (alt? ctrl? shift? : Option Bool) : Input.Mods :=
  { shift := shift?.getD false, alt := alt?.getD false, ctrl := ctrl?.getD false }

/-- A mouse event's position in pixels, of its column and row in pixels: both, or none for
neither; nothing for one alone. -/
@[expose]
def Stroke.pixels? : Option Nat → Option Nat → Option (Option (Nat × Nat))
  | some x, some y => some (some (x, y))
  | none, none => some none
  | _, _ => none

/-- **The event a key event names**: a key by its name (`Stroke.named?`), a mouse event by its
action and its button, with its position in pixels when it carries one (`Stroke.pixels?`), and a
paste, each with the modifiers it holds; none when a name names nothing, or when a mouse event
carries one of its position's pixels alone. -/
@[expose]
def Stroke.event? : Stroke → Option Input.Event
  | .key alt? ctrl? name shift? =>
    (Stroke.named? name).map fun k => .key k (Stroke.mods alt? ctrl? shift?)
  | .mouse action alt? button col ctrl? row shift? x? y? =>
    (Stroke.action? action).bind fun a =>
      (Stroke.button? button).bind fun b =>
        (Stroke.pixels? x? y?).map fun pixels =>
          .mouse
            { action := a, button := b, column := col, row, mods := Stroke.mods alt? ctrl? shift?,
              pixels }
  | .paste text => some (.paste text)

/-- A modifier as `session/keys` writes it: `true` when held, and left out when not. -/
@[expose]
def Stroke.held (held : Bool) : Option Bool := if held then some true else none

/-- **An event as `session/keys` carries it**, which `Stroke.event?` reads back: a key by its name,
a mouse event by its action and its button, with its position in pixels when it has one, and a
paste, each modifier written only when held. -/
@[expose]
def Stroke.of : Input.Event → Stroke
  | .key k mods =>
    .key (Stroke.held mods.alt) (Stroke.held mods.ctrl) (Stroke.nameOf k) (Stroke.held mods.shift)
  | .mouse e =>
    .mouse (Stroke.actionOf e.action) (Stroke.held e.mods.alt) (Stroke.buttonOf e.button) e.column
      (Stroke.held e.mods.ctrl) e.row (Stroke.held e.mods.shift) (e.pixels.map (·.1))
      (e.pixels.map (·.2))
  | .paste text => .paste text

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

/-! ## JSON-RPC's request and notification -/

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

/-! ## JSON-RPC's response and notification, read

How linger reads a message of `serve`'s, its own machine's or a host's: as a response (§5) or a
notification (§4.1) exactly when JSON-RPC 2.0 says it is one, and as neither otherwise. -/

/-- **An error object, read** (JSON-RPC 2.0, §5.1): of an object whose `code` is an integer and
whose `message` is a string, the error, with its `data` when it has one; none of any other
value. -/
@[expose]
def errorObject? (v : Value) : Option ExactJSON.RPC.Error :=
  match member? "code" v, member? "message" v with
  | some (.integer code), some (.string message) =>
    some { code, message, data? := member? "data" v }
  | _, _ => none

/-- **A response, read** (JSON-RPC 2.0, §5): of an object whose `jsonrpc` is `"2.0"`, which has no
`method`, whose `id` is a request's id (`RPC.RequestId.of?`) and which holds exactly one of a
`result` and an `error` that is an error object (`errorObject?`), its id and its result or its
error; none of any other value. Its other members are left out, as `RPC.request?` leaves out a
request's. -/
@[expose]
def response? (m : Value) : Option (Id × Except ExactJSON.RPC.Error Value) :=
  match member? "jsonrpc" m, member? "method" m, (member? "id" m).bind ExactJSON.RPC.RequestId.of?,
    member? "result" m, member? "error" m with
  | some (.string "2.0"), none, some id, some r, none => some (id, .ok r)
  | some (.string "2.0"), none, some id, none, some e =>
    (errorObject? e).map fun e => (id, .error e)
  | _, _, _, _, _ => none

/-- **A notification, read** (JSON-RPC 2.0, §4.1): of a request object with no `id`
(`RPC.request?`), its method and its params; none of any other value. -/
@[expose]
def notification? (m : Value) : Option (String × Value) :=
  match ExactJSON.RPC.request? m with
  | some (none, method, params) => some (method, params)
  | _ => none

/-! ## What linger writes a host's `serve`

What linger writes a remote host's `serve`, each line a message of JSON-RPC's as `render` writes its
value, linger's ExactJSON's canonical text (`ExactJSON.write`): a call's handshake and the call
(`Remote.lines`), whose method and params ask the request at the host's session (`Remote.call`);
an attach's conversation (`Remote.up`), a table's request and its keys and size (`Remote.tabling`,
`Remote.noted`), a control forwarded to the host (`Remote.forwarded`), and its leaving
(`Remote.leave`). -/

/-- A request, with this id, as the line linger writes a host's `serve` with `render`, its members
by increasing key. -/
@[expose]
def Remote.request (render : Value → String) (id : Nat) (method : String) (params : Value) :
    String := (render (Linger.App.Serve.request (.integer id) method params)).push '\n'

/-- A notification as the line linger writes a host's `serve` with `render`. -/
@[expose]
def Remote.notification (render : Value → String) (method : String) (params : Value) : String :=
  (render (Linger.App.Serve.notification method params)).push '\n'

/-- The handshake linger writes a host's `serve` with `render` for the client `client`, whose
request it calls there: `initialize`, request 1, asking for the version this linger speaks and
giving the client's name, which a session the call starts there records as its starter, as a start
here would, and `initialized`. -/
@[expose]
def Remote.handshake (render : Value → String) (client : String) : String :=
  Remote.request render 1 "initialize"
      (Initialize.json
        { capabilities? := some {}, clientInfo := { name := client, version? := none },
          protocolVersion := protocolVersion }) ++
    Remote.notification render "initialized" (NoParams.json {})

/-- **The lines linger writes a host's `serve` for a call** of the client `client`, with `render`:
the handshake, then the call, request 2; then its standard input ends, and `serve` answers what it
read and ends. -/
@[expose]
def Remote.lines (render : Value → String) (client method : String) (params : Value) : String :=
  Remote.handshake render client ++ Remote.request render 2 method params

/-- A method's params that name only a session. -/
@[expose]
def Remote.named (name : String) : Value := Named.json { name }

/-- `session/attach`'s params: the session, read-only on request, and its command, when one is
given. -/
@[expose]
def Remote.attaching (name : String) (readOnly : Bool) (command : List String) : Value :=
  Attaching.json
    { command? := if command.isEmpty then none else some command, name,
      readOnly? := if readOnly then some true else none }

/-- **The call a request at a host's session makes**, the session `name` there, its standard
input `input`: the method of the request's operation and the params that carry each of its
arguments (`Remote.asked`), as JSON, so no word reaches a shell; none for a request no method
performs on one session. -/
@[expose]
def Remote.call (request : Api.Request) (name : String) (input : List UInt8) :
    Option (String × Value) :=
  match request with
  | .attach readOnly _ command => some ("session/attach", Remote.attaching name readOnly command)
  | .list (.named _ _) => some ("sessions/list", Listed.json { names? := some [name] })
  | .list _ => none
  | .start _ program args =>
    some ("session/start", Starting.json { args? := some args, name, program })
  | .resume _ => some ("session/resume", Remote.named name)
  | .send _ (.text text) =>
    some ("session/send", Sending.json { data := Base64.encode text.toUTF8.toList, name })
  | .send _ .stdin => some ("session/send", Sending.json { data := Base64.encode input, name })
  | .detach _ => some ("session/detach", Remote.named name)
  | .kill _ => some ("session/kill", Remote.named name)
  | .rename _ new => some ("session/rename", Renaming.json { name, new })
  | .capture history _ =>
    some ("session/capture", Capturing.json { history? := some history, name })
  | .resize _ cols rows => some ("session/resize", Resizing.json { cols, name, rows })
  | .wait _ => some ("session/wait", Remote.named name)
  | .serve | .serveTable .. => none

/-- The params of `session/resize` of the attach `id` to a terminal's size, the emulator's, at most
1000 either way (`Vt.clampDim`). -/
@[expose]
def Remote.size (id : Id) (cols rows : UInt32) : Value :=
  Sized.json
    { cols := Terminal.Vt.clampDim cols.toNat, rows := Terminal.Vt.clampDim rows.toNat,
      subscription := id }

/-- What linger writes the host's `serve` with `render` of a control, the method `method` with the
params `params`, that awaits no answer: to a host of `Remote.fencedBuild` or later (`fenced`), a
notification, which it answers nothing, since as a request it would await the session's daemon
there, and one past the controls that may await it (`awaitCap`) would be refused, its keys lost; to
an older host, whose `serve` answers a control once it wrote it, and before build 245 performs none
that is a notification, the request `next`. -/
@[expose]
def Remote.control (render : Value → String) (fenced : Bool) (next : Nat) (method : String)
    (params : Value) : String :=
  if fenced then Remote.notification render method params
  else Remote.request render next method params

/-- What linger writes the host's `serve` with `render` of the keys and the size an attach client
sends the attach or the table `id`, to a host that is `fenced` or not, `next` the id of the next
request: the keys as `session/input`, with the params `keys` writes of them, and a size its
terminal has as `session/resize` (`Remote.size`), each a control that awaits no answer
(`Remote.control`); and nothing of any other message. -/
@[expose]
def Remote.noted (render : Value → String) (keys : Id → List UInt8 → Value) (id : Id)
    (fenced : Bool) (next : Nat) : Session.Wire.Msg → List String
  | .input bytes => [Remote.control render fenced next "session/input" (keys id bytes)]
  | .resize cols rows =>
    if cols == 0 || rows == 0 then []
    else [Remote.control render fenced next "session/resize" (Remote.size id cols rows)]
  | _ => []

/-- What linger writes the host's `serve` with `render` of a message an attach client sends the
attach `id`, to a host that is `fenced` or not, `next` the id of the next request: `session/attach`
of the session `name`, with its mode and its command, request 2, then, for a writable attach whose
terminal has a size, that size; and the keys, with the params `keys` writes of them, and the size
the client sends then (`Remote.noted`). -/
@[expose]
def Remote.up (render : Value → String) (keys : Id → List UInt8 → Value) (id : Id) (name : String)
    (command : List String) (fenced : Bool) (next : Nat) : Session.Wire.Msg → List String
  | .attach mode cols rows =>
    let readOnly := mode == .readOnly
    let attached :=
      Remote.request render 2 "session/attach" (Remote.attaching name readOnly command)
    if readOnly then [attached]
    else attached :: Remote.noted render keys id fenced next (.resize cols rows)
  | message => Remote.noted render keys id fenced next message

/-- What linger writes the host's `serve` with `render` when the attach `id`'s client leaves:
`session/detach` of it, the session running on. -/
@[expose]
def Remote.leave (render : Value → String) (id : Id) (next : Nat) : String :=
  Remote.request render next "session/detach" (Subscription.json { subscription := id })

/-- `session/table` of the session `name`, request 2, read-only on request, written with `render`:
what a table of a host's session asks its host's `serve` once it has shaken hands. -/
@[expose]
def Remote.tabling (render : Value → String) (name : String) (readOnly : Bool) : String :=
  Remote.request render 2 "session/table"
    (Tabling.json { name, readOnly? := if readOnly then some true else none })

/-- What linger writes a host's `serve` with `render` of a message a control of `serve`'s attach or
table `id` forwards to it (`Effect.forward`), `next` the id of the next request: its keys as
`session/input`, with the params `keys` writes of them, its size as `session/resize`, as an
attach's (`Remote.up`), and the events its keys mean as `session/keys` (`Session.Wire.Key.joinFrom`,
`Stroke.of`), each a request with that id when the control awaits the host's answers (`asks`), and
otherwise a notification, which the host answers nothing; nothing of any other message. -/
@[expose]
def Remote.forwarded (render : Value → String) (keys : Id → List UInt8 → Value) (id : Id)
    (asks : Bool) (next : Nat) : Session.Wire.Msg → Option String
  | .input bytes =>
    some
      (if asks then Remote.request render next "session/input" (keys id bytes)
      else Remote.notification render "session/input" (keys id bytes))
  | .resize cols rows =>
    some
      (if asks then Remote.request render next "session/resize" (Remote.size id cols rows)
      else Remote.notification render "session/resize" (Remote.size id cols rows))
  | .keys ks =>
    some
      (if asks then
        Remote.request render next "session/keys"
          (Strokes.json
            { events := (Session.Wire.Key.joinFrom "" ks).map Stroke.of, subscription := id })
      else
        Remote.notification render "session/keys"
          (Strokes.json
            { events := (Session.Wire.Key.joinFrom "" ks).map Stroke.of, subscription := id }))
  | _ => none

end Linger.App.Serve
