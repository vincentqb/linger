module

public import Linger.Display.CoreSpec
public import Linger.App.CoreSpec.Commands
public import ExactJSON.Value
public import ExactJSON.RPC.Spec

public section

namespace Linger.App.Serve

open ExactJSON (Value)

-- \cite{rfc4648}
@[expose]
def Base64.digit (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else
    if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
    else
      if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat + 52)
      else if c = '+' then some 62 else if c = '/' then some 63 else none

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

@[expose]
def Base64.char (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n)
  else
    if n < 52 then Char.ofNat (71 + n)
    else if n < 62 then Char.ofNat (n - 4) else if n = 62 then '+' else '/'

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

@[expose]
def Base64.encode (bytes : List UInt8) : String := Base64.encodeTo "" bytes

@[expose]
def member? (key : String) : Value → Option Value
  | .table members => members.toList.lookup key
  | _ => none

@[expose]
def strings (texts : List String) : Value := .array (texts.map Value.string).toArray

@[expose]
def optional {α : Type} (key : String) (json : α → Value) (o : Option α) : List (String × Value) :=
  (o.map fun a => (key, json a)).toList

@[expose]
def protocolVersion : String := "1"

@[expose]
def versions : List String := [protocolVersion]

abbrev Id : Type := ExactJSON.RPC.RequestId

structure NoParams where
  deriving DecidableEq, Repr

structure Named where
  name : String
  deriving DecidableEq, Repr

structure Listed where
  names? : Option (List String)
  deriving DecidableEq, Repr

structure Attaching where
  command? : Option (List String)
  name : String
  readOnly? : Option Bool
  deriving DecidableEq, Repr

structure Tabling where
  name : String
  readOnly? : Option Bool
  deriving DecidableEq, Repr

structure Starting where
  args? : Option (List String)
  name : String
  program : String
  deriving DecidableEq, Repr

structure Sending where
  data : String
  name : String
  deriving DecidableEq, Repr

structure Renaming where
  name : String
  new : String
  deriving DecidableEq, Repr

structure Capturing where
  history? : Option Bool
  name : String
  deriving DecidableEq, Repr

structure Resizing where
  cols : Nat
  name : String
  rows : Nat
  deriving DecidableEq, Repr

structure Subscription where
  subscription : Id
  deriving DecidableEq, Repr

structure Keys where
  data : String
  subscription : Id
  deriving DecidableEq, Repr

structure Sized where
  cols : Nat
  rows : Nat
  subscription : Id
  deriving DecidableEq, Repr

inductive Stroke where
  | key (alt? : Option Bool) (ctrl? : Option Bool) (name : String) (shift? : Option Bool)
  |
  mouse (action : String) (alt? : Option Bool) (button : String) (col : Nat) (ctrl? : Option Bool)
    (row : Nat) (shift? : Option Bool) (x? : Option Nat) (y? : Option Nat)
  | paste (text : String)
  deriving DecidableEq, Repr

structure Strokes where
  events : List Stroke
  subscription : Id
  deriving DecidableEq, Repr

structure Info where
  name : String
  version? : Option String
  deriving DecidableEq, Repr

structure Initialize where
  capabilities? : Option NoParams
  clientInfo : Info
  protocolVersion : String
  deriving DecidableEq, Repr

@[expose]
def clientNameBytes : Nat := 255

@[expose]
def ClientName (name : String) : Prop :=
  name.toUTF8.size ≤ clientNameBytes ∧ ∀ c ∈ name.toList, Display.Printable c

instance ClientName.decidable (name : String) : Decidable (ClientName name) :=
  inferInstanceAs
    (Decidable (name.toUTF8.size ≤ clientNameBytes ∧ ∀ c ∈ name.toList, Display.Printable c))

@[expose]
def unclean : String :=
  "the client's name must be clean text: no control character, and at most 255 bytes"

@[expose]
def NoParams.json (_ : NoParams) : Value := .tableOf []

@[expose]
def Named.json (p : Named) : Value := .tableOf [("name", .string p.name)]

@[expose]
def Listed.json (p : Listed) : Value := .tableOf (optional "names" strings p.names?)

@[expose]
def Attaching.json (p : Attaching) : Value :=
  .tableOf
    (optional "command" strings p.command? ++ [("name", Value.string p.name)] ++
      optional "readOnly" Value.boolean p.readOnly?)

@[expose]
def Tabling.json (p : Tabling) : Value :=
  .tableOf ([("name", Value.string p.name)] ++ optional "readOnly" Value.boolean p.readOnly?)

@[expose]
def Starting.json (p : Starting) : Value :=
  .tableOf
    (optional "args" strings p.args? ++
      [("name", Value.string p.name), ("program", Value.string p.program)])

@[expose]
def Sending.json (p : Sending) : Value :=
  .tableOf [("data", .string p.data), ("name", .string p.name)]

@[expose]
def Renaming.json (p : Renaming) : Value :=
  .tableOf [("name", .string p.name), ("new", .string p.new)]

@[expose]
def Capturing.json (p : Capturing) : Value :=
  .tableOf (optional "history" Value.boolean p.history? ++ [("name", Value.string p.name)])

@[expose]
def Resizing.json (p : Resizing) : Value :=
  .tableOf [("cols", .integer p.cols), ("name", .string p.name), ("rows", .integer p.rows)]

@[expose]
def Subscription.json (p : Subscription) : Value :=
  .tableOf [("subscription", p.subscription.value)]

@[expose]
def Keys.json (p : Keys) : Value :=
  .tableOf [("data", .string p.data), ("subscription", p.subscription.value)]

@[expose]
def Sized.json (p : Sized) : Value :=
  .tableOf
    [("cols", .integer p.cols), ("rows", .integer p.rows), ("subscription", p.subscription.value)]

@[expose]
def Stroke.json : Stroke → Value
  | .key alt? ctrl? name shift? =>
    .tableOf
      [("key",
          .tableOf
            (optional "alt" Value.boolean alt? ++ optional "ctrl" Value.boolean ctrl? ++
              [("name", Value.string name)] ++
              optional "shift" Value.boolean shift?))]
  | .mouse action alt? button col ctrl? row shift? x? y? =>
    .tableOf
      [("mouse",
          .tableOf
            ([("action", Value.string action)] ++ optional "alt" Value.boolean alt? ++
              [("button", Value.string button), ("col", Value.integer col)] ++
              optional "ctrl" Value.boolean ctrl? ++
              [("row", Value.integer row)] ++
              optional "shift" Value.boolean shift? ++
              optional "x" (fun x : Nat => Value.integer x) x? ++
              optional "y" (fun y : Nat => Value.integer y) y?))]
  | .paste text => .tableOf [("paste", .tableOf [("text", .string text)])]

@[expose]
def Strokes.json (p : Strokes) : Value :=
  .tableOf
    [("events", .array (p.events.map Stroke.json).toArray), ("subscription", p.subscription.value)]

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

@[expose]
def Stroke.functions : List Input.Named :=
  [.enter, .tab, .backspace, .escape, .up, .down, .right, .left, .home, .end_, .pageUp, .pageDown,
    .insert, .delete, .f 0, .f 1, .f 2, .f 3, .f 4, .f 5, .f 6, .f 7, .f 8, .f 9, .f 10, .f 11]

@[expose]
def Stroke.named? (name : String) : Option Input.Named :=
  match Stroke.functions.find? fun k => Stroke.nameOf k == name with
  | some k => some k
  | none =>
    match name.toList with
    | [c] => if Input.printing c then some (.char c) else none
    | _ => none

@[expose]
def Stroke.actionOf : Input.Action → String
  | .press => "press"
  | .release => "release"
  | .motion => "motion"

@[expose]
def Stroke.buttonOf : Input.Button → String
  | .left => "left"
  | .middle => "middle"
  | .right => "right"
  | .none => "none"
  | .wheelUp => "wheelUp"
  | .wheelDown => "wheelDown"

@[expose]
def Stroke.action? (name : String) : Option Input.Action :=
  [Input.Action.press, .release, .motion].find? fun a => Stroke.actionOf a == name

@[expose]
def Stroke.button? (name : String) : Option Input.Button :=
  [Input.Button.left, .middle, .right, .none, .wheelUp, .wheelDown].find? fun b =>
    Stroke.buttonOf b == name

@[expose]
def Stroke.mods (alt? ctrl? shift? : Option Bool) : Input.Mods :=
  { shift := shift?.getD false, alt := alt?.getD false, ctrl := ctrl?.getD false }

@[expose]
def Stroke.pixels? : Option Nat → Option Nat → Option (Option (Nat × Nat))
  | some x, some y => some (some (x, y))
  | none, none => some none
  | _, _ => none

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

@[expose]
def Stroke.held (held : Bool) : Option Bool := if held then some true else none

@[expose]
def Stroke.of : Input.Event → Stroke
  | .key k mods =>
    .key (Stroke.held mods.alt) (Stroke.held mods.ctrl) (Stroke.nameOf k) (Stroke.held mods.shift)
  | .mouse e =>
    .mouse (Stroke.actionOf e.action) (Stroke.held e.mods.alt) (Stroke.buttonOf e.button) e.column
      (Stroke.held e.mods.ctrl) e.row (Stroke.held e.mods.shift) (e.pixels.map (·.1))
      (e.pixels.map (·.2))
  | .paste text => .paste text

@[expose]
def Info.json (p : Info) : Value :=
  .tableOf ([("name", Value.string p.name)] ++ optional "version" Value.string p.version?)

@[expose]
def Initialize.json (p : Initialize) : Value :=
  .tableOf
    (optional "capabilities" NoParams.json p.capabilities? ++
      [("clientInfo", p.clientInfo.json), ("protocolVersion", Value.string p.protocolVersion)])

@[expose]
def Remote.request (render : Value → String) (id : Nat) (method : String) (params : Value) :
    String := (render (ExactJSON.RPC.request (.integer id) method params)).push '\n'

@[expose]
def Remote.notification (render : Value → String) (method : String) (params : Value) : String :=
  (render (ExactJSON.RPC.notification method params)).push '\n'

@[expose]
def Remote.handshake (render : Value → String) (client : String) : String :=
  Remote.request render 1 "initialize"
      (Initialize.json
        { capabilities? := some {}, clientInfo := { name := client, version? := none },
          protocolVersion := protocolVersion }) ++
    Remote.notification render "initialized" (NoParams.json {})

@[expose]
def Remote.lines (render : Value → String) (client method : String) (params : Value) : String :=
  Remote.handshake render client ++ Remote.request render 2 method params

@[expose]
def Remote.named (name : String) : Value := Named.json { name }

@[expose]
def Remote.attaching (name : String) (readOnly : Bool) (command : List String) : Value :=
  Attaching.json
    { command? := if command.isEmpty then none else some command, name,
      readOnly? := if readOnly then some true else none }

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

@[expose]
def Remote.size (id : Id) (cols rows : UInt32) : Value :=
  Sized.json
    { cols := Terminal.Vt.clampDim cols.toNat, rows := Terminal.Vt.clampDim rows.toNat,
      subscription := id }

@[expose]
def Remote.control (render : Value → String) (asks : Bool) (next : Nat) (method : String)
    (params : Value) : String :=
  if asks then Remote.request render next method params
  else Remote.notification render method params

@[expose]
def Remote.noted (render : Value → String) (id : Id) : Session.Wire.Msg → List String
  | .resize cols rows =>
    if cols == 0 || rows == 0 then []
    else [Remote.notification render "session/resize" (Remote.size id cols rows)]
  | _ => []

@[expose]
def Remote.up (render : Value → String) (id : Id) (name : String) (command : List String) :
    Session.Wire.Msg → List String
  | .attach mode cols rows =>
    let readOnly := mode == .readOnly
    let attached :=
      Remote.request render 2 "session/attach" (Remote.attaching name readOnly command)
    if readOnly then [attached] else attached :: Remote.noted render id (.resize cols rows)
  | message => Remote.noted render id message

@[expose]
def Remote.leave (render : Value → String) (id : Id) (next : Nat) : String :=
  Remote.request render next "session/detach" (Subscription.json { subscription := id })

@[expose]
def Remote.tabling (render : Value → String) (name : String) (readOnly : Bool) : String :=
  Remote.request render 2 "session/table"
    (Tabling.json { name, readOnly? := if readOnly then some true else none })

inductive Handed where
  | type (bytes : List UInt8)
  | keys (events : List Input.Event)
  | size (cols rows : UInt32)
  deriving DecidableEq, Repr

@[expose]
def Remote.forwarded (render : Value → String) (keys : Id → List UInt8 → Value) (id : Id)
    (asks : Bool) (next : Nat) : Handed → String
  | .type bytes => Remote.control render asks next "session/input" (keys id bytes)
  | .keys events =>
    Remote.control render asks next "session/keys"
      (Strokes.json { events := events.map Stroke.of, subscription := id })
  | .size cols rows => Remote.control render asks next "session/resize" (Remote.size id cols rows)

end Linger.App.Serve
