module

public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Attach
public import Linger.Display.CoreSpec
public import Linger.App.CoreSpec.Screen
public import Linger.App.CoreSpec.Commands
public import Linger.App.CoreSpec.Remote
public import ExactJSON.Value
public import ExactJSON.Canonical
public import ExactJSON.RPC.Spec

public section

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value ToValue FromValue toValue)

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

inductive Shape where
  | ask
  | table
  | log
  deriving Repr, DecidableEq

inductive Life (ε : Type) where
  | live
  | ended (ending : ε)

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

inductive Method where
  | initialize (capabilities? : Option NoParams) (clientInfo : Info) (protocolVersion : String)
  | initialized
  | «sessions/list» (names? : Option (List String))
  | «sessions/subscribe»
  | «sessions/unsubscribe» (subscription : Id)
  | «session/screen» (name : String)
  | «session/history» (name : String)
  | «session/attach» (command? : Option (List String)) (name : String) (readOnly? : Option Bool)
  | «session/table» (name : String) (readOnly? : Option Bool)
  | «session/start» (args? : Option (List String)) (name : String) (program : String)
  | «session/resume» (name : String)
  | «session/send» (data : String) (name : String)
  | «session/input» (data : String) (subscription : Id)
  | «session/keys» (events : List Stroke) (subscription : Id)
  | «session/detach» (name? : Option String) (subscription? : Option Id)
  | «session/kill» (name : String)
  | «session/rename» (name : String) (new : String)
  | «session/capture» (history? : Option Bool) (name : String)
  | «session/resize» (cols : Nat) (name? : Option String) (rows : Nat) (subscription? : Option Id)
  | «session/wait» (name : String)
  deriving DecidableEq, Repr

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

structure Params.Member where
  key : String
  optional : Bool
  view : Value → Value
  why : Value → Option String

@[expose]
def Params.view (members : List Params.Member) : Value → Value :=
  Value.keepWith (members.map fun m => (m.key, m.view))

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
@[expose]
def Params.mismatch (what : String) : Value → String
  | .null => s!"expected {what}, found null"
  | v => s!"expected {what}, found {Params.kind v} {write v}"

@[expose]
def Params.why (name : String) (members : List Params.Member) : Value → Option String
  | .table ms =>
    match members.find? fun m => !m.optional && (ms.toList.lookup m.key).isNone with
    | some m => some s!"missing key {ExactJSON.stringText m.key}"
    | none =>
      members.findSome? fun m =>
        (ms.toList.lookup m.key).bind fun v => (m.why v).map fun e => s!"{m.key}: {e}"
  | v => some (Params.mismatch s!"a table ({name})" v)

@[expose]
def Params.text : Value → Option String
  | .string _ => none
  | v => some (Params.mismatch "a string" v)

@[expose]
def Params.flag : Value → Option String
  | .boolean _ => none
  | v => some (Params.mismatch "a boolean" v)

@[expose]
def Params.count : Value → Option String
  | .integer n => if 0 ≤ n then none else some (Params.mismatch "a natural number" (.integer n))
  | v => some (Params.mismatch "a natural number" v)

@[expose]
def Params.requestId (v : Value) : Option String :=
  match ExactJSON.RPC.RequestId.of? v with
  | some _ => none
  | none => some "expected a string, a number or null (an id)"

@[expose]
def Params.firstItem (why : Value → Option String) : Nat → List Value → Option String
  | _, [] => none
  | i, v :: items =>
    match why v with
    | some e => some s!"[{i}]: {e}"
    | none => Params.firstItem why (i + 1) items

@[expose]
def Params.items (why : Value → Option String) : Value → Option String
  | .array ⟨items⟩ => Params.firstItem why 0 items
  | v => some (Params.mismatch "an array" v)

@[expose]
def Params.each (view : Value → Value) : Value → Value
  | .array items => .array (items.map view)
  | v => v

@[expose]
def Params.Member.must (key : String) (why : Value → Option String) (view : Value → Value := id) :
    Params.Member := { key, optional := false, view, why }

@[expose]
def Params.Member.may (key : String) (why : Value → Option String) (view : Value → Value := id) :
    Params.Member := { key, optional := true, view, why }

@[expose]
def Params.Member.table (key : String) (optional : Bool) (members : List Params.Member) :
    Params.Member := { key, optional, view := Params.view members, why := Params.why key members }

@[expose]
def Params.callView (calls : List (String × List Params.Member)) : Value → Value :=
  Value.keepWith (calls.map fun c => (c.1, Params.view c.2))

@[expose]
def Params.callWhy (calls : List (String × List Params.Member)) (method : String) (params : Value) :
    Option String :=
  ((calls.lookup method).bind fun members => Params.why method members params).map fun e =>
    s!"{method}: {e}"

@[expose, reducible]
def Params.Reads {α : Type} (json : α → Value) (reader : FromValue α)
    (calls : List (String × List Params.Member)) : Prop :=
  @ExactJSON.LawfulValue α ⟨json⟩ reader ∧
    reader.view = Params.callView calls ∧
    ∀ method params e,
      method ∈ calls.map (·.1) →
        reader.fromValue? (.tableOf [(method, params)]) = .error e →
        Params.callWhy calls method params = some e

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

@[expose]
def Stroke.view : Value → Value := Params.callView Stroke.params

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

@[expose]
def Info.members : List Params.Member := [.must "name" Params.text, .may "version" Params.text]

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

inductive Call where
  | list (params : Listed)
  | subscribe (params : NoParams)
  | screen (params : Named)
  | history (params : Named)
  | attach (params : Attaching)
  | table (params : Tabling)
  | start (params : Starting)
  | resume (params : Named)
  | send (params : Sending)
  | detach (params : Named)
  | kill (params : Named)
  | rename (params : Renaming)
  | capture (params : Capturing)
  | resize (params : Resizing)
  | wait (params : Named)
  deriving DecidableEq, Repr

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

@[expose]
def Call.words (call : Call) : List String :=
  ((methods.lookup call.method).map fun (_, word, _) => word).getD "" :: call.operands

@[expose]
def Call.input : Call → Option (List UInt8)
  | .send p => Base64.decode p.data.toList
  | _ => some []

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

@[expose]
def Call.subscribes : Call → Bool
  | .subscribe _ | .screen _ | .history _ | .attach _ | .table _ => true
  | _ => false

@[expose]
def Call.watches : Call → Bool
  | .screen _ | .history _ | .attach _ | .table _ => true
  | _ => false

abbrev Record : Type := Linger.Display.Listing.Record

@[expose]
def Record.key (record : Record) : String := Linger.Display.Listing.Record.key record

@[expose]
def Record.reading (record : Record) : Record := (record.erase "idle").erase "lastout"

@[expose]
def Record.json (record : Record) : Value :=
  .tableOf (record.toList.map fun (key, field) => (key, toValue field))

@[expose]
def changes (told latest : List Record) : List Record :=
  latest.filter fun record =>
    (told.find? (·.key == record.key)).map Record.reading != some record.reading

@[expose]
def removed (told latest : List Record) : List String :=
  (told.map Record.key).filter fun key => !latest.any (·.key == key)

structure Changed where
  records : List Record
  removed : List String
  subscription : Id

@[expose]
def Changed.json (c : Changed) : Value :=
  .tableOf
    [("records", .array (c.records.map Record.json).toArray), ("removed", strings c.removed),
      ("subscription", c.subscription.value)]

@[expose]
def update (id : Id) (records : List Record) (gone : List String) : Value :=
  Changed.json { records, removed := gone, subscription := id }

@[expose]
def View.of (records : List Record) (key : String) : Option Record := records.find? (·.key == key)

@[expose]
def View.apply (view : String → Option Record) (records : List Record) (gone : List String)
    (key : String) : Option Record :=
  if gone.contains key then none else (records.find? (·.key == key)).or (view key)

structure Awaiting where
  asker : Id
  owed : Nat
  first : Option ExactJSON.RPC.Error := none

structure Link where
  host : Option String := none
  awaiting : List Awaiting := []

@[expose]
def Link.fresh (host : Option String) : Link := { host }

inductive Watch where
  | asked (history : Bool)
  | screen (told latest : Screen)
  | history (pending : Log Line)
  | attaching (readOnly : Bool) (host : Option String)
  | stream (readOnly : Bool) (pending : List UInt8) (link : Link)
  | tabling (readOnly : Bool) (host : Option String)
  |
  table (readOnly : Bool) (version : Nat) (told : Option Table.Grid) (latest : Table.Grid)
    (pending : Table.Passed) (link : Link)

@[expose]
def maxWatches : Nat := 16

@[expose]
def targetHost (target : String) : Option String :=
  if (target.splitOn "@").tail.isEmpty then none
  else some (String.intercalate "@" (target.splitOn "@").tail)

@[expose]
def readsOnly : Api.Request → Bool
  | .attach readOnly _ _ => readOnly
  | _ => false

@[expose]
def Call.watch? : Call → Api.Request → Option Watch
  | .screen _, _ => some (.asked false)
  | .history _, _ => some (.asked true)
  | .attach p, request => some (.attaching (readsOnly request) (targetHost p.name))
  | .table p, request => some (.tabling (readsOnly request) (targetHost p.name))
  | _, _ => none

@[expose]
def Watch.host? : Watch → Option String
  | .attaching _ host | .tabling _ host => host
  | .stream _ _ link | .table _ _ _ _ _ link => link.host
  | _ => none

@[expose]
def Watch.link? : Watch → Option Link
  | .stream _ _ link | .table _ _ _ _ _ link => some link
  | _ => none

@[expose]
def Watch.opened : Watch → Bool
  | .table .. => true
  | _ => false

@[expose]
def Watch.withLink (link : Link) : Watch → Watch
  | .stream readOnly pending _ => .stream readOnly pending link
  | .table readOnly version told latest pending _ =>
    .table readOnly version told latest pending link
  | w => w

@[expose]
def Watch.Unanswered : Watch → Prop
  | .asked _ | .attaching .. | .tabling .. => True
  | _ => False

@[expose]
def Watch.Open : Watch → Prop
  | .screen .. | .history _ | .stream .. | .table .. => True
  | _ => False

@[expose]
def hexByte (b : UInt8) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)]

inductive Hue where
  | index (value : Nat)
  | rgb (text : String)
  deriving DecidableEq, Repr

@[expose]
def Hue.json : Hue → Value
  | .index value => .integer value
  | .rgb text => .string text

instance : ToValue Hue := ⟨Hue.json⟩

instance : FromValue Hue where
  fromValue?
    | .integer value =>
      if 0 ≤ value then .ok (.index value.toNat) else .error "a palette index below 0"
    | .string text => .ok (.rgb text)
    | _ => .error "a colour that is neither an index nor a string"

@[expose]
def Hue.of : Terminal.Vt.Color → Option Hue
  | .default => none
  | .idx i => some (.index i.toNat)
  | .rgb r g b => some (.rgb ("#" ++ hexByte r ++ hexByte g ++ hexByte b))

structure Style where
  bg? : Option Hue := none
  blink? : Option Bool := none
  bold? : Option Bool := none
  dim? : Option Bool := none
  fg? : Option Hue := none
  italic? : Option Bool := none
  reverse? : Option Bool := none
  strike? : Option Bool := none
  underline? : Option Bool := none
  deriving DecidableEq, Repr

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

@[expose]
def setFlag (set : Bool) : Option Bool := if set then some true else none

@[expose]
def Style.of (p : Terminal.Vt.Pen) : Style :=
  { bg? := Hue.of p.bg, blink? := setFlag p.blink, bold? := setFlag p.bold, dim? := setFlag p.dim,
    fg? := Hue.of p.fg, italic? := setFlag p.italic, reverse? := setFlag p.reverse,
    strike? := setFlag p.strike, underline? := setFlag p.underline }

@[expose]
def Span.wire (s : Span) : Nat × Style := (s.length, Style.of s.pen)

@[expose]
def spanJson (s : Nat × Style) : Value := .array #[.integer s.1, s.2.json]

@[expose]
def Line.textOf (line : Line) : String :=
  (String.fromUTF8? (ByteArray.mk line.text.toArray)).getD ""

structure Numbered where
  line : Nat
  spans : List (Nat × Style)
  text : String
  deriving DecidableEq, Repr

@[expose]
def Numbered.json (r : Numbered) : Value :=
  .tableOf
    [("line", .integer r.line), ("spans", .array (r.spans.map spanJson).toArray),
      ("text", .string r.text)]

@[expose]
def Line.row (y : Nat) (line : Line) : Numbered :=
  { line := y, spans := line.spans.map Span.wire, text := line.textOf }

structure Scrolled where
  spans : List (Nat × Style)
  text : String
  deriving DecidableEq, Repr

@[expose]
def Scrolled.json (r : Scrolled) : Value :=
  .tableOf [("spans", .array (r.spans.map spanJson).toArray), ("text", .string r.text)]

@[expose]
def Line.scrolled (line : Line) : Scrolled :=
  { spans := line.spans.map Span.wire, text := line.textOf }

@[expose]
def Cursor.json (c : Cursor) : Value :=
  .tableOf [("visible", .boolean c.visible), ("x", .integer c.x), ("y", .integer c.y)]

structure Shows where
  cursor? : Option Cursor := none
  data? : Option String := none
  ending? : Option Record := none
  records? : Option (List Record) := none
  rows? : Option (List Numbered) := none
  said? : Option (List String) := none
  saidDropped? : Option Nat := none
  text? : Option String := none
  title? : Option String := none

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

structure Result extends Shows where
  answer : String
  code : Nat

@[expose]
def Result.json (r : Result) : Value :=
  .tableOf
    ([("answer", Value.string r.answer), ("code", Value.integer r.code)] ++ r.toShows.members)

@[expose]
def Said.shows (clean : Char → Char) (said : Log String) : Shows :=
  { said? := some (said.tail.map (·.map clean)), saidDropped? := some said.dropped }

@[expose]
def endRecord (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String)) : Api.Found → Option Record
  | .ended ending => (records [fields ending]).head?
  | _ => none

@[expose]
def callShows (clean : Char → Char) (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String)) (found : Api.Found) (said : Log String) :
    Shows := { Said.shows clean said with ending? := endRecord records fields found }

@[expose]
def Result.of (answerOf : Api.Found → Os.Answer) (code : Os.Answer → UInt32) (found : Api.Found)
    (shows : Shows) : Result :=
  { toShows := shows, answer := answerName (answerOf found), code := (code (answerOf found)).toNat }

@[expose]
def neverOpened : Api.Found → Api.Found
  | .done | .heard .done => .refused
  | found => found

@[expose]
def endResult (answerOf : Api.Found → Os.Answer) (code : Os.Answer → UInt32) (clean : Char → Char)
    (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String)) (found : Api.Found) (said : Log String) :
    Result := Result.of answerOf code found (callShows clean records fields found said)

@[expose]
def Screen.shows (screen : Screen) : Shows :=
  { cursor? := some screen.cursor,
    rows? := some (screen.lines.zipIdx.map fun (line, y) => line.row y),
    title? := some screen.title }

structure ScreenChanged where
  closed? : Option Result := none
  cursor? : Option Cursor := none
  removed : List Nat
  rows : List Numbered
  subscription : Id
  title? : Option String := none

@[expose]
def ScreenChanged.json (u : ScreenChanged) : Value :=
  .tableOf
    (optional "closed" Result.json u.closed? ++ optional "cursor" Cursor.json u.cursor? ++
      [("removed", .array (u.removed.map fun (y : Nat) => .integer y).toArray),
        ("rows", .array (u.rows.map Numbered.json).toArray),
        ("subscription", u.subscription.value)] ++
      optional "title" Value.string u.title?)

@[expose]
def Screen.update (id : Id) (u : Screen.Update) (closed : Option Result := none) : Value :=
  ScreenChanged.json
    { closed? := closed, cursor? := u.cursor, removed := u.removed,
      rows := u.lines.map fun (y, line) => line.row y, subscription := id, title? := u.title }

structure HistoryChanged where
  closed? : Option Result := none
  dropped : Nat
  lines : List Scrolled
  subscription : Id

@[expose]
def HistoryChanged.json (u : HistoryChanged) : Value :=
  .tableOf
    (optional "closed" Result.json u.closed? ++
      [("dropped", .integer u.dropped), ("lines", .array (u.lines.map Scrolled.json).toArray),
        ("subscription", u.subscription.value)])

@[expose]
def Log.update (id : Id) (log : Log Line) (closed : Option Result := none) : Value :=
  HistoryChanged.json
    { closed? := closed, dropped := log.dropped, lines := log.tail.map Line.scrolled,
      subscription := id }

structure Output where
  closed? : Option Result := none
  data : String
  subscription : Id

@[expose]
def Output.json (u : Output) : Value :=
  .tableOf
    (optional "closed" Result.json u.closed? ++
      [("data", .string u.data), ("subscription", u.subscription.value)])

@[expose]
def lineCap : Nat := 1048576

@[expose]
def hostLineCap : Nat := 67108864

inductive Received where
  | text (bytes : List UInt8)
  | overlong

@[expose]
def Received.ofLineAt (cap : Nat) (line : List UInt8) : Received :=
  if line.length ≤ cap then .text line else .overlong

@[expose]
def Received.ofLine (line : List UInt8) : Received := Received.ofLineAt lineCap line

@[expose]
def Received.linesAfter (cap : Nat) : List UInt8 → List UInt8 → List Received
  | _, [] => []
  | held, b :: bytes =>
    if b = 10 then Received.ofLineAt cap held :: Received.linesAfter cap [] bytes
    else Received.linesAfter cap (held ++ [b]) bytes

@[expose]
def Received.linesAt (cap : Nat) (bytes : List UInt8) : List Received :=
  Received.linesAfter cap [] bytes

@[expose]
def Received.lines (bytes : List UInt8) : List Received := Received.linesAt lineCap bytes

@[expose]
def Received.heldAfter (cap : Nat) : List UInt8 → List UInt8 → List UInt8
  | held, [] => held.take (cap + 1)
  | held, b :: bytes =>
    if b = 10 then Received.heldAfter cap [] bytes else Received.heldAfter cap (held ++ [b]) bytes

@[expose]
def Received.heldAt (cap : Nat) (bytes : List UInt8) : List UInt8 := Received.heldAfter cap [] bytes

@[expose]
def Received.held (bytes : List UInt8) : List UInt8 := Received.heldAt lineCap bytes

@[expose]
def Received.readAt (cap : Nat) (readLine : ByteArray → Except ExactJSON.ReadError Value) :
    Received → Except ExactJSON.ReadError Value
  | .text bytes => readLine (ByteArray.mk bytes.toArray)
  | .overlong => .error { offset := cap, message := s!"the line is longer than {cap} bytes" }

@[expose]
def Received.read (readLine : ByteArray → Except ExactJSON.ReadError Value) :
    Received → Except ExactJSON.ReadError Value := Received.readAt lineCap readLine

inductive HostLine where
  | text (bytes : ByteArray)
  | overlong

@[expose]
def HostLine.received : HostLine → Received
  | .text bytes => .text bytes.data.toList
  | .overlong => .overlong

@[expose]
def HostLine.read (readLine : ByteArray → Except ExactJSON.ReadError Value) :
    HostLine → Except ExactJSON.ReadError Value
  | .text bytes => readLine bytes
  | .overlong =>
    .error { offset := hostLineCap, message := s!"the line is longer than {hostLineCap} bytes" }

structure Json where
  reader : FromValue Method
  L : Type
  start : L
  feed : L → List UInt8 → L × List Received
  readLine : ByteArray → Except ExactJSON.ReadError Value
  request? : Call → Except String (Api.Request × List UInt8)
  result : Api.Found → Shows → Value
  records : List (List (String × String)) → List Record

@[expose]
def Json.run (J : Json) : J.L → List (List UInt8) → J.L × List Received
  | l, [] => (l, [])
  | l, chunk :: chunks =>
    ((Json.run J (J.feed l chunk).1 chunks).1,
      (J.feed l chunk).2 ++ (Json.run J (J.feed l chunk).1 chunks).2)

-- \cite{lsp}
@[expose]
def notInitialized : ExactJSON.RPC.Error := { code := -32002, message := "not initialized" }

@[expose]
def readOnlyRefused : ExactJSON.RPC.Error :=
  { code := -32001, message := "read-only: input refused" }

@[expose]
def noSuchSubscription : ExactJSON.RPC.Error := ExactJSON.RPC.invalidParams "no such subscription"

@[expose]
def sizeRange : String := "cols and rows must each be from 1 to 1000"

@[expose]
def refused (why : String) : ExactJSON.RPC.Error :=
  { ExactJSON.RPC.invalidRequest with data? := some (.string why) }

@[expose]
def alone : String :=
  "the handshake and each subscription are messages of their own, outside any batch, and a \
    subscription is a request, with an id"

@[expose]
def controlAlone : String :=
  "each control of an attach or a table is a message of its own, outside any batch"

@[expose]
def noAnswer (host : String) : ExactJSON.RPC.Error :=
  { code := -32803, message := "no answer from linger serve on '" ++ host ++ "'" }

@[expose]
def unconfirmed : ExactJSON.RPC.Error := { code := -32803, message := "no answer from the session" }

@[expose]
def awaitCap : Nat := 64

@[expose]
def nearFull : ExactJSON.RPC.Error :=
  { code := -32803,
    message := "more than 64 requests would await an answer from the session: nothing was typed" }

@[expose]
def farFull (host : String) : ExactJSON.RPC.Error :=
  { code := -32803,
    message :=
      "more than 64 requests would await an answer from linger serve on '" ++ host ++
        "': nothing was typed" }

@[expose]
def inTurn (_ : Method) :
    StateM (List (Except ExactJSON.RPC.Error Value)) (Except ExactJSON.RPC.Error Value) :=
  modifyGet fun answers =>
    match answers with
    | answer :: rest => (answer, rest)
    | [] => (.error ExactJSON.RPC.invalidRequest, [])

-- \cite{jsonrpc, exactjson}
@[expose]
def respondIn (reader : FromValue Method) (read : Except ExactJSON.ReadError Value)
    (answers : List (Except ExactJSON.RPC.Error Value)) : Option Value :=
  (@ExactJSON.RPC.respond (StateM (List (Except ExactJSON.RPC.Error Value))) _ Method reader inTurn
        read).run'
    answers

@[expose]
def Calls (reader : FromValue Method) (read : Except ExactJSON.ReadError Value) : List Method :=
  ((@ExactJSON.RPC.respond (StateM (List Method)) _ Method reader
          (fun call => modifyGet fun calls => (.ok .null, call :: calls)) read).run
      []).2.reverse

@[expose]
def results : Value → List Value
  | .array items => items.toList.filterMap (member? "result")
  | response => (member? "result" response).toList

inductive Phase where
  | fresh
  | negotiated (version : String)
  | ready (version : String)
  deriving Repr, DecidableEq

inductive Asker where
  | call (ticket : Nat)
  | stream (id : Id)
  deriving DecidableEq, Repr

inductive Event where
  | received (read : Except ExactJSON.ReadError Value)
  | ended
  | answered (asker : Asker) (found : Api.Found) (shows : Shows)
  | opened (id : Id) (records : List Record)
  | sampled (records : List Record)
  | writable
  | watched (id : Id) (screen : Screen) (left : Log Line)
  | tabled (id : Id) (look : Table.Look)
  | flush (id : Id)
  | unwatched (id : Id) (found : Api.Found) (said : Log String)
  | read (id : Id) (bytes : List UInt8)
  | parted (id : Id) (last : Option Table.Look)
  | replied (id asker : Id) (answer : Except ExactJSON.RPC.Error Value)
  | ticked

@[expose]
def Event.look? (key : Id) : Event → Option (Table.Look × Bool)
  | .tabled id look => if id = key then some (look, false) else none
  | .parted id last => if id = key then last.map fun look => (look, true) else none
  | _ => none

inductive Turn where
  | table
  | watch (id : Id)
  deriving DecidableEq, Repr

@[expose]
def Turn.event : Turn → Event
  | .table => .writable
  | .watch id => .flush id

@[expose]
def Event.writer : Event → Bool
  | .writable | .flush _ => true
  | _ => false

inductive Effect where
  | respond (response : Value)
  | answer (id : Id) (result : Value)
  | notify (method : String) (params : Value)
  |
  perform (asker : Asker) (method : String) (request : Api.Request) (input : List UInt8)
    (client : String)
  | forward (id : Id) (asker : Option Id) (handed : List Handed)
  | reply (id : Id) (answer : Except ExactJSON.RPC.Error Value)

@[expose]
def Effect.line? : Effect → Option Value
  | .respond response => some response
  | .answer id result => some (ExactJSON.RPC.response id (.ok result))
  | .reply id heard => some (ExactJSON.RPC.response id heard)
  | .notify method params => some (notification method params)
  | .perform .. | .forward .. => none

@[expose]
def Effect.pending : Effect := .notify "serve/pending" (.tableOf [])

@[expose]
def Link.unanswered (link : Link) : ExactJSON.RPC.Error := (link.host.map noAnswer).getD unconfirmed

@[expose]
def Link.full (link : Link) : ExactJSON.RPC.Error := (link.host.map farFull).getD nearFull

@[expose]
def Link.fault (done : Value) (link : Link) :
    Except ExactJSON.RPC.Error Value → Option ExactJSON.RPC.Error
  | .error e => some e
  | .ok v => if v = done then none else some link.unanswered

@[expose]
def Awaiting.answer (done : Value) : Option ExactJSON.RPC.Error → Except ExactJSON.RPC.Error Value
  | some e => .error e
  | none => .ok done

@[expose]
def Awaiting.hear (done : Value) (asker : Id) (fault : Option ExactJSON.RPC.Error) :
    List Awaiting → List Awaiting × List Effect
  | [] => ([], [])
  | a :: rest =>
    if a.asker = asker then
      if a.owed ≤ 1 then (rest, [.reply asker (Awaiting.answer done (a.first.or fault))])
      else
        ({ a with
              owed := a.owed - 1, first := a.first.or fault } ::
            rest,
          [])
    else (a :: (Awaiting.hear done asker fault rest).1, (Awaiting.hear done asker fault rest).2)

@[expose]
def Link.hear (done : Value) (link : Link) (asker : Id)
    (answer : Except ExactJSON.RPC.Error Value) : Link × List Effect :=
  ({ link with awaiting := (Awaiting.hear done asker (link.fault done answer) link.awaiting).1 },
    (Awaiting.hear done asker (link.fault done answer) link.awaiting).2)

@[expose]
def Link.settle (link : Link) : List Effect :=
  link.awaiting.map fun a => .reply a.asker (.error link.unanswered)

@[expose]
def Link.drained (link : Link) : Link := { link with awaiting := [] }

@[expose]
def tickets (effects : List Effect) : List Nat :=
  effects.filterMap fun
    | .perform (.call ticket) .. => some ticket
    | _ => none

@[expose]
def responses (effects : List Effect) : List Value :=
  effects.filterMap fun
    | .respond response => some response
    | _ => none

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

@[expose]
def reach {σ : Type} (init : σ) (step : σ → Event → σ × List Effect) (evs : List Event) : σ :=
  evs.foldl (fun s ev => (step s ev).1) init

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

@[expose, reducible]
def Reached {σ : Type} (init : σ) (step : σ → Event → σ × List Effect) (p : σ → Prop) : Prop :=
  ∀ evs, p (reach init step evs)

structure Machine where
  State : Type
  init : State
  phase : State → Phase
  subscription : State → Option Id
  told : State → Option (List Record)
  latest : State → Option (List Record)
  watching : State → Id → Option Watch
  turns : State → List Turn
  client : State → String
  lines : State → List (List Nat)
  listings : State → List Id
  step : State → Event → State × List Effect
  noticeMs : Nat

structure Abilities where
  methods : List String
  notifications : List String
  deriving DecidableEq, Repr

@[expose]
def Abilities.json (a : Abilities) : Value :=
  .tableOf [("methods", strings a.methods), ("notifications", strings a.notifications)]

structure Server where
  build : Nat
  name : String
  version : String
  deriving DecidableEq, Repr

@[expose]
def Server.json (p : Server) : Value :=
  .tableOf [("build", .integer p.build), ("name", .string p.name), ("version", .string p.version)]

structure Welcome where
  capabilities : Abilities
  protocolVersion : String
  serverInfo : Server
  deriving DecidableEq, Repr

@[expose]
def Welcome.json (w : Welcome) : Value :=
  .tableOf
    [("capabilities", w.capabilities.json), ("protocolVersion", .string w.protocolVersion),
      ("serverInfo", w.serverInfo.json)]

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

@[expose]
def welcome (version linger : String) (build : Nat) : Value :=
  (Welcome.of version linger build).json

@[expose]
def Effect.Negotiating : Effect → Prop
  | .respond response =>
    ∀ result ∈ results response, ∃ version linger build, result = welcome version linger build
  | _ => False

@[expose]
def Effect.Answers (id : Id) : Effect → Prop
  | .respond response => ∃ answer, response = ExactJSON.RPC.response id answer
  | .perform (.call _) .. => True
  | .perform (.stream opened) .. => opened = id
  | .forward _ asker _ => asker = some id
  | .answer .. | .notify .. | .reply .. => False

@[expose]
def Negotiated {σ : Type} (reader : FromValue Method) (init : σ) (phase : σ → Phase)
    (subscription : σ → Option Id) (watching : σ → Id → Option Watch)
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
                      ∃ readOnly pending link,
                        watching s id = some (.stream readOnly pending link)) ∨
                  method = "session/table/changed" ∧
                    ∃ readOnly version told latest pending link,
                      watching s id = some (.table readOnly version told latest pending link))) ∧
    (∀ e ∈ (step s ev).2,
      ∀ id asker handed,
        e = .forward id asker handed →
          (∃ pending link, watching s id = some (.stream false pending link)) ∨
            ∃ version told latest pending link,
              watching s id = some (.table false version told latest pending link)) ∧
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

@[expose]
def maxAsks : Nat := 64

@[expose]
def maxInFlight : Nat := 64

@[expose]
def subscribing (effects : List Effect) : List Id :=
  effects.filterMap fun
    | .perform (.stream id) method .. => if method = "sessions/subscribe" then some id else none
    | _ => none

@[expose]
def awaiting {σ : Type} (lines : σ → List (List Nat)) (listings : σ → List Id) (s : σ) : Nat :=
  (lines s).flatten.length + (listings s).length

@[expose]
def Roomy {σ : Type} (init : σ) (step : σ → Event → σ × List Effect) (lines : σ → List (List Nat))
    (listings : σ → List Id) (evs : List Event) : Prop :=
  ∀ (n : Nat) (read : Except ExactJSON.ReadError Value),
    evs[n]? = some (.received read) →
      awaiting lines listings (reach init step (evs.take n)) < maxInFlight

@[expose]
def tooMany : String := "a line performs at most 64 requests"

@[expose]
def unsupported : ExactJSON.RPC.Error :=
  ExactJSON.RPC.invalidParams
    s!"unsupported protocol version: serve speaks {String.intercalate ", " versions}"

@[expose]
def alreadyInitialized : String := "already initialized"

@[expose]
def notBase64 : String := "data is no base64"

@[expose]
def unreadStroke : String :=
  "each event names a key, or a mouse event's action and button, with both of its pixels or neither"

@[expose]
def keysTooLong : String := s!"each key event's line to the host takes at most {lineCap} bytes"

@[expose]
def notTaken : String := "params its command line does not take"

@[expose]
def Call.requestOf (parse : List String → Option Api.Request) (call : Call) :
    Except String (Api.Request × List UInt8) :=
  match parse call.words, call.input with
  | some request, some bytes => .ok (request, bytes)
  | some _, none => .error notBase64
  | none, _ => .error notTaken

@[expose]
def single : Except ExactJSON.ReadError ExactJSON.Value → Option (Option Id)
  | .ok v => (ExactJSON.RPC.request? v).map (·.1)
  | .error _ => none

@[expose]
def Method.greets : Method → Bool
  | .initialize .. | .initialized => true
  | _ => false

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

@[expose]
def oneTarget : String := "the params name either a session or a subscription"

@[expose]
def ScreenTable {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (result : Api.Found → Shows → Value) (answerOf : Api.Found → Os.Answer)
    (code : Os.Answer → UInt32) (clean : Char → Char)
    (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String)) (changes : Screen → Screen → Screen.Update)
    (s : σ) (id : Id) (told latest screen : Screen) (left : Log Line) (found : Api.Found)
    (said : Log String) : Prop :=
  (watching s id = some (.asked false) →
      (step s (.watched id screen left)).2 = [.answer id (result .done screen.shows)] ∧
        watching (step s (.watched id screen left)).1 id = some (.screen screen screen) ∧
        (step s (.unwatched id found said)).2 =
          [.answer id (result (neverOpened found) (callShows clean records fields found said))] ∧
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

@[expose]
def HistoryLog {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (result : Api.Found → Shows → Value) (answerOf : Api.Found → Os.Answer)
    (code : Os.Answer → UInt32) (clean : Char → Char)
    (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String)) (s : σ) (id : Id) (pending : Log Line)
    (screen : Screen) (left : Log Line) (found : Api.Found) (said : Log String) : Prop :=
  (watching s id = some (.asked true) →
      (step s (.watched id screen left)).2 = [.answer id (result .done {})] ∧
        (∃ kept,
          watching (step s (.watched id screen left)).1 id = some (.history kept) ∧
            Log.Masks kept.reads left.reads) ∧
        (step s (.unwatched id found said)).2 =
          [.answer id (result (neverOpened found) (callShows clean records fields found said))] ∧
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

namespace Table

@[expose]
def Color.json : Color → Value
  | .own => .null
  | .index i => .integer i.toNat
  | .rgb r g b => .array #[.integer r.toNat, .integer g.toNat, .integer b.toNat]

@[expose]
def Pen.json (p : Pen) : Value := .array #[p.fg.json, p.bg.json, .integer p.attrs]

@[expose]
def Cell.json (c : Cell) : Value :=
  .array (Value.integer c.width :: c.scalars.map fun ch => Value.integer ch.toNat).toArray

@[expose]
def Span.json (s : Span) : Value := .array #[s.pen.json, .array (s.cells.map Cell.json).toArray]

@[expose]
def rowJson (row : Nat × List Span) : Value :=
  .array #[.integer row.1, .array (row.2.map Span.json).toArray]

@[expose]
def Clip.json (c : Terminal.Mediation.Clip) : Value := .array #[.string c.selection, .string c.data]

@[expose]
def Modes.json (m : Modes) : Value :=
  .tableOf
    [("appCursor", .boolean m.appCursor), ("appKeypad", .boolean m.appKeypad),
      ("bracketedPaste", .boolean m.bracketedPaste), ("cursorBlink", .boolean m.cursorBlink),
      ("cursorShape", .integer m.cursorShape), ("focus", .boolean m.focus),
      ("mouse", .integer m.mouse), ("mouseEncoding", .integer m.mouseEncoding),
      ("reverseVideo", .boolean m.reverseVideo)]

@[expose]
def Frame.lead (f : Frame) : List (String × Value) :=
  [("clipboard",
      .tableOf
        [("dropped", .integer f.passed.clips.dropped),
          ("writes", .array (f.passed.clips.tail.map fun c => c.elim .null Clip.json).toArray)])]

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

@[expose]
def Frame.tail (f : Frame) : List (String × Value) :=
  [("title", .array (f.title.toList.map fun ch => Value.integer ch.toNat).toArray),
    ("version", .integer f.version)]

@[expose]
def Frame.json (f : Frame) : Value := .tableOf (f.lead ++ f.head ++ f.tail)

@[expose]
def Frame.WrittenIn (f : Frame) (params : Value) : Prop :=
  ∀ m ∈ f.lead ++ f.head ++ f.tail, member? m.1 params = some m.2

@[expose]
def update (id : Id) (f : Frame) (closed : Option Result) : Value :=
  .tableOf
    (f.lead ++ optional "closed" Result.json closed ++ f.head ++ [("subscription", id.value)] ++
      f.tail)

@[expose]
def changed (key : Id) (effects : List Effect) : List Value :=
  effects.filterMap fun e =>
    match e with
    | .notify method params =>
      if method = "session/table/changed" ∧ member? "subscription" params = some key.value then
        some params
      else none
    | _ => none

@[expose]
def Told {S σ : Type} (live : S → Prop) (feed : S → List UInt8 → S) (resize : S → Nat → Nat → S)
    (quiesce : S → S) (grid : S → Grid) (history : Option S → S → Edit)
    (clips : List (Option Terminal.Mediation.Clip) → Log (Option Terminal.Mediation.Clip))
    (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect) (key : Id) :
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

@[expose]
def Sent {S σ : Type} (scrollback : S → List Terminal.Vt.Row) (pushes takes erases : S → Nat)
    (runs : Terminal.Vt.Row → List Span) (watching : σ → Id → Option Watch)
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

@[expose]
def Joined {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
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

@[expose]
def TableFollows {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (result : Api.Found → Shows → Value) (answerOf : Api.Found → Os.Answer)
    (code : Os.Answer → UInt32) (clean : Char → Char)
    (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String))
    (changes : Nat → Option Table.Grid → Table.Grid → Table.Frame) (s : σ) : Prop :=
  ∀ (id : Id) (readOnly : Bool) (version : Nat) (told : Option Table.Grid) (latest : Table.Grid)
    (pending : Table.Passed) (look : Table.Look) (found : Api.Found) (said : Log String)
    (host : Option String) (link : Link) (tabling : Tabling),
    (∀ w,
        watching s id = none →
          watching (step s (.received (.ok (request id "session/table" tabling.json)))).1 id =
            some w →
          ∃ readOnly host, w = .tabling readOnly host) ∧
      (watching s id = some (.tabling readOnly host) →
        (step s (.tabled id look)).2 = [.answer id (result .done {})] ∧
          watching (step s (.tabled id look)).1 id =
            some
              (.table readOnly 0 none look.grid (Table.Passed.join {} look.passed)
                (Link.fresh host)) ∧
          (step s (.parted id (some look))).2 = [.answer id (result .done {})] ∧
          watching (step s (.parted id (some look))).1 id =
            some
              (.table true 0 none look.grid (Table.Passed.join {} look.passed) (Link.fresh host)) ∧
          (step s (.parted id none)).2 = [] ∧
          watching (step s (.parted id none)).1 id = some (.tabling true host) ∧
          (step s (.unwatched id found said)).2 =
            [.answer id (result (neverOpened found) (callShows clean records fields found said))] ∧
          watching (step s (.unwatched id found said)).1 id = none) ∧
      (watching s id = some (.table readOnly version told latest pending link) →
        (step s (.tabled id look)).2 = [] ∧
          watching (step s (.tabled id look)).1 id =
            some (.table readOnly version told look.grid (pending.join look.passed) link) ∧
          (step s (.parted id (some look))).2 = link.settle ∧
          watching (step s (.parted id (some look))).1 id =
            some (.table true version told look.grid (pending.join look.passed) link.drained) ∧
          (step s (.parted id none)).2 = link.settle ∧
          watching (step s (.parted id none)).1 id =
            some (.table true version told latest pending link.drained) ∧
          (step s (.flush id)).2 =
            (if told = some latest ∧ pending.isEmpty = true then []
            else
              [.notify "session/table/changed"
                  (Table.update id { changes (version + 1) told latest with passed := pending }
                    none)]) ∧
          watching (step s (.flush id)).1 id =
            (if told = some latest ∧ pending.isEmpty = true then
              some (.table readOnly version told latest pending link)
            else some (.table readOnly (version + 1) (some latest) latest pending.flushed link)) ∧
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

@[expose]
def typing (n key : Id) (data : String) : Event :=
  .received (.ok (request n "session/input" (Keys.json { data, subscription := key })))

@[expose]
def sizing (n key : Id) (cols rows : Nat) : Event :=
  .received (.ok (request n "session/resize" (Sized.json { cols, rows, subscription := key })))

@[expose]
def detaching (n key : Id) : Event :=
  .received (.ok (request n "session/detach" (Subscription.json { subscription := key })))

@[expose]
def typingNote (key : Id) (data : String) : Event :=
  .received (.ok (notification "session/input" (Keys.json { data, subscription := key })))

@[expose]
def sizingNote (key : Id) (cols rows : Nat) : Event :=
  .received (.ok (notification "session/resize" (Sized.json { cols, rows, subscription := key })))

@[expose]
def keying (n key : Id) (events : List Stroke) : Event :=
  .received (.ok (request n "session/keys" (Strokes.json { events, subscription := key })))

@[expose]
def keyingNote (key : Id) (events : List Stroke) : Event :=
  .received (.ok (notification "session/keys" (Strokes.json { events, subscription := key })))

@[expose]
def Stroke.events? (strokes : List Stroke) : Option (List Input.Event) := strokes.mapM Stroke.event?

open ExactJSON (write) in
@[expose]
def Link.keysLine (events : List Input.Event) : Nat :=
  (Remote.notification write "session/keys"
      (Strokes.json { events := events.map Stroke.of, subscription := .integer 2 })).utf8ByteSize

@[expose]
def Link.fits (link : Link) (asks : Bool) (events : List Input.Event) : Bool :=
  link.host.isNone || decide (Link.keysLine events + (if asks then 26 else 0) ≤ lineCap)

@[expose]
def unsubscribingFrom (n key : Id) : Event :=
  .received (.ok (request n "sessions/unsubscribe" (Subscription.json { subscription := key })))

@[expose]
def Sizable (cols rows : Nat) : Prop := 1 ≤ cols ∧ cols ≤ 1000 ∧ 1 ≤ rows ∧ rows ≤ 1000

@[expose]
def Watch.converses : Watch → Option Bool
  | .stream readOnly _ _ => some readOnly
  | .table readOnly _ _ _ _ _ => some readOnly
  | _ => none

@[expose]
def Forwards.Sent {σ : Type} (watching : σ → Id → Option Watch) (key n : Id) (w : Watch)
    (link : Link) (handed : List Handed) (after : σ × List Effect) : Prop :=
  (handed ≠ [] →
      (link.awaiting.map (·.owed)).sum + handed.length ≤ awaitCap →
      after.2 = [.forward key (some n) handed] ∧
        watching after.1 key =
          some
            (w.withLink
              { link with awaiting := link.awaiting ++ [{ asker := n, owed := handed.length }] })) ∧
    (handed ≠ [] →
      awaitCap < (link.awaiting.map (·.owed)).sum + handed.length →
      after.2 = [.respond (ExactJSON.RPC.response n (.error link.full))])

@[expose]
def Forwards {σ : Type} (watching : σ → Id → Option Watch) (result : Api.Found → Shows → Value)
    (key n : Id) (w : Watch) (link : Link) (handed : List Handed) (after : σ × List Effect) :
    Prop :=
  (handed = [] → after.2 = [.respond (ExactJSON.RPC.response n (.ok (result .done {})))]) ∧
    Forwards.Sent watching key n w link handed after

@[expose]
def ControlsReach {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (result : Api.Found → Shows → Value) (s : σ) : Prop :=
  ∀ (key n asker : Id) (data : String) (bytes : List UInt8) (cols rows : Nat)
    (answer : Except ExactJSON.RPC.Error Value) (tabling : Tabling) (attaching : Attaching),
    (Base64.decode data.toList = some bytes →
        (∀ w link,
            watching s key = some w →
              w.converses = some false →
              w.link? = some link →
              ∃ chunks : List (List UInt8),
                chunks.flatten = bytes ∧
                  (link.host = none → chunks.length ≤ 1) ∧
                  Forwards watching result key n w link (chunks.map Handed.type)
                    (step s (typing n key data)) ∧
                  step s (typingNote key data) =
                    (s, [.forward key none (chunks.map Handed.type)])) ∧
          ((watching s key).bind Watch.converses = some true →
            (step s (typing n key data)).2 =
              [.respond (ExactJSON.RPC.response n (.error readOnlyRefused))]) ∧
          ((watching s key).bind Watch.converses = none →
            (step s (typing n key data)).2 =
              [.respond (ExactJSON.RPC.response n (.error noSuchSubscription))])) ∧
      (Sizable cols rows →
        (∀ w link,
            watching s key = some w →
              w.converses = some false →
              w.link? = some link →
              Forwards.Sent watching key n w link [.size cols.toUInt32 rows.toUInt32]
                  (step s (sizing n key cols rows)) ∧
                step s (sizingNote key cols rows) =
                  (s, [.forward key none [.size cols.toUInt32 rows.toUInt32]])) ∧
          ((watching s key).bind Watch.converses = some true →
            (step s (sizing n key cols rows)).2 =
              [.respond (ExactJSON.RPC.response n (.error readOnlyRefused))]) ∧
          ((watching s key).bind Watch.converses = none →
            (step s (sizing n key cols rows)).2 =
              [.respond (ExactJSON.RPC.response n (.error noSuchSubscription))])) ∧
      (¬Sizable cols rows →
        (step s (sizing n key cols rows)).2 =
          [.respond (ExactJSON.RPC.response n (.error (ExactJSON.RPC.invalidParams sizeRange)))]) ∧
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
            ∃ readOnly host, w = .tabling readOnly host) →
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
            ∃ readOnly host, w = .tabling readOnly host) →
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
      (∀ w link,
        watching s key = some w →
          w.link? = some link →
          (step s (.replied key asker answer)).2 = (link.hear (result .done {}) asker answer).2 ∧
            watching (step s (.replied key asker answer)).1 key =
              some (w.withLink (link.hear (result .done {}) asker answer).1)) ∧
      ((watching s key).bind Watch.link? = none → (step s (.replied key asker answer)).2 = []) ∧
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

@[expose]
def KeysReach {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (result : Api.Found → Shows → Value) (s : σ) : Prop :=
  ∀ (key n : Id) (strokes : List Stroke),
    (∀ events : List Input.Event,
        Stroke.events? strokes = some events →
          (∀ w link,
              watching s key = some w →
                w.converses = some false →
                w.link? = some link →
                ((events.all fun e => link.fits true [e]) = true →
                    ∃ groups : List (List Input.Event),
                      groups.flatten = events ∧
                        (link.host = none → groups.length ≤ 1) ∧
                        (∀ g ∈ groups, link.fits true g = true) ∧
                        Forwards watching result key n w link (groups.map Handed.keys)
                          (step s (keying n key strokes))) ∧
                  ((events.all fun e => link.fits true [e]) = false →
                    (step s (keying n key strokes)).2 =
                      [.respond
                          (ExactJSON.RPC.response n
                            (.error (ExactJSON.RPC.invalidParams keysTooLong)))]) ∧
                  ((events.all fun e => link.fits false [e]) = true →
                    ∃ groups : List (List Input.Event),
                      groups.flatten = events ∧
                        (link.host = none → groups.length ≤ 1) ∧
                        (∀ g ∈ groups, link.fits false g = true) ∧
                        step s (keyingNote key strokes) =
                          (s, [.forward key none (groups.map Handed.keys)])) ∧
                  ((events.all fun e => link.fits false [e]) = false →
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

@[expose]
def Carries (id : Id) (bytes : List UInt8) (params : Value) : Prop :=
  member? "subscription" params = some id.value ∧
    ∃ text, member? "data" params = some (.string text) ∧ Base64.decode text.toList = some bytes

@[expose]
def AttachStream {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (result : Api.Found → Shows → Value) (answerOf : Api.Found → Os.Answer)
    (code : Os.Answer → UInt32) (clean : Char → Char)
    (records : List (List (String × String)) → List Record)
    (fields : Session.Ending → List (String × String)) (s : σ) (id : Id)
    (pending bytes : List UInt8) (found : Api.Found) (said : Log String) : Prop :=
  ∀ readOnly host link,
    (watching s id = some (.attaching readOnly host) →
        (step s (.read id bytes)).2 = [.answer id (result .done {})] ∧
          watching (step s (.read id bytes)).1 id =
            some (.stream readOnly bytes (Link.fresh host)) ∧
          (step s (.unwatched id found said)).2 =
            [.answer id (result (neverOpened found) (callShows clean records fields found said))] ∧
          watching (step s (.unwatched id found said)).1 id = none) ∧
      (watching s id = some (.stream readOnly pending link) →
        (step s (.read id bytes)).2 = [] ∧
          watching (step s (.read id bytes)).1 id =
            some (.stream readOnly (pending ++ bytes) link) ∧
          (pending = [] → (step s (.flush id)).2 = []) ∧
          (pending ≠ [] →
            ∃ params,
              (step s (.flush id)).2 = [.notify "session/output" params] ∧
                Carries id pending params ∧ member? "closed" params = none) ∧
          watching (step s (.flush id)).1 id = some (.stream readOnly [] link) ∧
          (∃ params : Value,
            (step s (.unwatched id found said)).2 =
                link.settle ++ [.notify "session/output" params] ∧
              Carries id pending params ∧
              member? "closed" params =
                some (endResult answerOf code clean records fields found said).json) ∧
          watching (step s (.unwatched id found said)).1 id = none)

structure Here where
  becomes : Terminal.Vt.Modes → Nat × Nat → Handed → List Session.Attach.Event
  answers : String → Nat → Send.Heard → Except ExactJSON.RPC.Error Value

@[expose, reducible]
def Here.TypesAlike {V : Type} (H : Here) (K : Client.Policy V) (done : Value) : Prop :=
  (∀ modes size bytes, H.becomes modes size (.type bytes) = [.typed bytes]) ∧
    (∀ modes size events,
      H.becomes modes size (.keys events) =
        [.typed (events.flatMap (Session.Hears.enc modes size))]) ∧
    (∀ modes size cols rows, H.becomes modes size (.size cols rows) = [.sized cols rows, .asked]) ∧
    ∀ name total heard,
      H.answers name total heard =
        if K.send total heard = .done then .ok done
        else
          .error
            { code := -32803, message := String.intercalate "\n" (K.sendSays name total heard) }

namespace Table

@[expose]
def hello : Value :=
  notification "serve/hello"
    (.tableOf [("protocol", .string "serve-table"), ("version", .integer 2)])

inductive Peer.Event where
  | pane (read : Except ExactJSON.ReadError Value)
  | serve (message : Value)

inductive Peer.Effect where
  | write (line : Value)
  | ask (line : Value)

@[expose]
def Peer.writes (effects : List Peer.Effect) : List Value :=
  effects.filterMap fun
    | .write line => some line
    | .ask _ => none

@[expose]
def Peer.asks (effects : List Peer.Effect) : List Value :=
  effects.filterMap fun
    | .ask line => some line
    | .write _ => none

@[expose]
def Peer.table : Id := .integer 1

inductive Peer.Control where
  | «ui/input» (bytes : String)
  | «ui/keys» (events : List Stroke)
  | «ui/resize» (cols rows : Nat)
  deriving DecidableEq, Repr

@[expose]
def Peer.Control.json : Peer.Control → Value
  | .«ui/input» bytes => .tableOf [("ui/input", .tableOf [("bytes", .string bytes)])]
  | .«ui/keys» events =>
    .tableOf [("ui/keys", .tableOf [("events", .array (events.map Stroke.json).toArray)])]
  | .«ui/resize» cols rows =>
    .tableOf [("ui/resize", .tableOf [("cols", .integer cols), ("rows", .integer rows)])]

@[expose]
def Peer.Control.params : List (String × List Params.Member) :=
  [("ui/input", [.must "bytes" Params.text]),
    ("ui/keys", [.must "events" (Params.items Stroke.why) (Params.each Stroke.view)]),
    ("ui/resize", [.must "cols" Params.count, .must "rows" Params.count])]

@[expose]
def Peer.refusal (reader : FromValue Peer.Control) (method : String) (params : Value) :
    Option ExactJSON.RPC.Error :=
  match
    @ExactJSON.RPC.call _root_.Id _ Peer.Control reader (fun _ => pure (.ok .null)) method
      params with
  | .error e => some e
  | .ok _ => none

@[expose]
def Peer.answer (version : Nat) : Value := .tableOf [("version", .integer version)]

@[expose]
def Peer.run {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ)
    (evs : List Peer.Event) : σ := evs.foldl (fun x ev => (step x ev).1) s

@[expose]
def Peer.Updates (m : Value) : Prop :=
  ∃ params,
    ExactJSON.RPC.notification? m = some ("session/table/changed", params) ∧
      member? "subscription" params = some Peer.table.value

@[expose]
def Peer.Answers (m : Value) (k : Id) : Prop := ∃ r, ExactJSON.RPC.response? m = some (k, r)

@[expose]
def Peer.Awaits {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ)
    (evs : List Peer.Event) (k : Id) : Prop :=
  ∃ a ev b,
    evs = a ++ ev :: b ∧
      (∃ line ∈ Peer.asks (step (Peer.run step s a) ev).2, member? "id" line = some k.value) ∧
      ∀ m, Peer.Event.serve m ∈ b → ¬Peer.Answers m k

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

structure Peer.Machine where
  State : Type
  start : String → Bool → State × List Peer.Effect
  readOnly : State → Bool
  version : State → Nat
  ended : State → Bool
  reader : FromValue Peer.Control
  step : State → Peer.Event → State × List Peer.Effect

end Table

structure Screener (V : Type) where
  render : V → Screen
  line : Terminal.Vt.Row → Line
  changes : Screen → Screen → Screen.Update
  push : {α : Type} → Nat → Log α → α → Log α
  runs : Terminal.Vt.Row → List Table.Span
  grid : V → Table.Grid
  frames : Nat → Option Table.Grid → Table.Grid → Table.Frame
  history : Option V → V → Table.Edit
  clips : List (Option Terminal.Mediation.Clip) → Log (Option Terminal.Mediation.Clip)
  resumed : V → List UInt8 → Nat → Nat → Log Line → Log Line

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

@[expose, reducible]
def Resumes {V : Type} (feed : V → List UInt8 → V) (scrollback : V → List Terminal.Vt.Row)
    (Sc : Screener V) : Prop :=
  ∀ (m : V) (paint : List UInt8) (entered kept : Nat) (left : Log Line),
    Sc.resumed m paint entered kept left =
      Log.resumed feed scrollback Sc.line (Sc.push historyCap) m paint entered kept left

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

@[expose]
def Method.ends? : Method → Option Id
  | .«sessions/unsubscribe» key => some key
  | .«session/detach» none key => key
  | _ => none

@[expose]
def Method.control? : Method → Option Id
  | .«session/input» _ key => some key
  | .«session/keys» _ key => some key
  | .«session/resize» _ none _ key => key
  | _ => none

@[expose]
def Link.awaits (link : Link) : List Id := link.awaiting.map (·.asker)

@[expose]
def Link.Bounded (link : Link) : Prop := (link.awaiting.map (·.owed)).sum ≤ awaitCap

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
    .parted key _ | .replied key _ _ => key = id
  | .ended | .answered .. | .opened .. | .sampled _ | .writable | .ticked => False

@[expose]
def Event.Owns (reader : FromValue Method) (told latest : Option (List Record))
    (watching : Id → Option Watch) (ev : Event) : Effect → Prop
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
                ∃ readOnly host, watching id = some (.tabling readOnly host)))) ∨
      (∃ screen left,
        ev = .watched id screen left ∧ ∃ history, watching id = some (.asked history)) ∨
      (∃ grid,
        ev = .tabled id grid ∧ ∃ readOnly host, watching id = some (.tabling readOnly host)) ∨
      ((∃ found said, ev = .unwatched id found said) ∧ ∃ w, watching id = some w ∧ w.Unanswered) ∨
      (∃ bytes,
        ev = .read id bytes ∧ ∃ readOnly host, watching id = some (.attaching readOnly host)) ∨
      ∃ last, ev = .parted id last ∧ ∃ readOnly host, watching id = some (.tabling readOnly host)
  | .notify method params =>
    (method = "sessions/changed" → ev = .writable ∧ told.isSome ∧ latest.isSome) ∧
      (method = "serve/pending" → ev = .ticked) ∧
      (method ≠ "sessions/changed" →
        method ≠ "serve/pending" →
        ∃ id,
          member? "subscription" params = some id.value ∧
            (ev = .flush id ∨ ∃ found said, ev = .unwatched id found said) ∧
            ∃ w, watching id = some w ∧ w.Open)
  | .perform (.call _) .. => ∃ read, ev = .received read
  | .perform (.stream id) .. =>
    ∃ v method params,
      ev = .received (.ok v) ∧ ExactJSON.RPC.request? v = some (some id, method, params)
  | .forward id .. => ∃ read, ev = .received read ∧ ∃ m ∈ Calls reader read, m.control? = some id
  | .reply n _ =>
    ∃ id w link,
      watching id = some w ∧
        w.link? = some link ∧
        n ∈ link.awaits ∧
        ((∃ read, ev = .received read ∧ ∃ m ∈ Calls reader read, m.ends? = some id) ∨
          (∃ last, ev = .parted id last) ∨
          (∃ found said, ev = .unwatched id found said) ∨ ∃ answer, ev = .replied id n answer)

@[expose]
def WatchesKept {σ : Type} (reader : FromValue Method) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : Prop :=
  ∀ id, watching (step s ev).1 id = watching s id ∨ ev.Names reader id

@[expose]
def EffectsNamed {σ : Type} (reader : FromValue Method) (told latest : σ → Option (List Record))
    (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    Prop := ∀ e ∈ (step s ev).2, ev.Owns reader (told s) (latest s) (watching s) e

inductive Effect.Subject where
  | response
  | answer (id : Id)
  | notification (subscription : Option Value)
  | write (id : Id)
  deriving DecidableEq, Repr

@[expose]
def Effect.subject? : Effect → Option Effect.Subject
  | .respond _ => some .response
  | .answer id _ => some (.answer id)
  | .notify _ params => some (.notification (member? "subscription" params))
  | .forward id .. => some (.write id)
  | .perform .. | .reply .. => none

@[expose]
def performed (effects : List Effect) : List (String × Api.Request × List UInt8) :=
  effects.filterMap fun
    | .perform _ method request input _ => some (method, request, input)
    | _ => none

@[expose]
def replies (effects : List Effect) : List Id :=
  effects.filterMap fun
    | .reply id _ => some id
    | _ => none

@[expose]
def Event.requests (reader : FromValue Method)
    (request? : Call → Except String (Api.Request × List UInt8)) :
    Event → List (String × Api.Request × List UInt8)
  | .received heard =>
    (Calls reader heard).filterMap fun m =>
      m.call?.bind fun call => (request? call).toOption.map fun r => (call.method, r.1, r.2)
  | _ => []

@[expose]
def EffectsCounted {σ : Type} (reader : FromValue Method)
    (request? : Call → Except String (Api.Request × List UInt8)) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : Prop :=
  ((step s ev).2.filterMap Effect.subject?).Nodup ∧
    (performed (step s ev).2).Sublist (ev.requests reader request?) ∧
    ∃ ids : List Id,
      ids.Nodup ∧
        (∀ id ∈ ids, ev.Names reader id) ∧
        (replies (step s ev).2).Sublist
          (ids.flatMap fun id => (((watching s id).bind Watch.link?).map Link.awaits).getD [])

end Linger.App.Serve
