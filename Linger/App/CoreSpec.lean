module

public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec
public import Linger.Display.CoreSpec
public import Linger.Import.CoreSpec
public import Linger.Selector.CoreSpec
public import Linger.App.CoreSpec.Screen
public import Linger.App.CoreSpec.Commands
public import Linger.App.CoreSpec.Patience
public import Linger.App.CoreSpec.Remote
public import Linger.App.CoreSpec.Relay
public import Linger.App.CoreSpec.Serve
public import Linger.App.CoreSpec.Frozen
public import ExactJSON.Value
public import ExactJSON.Canonical
public import ExactJSON.RPC.Spec

public section

namespace Linger.App.Serve

open ExactJSON (Value ToValue FromValue toValue write)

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
  | .send _ (.text text) => some (.send name .stdin, text.toUTF8.toList)
  | .send _ .stdin => some (.send name .stdin, input)
  | .detach _ => some (.detach name, [])
  | .kill _ => some (.kill name, [])
  | .rename _ new => some (.rename name new, [])
  | .capture history _ => some (.capture history name, [])
  | .resize _ cols rows =>
    if Terminal.Vt.clampDim cols = cols ∧ Terminal.Vt.clampDim rows = rows then
      some (.resize name cols rows, [])
    else none
  | .wait _ => some (.wait [name], [])
  | .serve | .serveTable .. => none

@[expose]
def Remote.answerOf (messages : List Value) (n : Int) (key : String) : Option Value :=
  (messages.find? fun message =>
        (ExactJSON.RPC.response? message).any fun read => read.1 == .integer n).bind
    (member? key)

@[expose]
def Remote.floor : Nat := 619

@[expose]
def Remote.Shook (messages : List Value) : Prop :=
  ∃ welcome : Welcome,
    Remote.answerOf messages 1 "result" = some welcome.json ∧
      welcome.protocolVersion ∈ versions ∧ Remote.floor ≤ welcome.serverInfo.build

@[expose]
def Remote.Answered (code : Os.Answer → UInt32) (messages : List Value) (answer : Os.Answer)
    (shows : Shows) : Prop :=
  (∃ result : Result,
      Remote.answerOf messages 2 "result" = some result.json ∧
        result.answer = answerName answer ∧
        result.code = (code answer).toNat ∧ result.toShows = shows) ∨
    Remote.answerOf messages 2 "result" = none ∧
      (Remote.answerOf messages 2 "error").isSome ∧ answer = .usage ∧ shows = {}

@[expose]
def Remote.Lists (code : Os.Answer → UInt32) (messages : List Value) (records : List Record) :
    Prop := ∃ shows, Remote.Answered code messages .done shows ∧ shows.records? = some records

@[expose]
def Remote.Foreign (messages : List Value) (status : UInt32) : Prop :=
  ¬Remote.Shook messages ∧
    (status = 2 ∨
      (Remote.answerOf messages 1 "result").isSome ∨ (Remote.answerOf messages 1 "error").isSome)

inductive Remote.Heard where
  | answered (answer : Os.Answer) (shows : Shows)
  | refused
  | silent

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
          ((reader.fromValue? (.tableOf [called])).toOption.bind Method.call?).bind fun read =>
            (perform read).toOption) =
      Remote.asked request name input ∧
    (heard messages status = .answered answer shows ↔
      Remote.Shook messages ∧ Remote.Answered code messages answer shows) ∧
    (heard messages status = .refused ↔ Remote.Foreign messages status) ∧
    answerOf (found answer shows) = answer ∧
    said host shows = (shows.said?.getD []).map fun text => clean host ++ ": " ++ clean text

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

@[expose]
def Remote.Unheard (unheard : String → List String → List String) (clean : String → String)
    (host : String) (errors : List String) : Prop :=
  unheard host errors =
    errors.map (fun line => clean host ++ ": " ++ clean line) ++
      [(Serve.noAnswer (clean host)).message]

@[expose]
def Remote.unawaited : List String :=
  ["session/wait", "session/kill", "session/attach", "session/table"]

@[expose]
def Remote.answerMs (method : String) : Option Nat :=
  if method ∈ Remote.unawaited then none else some Patience.remoteWaitMs

@[expose]
def Remote.reads : List String := ["initialize", "sessions/list", "session/capture", "session/wait"]

@[expose]
def Remote.overdueWords (host : String) (untold : Bool) : String :=
  "no answer from linger serve on '" ++ host ++ "' within " ++
    toString (Patience.remoteWaitMs / 1000) ++
    " s, so linger ended its transport: " ++
    if untold then "it cannot tell what was done there" else "it changed nothing there"

@[expose]
def Remote.Overdue (says : String → Bool → List String → List String) (clean : String → String)
    (host : String) (untold : Bool) (errors : List String) : Prop :=
  says host untold errors =
    errors.map (fun line => clean host ++ ": " ++ clean line) ++
      [Remote.overdueWords (clean host) untold]

@[expose]
def Remote.noticed : List String := ["session/wait", "session/kill"]

@[expose]
def Remote.deadMs (method : String) : Option Nat :=
  if method ∈ Remote.noticed then some Patience.remoteWaitMs else none

@[expose]
def Remote.deadWords (host : String) (untold : Bool) : String :=
  "linger serve on '" ++ host ++ "' wrote nothing for " ++
    toString (Patience.remoteWaitMs / 1000) ++
    " s, so linger ended its transport: " ++
    if untold then "it cannot tell what was done there" else "it changed nothing there"

@[expose]
def Remote.Dead (says : String → Bool → List String → List String) (clean : String → String)
    (host : String) (untold : Bool) (errors : List String) : Prop :=
  says host untold errors =
    errors.map (fun line => clean host ++ ": " ++ clean line) ++
      [Remote.deadWords (clean host) untold]

@[expose]
def Remote.Listing (rows : String → List Record → List Record)
    (listing : List (String × Option (List Record)) → List Record × Api.Found)
    (hosts : List (String × Option (List Record))) : Prop :=
  listing hosts =
    (hosts.flatMap fun host => (host.2.map (rows host.1)).getD [],
      if hosts.all fun host => host.2.isSome then .done else .refused)

structure RemoteClient where
  call : Api.Request → String → List UInt8 → Option (String × Value)
  heard : List Value → UInt32 → Remote.Heard
  found : Os.Answer → Shows → Api.Found
  said : String → Shows → List String
  rows : String → List Record → List Record
  unheard : String → List String → List String
  answerMs : String → Option Nat
  overdue : String → Bool → Api.Found
  overdueSays : String → Bool → List String → List String
  deadMs : String → Option Nat
  deadSays : String → Bool → List String → List String
  listing : List (String × Option (List Record)) → List Record × Api.Found
  relay : Id → Value → List Session.Wire.Msg
  tableRelay : Id → Option Table.Grid → Value → Option Table.Look × List Session.Wire.Msg
  keys : Id → List UInt8 → Value
  handshake : String → String
  request : Nat → String → Value → String
  lines : String → String → Value → String
  up : Id → String → List String → Session.Wire.Msg → List String
  noted : Id → Session.Wire.Msg → List String
  forwarded : Id → Bool → Nat → Handed → String
  leave : Id → Nat → String
  tabling : String → Bool → String
  H : Type
  hostStart : H
  hostFeed : H → ByteArray → H × Array HostLine

@[expose]
def RemoteClient.hostRun (R : RemoteClient) : R.H → List (List UInt8) → R.H × List HostLine
  | h, [] => (h, [])
  | h, chunk :: chunks =>
    ((RemoteClient.hostRun R (R.hostFeed h (ByteArray.mk chunk.toArray)).1 chunks).1,
      (R.hostFeed h (ByteArray.mk chunk.toArray)).2.toList ++
        (RemoteClient.hostRun R (R.hostFeed h (ByteArray.mk chunk.toArray)).1 chunks).2)

@[expose, reducible]
def OneRequest (J : Json) (C : Cli) (M : Machine) (R : RemoteClient) (T : Linger.Target.Targets)
    (S : Linger.Display.Statuses) : Prop :=
  J.request? = Call.requestOf C.parse ∧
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
            M.client (M.step s ev).1 =
              (Initialize.named? J.reader (M.phase s) ev).getD (M.client s) ∧
            ∀ (v : Value) (id : Id) (params : Value) (capabilities : Option NoParams)
              (clientInfo : Info) (version : String),
              M.phase s = .fresh →
                ev = .received (.ok v) →
                ExactJSON.RPC.request? v = some (some id, "initialize", params) →
                J.reader.fromValue? (.tableOf [("initialize", params)]) =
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
    ((∀ (host : String) (messages : List Value) (status : UInt32) (records : List Record),
        Remote.Rows R.heard R.rows T.accept C.code S T.scrub host messages status records) ∧
      (∀ (host : String) (errors : List String), Remote.Unheard R.unheard T.scrub host errors) ∧
      (∀ hosts : List (String × Option (List Record)), Remote.Listing R.rows R.listing hosts) ∧
      (∀ method : String, R.answerMs method = Remote.answerMs method) ∧
      (∀ method : String, R.overdue method false = .late) ∧
      (∀ method : String,
        R.overdue method true = if method ∈ Remote.reads then .late else .untold) ∧
      ∀ (host : String) (untold : Bool) (errors : List String),
        Remote.Overdue R.overdueSays T.scrub host untold errors) ∧
    (∀ t : Linger.Target.Remote.Transport, T.argv t = t.command ++ ["linger", "serve"]) ∧
    Reached M.init M.step
      (fun s =>
        (∀ ids : List Id,
            ids.Nodup → (∀ i ∈ ids, (M.watching s i).isSome) → ids.length ≤ maxWatches) ∧
          (∀ (id : Id) (w : Watch) (link : Link),
            M.watching s id = some w →
              w.link? = some link → link.Bounded ∧ (w.converses = some true → link.awaits = [])) ∧
          ∀ (version : String) (v : Value) (id : Id) (params : Value) (m : Method) (c : Call)
            (request : Api.Request) (bytes : List UInt8),
            M.phase s = .ready version →
              ExactJSON.RPC.request? v = some (some id, c.method, params) →
              J.reader.fromValue? (.tableOf [(c.method, params)]) = .ok m →
              m.call? = some c →
              J.request? c = .ok (request, bytes) →
              (c.subscribes = false →
                  ∃ ticket,
                    (M.step s (.received (.ok v))).2 =
                      [.perform (.call ticket) c.method request bytes (M.client s)]) ∧
                (c.subscribes = true →
                  c.watches = false →
                  M.subscription s = none →
                  M.watching s id = none →
                  (M.step s (.received (.ok v))).2 =
                      [.perform (.stream id) c.method request bytes (M.client s)] ∧
                    M.subscription (M.step s (.received (.ok v))).1 = some id ∧
                    M.watching (M.step s (.received (.ok v))).1 = M.watching s) ∧
                (c.subscribes = true →
                  c.watches = false →
                  (M.subscription s ≠ none ∨ (M.watching s id).isSome) →
                  M.step s (.received (.ok v)) =
                    (s, [.respond (ExactJSON.RPC.response id (.ok (J.result .refused {})))])) ∧
                (c.watches = true →
                  M.subscription s ≠ some id →
                  M.watching s id = none →
                  (∀ ids : List Id,
                    ids.Nodup → (∀ i ∈ ids, (M.watching s i).isSome) → ids.length < maxWatches) →
                  (M.step s (.received (.ok v))).2 =
                      [.perform (.stream id) c.method request bytes (M.client s)] ∧
                    M.watching (M.step s (.received (.ok v))).1 id = c.watch? request) ∧
                (c.watches = true →
                  (M.subscription s = some id ∨
                    (M.watching s id).isSome ∨
                    ∃ ids : List Id,
                      ids.Nodup ∧ (∀ i ∈ ids, (M.watching s i).isSome) ∧ maxWatches ≤ ids.length) →
                  M.step s (.received (.ok v)) =
                    (s, [.respond (ExactJSON.RPC.response id (.ok (J.result .refused {})))]))) ∧
    (∀ s, T.scrub s = Linger.Target.Remote.dropControls s) ∧
    (∀ hosts, T.checkHosts hosts = Linger.Target.Remote.exactHosts hosts) ∧
    (∀ lines, T.config lines = Linger.Target.Remote.configOf T.checkHosts T.scrub lines) ∧
    (∀ config host, T.transportFor config host = Linger.Target.Remote.transportIn config host) ∧
    R.handshake = Remote.handshake write ∧
    R.request = Remote.request write ∧
    R.lines = Remote.lines write ∧
    R.up = Remote.up write ∧
    R.noted = Remote.noted write ∧
    R.forwarded = Remote.forwarded write R.keys ∧
    R.leave = Remote.leave write ∧
    R.tabling = Remote.tabling write ∧
    R.call = Remote.call ∧
    ∀ chunks : List (List UInt8),
      (R.hostRun R.hostStart chunks).2.map HostLine.received =
          Received.linesAt hostLineCap chunks.flatten ∧
        (R.hostRun R.hostStart chunks).1 =
          (R.hostFeed R.hostStart
              (ByteArray.mk (Received.heldAt hostLineCap chunks.flatten).toArray)).1

@[expose, reducible]
def DeadLinksFound (M : Machine) (R : RemoteClient) (T : Linger.Target.Targets) : Prop :=
  (∀ method : String, R.deadMs method = Remote.deadMs method) ∧
    (∀ (method : String) (ms : Nat), R.deadMs method = some ms → M.noticeMs + Patience.lagMs < ms) ∧
    ∀ (host : String) (untold : Bool) (errors : List String),
      Remote.Dead R.deadSays T.scrub host untold errors

@[expose]
def Remote.output (params : Value) : Value :=
  .tableOf [("jsonrpc", .string "2.0"), ("method", .string "session/output"), ("params", params)]

@[expose]
def Remote.keys (id : Id) (bytes : List UInt8) : Value :=
  Keys.json { data := Base64.encode bytes, subscription := id }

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
    (∀ message,
      ExactJSON.RPC.notification? message = none →
        ExactJSON.RPC.response? message = none → relay id message = []) ∧
    Carries id typed (keys id typed)

@[expose]
def Remote.unadmitted : List UInt8 :=
  "the host sent a frame serve-table 2 does not admit".toUTF8.toList

@[expose]
def Remote.tableEnd (relay : Id → Value → List Session.Wire.Msg) (id : Id) (params : Value) :
    List Session.Wire.Msg :=
  match member? "closed" params with
  | some closed =>
    relay id (Remote.output (.tableOf [("closed", closed), ("subscription", id.value)]))
  | none => []

@[expose]
def Remote.Tables
    (tableRelay : Id → Option Table.Grid → Value → Option Table.Look × List Session.Wire.Msg)
    (relay : Id → Value → List Session.Wire.Msg) (id : Id) : Prop :=
  (∀ grid message params (f : Table.Frame),
      ExactJSON.RPC.notification? message = some ("session/table/changed", params) →
        member? "subscription" params = some id.value →
        Table.Admits f →
        f.WrittenIn params →
        tableRelay id grid message =
          (some { grid := Table.Grid.apply grid f, passed := f.passed },
            Remote.tableEnd relay id params)) ∧
    (∀ grid message params,
      ExactJSON.RPC.notification? message = some ("session/table/changed", params) →
        member? "subscription" params = some id.value →
        (∀ f : Table.Frame, Table.Admits f → ¬f.WrittenIn params) →
        tableRelay id grid message = (none, [.err Remote.unadmitted])) ∧
    (∀ grid message params,
      ExactJSON.RPC.notification? message = some ("session/table/changed", params) →
        member? "subscription" params ≠ some id.value → tableRelay id grid message = (none, [])) ∧
    ∀ grid message,
      (∀ params, ExactJSON.RPC.notification? message ≠ some ("session/table/changed", params)) →
        tableRelay id grid message = (none, relay id message)

@[expose]
def Remote.Older (heard : List Value → UInt32 → Remote.Heard)
    (relay : Id → Value → List Session.Wire.Msg)
    (tableRelay : Id → Option Table.Grid → Value → Option Table.Look × List Session.Wire.Msg) :
    Prop :=
  ∀ host ∈ Frozen.hosts,
    heard [host.welcome, host.listed] 0 =
        .answered .done { records? := some [], said? := some [], saidDropped? := some 0 } ∧
      heard [host.welcome, host.refused] 0 = .answered .usage {} ∧
      Session.Wire.shown (relay (.integer 2) host.output) = host.shown ∧
      tableRelay (.integer 2) none host.changed = (some host.look, [])

@[expose, reducible]
def Table.Relayed.of (R : RemoteClient) (M : Machine) (key : Id) (evs : List Event)
    (frames : List Table.Frame) : Prop :=
  Table.Relayed R.tableRelay M.step key none M.init evs frames

@[expose, reducible]
def Table.Joined.of (M : Machine) (key : Id) (evs : List Event) (frames : List Table.Frame) :
    Prop := Table.Joined M.watching M.step key {} M.init evs frames

@[expose]
def SubscriptionsExact {V : Type} (live : V → Prop) (screenText : V → List UInt8)
    (rowCount : V → Nat) (getRow : V → Nat → Terminal.Vt.Row) (cursorPos : V → Nat × Nat)
    (getModes : V → Terminal.Vt.Modes) (windowTitle : V → String) (textChar : Char → Char)
    (rowText : Terminal.Vt.Row → List UInt8) (M : Machine) (J : Json) (C : Cli) (Sc : Screener V)
    (R : RemoteClient) (colCount : V → Nat) (utf8s : List Char → List UInt8)
    (trim : List Char → List Char) (P : Table.Peer.Machine)
    (fields : Session.Ending → List (String × String)) : Prop :=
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
    Table.OneRenderer live rowCount colCount getRow getModes utf8s trim rowText Sc.render Sc.runs
      Sc.grid Sc.frames ∧
    Reached M.init M.step
      (fun s =>
        ∀ version,
          M.phase s = .ready version →
            (∀ id pending screen left found said,
                HistoryLog M.watching M.step J.result C.answer C.code textChar J.records fields s id
                  pending screen left found said) ∧
              (∀ id pending bytes found said,
                AttachStream M.watching M.step J.result C.answer C.code textChar J.records fields s
                  id pending bytes found said) ∧
              (∀ id was now screen left found said,
                ScreenTable M.watching M.step J.result C.answer C.code textChar J.records fields
                  Sc.changes s id was now screen left found said) ∧
              TableFollows M.watching M.step J.result C.answer C.code textChar J.records fields
                Sc.frames s ∧
              ControlsReach M.watching M.step J.result s ∧
              KeysReach M.watching M.step J.result s ∧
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
    R.keys = Remote.keys ∧ ∀ id, Remote.Tables R.tableRelay R.relay id

@[expose]
def Turn.Due (M : Machine) (s : M.State) : Turn → Prop
  | .table => (M.step s .writable).2 ≠ [] ∧ M.told s ≠ M.latest s
  | .watch id => (M.step s (.flush id)).2 ≠ []

@[expose]
def UpdatesInTurn (M : Machine) : Prop :=
  Reached M.init M.step fun s =>
    (M.turns s).Nodup ∧
      (M.turns s).length ≤ maxWatches + 1 ∧
      (∀ t ∈ M.turns s,
        (t = .table ∧ (M.subscription s).isSome) ∨ ∃ id, t = .watch id ∧ (M.watching s id).isSome) ∧
      (∀ t, t.Due M s → t ∈ M.turns s) ∧
      (∀ t rest, M.turns s = t :: rest → M.turns (M.step s t.event).1 = rest) ∧
      ∀ ev,
        ev.writer = false →
          ∃ kept added,
            kept.Sublist (M.turns s) ∧
              M.turns (M.step s ev).1 = kept ++ added ∧ ∀ t ∈ added, t ∉ M.turns s

@[expose]
def Turn.Waits (M : Machine) (t : Turn) : M.State → List Event → Prop
  | _, [] => True
  | s, ev :: evs =>
    t.Due M s ∧
      (ev.writer = true → ∃ first rest, M.turns s = first :: rest ∧ first ≠ t ∧ ev = first.event) ∧
      Turn.Waits M t (M.step s ev).1 evs

@[expose]
def LinesBounded (M : Machine) : Prop :=
  M.lines M.init = [] ∧
    M.listings M.init = [] ∧
    Reached M.init M.step
      (fun s =>
        (∀ line ∈ M.lines s, line ≠ []) ∧
          (M.lines s).flatten.Nodup ∧
          (∀ read,
            M.lines (M.step s (.received read)).1 =
                (if tickets (M.step s (.received read)).2 = [] then []
                  else [tickets (M.step s (.received read)).2]) ++
                  M.lines s ∧
              M.listings (M.step s (.received read)).1 =
                M.listings s ++ subscribing (M.step s (.received read)).2) ∧
          (∀ ticket found shows,
            ticket ∈ (M.lines s).flatten →
              M.lines (M.step s (.answered (.call ticket) found shows)).1 =
                  ((M.lines s).map (·.erase ticket)).filter (· ≠ []) ∧
                M.listings (M.step s (.answered (.call ticket) found shows)).1 = M.listings s) ∧
          (∀ ticket found shows,
            ticket ∉ (M.lines s).flatten →
              M.step s (.answered (.call ticket) found shows) = (s, [])) ∧
          (∀ id found shows,
            id ∈ M.listings s →
              M.listings (M.step s (.answered (.stream id) found shows)).1 =
                  (M.listings s).erase id ∧
                M.lines (M.step s (.answered (.stream id) found shows)).1 = M.lines s) ∧
          (∀ id found shows,
            id ∉ M.listings s → M.step s (.answered (.stream id) found shows) = (s, [])) ∧
          ∀ ev,
            (∀ read, ev ≠ .received read) →
              (∀ asker found shows, ev ≠ .answered asker found shows) →
              M.lines (M.step s ev).1 = M.lines s ∧ M.listings (M.step s ev).1 = M.listings s) ∧
    (∀ evs,
      Roomy M.init M.step M.lines M.listings evs →
        awaiting M.lines M.listings (reach M.init M.step evs) < maxInFlight + maxAsks) ∧
    ∃ evs read,
      Roomy M.init M.step M.lines M.listings (evs ++ [.received read]) ∧
        (∃ version, M.phase (reach M.init M.step evs) = .ready version) ∧
        tickets (M.step (reach M.init M.step evs) (.received read)).2 ≠ []

@[expose, reducible]
def PendingNoticed (M : Machine) : Prop :=
  M.noticeMs = Patience.noticeMs ∧
    Reached M.init M.step
      (fun s =>
        (M.step s .ticked).1 = s ∧
          (∀ version,
            M.phase s = .ready version →
              (M.step s .ticked).2 =
                if awaiting M.lines M.listings s = 0 then [] else [Effect.pending]) ∧
          ((∀ version, M.phase s ≠ .ready version) → (M.step s .ticked).2 = []))

end Linger.App.Serve

namespace Linger.App

@[expose, reducible]
def ResumeRestores {V S P : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V)
    (init : Nat → Nat → V) (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (quiesce : V → V) (decodable : V → Prop) (renewed : V → V)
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
              renewed (quiesce c.vt) ∧
            fieldList
                (boot (bootVt ((store.load (store.save c)).map (·.vt)))
                  (((store.load (store.save c)).map (·.fields)).getD []) metaKv) =
              (c.fields.filter (Session.recordField ·.1)).take Session.maxFields) ∧
    (∀ (create : Bool) (file : Os.Found ByteArray),
      K.recover create file =
        match file with
        | .missing => if create then .fresh else .refuse .notFound
        | .found bytes => ((store.load bytes).map Recovery.resume).getD (.refuse .notDone)
        | .failed _ => .refuse .failed) ∧
    (∀ (pane : Import.Resurrect.Pane) (contents : Option String),
      (I.checkpoint pane contents).cwd = pane.dir ∧
        (I.checkpoint pane contents).fields.lookup "tmux.command" = some pane.details.command ∧
        (I.checkpoint pane contents).fields.lookup "tmux.saved-command" =
          some pane.details.savedCommand ∧
        (I.checkpoint pane contents).fields.lookup "tmux.capture" =
          some (if contents.isSome then "saved" else "none")) ∧
    (∀ (saved final : Os.Found ByteArray),
      K.shows saved final =
        match saved with
        | .found bytes =>
          ((store.load bytes).map fun c => Capture.Shown.screen c.vt).getD (.damaged .checkpoint)
        | .failed why => .unread .checkpoint why
        | .missing =>
          match final with
          | .found bytes =>
            ((store.load bytes).map fun c => Capture.Shown.screen c.vt).getD (.damaged .finalScreen)
          | .failed why => .unread .finalScreen why
          | .missing => .missing) ∧
    (∀ (restored : Option V), bootVt restored = (restored.map renewed).getD (init 80 24)) ∧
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

@[expose, reducible]
def UnloadedTold {V : Type} (K : Client.Policy V) : Prop :=
  (∀ file name path read, K.unloaded file name path read = Recovery.says file name path read) ∧
    ∀ name state why, K.unresolved name state why = Recovery.unresolved name state why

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
          K.recover create
                (Os.Found.ofOption (afterCrash (some (store.save old)) (store.save new) synced)) =
              .resume c ∧
            (c = { new with vt := quiesce new.vt } ∨
              synced = false ∧ c = { old with vt := quiesce old.vt })) ∧
    (∀ (vt : V) (fields metaKv : List (String × String)) (post : List Session.Event),
      Session.Trace.unended post = true →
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
      Session.Trace.unended (pre ++ ev :: post) = true →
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
      Session.Trace.unended (pre ++ .checkpointFailed :: post) = true →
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

namespace Disk

@[expose]
def path (P : Session.Process) : Session.Disk.Fence → Nat
  | .begin => P.claimWaitMs
  | .release | .exit => 0

@[expose]
def races {V : Type} (P : Session.Process) (K : Client.Policy V) :
    Session.Disk.Fence → List (Nat × Nat)
  | .begin =>
    [(path P .begin, K.startWaitMs), (path P .begin, K.socketWaitCapMs), (0, K.takenWaitMs)]
  | .release => [(path P .release, K.heldNameMs)]
  | .exit => []

end Disk

@[expose, reducible]
def AnswersTrue {V W : Type} (store : Session.Checkpoint.Store V) (I : Import.Importer W)
    (K : Client.Policy V) (outcomeFields : Session.Outcome → List (String × String))
    (endingFields : Session.Ending → List (String × String))
    (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  (∀ (deadline heldSince : Option Nat) (now : Nat) (pane : Bool),
      (afterSave (store.writeRecord I.dismissal)).bind Session.Record.decode = some .dismissed ∧
        K.kept (afterSave (store.writeRecord I.dismissal)) false false pane = .nothing true ∧
        Wait.Next.told
            (K.wait deadline heldSince now
              (.recorded
                (K.kept (afterSave (store.writeRecord I.dismissal)) false false pane).answer)) =
          some .notFound) ∧
    (∀ (viewer : Visit.Viewer) (o : Session.Outcome) (n : UInt8) (seen : Option Session.Seen),
      K.visit viewer (afterSave (store.writeRecord (.ended o))) =
          (if viewer = .watcher then [.show, .tell o]
          else
            if o.interrupts = true then [.resume]
            else if viewer = .typist then [.show, .tell o, .discard] else [.show, .tell o]) ∧
        K.visit viewer (afterSave (store.writeRecord (.saved n))) =
          (if viewer = .watcher then [.show] else [.resume]) ∧
        K.visit viewer (afterSave (store.writeRecord (.running seen))) =
          (if viewer = .watcher then [.show] else [.resume]) ∧
        K.visit viewer none = (if viewer = .watcher then [.show] else [.resume])) ∧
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
        (heard = .elsewhere →
          (∀ due, deadline = some due → now < due) →
          K.wait deadline heldSince now heard = .again none)) ∧
    (∀ heard : Kill.Heard,
      K.kill heard =
          (if heard = .free ∨ heard = .newer ∨ heard = .ended then .answer .done else .again) ∧
        ∀ name, K.killSays name heard = Kill.says name heard) ∧
    ((∀ total count,
        K.send total (.typed count) =
          if total ≤ count then .done else if count = 0 then .missing else .refused) ∧
      (∀ total, K.send total .cut = .unknown) ∧
      (∀ total why, K.send total (.refused why) = .refused) ∧
      (∀ total, K.send total .gone = .missing) ∧
      ∀ name total heard, K.sendSays name total heard = Send.says name total heard) ∧
    (∀ name asked, K.waitingSays name asked = Connect.says name asked) ∧
    (∀ why, K.attachFound why = Attach.found why) ∧
    (∀ name unsent, K.unsentSays name unsent = Attach.says name unsent) ∧
    (∀ o, endingFields (.program o) = outcomeFields o) ∧
    (∀ e₁ e₂, endingFields e₁ = endingFields e₂ → e₁ = e₂) ∧
    (∀ (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard),
      K.wait deadline heldSince now heard = Wait.decide K.heldNameMs deadline heldSince now heard) ∧
    ∀ (viewer : Visit.Viewer) (record : Option (List UInt8)),
      K.visit viewer record = Recovery.visit viewer record

@[expose, reducible]
def StartsOnce {V : Type} (K : Client.Policy V) : Prop :=
  ∀ looks : List Bool, Attach.begun K.starts looks false = if looks.contains true then 1 else 0

@[expose, reducible]
def NamesReadAsWritten (N : Session.Names.Directory) : Prop :=
  (∀ name, Target.Name.Accepted name → N.entryName (N.entryFile name) = some name) ∧
    (∀ id, Session.Names.Fresh id ∨ Target.Name.Valid id → N.idOf (N.entryBytes id) = some id) ∧
    (∀ bytes, N.idOf bytes = Session.Names.idOf bytes) ∧
    (∀ r ∈ Session.Names.references, Session.Names.readOf N r.files = r.table) ∧
    (∀ name,
      Target.Name.Accepted name →
        Session.Names.NameRecord.decode (N.recordBytes name) = some name ∧
          Session.Names.NameRecord.headed Session.Names.NameRecord.version (N.recordBytes name) =
            true) ∧
    (∀ v ∈ Session.Names.NameRecord.formats,
      ∃ r ∈ Session.Names.NameRecord.references,
        r.format = v ∧ Session.Names.NameRecord.headed v r.bytes = true) ∧
    ∀ r ∈ Session.Names.NameRecord.references, Session.Names.NameRecord.decode r.bytes = some r.name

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
    (∀ args, T.targetArgs args = Target.Remote.operand args) ∧
    (∀ target, T.parseTarget target = Target.Remote.targetOf T.targetValid target) ∧
    NamesReadAsWritten N

@[expose, reducible]
def OneOwner {V : Type} (grant : Session.Claim.State → Nat → Nat → Bool)
    (N : Session.Names.Directory) (P : Session.Process) (I : Import.Importer V) : Prop :=
  (∀ s,
      Session.Claim.Reachable grant N.enters s →
        ∀ (a b resource : Nat) (left right : Session.Claim.Lease),
          s.active a = some left →
            s.active b = some right → left.Uses resource → right.Uses resource → a = b) ∧
    (((∀ look, P.heard look = Session.Start.heardOf look) ∧
        ∀ failure, P.unreached failure = Session.Start.unreachedOf failure) ∧
      (∀ heard saved fails, P.result heard saved fails = Session.Start.expected heard saved fails) ∧
      ∀ heard saved, P.resumes heard saved = Session.Start.resumeOf heard saved) ∧
    (∀ r,
      Session.Start.Reachable P.runs P.begins P.answer r →
        (r.answer = some .started → r.runs = true) ∧
          (r.answer = some .notStarted → r.runs = false) ∧
          (r.taker = some .daemon →
            r.settled = false →
            ∀ saved,
              ∃ s,
                Session.Start.Step P.runs P.begins P.answer r s ∧
                  s.saved = saved ∧ s.runs = true)) ∧
    (∀ took said, P.answer took said = .unknown → took = false ∧ said = none) ∧
    (∀ records panes, I.listed records panes = panes.filter fun pane => !records.holds pane.name) ∧
    (∀ records pane contents,
      I.adopt records pane contents =
        if records.holds pane.name then none else some (I.checkpoint pane contents)) ∧
    (∀ records name, N.release records name = Session.Locks.releaseOf records name) ∧
    ∀ socket checkpoint, N.enters socket checkpoint = Session.Claim.entersOf socket checkpoint

@[expose, reducible]
def Bounded {V S H P : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × H)) (step : S → Session.Event → S × List (Session.Effect P))
    (fields : S → List (String × String)) (nextTick : S → Option Nat) (Q : Session.Process)
    (K : Client.Policy V) (I : Import.Importer V) : Prop :=
  Session.Bounds boot load step fields nextTick ∧
    Session.Offloop.Coalesces Q.ask Q.done ∧
    (∀ (R W : Type) (o : Session.Offloop R W) (w : W), Q.ask o w = Session.Offloop.askOf o w) ∧
    Capture.LocksToRead K.phases K.capture ∧
    (∀ now deadlines, Q.pollTimeout now deadlines = Session.Poll.timeoutOf now deadlines) ∧
    (∀ contents, (I.captureBytes contents).length ≤ 2 * I.captureLimit) ∧
    I.captureLimit = Import.Resurrect.captureLimit ∧
    Q.handedCap = Session.Start.handedCap ∧
    Q.handedStep = Session.Start.handedStep ∧
    (∀ held seen bytes, Q.handedStep held seen = .holds bytes → bytes.size ≤ Q.handedCap) ∧
    (∀ seen, Session.Start.Handed.polls Q.handedStep ByteArray.empty seen ≤ Q.handedCap + 1) ∧
    Q.answerCap = Session.Upgrade.answerCap ∧
    Q.room = Session.Upgrade.room ∧
    Q.gather = Session.Upgrade.gather ∧
    (∀ held, Q.admits held = Session.maxClients - held) ∧
    ∀ peers, Q.lets peers = Session.Peer.excess peers

@[expose, reducible]
def HandedFits (starts : List (List UInt8) → List (List UInt8) → Bool) (P : Session.Process) :
    Prop :=
  (∀ entries,
      (P.handEnvironment entries).size =
        (Session.Start.handedHeader entries.length).toUTF8.size + 1 +
          (entries.map (·.length + 1)).sum) ∧
    ∀ argv entries, starts argv entries = true → (P.handEnvironment entries).size ≤ P.handedCap

@[expose, reducible]
def Patient {V : Type} (P : Session.Process) (N : Session.Names.Directory) (K : Client.Policy V)
    (I : Import.Importer V) (L : Display.Listings) : Prop :=
  P.claimWaitMs = Session.claimWaitMs ∧
    P.probeMs = Session.probeMs ∧
    P.handedWaitMs = Session.handedWaitMs ∧
    P.replyMs = Session.replyMs ∧
    (∀ knocked, P.knocks knocked = Session.knocksOf knocked) ∧
    N.lockWaitMs = Session.Names.lockWaitMs ∧
    K.summaryMs = Patience.summaryMs ∧
    K.startWaitMs = Patience.startWaitMs ∧
    K.socketWaitCapMs = Patience.socketWaitCapMs ∧
    K.takenWaitMs = Patience.takenWaitMs ∧
    K.upgradeWaitMs = Patience.upgradeWaitMs ∧
    K.heldNameMs = Patience.heldNameMs ∧
    I.exportMs = Import.Resurrect.exportMs ∧
    I.commandMs = Import.Resurrect.commandMs ∧
    I.listedMs = Import.Resurrect.listedMs ∧
    P.drainTimeoutMs = Session.drainTimeoutMs ∧
    (∀ look, P.again look = Session.Start.asksAgain look) ∧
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

@[expose, reducible]
def DiskWaitsBounded {V : Type} (P : Session.Process) (K : Client.Policy V) : Prop :=
  P.lateMs = Session.Disk.lateMs ∧
    (∀ f, ∀ race ∈ Disk.races P K f, race.1 + Session.Disk.marginMs ≤ race.2) ∧
    P.probeMs + P.probeMs + Session.Disk.marginMs ≤ K.upgradeWaitMs

@[expose, reducible]
def KillWaits {V S W Plan : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Session.Event → S × List (Session.Effect Plan))
    (client? : S → Nat → Option Session.Peer) (peers : S → List Session.Peer) (P : Session.Process)
    (K : Client.Policy V) : Prop :=
  (∀ e : Session.Ending,
      K.killHears e = Kill.hears e ∧
        K.kill (K.killHears e) = if e.outlived then .again else .answer .done) ∧
    (∀ look, P.again look = true → P.heard look = none) ∧
    (∀ c : Session.Loop.Call, ∃ w ∈ P.writers, P.callOn c = some w) ∧
    (∀ (c : Session.Loop.Call) (ms : Nat), P.awaits c = .upTo ms → 2 * ms ≤ P.replyMs) ∧
    2 * P.failedNapCapMs ≤ P.replyMs ∧
    ∀ (o : Session.Origin V) (pre : List Session.Event) (s : S),
      Session.Trace.unended pre = true →
        Session.reach boot load step o pre = some s →
        (∀ (id : Nat) (m : Session.Wire.Msg),
            (Session.Event.msg id m).kills (client? s) = true →
              Session.Kill.only id (step s (.msg id m)).2 = true) ∧
          ∀ outcome : Session.Outcome,
            (step s (.stopped outcome)).2 =
              Session.Ending.effects (.stopped outcome) (peers s)
                ((step s (.stopped outcome)).2.filter Session.Effect.isOutput)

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
    S.legend =
      "Attention" ::
          [Display.Status.Attention.asked, .unread].map
            (fun a => Display.Status.legendLine (S.mark a) a.meaning) ++
        "State" ::
          Display.Status.State.listed.map
            (fun x => Display.Status.legendLine (S.icon x) x.meaning) ∧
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
        Display.Status.Is (L.rowStatus (.recorded status))
          { daemonUp := false, exit := some status } ∧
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

@[expose, reducible]
def CliOneMeaning (C : Cli) (T : Target.Targets) (versionNumber : String) : Prop :=
  C.route = Entry.Route.of ∧
    (∀ args argv request,
      Entry.Route.of args = .session argv →
        C.parse argv = some request → (C.lookup (argv.headD "")).map (·.op) = some request.op) ∧
    C.plan = Api.Request.act ∧
    C.answer = Api.Found.answer ∧
    (∀ said : Api.Said,
      C.render said =
        (if said.fresh then "\r\n" else "") ++ "linger: " ++ said.text.map Api.Said.drawn ++ "\n") ∧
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
    C.usageLine = Commands.usageLine ∧
    C.complaint = Api.complaint T.targetArgs ∧ C.worse = Api.Found.worse

@[expose, reducible]
def CliOrthogonal (C : Cli) (T : Target.Targets) : Prop :=
  (∀ argv request,
      C.parse argv = some request ↔
        Api.Request.Spelled request ∧ (argv = request.argv ∨ argv = request.line.ended)) ∧
    (∀ request other,
      Api.Request.Spelled request →
        Api.Request.Spelled other →
        C.plan request = C.plan other → request.targets = other.targets → request = other) ∧
    (∀ command ∈ C.table,
      ∀ option ∈ command.options,
        ∃ request,
          Api.Request.Spelled request ∧ request.op = command.op ∧ option ∈ request.line.options) ∧
    (∀ request,
      Api.Request.Spelled request →
        ∃ command ∈ C.table,
          command.op = request.op ∧
            command.word = request.line.word ∧
            request.line.options.Sublist command.options ∧
            command.named.Fits request.line.names request.line.words) ∧
    C.top = Entry.top C.parse C.lookup ∧
    ∀ s name, T.fresh s = some name ↔ name = s ∧ Target.Name.Usable s

@[expose, reducible]
def HelpExact (C : Cli) (S : Display.Statuses) : Prop :=
  C.helpFooter = Commands.helpFooter S.legend [S.mark .asked, S.mark .unread] C.code

end Linger.App

namespace Linger.App.Signals

@[expose]
def startStatus : Session.Spawn.Failure → UInt8
  | .directory _ => 125
  | .notFound _ => 127
  | .notRunnable _ => 126

@[expose, reducible]
def Standard (C : Cli) (P : Session.Process) (E : Os.Env.Policy) : Prop :=
  C.code = Os.Answer.standard ∧
    (P.failureStatus = startStatus ∧ P.unsaved = .failed) ∧
    E.withColor = Os.Env.colorOf ∧
    E.escapes = Os.Env.escapesOf ∧
    E.shellOf = Os.Env.shellPolicy ∧
    E.detachEnabled = Os.Env.detachPolicy ∧
    E.remotesFile = Os.Env.remotesOf ∧
    E.resumeDir = Os.Env.resumeOf ∧
    C.ofCode = Os.Answer.ofCode ∧
    P.stopOf = Session.stopOf ∧
    P.endOfRound = Session.endOfRound ∧
    E.pathOf = Os.Env.pathPolicy ∧
    E.xdgOf = Os.Env.xdgPolicy ∧
    P.varOf = Session.Start.varOf ∧
    E.homeDir = Os.Env.homeOf ∧
    E.stateDir = Os.Env.stateOf ∧ C.uncaught = .failed ∧ C.noThread = .unknown

@[expose, reducible]
def StopHeard (reads : List UInt8 → List UInt8 → List (List UInt8)) (P : Session.Process) : Prop :=
  ∀ held came,
    (∀ b ∈ held ++ came, b ∈ Os.Signal.kinds) →
      (∀ r ∈ reads held came,
          ∀ ended : List Session.Event,
            (∀ s,
                r.find? Session.stopSignals.contains = some s →
                  (s ∈ held ∨ s ∈ came) ∧
                    P.endOfRound (P.stopOf r) ended =
                      (true,
                        if (r.takeWhile (!Session.stopSignals.contains ·)).contains 0 then
                          ended ++ [.signal s]
                        else .signal s :: ended)) ∧
              (r.find? Session.stopSignals.contains = none →
                P.endOfRound (P.stopOf r) ended = (!ended.isEmpty, ended))) ∧
        ((∃ s ∈ came, s ∈ Session.stopSignals) ∨ (came ≠ [] ∧ ∃ s ∈ held, s ∈ Session.stopSignals) →
          ∃ r ∈ reads held came, ∃ s ∈ r, s ∈ Session.stopSignals)

@[expose, reducible]
def EndHeard (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool)
    (P : Session.Process) : Prop :=
  (∀ t, P.asks t = Session.asksOf t) ∧
    (∀ carried closed, P.asks { piped := false, carried, closed } = true) ∧
    ∀ held came,
      (∀ b ∈ held ++ came, b ∈ Os.Signal.kinds) →
        (0 ∈ came ∨ came ≠ [] ∧ 0 ∈ held →
            ∃ r ∈ reads held came,
              0 ∈ r ∧ ∀ closed, P.asks { piped := true, carried := true, closed } = true) ∧
          (0 ∈ held → ∀ carried, P.asks { piped := true, carried, closed := hangs false } = true)

end Linger.App.Signals

namespace Linger.App

@[expose, reducible]
def WritesClean {V P S W F : Type} (L : Display.Listings) (J : Serve.Json)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Session.Event → S × List F)
    (infoText : S → List UInt8) (Sel : Selector.Machine) (titleAnsi : String → List UInt8)
    (titleUpdate : P → String → List UInt8) (screenText history : V → List UInt8)
    (leaveFrom : Bool → Nat → List UInt8) : Prop :=
  (∀ width layout info, ∀ c ∈ L.rowText width layout info, Display.Drawable c) ∧
    (∀ paint width rows, Display.Drawn (L.terminalListing paint width rows)) ∧
    (∀ rows record (key : String) (field : Display.Listing.Field),
      record ∈ J.records rows →
        record[key]? = some field → ∀ c ∈ key.toList ++ field.render.toList, Display.Printable c) ∧
    (∀ name notice, Display.Drawn (L.notification name notice)) ∧
    (∀ (o : Session.Origin V) pre s,
      Session.reach boot load step o pre = some s →
        ∃ cs : List Char,
          infoText s = cs.flatMap String.utf8EncodeChar ∧
            ∀ c ∈ cs, c = '\t' ∨ c = '\n' ∨ Display.Printable c) ∧
    Selector.Picker.Reached Sel.step Sel.enter Sel.relist
      (fun s =>
        ∀ snapshot statusOf loaded paint savedTmux remoteAge cols rows,
          Display.Drawn (Sel.frame s snapshot statusOf loaded paint savedTmux remoteAge cols rows) ∧
            ∀ row ∈ Sel.frameRows s snapshot statusOf loaded paint savedTmux remoteAge cols rows,
              Display.Drawn row) ∧
    (∀ before after, (∀ row ∈ after, Display.Drawn row) → Display.Drawn (Sel.update before after)) ∧
    Display.Clean Sel.enterAnsi ∧
    Display.Clean Sel.exitAnsi ∧
    (∀ title, Display.Clean (titleAnsi title)) ∧
    (∀ v title, Display.Clean (titleUpdate v title)) ∧
    (∀ v session application summary capacity,
      (∀ c ∈ summary.toList, Target.Name.bidiControl c = false) →
        Display.Drawn (titleUpdate v (L.compose session application summary capacity))) ∧
    (∀ v, Display.Clean (screenText v)) ∧
    (∀ v, Display.Clean (history v)) ∧
    ∀ width,
      Display.Clean (leaveFrom true width) ∧ leaveFrom false width = 0x18 :: leaveFrom true width

@[expose, reducible]
def Handover.Exact (plan : Api.Act → Nat → List (String × String) → Handover.Plan) : Prop :=
  ∀ (act : Api.Act) (b : Nat) (info : List (String × String)) (took : Bool),
    (plan act b info = .handOver ↔
        act.needsWire = true ∧
          (Handover.Daemon.ofInfo info).hands = true ∧
          (Handover.Daemon.ofInfo info).older b = true) ∧
      (act.needsWire = true →
        (Handover.Daemon.ofInfo info).hands = true →
        (∃ n,
            Handover.after (plan act b info) took (Handover.Daemon.ofInfo info) b = some n ∧
              b ≤ n) ∨
          plan act b info = .handOver ∧
            took = false ∧
            Handover.after (plan act b info) took (Handover.Daemon.ofInfo info) b =
              (Handover.Daemon.ofInfo info).build)

@[expose, reducible]
def UpgradeContinues {V S F : Type} (init : Nat → Nat → V) (feed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V) (quiesce : V → V) (decodable : V → Prop)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × Session.Handoff.World)) (step : S → Session.Event → S × List F)
    (save : S → Session.Handoff.World → Option (List UInt8)) (P : Session.Process)
    (K : Client.Policy V) (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat) : Prop :=
  (∀ (o : Session.Origin V) (pre : List Session.Event) (w : Session.Handoff.World),
      (Session.saveAt boot load step save o pre w).isSome =
        ((Session.reach boot load step o pre).isSome && Session.Trace.unended pre)) ∧
    (∀ (o : Session.Origin V),
      o.holds (Terminal.Vt.Live init feed resize quiesce decodable) →
        ∀ (pre : List Session.Event) (w : Session.Handoff.World) (b : List UInt8),
          Session.saveAt boot load step save o pre w = some b →
            load b = (Session.reach boot load step o pre).map fun s => (s, w)) ∧
    (∀ (reported : Option (List Nat)),
      P.proceeds reported = true ↔
        ∃ formats, reported = some formats ∧ Session.Handoff.version ∈ formats) ∧
    (∀ (pid : Nat) (w : Session.Handoff.World),
      w.fds.all (exec pid [w.childPid] (P.kept w)).2.2.contains = true) ∧
    Handover.Exact K.handover ∧
    K.reach = Handover.Reach.of ∧
    K.refusal = Handover.Refusal.says ∧
    P.formatsText = Session.Upgrade.formatsText ∧ P.readFormats = Session.Upgrade.readFormats

@[expose, reducible]
def ListingExact {V : Type} (L : Display.Listings) (S : Display.Statuses) (textChar : Char → Char)
    (J : Serve.Json) (Sel : Selector.Machine) (T : Target.Targets) (I : Import.Importer V) : Prop :=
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
            ' ' :: ((info.lookup "name").getD "").toList.map (Display.drawnText textChar) <+:
          L.rowText width layout info) ∧
        ∀ w,
          width = some w →
            Display.drawnColumns (L.rowText width layout info) ≤
              max w (4 + Display.drawnColumns ((info.lookup "name").getD "").toList)) ∧
    (∀ (layout : Display.Listing.Layout) (info : List (String × String)),
      (∃ blanks : List Char,
          (∀ c ∈ blanks, c = ' ') ∧
            (L.columns layout info).flatten = L.rowText none layout info ++ blanks) ∧
        (Display.drawnColumns ((info.lookup "name").getD "").toList ≤ layout.nameCol →
          ∀ k,
            Display.drawnColumns ((L.columns layout info).take k).flatten =
              (layout.spans.take k).sum)) ∧
    (∀ i (info info' : List (String × String)),
      (∀ key ∈ Display.Listing.cellSources.getD i [], info.lookup key = info'.lookup key) →
        (L.cells info)[i]? = (L.cells info')[i]?) ∧
    (∀ rows,
      J.records rows =
          rows.map
            (fun row =>
              Display.Listing.Record.ofRow
                (row.map fun field => (field.1.map textChar, field.2.map textChar))) ∧
        L.porcelain rows =
          String.join
            ((J.records rows).map fun record =>
              ExactJSON.write (ExactJSON.toValue record) ++ "\n")) ∧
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
      L.terminalListing .plain width rows =
          Display.Listing.printed
            (L.rowText width (Display.Listing.Layout.of L.cells rows width.isSome)) rows ∧
        ∀ paint,
          Display.unstyled (L.terminalListing paint width rows) =
            L.terminalListing .plain width rows) ∧
    (∀ info : List (String × String), L.program info = Display.Listing.program info) ∧
    (∀ w layout (info : List (String × String)),
      L.rowText (some w) layout info =
        (L.rowText none layout info).take (4 + ((info.lookup "name").getD "").length) ++
          Display.Listing.clip (w - 4 - Display.drawnColumns ((info.lookup "name").getD "").toList)
            ((L.rowText none layout info).drop (4 + ((info.lookup "name").getD "").length))) ∧
    (∀ (layout : Display.Listing.Layout) (info : List (String × String)),
      (L.columns layout info).drop 3 =
        layout.widths.zipIdx.map fun wi =>
          (if wi.1 = 0 then []
              else
                ' ' ::
                    Display.Listing.padTo wi.1
                      (Display.Listing.clip wi.1 ((L.cells info).getD wi.2 "").toList) ++
                  [' ']).map
            (Display.drawnText textChar)) ∧
    (∀ info : List (String × String),
      L.cells info =
        [Display.Listing.noteCell S.ofName
            (Display.Listing.only (Display.Listing.cellSources.getD 0 []) info),
          Display.Listing.captionCell S.ofAttentionName
            (L.caption (Display.Listing.only (Display.Listing.cellSources.getD 1 []) info))
            (Display.Listing.only (Display.Listing.cellSources.getD 1 []) info),
          L.program (Display.Listing.only (Display.Listing.cellSources.getD 2 []) info),
          Display.Listing.dirCell
            (L.caption (Display.Listing.only (Display.Listing.cellSources.getD 3 []) info))
            (Display.Listing.only (Display.Listing.cellSources.getD 3 []) info),
          Display.Listing.ageCell S.ofName
            (Display.Listing.only (Display.Listing.cellSources.getD 4 []) info),
          Display.Listing.watchCell
            (Display.Listing.only (Display.Listing.cellSources.getD 5 []) info)]) ∧
    (∀ (layout : Display.Listing.Layout) (info : List (String × String)),
      (L.columns layout info)[2]? =
        some
          ((Display.Listing.padTo layout.nameCol ((info.lookup "name").getD "").toList).map
            (Display.drawnText textChar))) ∧
    (∀ (layout : Display.Listing.Layout) (info : List (String × String)),
      L.rowText none layout info =
        (L.columns layout info).flatten.take (4 + ((info.lookup "name").getD "").length) ++
          (((L.columns layout info).flatten.drop
                  (4 + ((info.lookup "name").getD "").length)).reverse.dropWhile
              (· == ' ')).reverse) ∧
    ∀ paint width rows,
      L.terminalListing paint width rows =
        Display.Listing.styled
          (fun row => (Display.Listing.badges S.ofAttentionName S.ofName row).map paint.keep)
          (L.rowText width (Display.Listing.Layout.of L.cells rows width.isSome)) rows

@[expose, reducible]
def NamedAsListed {V : Type} (K : Client.Policy V) (L : Display.Listings) (S : Display.Statuses)
    (outcomeFields : Session.Outcome → List (String × String)) : Prop :=
  (∀ name row, K.named name (.listed row) = .lists row) ∧
    (∀ name outcome,
      K.named name (.recorded (some (.program outcome))) =
        .lists
          (L.rowFields name
            (("status", S.name (L.rowStatus (.recorded outcome.status.toNat)).state) ::
              ("attention",
                S.attentionName (L.rowStatus (.recorded outcome.status.toNat)).attention) ::
              outcomeFields outcome))) ∧
    (∀ name signal, K.named name (.recorded (some (.saved signal))) = .answer .missing) ∧
    (∀ name, K.named name (.recorded (some .dismissed)) = .answer .missing) ∧
    (∀ name, K.named name (.recorded none) = .answer .missing) ∧
    ∀ name, K.named name .held = .answer .refused

@[expose, reducible]
def SavedListed {V S W Plan : Type} (store : Session.Checkpoint.Store V)
    (outcomeFields : Session.Outcome → List (String × String))
    (endingFields : Session.Ending → List (String × String))
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Session.Event → S × List (Session.Effect Plan))
    (infoFields metaKv : S → List (String × String)) : Prop :=
  (∀ (o : Session.Origin V) (pre : List Session.Event) (s : S),
      Session.reach boot load step o pre = some s →
        (∀ kv ∈ metaKv s, kv.1 ∉ Session.Ending.keys) →
        store.told (infoFields s) =
          (Session.traceAfter boot load step o [] pre).bind Session.Effect.leaves) ∧
    (∀ why head, store.savedRow (.failed why) head = (.broken, [])) ∧
    ∀ (record : Option (List UInt8)) (head : List UInt8),
      ((store.savedRow (Os.Found.ofOption record) head).1 = .stale ↔
          Recovery.visit .typist record = [.resume]) ∧
        (∀ status,
          (store.savedRow (Os.Found.ofOption record) head).1 = .ended status ↔
            ∃ outcome : Session.Outcome,
              Recovery.visit .typist record = [.show, .tell outcome, .discard] ∧
                outcome.status.toNat = status) ∧
        ((store.savedRow (Os.Found.ofOption record) head).1 = .stale ∨
          ∃ status, (store.savedRow (Os.Found.ofOption record) head).1 = .ended status) ∧
        (store.savedRow (Os.Found.ofOption record) head).2 =
          Session.Record.listedFields outcomeFields endingFields
              (record.bind Session.Record.decode) ++
            if Recovery.visit .typist record = [.resume] then
              (store.asked (head.take Session.Checkpoint.askedSpan)).toList.map fun t =>
                ("lastsave", toString t)
            else []

@[expose, reducible]
def KeptAlike {V : Type} (K : Client.Policy V) (P : Session.Process) : Prop :=
  (∀ (record : Option (List UInt8)) (checkpoint final pane : Bool),
      K.kept record checkpoint final pane = Kept.of record checkpoint final pane) ∧
    (∀ signal, K.discard (.save signal) = .save) ∧
    (∀ outcome, K.discard (.unseen outcome) = .screen) ∧
    (∀ outcome, K.discard (.screen outcome) = .screen) ∧
    (∀ outcome, K.discard (.ending outcome) = .ending) ∧
    K.discard .pane = .pane ∧
    (∀ dismissed, K.discard (.nothing dismissed) = .nothing) ∧
    (∀ (record : Option (List UInt8)) (checkpoint final pane : Bool),
      P.resumes .nobody checkpoint = .resume ↔
        K.discard (K.kept record checkpoint final pane) = .save ∨
          ∃ outcome, K.kept record checkpoint final pane = .unseen outcome) ∧
    (∀ (record : Option (List UInt8)) (saved final : Option ByteArray) (pane : Bool),
      K.shows (Os.Found.ofOption saved) (Os.Found.ofOption final) = .missing ↔
        K.discard (K.kept record saved.isSome final.isSome pane) ≠ .save ∧
          K.discard (K.kept record saved.isSome final.isSome pane) ≠ .screen) ∧
    (∀ (record : Option (List UInt8)) (checkpoint final pane : Bool)
      (deadline heldSince : Option Nat) (now : Nat),
      Wait.Next.told
            (K.wait deadline heldSince now
              (.recorded (K.kept record checkpoint final pane).answer)) =
          some .notFound ↔
        K.discard (K.kept record checkpoint final pane) = .nothing ∨
          K.discard (K.kept record checkpoint final pane) = .pane) ∧
    ∀ (name : String) (record : Option (List UInt8)) (final : Bool),
      K.named name (.recorded (K.kept record false final false).answer) = .answer .missing ↔
        K.discard (K.kept record false final false) = .nothing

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
          ∀ (na nb : Selector.Picker.Snapshot) (fa fb : String → Display.Status.Status) (la : Bool)
            (ca : Display.Listing.Paint) (ta lb : Bool) (cb : Display.Listing.Paint) (tb : Bool)
            (aa ab : Option Nat) (v : T),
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
                              []).length).sum ∧
                ∃ paints : List (List UInt8),
                  Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v) =
                      paints.map (Terminal.Vt.Ref.csi [0] 0x6D ++ ·) ∧
                    Sel.frame sb nb fb lb cb tb ab (colCount v) (rowCount v) =
                      Terminal.Vt.Ref.csi [0] 0x6D ++ Terminal.Vt.Ref.csi [] 0x48 ++
                        (paints.intersperse [0x0D, 0x0A]).flatten) ∧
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
        ((current.map (·.1)).Nodup → (L.announce since known current own).Nodup) ∧
        (L.announce since known current own).Sublist (current.map (·.1))) ∧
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
    (∀ (summary : String) (failed : Bool),
      L.attention summary failed = Display.Title.attention summary failed) ∧
    L.before = Display.View.before

end Linger.App
