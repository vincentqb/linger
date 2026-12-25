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
public import Linger.App.CoreSpec.Serve
public import Linger.App.CoreSpec.Frozen
public import ExactJSON.Value
public import ExactJSON.Canonical
public import ExactJSON.RPC.Spec

public section

/-! # What command-line headlines are stated in

What `linger serve` reads, writes and shows, for its own sessions and as a remote host's client,
what a resume restores and what a crash costs a session, what a status declares, what an upgrade
carries over, and what each listing and view shows, over the command line that
`Linger.App.CoreSpec.Commands` states, how long its commands wait for a daemon, that
`Linger.App.CoreSpec.Patience` states, the JSON and the lines to a host's `serve` that
`Linger.App.CoreSpec.Remote` states, `serve`'s methods, its connection's machine and what it
shows of a screen, that `Linger.App.CoreSpec.Serve` states, and the lines older hosts' `serve`
wrote, that `Linger.App.CoreSpec.Frozen` holds, which this module imports. It also states what
every exit status and variable linger reads means, and that what linger writes to a terminal is
clean text. -/

namespace Linger.App.Serve

open ExactJSON (Value ToValue FromValue toValue write)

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
a command and a size `resize` does not take. -/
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

/-- The member `key` of the first message among `messages` that is a response to the request whose
id is the integer `n` (`ExactJSON.RPC.response?`), and none when that response has no member
`key`: JSON-RPC 2.0 answers a request with one response, so a later response to the same id
answers nothing. -/
@[expose]
def Remote.answerOf (messages : List Value) (n : Int) (key : String) : Option Value :=
  (messages.find? fun message =>
        (ExactJSON.RPC.response? message).any fun read => read.1 == .integer n).bind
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

/-- The first build whose `serve` writes a client it has yet to answer and has written nothing for
`Patience.noticeMs` that it still works on its requests (`Effect.pending`): the step that brought
that, which `scripts/gates.sh` reads in the commit that first wrote `Effect.pending`. -/
@[expose]
def Remote.noticeBuild : Nat := 587

/-- **A host's `serve` is of the build `threshold` or a later one**: it shook hands as such a
build. -/
@[expose]
def Remote.Since (messages : List Value) (threshold : Nat) : Prop :=
  ∃ welcome : Welcome,
    Remote.answerOf messages 1 "result" = some welcome.json ∧
      welcome.protocolVersion ∈ versions ∧ threshold ≤ welcome.serverInfo.build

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
          ((reader.fromValue? (.tableOf [called])).toOption.bind Method.call?).bind fun read =>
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

/-- **What linger says of a host that gave no answer it reads**, of how `unheard` says it and how
`clean` makes a line clean text: each line the host's transport wrote on standard error, in order,
as the host's, its name and then the line, and then that the host's `serve` gave no answer
(`Serve.noAnswer`), the same lines whether a command asked a session of that host or `ls -r`
listed nothing of it. -/
@[expose]
def Remote.Unheard (unheard : String → List String → List String) (clean : String → String)
    (host : String) (errors : List String) : Prop :=
  unheard host errors =
    errors.map (fun line => clean host ++ ": " ++ clean line) ++
      [(Serve.noAnswer (clean host)).message]

/-- The methods of a host's `serve` whose answer linger awaits for no stated time: `session/wait`'s,
which comes as its session ends, whenever that is, as a local `wait` waits, and
`session/attach`'s and `session/table`'s, whose attach or table converses until a person leaves it
with the detach key or a signal, which linger hears itself. -/
@[expose]
def Remote.unawaited : List String := ["session/wait", "session/attach", "session/table"]

/-- **How long a command on a `name@host` session waits for its host's answer to a call of a
method**: none for a method in `Remote.unawaited`, and for every other, the handshake's
`initialize` among them, `Patience.remoteWaitMs`, from when linger begins to write the call. -/
@[expose]
def Remote.answerMs (method : String) : Option Nat :=
  if method ∈ Remote.unawaited then none else some Patience.remoteWaitMs

/-- The methods of a host's `serve` that linger calls and whose call changes nothing there: the
handshake's `initialize`, `sessions/list` and `session/capture`, which read its sessions, and
`session/wait`, which waits for them to end. -/
@[expose]
def Remote.reads : List String := ["initialize", "sessions/list", "session/capture", "session/wait"]

/-- What linger says last of a host, named as clean text, whose `serve` gave no answer within
`Patience.remoteWaitMs`, once it has ended the host's transport: that no answer came within that
many seconds, and either that it cannot tell what was done there (`untold`) or that the command
changed nothing there. -/
@[expose]
def Remote.overdueWords (host : String) (untold : Bool) : String :=
  "no answer from linger serve on '" ++ host ++ "' within " ++
    toString (Patience.remoteWaitMs / 1000) ++
    " s, so linger ended its transport: " ++
    if untold then "it cannot tell what was done there" else "it changed nothing there"

/-- **What linger says of a host that gave no answer in time**, of how `says` says it, of whether
the command can tell what was done there and of what the host's transport wrote on standard
error, and of how `clean` makes a line clean text: each line the transport wrote on standard error,
in order, as the host's, its name and then the line, and then that the host's `serve` gave no
answer within `Patience.remoteWaitMs`, that linger ended its transport, and whether the command
can tell what was done there (`Remote.overdueWords`). -/
@[expose]
def Remote.Overdue (says : String → Bool → List String → List String) (clean : String → String)
    (host : String) (untold : Bool) (errors : List String) : Prop :=
  says host untold errors =
    errors.map (fun line => clean host ++ ": " ++ clean line) ++
      [Remote.overdueWords (clean host) untold]

/-- The methods of a host's `serve` whose answer linger awaits for no stated time, but whose link
it takes as lost once a host that notices them has written nothing for `Patience.remoteWaitMs`:
`session/wait`'s, during which such a host writes that it still works on its requests at least
every `Patience.noticeMs` (`Effect.pending`). An attach's and a table's, which a person may leave
quiet for hours, are not among them. -/
@[expose]
def Remote.noticed : List String := ["session/wait"]

/-- What linger says last of a host, named as clean text, whose `serve` wrote nothing for
`Patience.remoteWaitMs` while linger awaited its answer to a call it notices, once it has ended
the host's transport: that the host wrote nothing for that many seconds, and that the command
changed nothing there, as no method linger notices changes anything there (`Remote.reads`). -/
@[expose]
def Remote.deadWords (host : String) : String :=
  "linger serve on '" ++ host ++ "' wrote nothing for " ++
    toString (Patience.remoteWaitMs / 1000) ++
    " s, so linger ended its transport: it changed nothing there"

/-- **What linger says of a host whose link it found dead**, of how `says` says it, of what the
host's transport wrote on standard error, and of how `clean` makes a line clean text: each line the
transport wrote on standard error, in order, as the host's, its name and then the line, and then
that the host's `serve` wrote nothing for `Patience.remoteWaitMs`, that linger ended its transport
and that the command changed nothing there (`Remote.deadWords`). -/
@[expose]
def Remote.Dead (says : String → List String → List String) (clean : String → String)
    (host : String) (errors : List String) : Prop :=
  says host errors =
    errors.map (fun line => clean host ++ ": " ++ clean line) ++ [Remote.deadWords (clean host)]

/-- **`ls -r` lists the sessions of the hosts that listed, and finds whether every host did**, of
how `rows` makes a host's rows of the records its `sessions/list` returned and how `listing` lists
them, of each host with the records it listed, none for a host that listed nothing, as one that
gave no answer linger reads, refused `serve` or welcomed as another build does: the rows of each
host that listed, in host order, and nothing of a host that listed nothing, which no row stands
for, since a row is a session's: linger says why on standard error instead, as a command at a
session of the host says it (`Remote.Unheard`); and `done` exactly when every host listed, else
`refused`, as that command finds, whose answer, not done, exits 1, as `ls` exits for a directory
it cannot read among those it lists. -/
@[expose]
def Remote.Listing (rows : String → List Record → List Record)
    (listing : List (String × Option (List Record)) → List Record × Api.Found)
    (hosts : List (String × Option (List Record))) : Prop :=
  listing hosts =
    (hosts.flatMap fun host => (host.2.map (rows host.1)).getD [],
      if hosts.all fun host => host.2.isSome then .done else .refused)

/-! ## What linger does as a remote host's client -/

/-- What linger does as the client of a remote host's `serve`: how it writes a remote call, reads
what the host wrote and its command's exit status, finds and says what the host answered and
makes the host's rows of the records it listed, what it says of a host that gave no answer it
reads, how long it waits for each answer and what it finds and says of a host that gave none in
that time, how long it waits for a host that notices a call to write something and what it says of
one that wrote nothing in that time, what `ls -r` lists of its hosts and what it finds, how it
relays the host's attach and writes the keys typed into it, what it takes of the host's table, on
which hosts it opens no writable attach or table, the lines it writes the host's `serve`, and how
it reads the lines the host's `serve` writes. linger's is `Linger.App.Serve.remote`. -/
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
  /-- The lines a command says of a host that gave no answer linger reads, of the lines its
  transport wrote on standard error (`Remote.Unheard`). -/
  unheard : String → List String → List String
  /-- How long, in milliseconds, a command on a `name@host` session waits for its host's answer
  to a call of a method, none for a method whose answer it awaits for no stated time
  (`Remote.answerMs`). -/
  answerMs : String → Option Nat
  /-- What a command finds once a host's `serve` gave no answer within that wait to a call of a
  method and linger ended its transport, of the method and of whether linger wrote any of the
  call. -/
  overdue : String → Bool → Api.Found
  /-- The lines a command says then of a host, of whether it can tell what was done there and of
  the lines its transport wrote on standard error (`Remote.Overdue`). -/
  overdueSays : String → Bool → List String → List String
  /-- How long, in milliseconds, a command on a `name@host` session waits for its host's `serve` to
  write something while it awaits the host's answer to a call of a method, from when it last did,
  of what the host wrote and the method, past which it takes the link as lost, ends the transport,
  and finds what it finds of a host that gave no answer in time to a call it wrote (`overdue`); none
  where it waits for the answer alone, as long as `answerMs` says. -/
  deadMs : List Value → String → Option Nat
  /-- The lines a command says then of a host, of the lines its transport wrote on standard error
  (`Remote.Dead`). -/
  deadSays : String → List String → List String
  /-- The remote rows of `ls -r` and what it finds, of each host with the records it listed, or
  none for a host that listed nothing (`Remote.Listing`). -/
  listing : List (String × Option (List Record)) → List Record × Api.Found
  /-- What linger relays to its attach client of a line a host's `serve` writes for an attach
  (`Remote.relay`). -/
  relay : Id → Value → List Session.Wire.Msg
  /-- What linger takes of a line a host's `serve` writes for a table, whose subscriber holds a
  grid: the look the line gives, the grid the subscriber holds next and what passed, when it gives
  one, and what linger relays to its attach client (`Remote.tableRelay`). -/
  tableRelay : Id → Option Table.Grid → Value → Option Table.Look × List Session.Wire.Msg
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
  /-- The handshake linger writes a host's `serve` for a client (`Remote.handshake`). -/
  handshake : String → String
  /-- A request, with its id, method and params, as the line linger writes a host's `serve`
  (`Remote.request`). -/
  request : Nat → String → Value → String
  /-- The lines linger writes a host's `serve` for a call of a client, of its method and params
  (`Remote.lines`). -/
  lines : String → String → Value → String
  /-- What linger writes a host's `serve` of a message an attach client sends an attach, of the
  session it names, its command, whether the host is fenced and the id of the next request
  (`Remote.up`). -/
  up : Id → String → List String → Bool → Nat → Session.Wire.Msg → List String
  /-- What linger writes a host's `serve` of the keys and the size a client sends an attach or a
  table, of whether the host is fenced and the id of the next request (`Remote.noted`). -/
  noted : Id → Bool → Nat → Session.Wire.Msg → List String
  /-- What linger writes a host's `serve` of a message a control of `serve`'s attach or table
  forwards to it, of whether the control awaits the host's answers and the id of the next request,
  or nothing (`Remote.forwarded`). -/
  forwarded : Id → Bool → Nat → Session.Wire.Msg → Option String
  /-- What linger writes a host's `serve` when an attach's client leaves, of the id of the next
  request (`Remote.leave`). -/
  leave : Id → Nat → String
  /-- What a table of a host's session asks its host's `serve`, read-only on request
  (`Remote.tabling`). -/
  tabling : String → Bool → String
  /-- What linger holds of the line it is reading of what a host's `serve` writes (`Reader`). -/
  H : Type
  /-- What linger holds of a host's lines before it reads a byte (`{}`). -/
  hostStart : H
  /-- What linger holds after it reads a chunk of what a host's `serve` writes, and the lines the
  chunk ends, in order (`Reader.feed hostLineCap`). -/
  hostFeed : H → ByteArray → H × Array HostLine

/-- The lines `R` reads of chunks of what a host's `serve` writes, from what it holds, `h`: what it
holds after them, and the lines they end, in order. -/
@[expose]
def RemoteClient.hostRun (R : RemoteClient) : R.H → List (List UInt8) → R.H × List HostLine
  | h, [] => (h, [])
  | h, chunk :: chunks =>
    ((RemoteClient.hostRun R (R.hostFeed h (ByteArray.mk chunk.toArray)).1 chunks).1,
      (R.hostFeed h (ByteArray.mk chunk.toArray)).2.toList ++
        (RemoteClient.hostRun R (R.hostFeed h (ByteArray.mk chunk.toArray)).1 chunks).2)

/-- **A call names one request and gets one answer**, of what `serve` reads and writes as JSON,
`J`, whose `request?` reads a call's request and input, whose `result` is the result `serve` gives
of what a request found and what it shows and whose `reader` reads methods, the command line `C`,
whose `parse` reads its words, whose `answer` gives the answer of what a request finds and whose
`code` gives the answers' codes, a connection, `M` (`Machine`), its start, `M.init`, phase,
`M.phase`, client, `M.client`, and step, `M.step`, what linger does as a remote host's client, `R`
(`RemoteClient`), whose `call` writes a remote call, whose `heard` reads what a host's `serve` wrote
and its command's exit status, whose `found` gives what a command finds of a host's answer, whose
`said` the lines a command says of what a host said, whose `rows` makes a host's rows of the
records it listed, whose `unheard` the lines a command says of a host that gave no answer it reads,
whose `answerMs` gives how long it waits for a host's answer, whose `overdue` and `overdueSays` give
what a command finds and says of a host that gave none in that time,
whose `listing` gives the remote rows of `ls -r` and what it finds, whose `refusing` names the build
of a host it opens no attach or table on, whose `sendUncounted` and `keysUncounted` name the build
of a host whose answers of a send and of a control's keys it takes as no confirmation, whose `keys`
writes the keys typed into an attach,
whose `handshake`, `request`, `lines`, `up`, `noted`, `forwarded`, `leave` and `tabling` write the
lines it writes a host's `serve` and whose `hostStart` and `hostFeed` read the lines a host's
`serve` writes, and linger's targets, `T`, whose `scrub` makes a name
or a line clean text, whose `checkHosts` checks a list of hosts, whose `config` reads the remotes
file, whose `transportFor` gives the transport that reaches a host, whose
`accept` says which names a command takes and whose `argv` gives the words a transport runs, and
linger's statuses, `S`, which read a remote row's status and give its porcelain words: a call reads
as `Call.requestOf` reads it with the command line's `parse`, as the request its words parse as,
with its input, exactly when it carries that input, and otherwise refused as data that is no base64
(`notBase64`) or as words its command line does not take (`notTaken`), and its method names the
request's operation; a result says the answer's name and code and what the request shows
(`Result.json`); at every state a connection holds (`Reached`), it performs each request as
its client, whose name becomes what an `initialize` it takes gives (`Initialize.named?`), a request
in a fresh connection in a version it speaks with a clean name, and stays the same at every other
event, and an `initialize` with a name that is not clean is refused with invalid params and changes
nothing; a remote call is exact (`Remote.Exact`) and a host's rows are what its `sessions/list`
returns, each the host's row of its record (`Remote.Rows`); of a host that gave no answer linger
reads, linger says what its transport wrote on standard error, as the host's, and that its `serve`
gave no answer (`Remote.Unheard`); `ls -r` lists the rows of each host that listed, no row of one
that listed nothing, and finds `done` exactly when every host listed (`Remote.Listing`); a command
on a `name@host` session waits for its host's answer to a call of any method but those of
`Remote.unawaited`, `wait`'s, an attach's and a table's, the handshake's among them,
`Patience.remoteWaitMs` (`Remote.answerMs`), and of a host that gave none in that time, whose
transport linger ends, it finds that it cannot tell what was done there, `untold`, once linger
wrote any of a call of a method that changes something there, one not in `Remote.reads`, and else
that nothing was done, `late`, and says what the transport wrote on standard error, as the host's,
that no answer came within that time and whether it can tell what was done there
(`Remote.Overdue`); a writable attach or table is refused on exactly a host whose `serve` is of a
build before `Remote.fencedBuild`, naming that build
(`Remote.Stale`), and a read-only one on none; the answer `done` or not done of a send is taken as
no confirmation of exactly a host whose `serve` is of a build before `Remote.sendCountBuild`, naming
that build (`Remote.Before`), whose `send` answers `done` whatever its session's daemon dropped, and
no other answer or request of any host; the answers of a control's requests of keys are taken so of
exactly a host whose `serve` is of a build before `Remote.keyCountBuild`, naming that build, whose
`serve` answers keys `done` whatever its session's daemon dropped, and those of a size, which a
daemon never drops, of none; a transport runs `linger serve` after its command; at every state a
connection holds, it holds at most `maxWatches` watches, and the link of each attach or table open
awaits at most `awaitCap` answers (`Link.Bounded`), a read-only one's none; at every state a ready
connection holds, a request alone on its line, of a call it reads as a request with its input, is
performed as that request, as its only effect: under a ticket, when the call opens no subscription
(`Call.subscribes`), and under the request's id, when it opens one, `sessions/subscribe` opening the
sessions table under that id and no watch, when the connection holds no subscription and no watch
under that id, and a watch's request (`Call.watches`) opening the watch its call asks for
(`Call.watch?`), when the connection holds no subscription and no watch under that id and fewer than
`maxWatches` watches, either otherwise answered `refused` and changing nothing; linger's targets
make text clean by dropping its control characters (`Target.Remote.dropControls`), check a list of
hosts as `Target.Remote.exactHosts` does, naming the first mistake, read the remotes file as
`Target.Remote.configOf` reads it with that check and that cleaning, and give a host the transport
the file gives it, or ssh (`Target.Remote.transportIn`); and linger writes a host's `serve` its
handshake, a request's line, a call's lines, an attach's, a table's and a forwarded control's lines,
its leaving and a table's request as `Remote.handshake`, `Remote.request`, `Remote.lines`,
`Remote.up`, `Remote.noted`, `Remote.forwarded`, `Remote.leave` and `Remote.tabling` write them in
ExactJSON's canonical text (`ExactJSON.write`), the keys as `R.keys` writes them, and a call's
method and params as `Remote.call` writes them; and linger reads what a host's `serve` writes, from
`R.hostStart` through `R.hostFeed`, as `serve` reads its own input, a host's cap in place of
`serve`'s: whatever the chunks it comes in, the lines it reads are the stream's lines up to
`hostLineCap` (`Received.linesAt`), a line of at most `hostLineCap` bytes as its bytes and a longer
one as overlong, and what it holds after them is what it holds of the line they leave unended, at
most a byte more than `hostLineCap` (`Received.heldAt`), read afresh. -/
@[expose, reducible]
def OneRequest {W : Session.Wire.Codec} (J : Json) (C : Cli) (M : Machine W) (R : RemoteClient)
    (T : Linger.Target.Targets) (S : Linger.Display.Statuses) : Prop :=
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
        (∀ ids : List Id,
            ids.Nodup → (∀ i ∈ ids, (M.watching s i).isSome) → ids.length ≤ maxWatches) ∧
          (∀ (id : Id) (w : Watch W.D) (link : Link),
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
                    M.watching (M.step s (.received (.ok v))).1 id = c.watch? W.start request) ∧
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
    R.up = Remote.up write R.keys ∧
    R.noted = Remote.noted write R.keys ∧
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

/-- **A remote wait finds a lost link, and never cuts a live one**, of a connection, `M`
(`Machine`), whose clock ticks once it wrote nothing for `M.noticeMs` (`Event.ticked`), what linger
does as a remote host's client, `R` (`RemoteClient`), whose `deadMs` gives how long it waits for a
host's `serve` to write something while it awaits an answer and whose `deadSays` what it says of a
host that wrote nothing in that time, and linger's targets, `T`, whose `scrub` makes a name or a
line clean text: linger waits for a host's `serve` to write something, while it awaits the host's
answer to a call of a method, `Patience.remoteWaitMs`, exactly when the method is one it notices
(`Remote.noticed`), `session/wait`, and the host shook hands as `Remote.noticeBuild` or a later
build (`Remote.Since`), whose `serve` writes that it still works on its requests once it wrote
nothing for `M.noticeMs` (`PendingNoticed`), and else waits for the answer alone
(`RemoteClient.answerMs`), for no stated time of `wait`'s, so that it never cuts the wait of a host
of an earlier build, which writes no such notice; that wait is longer than the connection's
silence before its notice and the longest a live link holds a line (`Patience.lagMs`) together, so
that a live link's notice always comes first; and of a host that wrote nothing in that time, whose
transport linger ends, linger says what the transport wrote on standard error, as the host's, and
then that the host wrote nothing for that long (`Remote.Dead`). -/
@[expose, reducible]
def DeadLinksFound {W : Session.Wire.Codec} (M : Machine W) (R : RemoteClient)
    (T : Linger.Target.Targets) : Prop :=
  (∀ (messages : List Value) (method : String) (ms : Nat),
      R.deadMs messages method = some ms ↔
        method ∈ Remote.noticed ∧
          ms = Patience.remoteWaitMs ∧ Remote.Since messages Remote.noticeBuild) ∧
    (∀ (messages : List Value) (method : String) (ms : Nat),
      R.deadMs messages method = some ms → M.noticeMs + Patience.lagMs < ms) ∧
    ∀ (host : String) (errors : List String), Remote.Dead R.deadSays T.scrub host errors

/-- The notification that carries an update of an attach's stream, `session/output`, with these
params. -/
@[expose]
def Remote.output (params : Value) : Value :=
  .tableOf [("jsonrpc", .string "2.0"), ("method", .string "session/output"), ("params", params)]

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
ends the attach (`Wire.Msg.ends`) when it names the attach; a line that is neither a notification
nor a response, as JSON-RPC 2.0 writes them (`ExactJSON.RPC.notification?`,
`ExactJSON.RPC.response?`), relays nothing; and the keys an attach client types reach the host as
one `session/input` that carries exactly them. -/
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

/-- `the host sent a frame serve-table 2 does not admit`, in UTF-8: what ends a remote table whose
host sent such a frame. -/
@[expose]
def Remote.unadmitted : List UInt8 :=
  "the host sent a frame serve-table 2 does not admit".toUTF8.toList

/-- **What ends a remote table as an update says**, of what linger relays of a line a host's
`serve` writes for an attach, `relay`, and the update's params: of an update that carries
`closed`, what `relay` relays of the update of the attach `id` that carries the same `closed` and
no bytes, so that a table ends as an attach does; and nothing of one that carries none. -/
@[expose]
def Remote.tableEnd (relay : Id → Value → List Session.Wire.Msg) (id : Id) (params : Value) :
    List Session.Wire.Msg :=
  match member? "closed" params with
  | some closed =>
    relay id (Remote.output (.tableOf [("closed", closed), ("subscription", id.value)]))
  | none => []

/-- **linger takes each frame a host's table sends as it is**, of what linger takes of a line a
host's `serve` writes for the table `id`, `tableRelay`, whose subscriber holds `grid`, and
what it relays of a line for an attach, `relay`: an update of the table, the notification
`session/table/changed` (`ExactJSON.RPC.notification?`) whose params name its subscription, holding
a frame serve-table 2 admits (`Table.Admits`) written in them (`Table.Frame.WrittenIn`), gives the
look of the grid serve-table 2's rule makes of the frame and `grid` (`Table.Grid.apply`), which the
subscriber then holds, and of what passed as the frame carries it, and relays what ends the table as
the update says (`Remote.tableEnd`); one whose params hold no frame serve-table 2 admits gives no
look and ends the table, with `Remote.unadmitted`; an update
of another subscription gives nothing; and any other line gives no look and is relayed as an
attach's (`relay`), so that a refused answer of the table's request is a refusal that says what the
host said. The four cases cover every line, so that of a given `relay` at most one `tableRelay`
meets them at `id` (`Remote.Tables.unique`): they state what it takes of each line as an
equation. -/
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

/-- **linger reads what older hosts' `serve` wrote as what it is**, of how linger reads what a
host's `serve` wrote and its command's exit status, `heard`, what it relays of a line a host's
`serve` writes for an attach, `relay`, and what it takes of one for a table, `tableRelay`: of the
`serve` of each older build (`Frozen.hosts`), 243, 245 and 257, its welcome and then its result of
a listing are a listing of no record, which says nothing; its welcome and then its refusal of a
call whose params it does not take are the usage answer, showing nothing; and its update of an
attach shows the bytes it carries. 257's update of a table, the first build's, a frame of
serve-table 1, which serve-table 2 replaced, gives no look and ends the table, with
`Remote.unadmitted`. -/
@[expose]
def Remote.Older (heard : List Value → UInt32 → Remote.Heard)
    (relay : Id → Value → List Session.Wire.Msg)
    (tableRelay : Id → Option Table.Grid → Value → Option Table.Look × List Session.Wire.Msg) :
    Prop :=
  (∀ host ∈ Frozen.hosts,
      heard [host.welcome, host.listed] 0 =
          .answered .done { records? := some [], said? := some [], saidDropped? := some 0 } ∧
        heard [host.welcome, host.refused] 0 = .answered .usage {} ∧
        Session.Wire.shown (relay (.integer 2) host.output) = host.shown) ∧
    tableRelay (.integer 2) none Frozen.changed257 = (none, [.err Remote.unadmitted])

/-- **The looks an executor tells a remote table** (`Table.Relayed`), of linger as a remote host's
client `R`, which takes a line of a host's table as `R.tableRelay` does, and of the connection `M`,
from its start, before any look. -/
@[expose, reducible]
def Table.Relayed.of {W : Session.Wire.Codec} (R : RemoteClient) (M : Machine W) (key : Id)
    (evs : List Event) (frames : List Table.Frame) : Prop :=
  Table.Relayed R.tableRelay M.step key none M.init evs frames

/-- **A remote table sends its host's frames, joined** (`Table.Joined`), of the connection `M`,
from its start, before any look and any frame. -/
@[expose, reducible]
def Table.Joined.of {W : Session.Wire.Codec} (M : Machine W) (key : Id) (evs : List Event)
    (frames : List Table.Frame) : Prop := Table.Joined M.watching M.step key {} M.init evs frames

/-! ## `serve`'s subscriptions are exact -/

/-- **Subscriptions are exact**, of what `serve` shows of a terminal, `Sc` (`Screener`), whose
`render` gives the screens of the terminals `live` admits, as `capture` prints them
(`screenText`), whose rows `rowCount` counts and `getRow` gives, whose cursor `cursorPos` places
and their modes (`getModes`) show or hide, and whose title is `windowTitle`, which `textChar` makes
clean, with the lines its `line` gives of rows as `capture` prints them (`rowText`); of the
connection `M` (`Machine W`), which starts in `M.init`, whose states read as `M.phase`,
`M.subscription`, the records it last told its subscriber, `M.told`, the latest records, `M.latest`,
and `M.watching`, whose transition is `M.step` and whose results are what `serve` gives as JSON,
`J.result` (`Serve.Json`), where the command line `C` gives the answer of what a watch found and
an answer's code, a watch's end shows what its request said, each character as `textChar` makes it,
and how a session it found ended, the record `J.records` gives of the ending's fields, `fields`,
as a call's result shows them (`callShows`), `Sc.paint` frames a screen an attach shows, `W`
decodes what a daemon sends as an attach client decodes it and `Sc.changes` gives a screen's
updates; of the logs `Sc.push` keeps;
of what linger, as a remote host's client, `R` (`RemoteClient`), relays of a host's attach
(`R.relay`), takes of a host's table (`R.tableRelay`) and the params it writes for keys (`R.keys`);
of a table's grids, which `Sc.grid` gives
of terminals whose columns `colCount` counts, of the runs `Sc.runs` draws of a row, where `utf8s`
writes scalars in UTF-8 and `trim` drops trailing blanks, and of the frames `Sc.frames` gives; and
of serve-table 2's peer, `P` (`Table.Peer.Machine`), whose start for a session's name is `P.start`,
whose states read as `P.readOnly`, `P.version` and `P.ended`, which reads the pane's controls as
`P.reader` reads them and whose transition is `P.step`. A live terminal's screen is a line per row,
each with the row's text as `capture` prints it and compact spans that expand to its pens, then its
cursor and its clean title, so that its lines' text is what `capture` prints, and one renderer draws
its table's grids, with the terminal's modes (`Table.OneRenderer`). At every state a connection
holds (`Reached`) once its handshake made it ready, a history's log counts what it drops
(`HistoryLog`), an attach's stream is exact (`AttachStream`), a screen's table is exact
(`ScreenTable`), a table follows its terminal exactly, in numbered frames (`TableFollows`), a
control's answer means what happened (`ControlsReach`), and key events reach their session as its
terminal asks for them (`KeysReach`); and of its subscription's sessions table, its opening,
whatever was told before, sends nothing, keeps the subscription, tells its records and holds them as
the latest, and once it told records a free writer sends exactly the records that changed and the
keys that went, when any did, after which it has told the latest records, so that what it sends
brings what the subscriber reads to the latest records, their keys distinct, while a listing sends
nothing and holds its records as the latest: a subscriber that stops reading costs no queue. At
every state it holds, an event keeps the subscription, the records it told and the latest, but for a
`sessions/subscribe` that opens the subscription and a `sessions/unsubscribe` of the open one that
closes it, each leaving nothing told and nothing latest, the opening of the open subscription's
listing, and, once it told records and holds the latest, the writer's being free and a later listing
(`TableKept`). Its first state holds no subscription, has told nothing, holds no latest records and
holds no watch; and at every state it holds, an event keeps every watch but those it names
(`WatchesKept`), and each effect it writes is one the event owns (`EffectsNamed`): a response, of a
line or a performed request's answer; an answer to a subscription's request, of that request's
answer, or of a watch it holds not answered yet, at a line that unsubscribes it or, an attach's or a
table's, detaches it, or at its end or the event of its kind that answers it; `sessions/changed`
only when the writer is free once it told records and holds the latest, and any other notification
of the watch it names, of an open one at its flush or its end, or of an attach at a read; a
performance only at a line, and a subscription's only at its own request; a relay or a forward only
at a line that is a control of the attach or the table, or at a read of its connection; and a
control's answer only of one a watch's link awaits. At every state it holds, an event also writes
each subject at most once, performs only requests its calls ask for, each at most once and in their
order, and answers only controls the links of distinct watches it names await, each at most once and
oldest first (`EffectsCounted`). A remote attach is relayed exactly (`Remote.Relays`); a table's
projection is serve-table 2's peer (`Table.Peer.Projects`); a log keeps its last entries, at most
its cap, and counts the ones before them that it dropped; the params of the `session/input` linger
writes of keys typed into a remote attach are the spec's (`Remote.keys`): the keys in base64, then
the attach's subscription, and no other member; and linger takes each frame a host's table sends as
it is (`Remote.Tables`). -/
@[expose]
def SubscriptionsExact {V : Type} {W : Session.Wire.Codec} (live : V → Prop)
    (screenText : V → List UInt8) (rowCount : V → Nat) (getRow : V → Nat → Terminal.Vt.Row)
    (cursorPos : V → Nat × Nat) (getModes : V → Terminal.Vt.Modes) (windowTitle : V → String)
    (textChar : Char → Char) (rowText : Terminal.Vt.Row → List UInt8) (M : Machine W) (J : Json)
    (C : Cli) (Sc : Screener V) (R : RemoteClient) (colCount : V → Nat)
    (utf8s : List Char → List UInt8) (trim : List Char → List Char) (P : Table.Peer.Machine)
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
              (∀ id dec pending bytes screen found said,
                AttachStream M.watching M.step J.result C.answer C.code textChar J.records fields
                  Sc.paint W.feed W.start W.failed s id dec pending bytes screen found said) ∧
              (∀ id was now screen left found said,
                ScreenTable M.watching M.step J.result C.answer C.code textChar J.records fields
                  Sc.changes s id was now screen left found said) ∧
              TableFollows M.watching M.step J.result C.answer C.code textChar J.records fields
                Sc.frames W.feed W.start W.failed s ∧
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

/-! ## `serve`'s writer takes updates in their turn -/

/-- **Whether a turn's update is due** at a state `s` of `M`: the writer would send something at the
turn's event (`Turn.event`), and, for the sessions table's, the records the subscriber was last told
are not the latest. -/
@[expose]
def Turn.Due {W : Session.Wire.Codec} (M : Machine W) (s : M.State) : Turn → Prop
  | .table => (M.step s .writable).2 ≠ [] ∧ M.told s ≠ M.latest s
  | .watch id => (M.step s (.flush id)).2 ≠ []

/-- **The writer takes updates in their turn**, first come, first served: at every state a
connection reaches, its turns (`Machine.turns`) are distinct and at most `maxWatches + 1`, each the
sessions table's while a subscription is open or a watch's it holds; every update due has its turn
(`Turn.Due`); the writer's taking the first turn's update, at its event (`Turn.event`), leaves the
other turns in their order; and any other event keeps the turns it keeps in their order, followed by
the turns it adds, none of which it held. So an update that stays due is sent within
`maxWatches + 1` of the writer's turns, however much the other watches' sessions print and however
slowly the client reads (`UpdatesInTurn.wait_bounded`). -/
@[expose]
def UpdatesInTurn {W : Session.Wire.Codec} (M : Machine W) : Prop :=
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

/-- **A turn waits through events** from a state `s` of `M`: before each event its update is due
(`Turn.Due`), and at each of the writer's events (`Event.writer`) the writer takes the first turn,
at its event (`Turn.event`), and that turn is another. -/
@[expose]
def Turn.Waits {W : Session.Wire.Codec} (M : Machine W) (t : Turn) : M.State → List Event → Prop
  | _, [] => True
  | s, ev :: evs =>
    t.Due M s ∧
      (ev.writer = true → ∃ first rest, M.turns s = first :: rest ∧ first ≠ t ∧ ev = first.event) ∧
      Turn.Waits M t (M.step s ev).1 evs

/-! ## `serve`'s lines in flight -/

/-- **The lines in flight are bounded, and each request is answered once**, of the connection `M`
(`Machine W`), which starts in `M.init`, whose states read as the tickets its lines wait on,
`M.lines`, and the listings its subscriptions wait on, `M.listings`, and whose transition is
`M.step`: its first state waits on nothing; at every state it holds (`Reached`), each line waiting
waits on a ticket, and on no ticket another line or itself waits on too; a line adds, the latest, a
line that waits on the tickets of the requests it performs (`tickets`), when it performs any, and
the listings of the subscriptions it opens (`subscribing`), after those it waited on; the answer of
a ticket a line waits on takes the ticket from the lines, dropping the line that waits on no ticket
any more, and keeps the listings, and the answer of any other ticket changes nothing and writes
nothing; the answer of a listing it waits on takes it from the listings and keeps the lines, and the
answer of any other listing changes nothing and writes nothing; and every other event, its input's
end among them (`Event.ended`), keeps the lines and the listings. So in a run that hears each line
while it waits on fewer than `maxInFlight` (`Roomy`), as `serve`'s executor reads its lines, it
waits on fewer than `maxInFlight + maxAsks` at every state it reaches; and some such run hears, at a
ready state, a line that performs a request. -/
@[expose]
def LinesBounded {W : Session.Wire.Codec} (M : Machine W) : Prop :=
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

/-- **A connection tells a client it has yet to answer that it still works on its requests**, of
the connection `M` (`Machine W`), whose clock ticks once it wrote nothing for `M.noticeMs`
(`Event.ticked`): it ticks once the connection wrote nothing for `Patience.noticeMs`; and at every
state the connection holds (`Reached`), a tick changes nothing, and writes, once the connection is
ready, that it still works on its requests (`Effect.pending`) exactly when it has yet to answer one
(`awaiting`), and nothing before. So a client that awaits an answer that may take hours, as
`session/wait`'s, hears from a live connection at least that often, and what the connection writes
at its other events is what it would write had its clock not ticked. -/
@[expose, reducible]
def PendingNoticed {W : Session.Wire.Codec} (M : Machine W) : Prop :=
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

/-! ## What a resume restores -/

/-- **A saved checkpoint resumes to its screen and the fields it may keep**, given linger's client
(`K`), whose `recover` decides what a command does with the bytes at a name's checkpoint path and
whose `shows` what a capture shows of the files it read, how linger writes a checkpoint and reads it
(`store`), the terminal's operations and the states its decoder's door admits (`decodable`), how a
session boots and steps, the terminal a boot starts from of what loads (`bootVt`), the terminal, the
record fields and the directory a session's checkpoint holds (`cwd`), and linger's import (`I`),
whose checkpoint of a tmux pane an adopted pane resumes: a checkpoint saved of a terminal a session
can hold resumes, through the terminal `bootVt` chooses of what loads, to that terminal with its
parser state forgotten and to the record fields it may keep, whatever metadata the resume gives it;
a command resumes the checkpoint at the name's path whenever one loads there, refuses bytes that do
not load as not done, with no file, which ENOENT alone says, starts a new session when it may and
answers that there is none when it may not, and of any other failed read starts nothing and answers
that linger failed; an adopted tmux pane resumes in its directory, its record naming its command,
its saved command and whether its screen was saved; a capture of a name no live session holds shows
the terminal of its checkpoint whenever one loads, and with no checkpoint the terminal of the final
screen its program left, a file there that does not load showing that it is damaged and one whose
read failed that it could not be read, never passed over for the other, and a name with neither
showing that no session holds it; a boot starts from the terminal that loads, and with none from an
80-column, 24-row one, the size tmux gives a session started detached, until a client sizes it; at
every state a boot's trace reaches, the directory its checkpoint saves, which a resumed session's
program starts in, is the one the session started in, its metadata's `"start_dir"`; an adopted tmux
pane resumes on the screen its capture draws on a fresh terminal of the pane's size, then the notice
of its saved command (`Import.Resurrect.commandNotice`), each quiesced; a capture, as terminal
input, is its first `I.captureLimit` bytes, the archive's final newline dropped and each other
newline a carriage return and a line feed (`Import.Resurrect.captureInput`); and an adopted pane's
record holds the fields that record it (`Import.Resurrect.paneLabels`), its source identity, title,
commands, window title and whether its screen was saved, then the description its window's name
gives it (`Session.Checkpoint.importDescription`), which `ls` shows as its caption. -/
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

/-! ## What a command says of a file it loads no session from -/

/-- **A command says truly why it loads no session from a name's file** (`unloaded_told`), given
linger's client (`K`): of a name's checkpoint or final screen it loads no session from, a command
says what `Recovery.says` says of what its read found, each saying that the file stays as it is:
that no session holds the name where no file is there; that the file could not be read, in the
system's words, where the read failed for any other reason; that a newer linger wrote it, in a
format this one does not read, where its header names a format past this linger's
(`Session.Checkpoint.newer`); and otherwise that it is damaged and does not decode. Of a name a read
of the names directory tells nothing of (`Session.Names.Unread`), a command answers and says what
`Recovery.unresolved` says of the state directory that holds it: which entry or name record and
why, never that no session holds the name. No words tell the person to discard such a file, which
may hold a session the linger that wrote it, or a read that succeeds, resumes. -/
@[expose, reducible]
def UnloadedTold {V : Type} (K : Client.Policy V) : Prop :=
  (∀ file name path read, K.unloaded file name path read = Recovery.says file name path read) ∧
    ∀ name state why, K.unresolved name state why = Recovery.unresolved name state why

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
whose save failed is saved again within the interval though nothing in it changes again; each of
the last three while no event of its trace ended the session (`Session.Trace.unended`), after which
a tick saves nothing, so that no tick brings back a checkpoint the ending or a kill discarded. -/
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

/-! ## How long a fence's path waits -/

namespace Disk

/-- The longest a daemon's path to a fence's answer waits by the clock, of its process (`P`), its
writes apart, which no clock bounds (`Session.Disk.decides`): a start's, the wait for its name's
locks, after which its first writes are the daemon's own, since a command whose wait runs out while
they are in flight takes its request's ticket, so that its daemon starts nothing; an upgrade's, its
probes of the binary, each its answer and its kill's end, and then the longest it holds the session
still for its writes; a release's, the signals its ending sends and their waits, after which its
daemon answers every request of its ended session until the name is free; and none for the end of
the process, which no client waits for. -/
@[expose]
def path (P : Session.Process) : Session.Disk.Fence → Nat
  | .begin => P.claimWaitMs
  | .replace => Session.Upgrade.probes * (P.probeMs + P.probeMs) + P.stillMs
  | .release => (P.ending.map (·.wait)).sum
  | .exit => 0

/-- Each fence's races, of a daemon's process (`P`) and linger's client (`K`): the longest wait by
the clock on the path to what a client waits for, and that client's patience: a start,
`startWaitMs`, an attach that began a daemon, `socketWaitCapMs`, and either, for a daemon past its
commit point, whose path waits by no clock, `takenWaitMs`; a command that hands its daemon over,
`upgradeWaitMs`; and `kill` and `wait`, on a name held while its session ends, `heldNameMs`. -/
@[expose]
def races {V : Type} (P : Session.Process) (K : Client.Policy V) :
    Session.Disk.Fence → List (Nat × Nat)
  | .begin =>
    [(path P .begin, K.startWaitMs), (path P .begin, K.socketWaitCapMs), (0, K.takenWaitMs)]
  | .replace => [(path P .replace, K.upgradeWaitMs)]
  | .release => [(path P .release, K.heldNameMs)]
  | .exit => []

end Disk

/-! ## How long a kill's path waits -/

namespace Kill

/-- The longest a kill's path waits, of a daemon's process (`P`), from the kill's request, its
command's first connect to the daemon, to the daemon's telling of how the session ended, which
waits for no write: the command's connects again (`P.connectWaitMs`), its wait for an answer
(`P.replyMs`) and the signals the ending sends and their waits (`P.ending`). -/
@[expose]
def path (P : Session.Process) : Nat := P.connectWaitMs + P.replyMs + (P.ending.map (·.wait)).sum

/-- How long linger lets a kill's path take (`path`): the sum of the waits it states on it, a
command's connects again (`Session.connectWaitMs`), its wait for a reply (`Session.replyMs`) and
the stop sequence's (`Session.Stop.ending`). -/
@[expose]
def stopPathMs : Nat :=
  Session.connectWaitMs + Session.replyMs + (Session.Stop.ending.map (·.wait)).sum

end Kill

/-! ## What linger says of an ending, and of a send -/

/-- **What linger says of an ending, and of a send, is what happened**, given how linger writes a
name's end record and reads the file at its path (`store`), linger's import (`I`), whose dismissal
of a saved pane leaves its name an end record (`I.dismissal`), linger's client (`K`): how `wait`
decides after a look and how long it lets a name stay held with no daemon answering
(`K.heldNameMs`), how `kill` decides after a look, what `send` answers and says of what it heard and
what a visit does with the bytes at a name's record path; the session's process (`P`), which tells
how long its daemon answers nobody as its session ends, the signals its ending sends and their
waits, before it answers every request until the name is free (`Disk.path`); and the fields `info`
and `ls` show of a program's outcome (`outcomeFields`) and of an ending (`endingFields`), where
`afterSave` is what a reader finds once linger saved a record, as `Session.Record.Kept` speaks of
it: a dismissal's record decodes back as one (`Session.Record.decode`), a name that keeps it alone
keeps nothing, since a kill discarded what it kept (`K.kept`), whether or not the latest
tmux-resurrect save has a pane of the name, and a wait that reads what it keeps answers that no
session has the name; a wait answers an ending it hears or reads as that ending, fails exactly on an
ending linger did not see or on a name held with no daemon answering for `K.heldNameMs`, looks again
on a held name while it may, never fails while a daemon whose session ends may still answer nobody,
and, until its deadline, looks again with no held time to keep at a name a daemon of another runtime
directory holds, which it holds for as long as its session runs there (`Wait.Heard.elsewhere`); a
kill answers done exactly when the session it asked gave the name up or its daemon says that its
session ended, holding the name only for its last writes (`Kill.Heard.ended`), not done or failed
only once `K.heldNameMs` passed since its request was taken, looks again until then, and answers
nothing else while a daemon whose session ends may still answer nobody; a send answers done exactly
when its daemon confirmed all it wrote, answering with `done` each `info` request it wrote after its
frames, which a daemon does only once it stepped them all, and told it that it dropped none of their
bytes (`Send.Heard`); not done when the daemon told it that it dropped some, or it knows that not
all it was to send was sent; late when the daemon answered nothing in time, so that nothing was
sent; that it could not find out when it wrote what its daemon did not confirm, with no drop told;
that no session holds the name, `missing`, as a shell answers for a command it cannot find, when no
daemon answers for it, and the same when its daemon says that its session ended, whether it exited
or holds the name for its last writes, one meaning for both; and what it says of each is
`Send.says`; a command whose daemon took none of its connections for as long as it connects again
(`Session.Start.Dial.late`), to which it sent nothing, answers late, as of a daemon that did not
answer in time, and says so (`Connect.says`), never that no session holds the name of one whose
daemon lives; an attach that left holding bytes typed for its session that its daemon did not take
says how many (`Attach.says`); a visit by a watcher shows a session, telling how its program ended
when its record says, and discards nothing; a writer's visit resumes a saved or running session, a
name with no record and a session whose program a signal ended or whose end linger did not see
(`Session.Outcome.interrupts`), and shows a program's exit and tells it, which only a typist's then
discards; and the fields of a program's ending are its outcome's, distinct endings showing distinct
fields. A wait decides after each look as the spec's does (`Wait.decide`), giving up on a held name
once `K.heldNameMs` passed, and a visit does with a record's bytes what the spec's does
(`Recovery.visit`), reading them as the spec reads them (`Session.Record.decode`), bytes no record
has among them, as a damaged record's or a newer linger's. -/
@[expose, reducible]
def AnswersTrue {V W : Type} (store : Session.Checkpoint.Store V) (I : Import.Importer W)
    (K : Client.Policy V) (P : Session.Process)
    (outcomeFields : Session.Outcome → List (String × String))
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
        (heard = .held →
          ∀ since,
            heldSince = some since →
              now < since + Disk.path P .release →
              Wait.Next.told (K.wait deadline heldSince now heard) ≠ some .failed) ∧
        (heard = .elsewhere →
          (∀ due, deadline = some due → now < due) →
          K.wait deadline heldSince now heard = .again none)) ∧
    (∀ (taken now : Nat) (heard : Kill.Heard),
      (Kill.Next.told (K.kill taken now heard) = some .done ↔
          heard = .free ∨ heard = .newer ∨ heard = .ended) ∧
        (Kill.Next.told (K.kill taken now heard) = some .notDone ↔
          heard = .asked ∧ taken + K.heldNameMs ≤ now) ∧
        (Kill.Next.told (K.kill taken now heard) = some .failed ↔
          heard = .held ∧ taken + K.heldNameMs ≤ now) ∧
        (Kill.Next.told (K.kill taken now heard) = none ↔
          (heard = .asked ∨ heard = .held) ∧ now < taken + K.heldNameMs) ∧
        (now < taken + Disk.path P .release →
          Kill.Next.told (K.kill taken now heard) = some .done ∨
            Kill.Next.told (K.kill taken now heard) = none)) ∧
    ((∀ dropped, K.send (.confirmed dropped) = if dropped = 0 then .done else .refused) ∧
      K.send .unanswered = .late ∧
      (∀ dropped why, K.send (.cut dropped why) = .refused) ∧
      (∀ dropped why,
        K.send (.unconfirmed dropped why) = if dropped = 0 then .unknown else .refused) ∧
      K.send .gone = .missing ∧
      K.send .ended = K.send .gone ∧
      ∀ name total heard, K.sendSays name total heard = Send.says name total heard) ∧
    (K.unconnected = .late ∧ ∀ name, K.unconnectedSays name = Connect.says name) ∧
    (∀ name unsent, K.unsentSays name unsent = Attach.says name unsent) ∧
    (∀ o, endingFields (.program o) = outcomeFields o) ∧
    (∀ e₁ e₂, endingFields e₁ = endingFields e₂ → e₁ = e₂) ∧
    (∀ (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard),
      K.wait deadline heldSince now heard = Wait.decide K.heldNameMs deadline heldSince now heard) ∧
    ∀ (viewer : Visit.Viewer) (record : Option (List UInt8)),
      K.visit viewer record = Recovery.visit viewer record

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

/-- **The names directory reads as every linger that kept one wrote it**, of a names directory
`N`: every name a session may have, a name a person gave or a key, reads back from the file its
entry is in (`entryFile`, `entryName`); every ID a session may have, a fresh one or a key, reads
back from the bytes its entry holds (`entryBytes`, `idOf`); any bytes hold the ID
`Session.Names.idOf` reads in them, so that an entry a person wrote with a newline after its ID
leads to it; each names directory an older linger left reads, as `Session.Names.readOf` reads
its files, as the table its sessions had (`Session.Names.references`); a command's load leaves
the table as `Session.Names.migrate` says, of the IDs some session's files have: each entry whose
name holds a bidirectional control moved, in the table's order, to the first of its candidates, the
name with each such character as `_` and then that name with `-2`, `-3` and so on, that no entry
and no session's files hold, keeping its ID; every name a session may have once a load migrated
it, a name a new session can have or a key, reads back from the name record that carries it
(`recordBytes`, `Session.Names.NameRecord.decode`), which begins with this version's header; and
every format of a name record, from the first to this version's, has a
frozen record (`Session.Names.NameRecord.references`), each holding the name its reference states,
so that a later format reads the records this one wrote. -/
@[expose, reducible]
def NamesReadAsWritten (N : Session.Names.Directory) : Prop :=
  (∀ name, Target.Name.Accepted name → N.entryName (N.entryFile name) = some name) ∧
    (∀ id, Session.Names.Fresh id ∨ Target.Name.Valid id → N.idOf (N.entryBytes id) = some id) ∧
    (∀ bytes, N.idOf bytes = Session.Names.idOf bytes) ∧
    (∀ r ∈ Session.Names.references, Session.Names.readOf N r.files = r.table) ∧
    (∀ ids t, N.migrate ids t = Session.Names.migrate ids t) ∧
    (∀ name,
      Target.Name.Usable name ∨ Target.Name.Valid name →
        Session.Names.NameRecord.decode (N.recordBytes name) = some name ∧
          Session.Names.NameRecord.headed Session.Names.NameRecord.version (N.recordBytes name) =
            true) ∧
    (∀ v ∈ Session.Names.NameRecord.formats,
      ∃ r ∈ Session.Names.NameRecord.references,
        r.format = v ∧ Session.Names.NameRecord.headed v r.bytes = true) ∧
    ∀ r ∈ Session.Names.NameRecord.references, Session.Names.NameRecord.decode r.bytes = some r.name

/-- **Names and sessions are one to one** (`names_one_to_one`), given how the operating system
places a name (`placed`, which the world claim `Os.Place.NoReplace` constrains), a names directory
(`Session.Names.Directory`), which tells how a name leads to an ID through the names table
(`resolve`) and an ID to its name (`nameOf`), how a start claims a name and a rename moves one,
`rename`'s plan, the call that places an entry, a name's entry file and the name it holds, and the
bytes an entry holds of its ID and the ID they hold, and
linger's targets (`Target.Targets`): how a name is checked and accepted, the one target grammar, how
a command's target is read from its words, how a list of hosts is checked and how a target
splits: in a table linger
keeps (`Session.Names.Wf`), two names that lead to one ID are one, and a name leads to an ID exactly
when the ID shows as that name; with no entries every name leads to its check; a rename of a name to
a free one keeps the table one linger keeps, leads the new name to the session's ID and the old one
elsewhere, and leaves every other name; a start's claim of an unnamed name for a fresh ID unused in
the table does too, the name then leading to the ID; a name an ID shows as is its entry's, or the ID
itself, checked; a rename plans as `Session.Names.Rename.planOf` says; of two placements of a name,
once the first places a file the second fails; a name is accepted exactly as itself, clean text as
an older linger took it, which may hold bidirectional controls, or a key, such a name reads back
from a command's target words and from its entry file, and clean text with spaces and symbols is a
name; a name checks exactly as itself, when it is a key; a list of hosts checks exactly as itself,
when no host repeats and each is clean; a target is valid exactly by the one target grammar
(`Target.Remote.validOf`); a command's target is read from its words as `Target.Remote.operand`
reads it, after `--` or not, with the words after it as they are; a target splits at its first `@`
as `Target.Remote.targetOf` splits one of that grammar, its name exact and its host verbatim; and
the names directory reads as every linger that kept one wrote it (`NamesReadAsWritten`). -/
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
        (Target.Name.Kept name →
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

/-! ## Who owns a session -/

/-- **A session has at most one owner** (`one_owner`), given which lock attempts the operating
system grants, a names directory (`Session.Names.Directory`), which tells how a process decides to
enter a session's lease from the locks it holds and what it leaves of the lock files as it lets a
name's locks go, the session's process (`P`), which tells what a look at a name's socket whose
connect failed comes to, what one ask of a daemon's `info` tells of it and what a start and a resume
of a name come to, how a daemon decides to run a request's program and to begin it and what the
command that asked answers, and linger's import (`I`), which tells which panes of a tmux-resurrect
save it offers, what an attach or a resume of a saved pane writes and the checkpoint it gives a
pane: at every state the leases reach no two processes have entered leases that share a resource; a
start of a name comes to what `Session.Start.expected` says of what it heard of the daemon that
answers for the name, which one ask of that daemon's `info` tells as `Session.Start.heardOf` says,
and a connection lost or silent does not, nor a connect that failed on a full queue of connections,
whose listener lives, which a look tells apart from one no daemon took
(`Session.Start.unreachedOf`): a session that holds the name keeps it, a live one before one that
ended, whose daemon holds the name until its last writes are over, and that before a saved one
(`Session.Start.planOf`), so a program starts only under a name no session holds and a start says
that a session runs only once its daemon answered for it live; a resume of a name comes to what
`Session.Start.resumeOf` says of the same, which that order decides too, so that it runs a saved
session's program again only where a saved session alone holds the name, never a live session's nor
one whose daemon holds the name for its last writes, and starts nothing under a name no session
holds; a command says the program started exactly when it runs, at every state a request reaches,
and at every state where the daemon holds the request's ticket undecided, its decision with a
program that could start runs the program whether or not a save on disk holds its session, so that
linger starts what it is asked for and a start waits for no save; a command says that it cannot
tell whether the program started only when the daemon took the ticket and its waits ran out before
that daemon said, so that it tells whatever it knows; an import offers exactly the panes no record
holds, in their order, and writes a pane's checkpoint only when no record holds its name; a release
keeps every other name's locks and each of the name's that a record still holds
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

/-! ## What linger bounds -/

/-- **What linger bounds**, given how a session boots, loads a handoff and steps, its observations,
the session's process (`Q`), which tells how its daemon polls and decides its off-loop writes, how
much of the environment a command handed it the daemon reads, and how much of a probe's answer it
reads at a time and holds, linger's client (`K`), whose `capture` and `phases` say how a capture of
a saved session runs, and linger's import (`I`), which captures a tmux pane: every state a daemon
runs keeps the session's bounds (`Session.Bounds`); the daemon's off-loop writes coalesce
(`Session.Offloop.Coalesces`), and a write it asks for starts at once while none runs, and otherwise
waits in place of any that waited (`Session.Offloop.askOf`), so that a checkpoint and an end record
reach the disk; a capture holds the name's locks only to read (`Capture.LocksToRead`); the daemon's
poll waits until its earliest deadline (`Session.Poll.timeoutOf`); a pane's capture is at most
`2 * I.captureLimit` bytes, a newline becoming two; the most of a pane's capture an import keeps is
`Import.Resurrect.captureLimit`, 8 MiB; the most a daemon reads of the environment a command handed
it is `Session.Start.handedCap`, 8 MiB, which it reads as `Session.Start.handedStep` does, a wait of
`Q.handedWaitMs` for each part, holding no more than that and so making at most one wait more than
that many bytes, whatever the command hands or withholds; a daemon reads a probe's answer a
read of `Session.Upgrade.room` at a time and holds it as `Session.Upgrade.gather` does, never more
of it than `Session.Upgrade.answerCap`, 4096 bytes; and an attach client reads its terminal as
`Session.Attach.room` says, a whole read while the frames its connection has not taken are fewer
than `Session.Attach.holdCap` bytes, 1 MiB, and none once they are as many, so that a daemon that
reads nothing holds the terminal back, where what a person types waits, rather than the client,
which drops none of it. -/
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
    I.captureLimit = Import.Resurrect.captureLimit ∧
    Q.handedCap = Session.Start.handedCap ∧
    Q.handedStep = Session.Start.handedStep ∧
    (∀ held seen bytes, Q.handedStep held seen = .holds bytes → bytes.size ≤ Q.handedCap) ∧
    (∀ seen, Session.Start.Handed.polls Q.handedStep ByteArray.empty seen ≤ Q.handedCap + 1) ∧
    Q.answerCap = Session.Upgrade.answerCap ∧
    Q.room = Session.Upgrade.room ∧
    Q.gather = Session.Upgrade.gather ∧ ∀ held, Q.attachRoom held = Session.Attach.room held

/-- **What a command hands its daemon fits in what the daemon reads** (`handed_fits`), given whether
an exec of a program with given words and environment starts it (`starts`, `Os.Exec.Within`) and
the session's process (`P`), which tells how a command hands its environment to the daemon it
begins and the most of it the daemon reads: the handoff of an environment is its header, a NUL,
and each entry and its NUL, and so exactly as long as they are; and the handoff of the environment
of any program that runs, as a command lists its own, fits in what the daemon reads, since an exec
takes at most `Os.Exec.argCap` bytes, 6 MiB, of words and environment together. -/
@[expose, reducible]
def HandedFits (starts : List (List UInt8) → List (List UInt8) → Bool) (P : Session.Process) :
    Prop :=
  (∀ entries,
      (P.handEnvironment entries).size =
        (Session.Start.handedHeader entries.length).toUTF8.size + 1 +
          (entries.map (·.length + 1)).sum) ∧
    ∀ argv entries, starts argv entries = true → (P.handEnvironment entries).size ≤ P.handedCap

/-! ## What linger waits for -/

/-- **No verdict linger gives rests on a wait shorter than the hang bound, each wait is the one
linger states, and no wait waits for a daemon** (`patient`), given the session's process (`P`),
which tells how long a starting daemon waits for its name's locks, a daemon for each probe of the
binary an upgrade names and for each part of the environment the command that begins it hands it, a
command for a daemon's reply and how long and how it connects again to a daemon whose queue of
connections is full, a daemon for a connection it closes to take what it is owed, and an ending
for the session's processes after each of its signals, the names directory (`N`), which
tells how long a rename waits for the names lock another rename holds and what a process does about
a session's lock it tried, from who holds it, linger's client (`K`), which tells how long
`ls --summary` waits for the daemons it asks, `start` and `resume` for their daemon's report, an
attach for the socket or the report of a daemon it spawned, each of these three how much longer
for a daemon that took its request, a command that hands its daemon over for the daemon's answer,
and a command for a name another process holds, as an offline reader or an ending daemon holds it,
linger's import (`I`), which tells how long `ls --resurrect` waits for each live daemon and how
long each command an import runs may take, and listings (`L`), which tell what an attached
client's sample counts: each of those waits but an ending's is the one linger states,
`Session.claimWaitMs`, `Session.probeMs`, `Session.handedWaitMs`, `Session.replyMs`,
`Session.drainTimeoutMs`, `Session.Names.lockWaitMs`, `Patience.summaryMs`, `Patience.startWaitMs`,
`Patience.socketWaitCapMs`, `Patience.takenWaitMs`, `Patience.upgradeWaitMs`, `Patience.heldNameMs`,
`Import.Resurrect.exportMs`, `Import.Resurrect.commandMs` and `Session.connectWaitMs`, so that
linger takes a silent peer as hung when it says it does, and
each of those waits is at least the hang bound, `Os.hangMs`, past which a silent peer is taken as
hung, since a loaded host slows an answer and never changes it; a command that finds its daemon's
queue of connections full connects again until it has been full for `Session.connectWaitMs` since
its first try, and then gives up on the daemon, to which it sent nothing, and goes on with any
other failed connect as with no daemon (`Session.Start.dialOf`), so that no command waits on a
stopped or stuck daemon past it, and takes no live daemon for none; a process that finds a session's
lock held tries it again only while a process that lets it go holds it, as an offline reader does
once it has read, until the deadline of the read that waits, and gives up at once on a lock a daemon
holds, in whichever runtime directory, since a daemon holds its name for its life and no wait would
end (`Claim.moveOf`); and a sample, whose window is shorter, is a provisional view: a live row whose
daemon gave no answer within it, whose status is unknown, counts what the sample before counted for
its name, so that a late daemon changes no count and is told no second time. -/
@[expose, reducible]
def Patient {V : Type} (P : Session.Process) (N : Session.Names.Directory) (K : Client.Policy V)
    (I : Import.Importer V) (L : Display.Listings) : Prop :=
  P.claimWaitMs = Session.claimWaitMs ∧
    P.probeMs = Session.probeMs ∧
    P.handedWaitMs = Session.handedWaitMs ∧
    P.replyMs = Session.replyMs ∧
    N.lockWaitMs = Session.Names.lockWaitMs ∧
    K.summaryMs = Patience.summaryMs ∧
    K.startWaitMs = Patience.startWaitMs ∧
    K.socketWaitCapMs = Patience.socketWaitCapMs ∧
    K.takenWaitMs = Patience.takenWaitMs ∧
    K.upgradeWaitMs = Patience.upgradeWaitMs ∧
    K.heldNameMs = Patience.heldNameMs ∧
    I.exportMs = Import.Resurrect.exportMs ∧
    I.commandMs = Import.Resurrect.commandMs ∧
    P.drainTimeoutMs = Session.drainTimeoutMs ∧
    P.connectWaitMs = Session.connectWaitMs ∧
    (∀ since now failure,
      P.dial since now failure = Session.Start.dialOf P.connectWaitMs since now failure) ∧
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

/-- **What a clock decides of a daemon's disk fits every client's patience** (`disk_waits_bounded`),
of a daemon's process (`P`) and linger's client (`K`): a save that has not ended is told late
`Session.Disk.lateMs` after it was asked, which decides nothing; an upgrade holds its session still
for its writes `Session.Disk.stillMs` at most; and for each fence, the longest wait by the clock on
its path, the locks', the probes' and an upgrade's own, or the stop sequence's, plus
`Session.Disk.marginMs`, is at most the patience of each client that waits for its answer
(`Disk.races`), so that no client gives up on a daemon whose disk is only slow, but a start, whose
command then says that nothing starts, which no slow disk makes false. -/
@[expose, reducible]
def DiskWaitsBounded {V : Type} (P : Session.Process) (K : Client.Policy V) : Prop :=
  P.lateMs = Session.Disk.lateMs ∧
    P.stillMs = Session.Disk.stillMs ∧
    ∀ f, ∀ race ∈ Disk.races P K f, race.1 + Session.Disk.marginMs ≤ race.2

/-- **A kill is told within `Kill.stopPathMs`** (`kill_told_within`), of a session machine, how it
boots, how it loads a handoff and its transition, observed through the record an identifier finds
(`client?`) and its connections (`peers`), and of the daemon's process (`P`), on a host where
`gone`, `member` and `reaches` say which processes a stop's signals reach and end: the waits on a
kill's path add up to at most the bound, no write to a disk among them; its loop waits for a call
it handed off, but an upgrade's probe, and naps after a failed round, for at most half the time a
command waits for its answer (`P.replyMs`); and at every state before the session ended a writer's
kill asks exactly the stop, whose answer tells how the session ended and asks for its end record. -/
@[expose, reducible]
def KillTold {V S W Plan : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Session.Event → S × List (Session.Effect Plan))
    (client? : S → Nat → Option Session.Peer) (peers : S → List Session.Peer) (P : Session.Process)
    (gone : UInt32 → Nat → Nat → Bool) (member reaches : Nat → Nat → Bool) : Prop :=
  Kill.path P ≤ Kill.stopPathMs ∧
    (∀ since now failure,
      P.dial since now failure = .again → failure = .busy ∧ now < since + P.connectWaitMs) ∧
    (∀ c : Session.Loop.Call, ∃ w ∈ P.writers, P.callOn c = some w) ∧
    (∀ c : Session.Loop.Call, c ≠ .probe → ∀ ms, P.awaits c = .upTo ms → 2 * ms ≤ P.replyMs) ∧
    2 * P.failedNapCapMs ≤ P.replyMs ∧
    (∀ (program : Nat) (alive : List Nat),
      alive.all (member program) = true →
        P.ending.foldl (Session.Stop.survivors (Session.Stop.reach program reaches) gone) alive =
          []) ∧
    ∀ (o : Session.Origin V) (pre : List Session.Event) (id : Nat) (m : Session.Wire.Msg) (s : S),
      Session.Trace.unended pre = true →
        Session.reach boot load step o pre = some s →
        (Session.Event.msg id m).kills (client? s) = true →
        Session.Kill.only id (step s (.msg id m)).2 = true ∧
          ∀ outcome : Session.Outcome,
            (step (step s (.msg id m)).1 (.stopped outcome)).2 =
              Session.Ending.effects (.stopped outcome) (peers (step s (.msg id m)).1)
                ((step (step s (.msg id m)).1 (.stopped outcome)).2.filter Session.Effect.isOutput)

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
and each attention's word reads back as it; the legend is an `Attention` heading, a line for the
asks and one for the unread, each its mark and what it means (`Display.Status.legendLine`), then a
`State` heading and a line for each state, in the order `Display.Status.State.listed` gives them,
its icon and what it means; the summary counts the asks and the unread with their marks; a saved
session reads as its ending, with news nobody saw, and one of which no checkpoint is kept either
as its ending with nothing unread, as no session is left to look at; a remote row reads through its
peer's words, as saved once the peer says its program ended; and a daemon that does not answer, a
live socket that sent nothing, reads `?` with no attention. -/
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

/-! ## What the command line means -/

/-- **The command line means one thing**, of the command line `C`, linger's targets `T` and
linger's version: every command line goes where `Entry.Route.of` says; the request of a command
line that reaches the session CLI is its first word's operation; a request takes its operation's
transition (`Api.Request.act`); a command answers what is true of what it found
(`Api.Found.answer`); what a command says is `linger: ` and the text on a line of its own, each
control and bidirectional control of it but a line break as U+FFFD (`Api.Said.drawn`), which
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
1 to 1000; and a command of several requests, as `ls` of several names, answers the worse of
their findings (`Api.Found.worse`), the one whose answer's standard status is the higher. -/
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

/-- **The command line is minimal and orthogonal**, of the command line `C` and linger's targets
`T`, in POSIX's utility syntax (XBD 12.2, `Commands.Line`): a session command line makes a request
exactly when it is that request's line as it is written (`Api.Request.argv`), or that line with
`--` before its operands, which every command takes (guideline 10), so that each request has one
spelling up to that `--`: its options in its row's order, each once, before its operands, a name
that starts with `-` after `--`, a size in plain decimal, and no line making a request another line
makes; no two requests take one transition of the same sessions, so that no two command lines do
one thing; each option a row lists is in some request's line, so that the table holds no option
nothing reads, and each request's line is its row's word, options its row lists, in its row's
order, which help shows (`Commands.Command.args`), and as many names as its row says; a session
command line is help, the version, a request, a usage error or one of linger's own entries as
`Entry.top` says, which `Entry.Top.told` says where it writes and what it answers: help and the
version on standard output, answering done, and a usage error on standard error, answering usage;
and a new session's name is clean text (`Target.Name.Usable`), so that no new name starts with
`-`. -/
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

/-- **Help says exactly what linger shows and answers**, of the command line `C` and linger's
statuses `S`: what `linger --help` prints after the commands' lines is the spec's
(`Commands.helpFooter`), of the statuses' legend, the marks of the asks and the unread, which titles
and `ls --summary` count, and `C`'s exit status of each answer: the program's two options, the
legend, which marks titles and `ls --summary` count, and the exit statuses every command shares,
then a line for each of linger's own answers, its status and what it means. -/
@[expose, reducible]
def HelpExact (C : Cli) (S : Display.Statuses) : Prop :=
  C.helpFooter = Commands.helpFooter S.legend [S.mark .asked, S.mark .unread] C.code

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

/-- Every exit status and every environment variable linger reads means what its standard says: each
answer's code on the command line `C` (`Os.Answer.standard`), the status of a program that could not
start in the session's process `P` (`startStatus`), and of a start one of whose first writes failed,
linger's own failure, and in the environment policy `E`, TERM, for whether linger writes escape
sequences (`Os.Env.escapesOf`), NO_COLOR and TERM, for whether it colors (`Os.Env.colorOf`), SHELL
(`Os.Env.shellPolicy`), LINGER_NO_DETACH_KEY (`Os.Env.detachPolicy`), and HOME, read as one home:
HOME when it is an absolute path, and otherwise the home of the user's entry in the account database
when that is one (`Os.Env.homeOf`), for the remote hosts file (`Os.Env.remotesOf`), for where a
resume runs (`Os.Env.resumeOf`) and, with LINGER_DIR and an absolute XDG_STATE_HOME, for where
linger keeps its state, which without a home is nowhere rather than below `/tmp` (`Os.Env.stateOf`);
a status read back on `C`, when it is all linger has, gives linger's own answer whose standard
status it is, and otherwise the program's (`Os.Answer.ofCode`); and each signal a daemon's signal
pipe carried in a poll round means what its standard says, as `P` reads the round's bytes: SIGHUP,
SIGINT, SIGQUIT and SIGTERM, which the system stops linger with at logout or shutdown, stop the
daemon, a child's end does not, and the first stop signal the round heard is the one that stops it,
before the program's end when it came first (`Session.stopOf`); `P` ends the round as the spec does:
when the round ends the session, by a stop or by the program's end, the daemon reads each open
connection once more for the fences the session answers before it ends, and it gives the session the
stop signal ahead of the program's end when it came first and behind it otherwise
(`Session.endOfRound`); and a variable that names a path, LINGER_DIR, HOME or SHELL, reads in `E` as
its bytes are, unset, its text or refused for bytes that are not UTF-8, never as unset or as another
text (`Os.Env.pathPolicy`), an XDG base directory as one that names a path when it is absolute and
as unset when it is relative, as the XDG Base Directory Specification has it (`Os.Env.xdgPolicy`),
and SHELL and HOME read in `P`, of the entries a command handed its daemon, as one that names a path
(`Session.Start.varOf`); and an error no command catches answers linger's own failure
(`Cli.uncaught`), 125, as `env` and `timeout` answer a failure of their own, and not the 1 of a
command that refused or failed and said why; and so does every "no thread can start now", as on a
host at its limit of processes: a command, an attach or a call of `serve` for which no thread can
start finds that linger failed (`Cli.noThread`), so that one condition has one answer wherever it
comes. -/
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

/-- **A daemon hears each stop that comes** (`stop_heard`), given what the reads of a process's
signal pipe hold (`reads`, `Os.Signal.Piped`), of the kinds of signal held for it across an
upgrade's exec and of those that came after, and the session's process (`P`), which tells what a
daemon makes of a read and does at the end of its poll round: of each read, with the events of its
program's end in the round, `ended`, a read that holds a stop signal ends the round with the first
it holds, a kind that was held or came, reading each open connection once more for its fences, and
gives the session that signal behind `ended` when the read holds a child's end before it, since a
SIGCHLD the read shows before the stop puts what it ended before the stop, and ahead of `ended`
otherwise; a read that holds no stop signal ends the round only when the program ended in it,
giving the session `ended` alone; and a stop signal that came, or one that was held across the
exec once any kind came after it, is in some read, so that the system's stop of a session, at
logout or shutdown, ends it, an upgrade's included. -/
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

/-- **A daemon hears its program's end** (`end_heard`), given what the reads of a process's signal
pipe hold (`reads`, `Os.Signal.Piped`), of the kinds of signal held for it across an upgrade's exec
and of those that came after, whether a terminal's master reads its end once its program ended
(`hangs`, `Linger.Session.Pty.Hangs`), and the session's process (`P`), which tells when a poll
round asks after the program's end: `P` asks as the spec does (`Session.asksOf`); a daemon with no
signal pipe asks every round; and of a program whose end, a child's end in the pipe as 0, was held
across the exec or came after it, a round asks: one whose read holds the child's end, which some
read does when it came, and when it was held, once any kind came after it; and, when it was held,
the round that reads the end of the terminal of a program that alone held it, whatever came. Linux
and XNU close an ending process's descriptors before it becomes waitable, so a master can read its
end before the program's end can be asked after; but a child's end held across the exec is one the
program had come to before the new image took the pipe over, which every round follows, so the
round that reads the terminal's end finds it, and one that came after is in some read. The claims
promise no round for a program whose terminal another process still holds, as a background job
that kept it does, and whose child's end was held with no kind after it, as macOS gives a held
kind only once another came: its daemon asks after its end once it takes another signal. Neither
kernel is expected to reach it, for reasons no claim states: Linux delivers a held SIGCHLD as the
new image adopts the pipe, and XNU revokes a session leader's terminal as it exits, so that its
master reads its end whatever else holds it. -/
@[expose, reducible]
def EndHeard (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool)
    (P : Session.Process) : Prop :=
  (∀ t, P.asks t = Session.asksOf t) ∧
    (∀ carried closed taken, P.asks { piped := false, carried, closed, taken } = true) ∧
    ∀ held came,
      (∀ b ∈ held ++ came, b ∈ Os.Signal.kinds) →
        (0 ∈ came ∨ came ≠ [] ∧ 0 ∈ held →
            ∃ r ∈ reads held came,
              0 ∈ r ∧
                ∀ closed taken, P.asks { piped := true, carried := true, closed, taken } = true) ∧
          (0 ∈ held →
            ∀ carried taken, P.asks { piped := true, carried, closed := hangs false, taken } = true)

end Linger.App.Signals

namespace Linger.App

/-! ## What linger writes to a terminal -/

/-- **Everything linger writes to a terminal is clean text** (`Display.Clean`), and what it
draws is drawn as written (`Display.Drawn`): the rows, listings, notifications and records of
`L` and `J`, the `info` replies of a session's states, the chooser `Sel`'s frames, rows and
sequences, titles and their updates, a screen's text, its history and the leave sequences. -/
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

/-! ## What an upgrade carries over -/

/-- **A command hands a daemon over exactly when it must speak the session's wire and may, and
takes the session over exactly when it must and the daemon speaks an older wire and cannot hand it
over**, as `plan` decides it of a request's transition, the command's binary's build `b` and the
daemon's `info` answer: it plans the handover exactly when the transition must speak this linger's
wire to the daemon (`Api.Act.needsWire`), as an attach in either mode, a send and a rename must,
and the daemon can hand its session to this binary and is of an older build, so that a listing, a
capture, a detach, a resize, a wait and a kill never hand one over; it plans the takeover exactly
when the transition must speak the wire and this linger reaches the daemon as `.older`
(`Handover.Reach.of`), so that those never take one over either; and after such a transition of a
daemon that can hand over, the daemon is of this build or a later one, or the command planned the
handover and the daemon did not take it, which leaves its build as it was. -/
@[expose, reducible]
def Handover.Exact (plan : Api.Act → Nat → List (String × String) → Handover.Plan) : Prop :=
  ∀ (act : Api.Act) (b : Nat) (info : List (String × String)) (took : Bool),
    (plan act b info = .handOver ↔
        act.needsWire = true ∧
          (Handover.Daemon.ofInfo info).hands = true ∧
          (Handover.Daemon.ofInfo info).older b = true) ∧
      (plan act b info = .takeOver ↔ act.needsWire = true ∧ Handover.Reach.of b info = .older) ∧
      (act.needsWire = true →
        (Handover.Daemon.ofInfo info).hands = true →
        (∃ n,
            Handover.after (plan act b info) took (Handover.Daemon.ofInfo info) b = some n ∧
              b ≤ n) ∨
          plan act b info = .handOver ∧
            took = false ∧
            Handover.after (plan act b info) took (Handover.Daemon.ofInfo info) b =
              (Handover.Daemon.ofInfo info).build)

/-- **An upgrade carries the session over, and its new image goes on as the old one would**,
given the terminal's operations, the states its decoder's door admits (`decodable`) and whether
its parser holds no partial sequence (`quiet`), how a session boots, loads a handoff, steps and
saves a handoff, what a session shows (its terminal, its record fields, its `info` answer, the
status it has seen, its connections, when it asks to be woken and its scanner), the session's
process (`P`), which tells whether a binary takes a handoff, whether an upgrade proceeds, the
descriptors an upgrade's exec keeps, and what a binary's probes print and how a daemon reads what
they printed, linger's client (`K`), whose `handover` plans what a command does with a daemon
before it speaks to it, whose `reach` tells how the command reaches the daemon, whose `refusal`
what it says when it refuses one for its wire level and whose `runsImage` whether it runs the image
of a daemon it can neither hand over nor take over, and how an exec treats the descriptors it
keeps (`exec`): a daemon saves a handoff exactly when the handoff loses nothing, the session
unended, its terminal quiet, its scanner outside any sequence, no connection holding part of a paste
and no input owed to its program;
from an origin whose scanner starts in step with its terminal (`Session.Origin.InStep`), its
scanner is outside any sequence whenever its terminal is quiet and the session unended, so that
the scanner never keeps such a daemon from saving; from a boot whose terminal a live
session can hold, or from a handoff, the bytes it saves load back to the world it saved, and the
new image then asks for the effects the old one would ask for on every later trace of events and
shows after it what the old one would show; a binary takes a handoff exactly when its own load
resumes a session from it; an upgrade proceeds exactly when the binary names the format this
version writes and answers that it takes the handoff; the exec keeps every descriptor the handoff
names; a command hands a daemon over exactly when it must speak the session's wire and may, and
takes the session over exactly when it must and the daemon hands nothing over
(`Handover.Exact`), tells how it reaches the daemon as `Handover.Reach.of` does, and says why it
refuses one as `Handover.Refusal.says` does; a binary prints the formats it reads and whether it
takes a handoff as `Session.Upgrade.formatsText` and `Session.Upgrade.takesLine` do, and a daemon
reads what a binary printed as `Session.Upgrade.readFormats` and `Session.Upgrade.readTakes` do;
a takeover runs its steps as `Session.Takeover.next` orders them; and a command runs the image of
a daemon it can neither hand over nor take over as `Handover.runsImage` decides. -/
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
            (fun s =>
              quiet (terminal s) && scanner s == .ground && Session.Trace.unended pre &&
                (peers s).all (·.held.isEmpty)) &&
          w.ptyIn.isEmpty)) ∧
    (∀ (o : Session.Origin V),
      o.InStep load quiet terminal scanner →
        ∀ (pre : List Session.Event) (s : S),
          Session.reach boot load step o pre = some s →
            Session.Trace.unended pre = true → quiet (terminal s) = true → scanner s = .ground) ∧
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
    Handover.Exact K.handover ∧
    K.reach = Handover.Reach.of ∧
    K.refusal = Handover.Refusal.says ∧
    P.formatsText = Session.Upgrade.formatsText ∧
    P.readFormats = Session.Upgrade.readFormats ∧
    P.takesLine = Session.Upgrade.takesLine ∧
    P.readTakes = Session.Upgrade.readTakes ∧
    P.takeover = Session.Takeover.next ∧ K.runsImage = Handover.runsImage

/-! ## What each listing shows -/

/-- **Each listing shows exactly its records' fields**, given listings (`Display.Listings`), which
give a row's fields of a session's `info` answer and its socket's name, a row's status, a terminal
listing, a row's text, its caption, its program, its columns and its cells, and `ls --porcelain`'s
text; statuses (`Display.Statuses`), which hold the attention marks, the status icons and the names
they read back from, and classify an observation; the character a listing shows for one it may not
print; what `serve` reads and writes as JSON (`Serve.Json`), whose
records it gives of a listing's rows, and the JSON lines that hold them; a chooser
(`Selector.Machine`), which reads that text and shows the fields of a target; linger's targets,
whose `targetValid` says which words are targets; and linger's import (`I`), which tells what a
pane's dismissal leaves and the panes a listing shows: a row's fields are its socket's name, under
`name`, and then every field of its session's answer but a `name`, in order; a row's text reads only
the keys a listing shows (`Display.Listing.sources`), begins with its attention mark, its status
icon and its name, and is no wider than its width, or the four columns before its name and the name;
its columns lay out its text, padded with blanks, each starting, as drawn, where the layout's
spans before it end when the name fits its column, the first two its mark and its icon, each with
a blank; a cell reads only its sources (`Display.Listing.cellSources`); the caption is the one the
specification gives
(`Display.Listing.caption`), the title, else the status text, else the description, and never holds
its program's command; `serve`'s records are the rows' fields, each character as a listing shows it,
and porcelain is those records, one JSON line each, a record's line its canonical text
(`ExactJSON.write`) and a line feed; the chooser reads from porcelain the targets of
the records and each one's fields, when each record's key is a target and no two are the same; a
pane's dismissal records the pane's end and touches no socket, checkpoint, entry or notification
socket, so that a later listing that keeps that end does not show the pane; each attention and state
is the status of some observation; a row's status is the one its statuses give it, by where it came
from (`Display.Statuses.ofRow`); a terminal listing prints each row's text in the view's layout
(`Display.Listing.Layout.of`), within the terminal's width when it is known, on a line of its own,
or `no sessions` when there is no row (`Display.Listing.printed`), when it is plain, and, in any
paint, those bytes with styles among them (`Display.unstyled`); a row's program is the one the
specification gives (`Display.Listing.program`), its foreground program, unless the caption holds
that program's command; a row's text within a width is its text, its four columns before its name
and the name whole, and then what follows them cut to the room the width leaves
(`Display.Listing.clip`); the columns after a row's name are its cells, each cut to its column's
width and padded to it (`Display.Listing.padTo`), between two blanks, each character as a listing
shows it, and nothing for a column of width zero; a row's cells are, each of its own fields
(`Display.Listing.only`), its caption cell, of its caption (`Display.Listing.captionCell`), its
program, its directory cell, of its caption (`Display.Listing.dirCell`), its age cell
(`Display.Listing.ageCell`) and its watchers cell (`Display.Listing.watchCell`), each state and
attention as its statuses read it; its name column is its name, padded to the column's width, each
character as a listing shows it; a row's text without a width is its columns, the four before its
name and the name as they are, then what follows them without its trailing blanks; and a terminal
listing in a paint is the plain one with each row's attention mark in its attention's style and
its state icon in its state's (`Display.Listing.badges`), each as the paint keeps it
(`Display.Listing.Paint.keep`), none when it is plain, without its colours when NO_COLOR asks for
none and whole when it colors, each kept style between the sequence that selects it and the one
that resets every attribute, and no other character styled (`Display.Listing.styled`). Each
character a row shows is drawn (`Display.drawnText`), a bidirectional control as U+FFFD, and each
width is the columns a text takes as drawn (`Display.drawnColumns`), as the terminal's reference
types it (`Terminal.Vt.Ref.columns`), while records keep such a
character as data. -/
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

/-- **`ls NAME` shows each local name as the listing of every session does** (`named_as_listed`),
given linger's client (`K`), listings (`L`) and statuses (`S`) and the fields a program's ending
gives (`outcomeFields`), of what `ls NAME` found of a local name (`Named.Heard`): of a name that
listing lists, the row it lists, as it is; of a session whose program ended and of which no
checkpoint is kept, which that listing does not list, the row of its ending, as that listing builds
a row (`L.rowFields`): its name, the status a row of that end record shows
(`Display.Listing.Row.recorded`), in the words porcelain gives its state and its attention, nothing
unread, as no session is left to look at, and how its program ended, with no `state` field, as it
neither runs nor is saved, so that it reads `ended` and how, and never `(busy)`; of
a name that leads to no session or that no session took, and of one whose end record says that a
signal to its daemon saved a session whose checkpoint is gone, or that a kill discarded what it
kept, no row, `missing`, as `resume` finds each; and of a name another process held throughout,
no row, `refused`. -/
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

/-- **A listing shows a saved session as an attach finds it** (`saved_listed`), given linger's
store (`store`) and the fields a program's outcome (`outcomeFields`) and a session's ending
(`endingFields`) give, of what a read of the name's end record found (`Os.Found`) and of the first
bytes of its checkpoint (`head`), no daemon answering for it: of a read that failed, which tells
nothing of what is there, the row that says the saved session cannot be read
(`Display.Listing.Row.broken`) and no field, never a row that says what an attach would do; and of
no record or its bytes, a row that says what a typist's attach does (`Recovery.visit`): resumable
exactly where the attach runs it again, ended with a status exactly where it shows the result of a
program that exited with that status by itself, and no other row; with the fields of how its
program ended or of the signal that saved it, as the record says (`Session.Record.listedFields`),
and then, where the attach resumes it, when its daemon asked for its checkpoint, as a count of
seconds since the epoch (`lastsave`), exactly where the checkpoint's first `askedSpan` bytes say
so (`Session.Checkpoint.Store.asked`), which a listing reads without the rest of the checkpoint.
No other row says when. -/
@[expose, reducible]
def SavedListed {V : Type} (store : Session.Checkpoint.Store V)
    (outcomeFields : Session.Outcome → List (String × String))
    (endingFields : Session.Ending → List (String × String)) : Prop :=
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

/-! ## What a name keeps, every command reads alike -/

/-- **Every command reads what a name keeps alike, and a kill discards the newest of it**
(`kept_alike`), given linger's client (`K`) and the session's process (`P`), of a name no daemon
answers for, from its files: the bytes of its end record, `none` for no file, its checkpoint and its
final screen, each present or not, and whether the latest tmux-resurrect save has a pane of the name
that no record of it hides. Each command reads them as `Kept.of` does. A kill discards a save,
leaving `dismissed`; the screen of a session whose program ended, its checkpoint or its final
screen, keeping how it ended; how a program ended, when that is all the name keeps, leaving
`dismissed`; and a pane, hiding it; and it finds no session of a name that keeps nothing. `resume`
runs again exactly a name whose save a kill would discard, or the checkpoint of a session whose
program ended unseen, as it takes a pane for a save before it runs it; `capture` shows a screen
exactly of a name whose screen or save a kill would discard; a wait finds no session exactly of a
name of which a kill finds nothing, or whose pane it would hide, as a pane is no session; and
`ls NAME`, of a name the listing of every session does not list, as it lists each checkpoint and
pane, lists a row exactly of one of which a kill would discard something. -/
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
row for each row that changed, and a frame is an SGR 0, the cursor's home (CUP) and the paints of
its rows, CR LF between them, and the rows an update compares are those paints, each after an
SGR 0; a listing queries remote hosts exactly when every event before it was a key, so before the
first listing, or a refresh key came since the last one; ticks leave the status
a session has seen alone, at every state; a title keeps its end for the attention summary; an alert
names each session, other than one's own, whose ask began after the client attached and after every
ask of it the client knew of, in the listing's order, once when the listing names each session
once; a sort keeps the rows, puts those that need attention first, keeps each row's place when no
row's attention changed and every live row stays live, puts no ended row above a live one of its
attention, and orders the rows by attention, then lifecycle, then as they were listed; names
compare as a strict total order that reads numbers by value; a later listing shows each live
target it found no answer for (`live`, `unknown`), which the snapshot shown before it listed, with
that snapshot's row, so that a late daemon's row keeps what it last answered and its place in a
sort, and every other row as it was listed; an alert's notification is one OSC 9 of the session's
name and its notice, or `bell`, as a title shows text (`Display.noticeText`); a title is the
session's name as a title shows it, then as much of the application's title as leaves room for the
summary and ends between glyphs, then the summary (`Display.Title.composed`); the attention a title
shows says what the session's row says of its saves, then the attention summary
(`Display.Title.attention`); and names compare as people read them (`Display.View.before`). -/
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
    (∀ (summary : String) (failed late : Bool),
      L.attention summary failed late = Display.Title.attention summary failed late) ∧
    L.before = Display.View.before

end Linger.App
