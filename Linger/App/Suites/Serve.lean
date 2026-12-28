module

public import Verify.Harness
public import Linger.App.CoreSpec

import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Here
import Linger.App.WorldCode.Serve

import Linger.Os.CoreCode.Answer
import Linger.Os.CoreCode.Env
import Linger.Selector.CoreCode.Picker
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Build
import Linger.Session.CoreCode.Wire
import Linger.Session.CoreSpec.Hold
import Linger.Session.Suites.Crash
import Linger.Session.WorldCode.Client
import Linger.Session.WorldCode.Daemon.Loop
import Terminal.CoreCode.Mediation
import Terminal.CoreCode.Vt
import ExactJSON.Solution.Read

public section

/-! # `linger serve`: linger's operations as JSON-RPC 2.0 over a child's pipes

A client runs `linger serve` as a child with its three streams on pipes, in the suite's namespace,
and speaks JSON-RPC 2.0 to it, one message a line. Before the handshake a request is refused with
-32002, with no data, and starts nothing, an `initialize` that asks for a version `serve` does not
speak is refused with -32602, its data the versions it speaks, and one whose client's name is not
clean text, or that gives none, gets -32602 and leaves its connection to a later `initialize`;
`initialize` then answers with the version, the methods and the server, linger at its version and
this binary's build, and until `initialized` a request is still refused. After it, the client lists,
starts a session, sends it input as base64, captures its screen and reads what it printed, waits for
its program's ending and kills another, and subscribes to the sessions' table, which sends
`sessions/changed` when a record changes, but not for a quiet session, and nothing once closed: each
result carries the answer the command line exits with, by name and code. It watches a session's
terminal as rows: the screen's table, whose lines it keeps in a grid of its own and finds, after
each step of the session's program, what `capture` prints, with the cursor `info` reports, each
update carrying only lines that changed and the last one how the session ended; and the history's
log, whose lines and drops are the lines that scrolled off, as `capture --history` prints them,
though its `serve` stopped through a burst past what its daemon holds for it, or through its
session's resizes, its rows and its columns shrunk and grown, each line it reports in its own place
and none twice. A screen's watch outlives its session's worker, killed under it: no update closes
it, and its grid is the screen `capture` prints once the program printed again; a history's ends
with that worker, its last update closing it. It
attaches to a session as a terminal client does: the stream's bytes, base64 in each update, open
with the synchronized repaint, then carry what the session prints; it types into the session, sizes
it, detaches, and hears the session's end in the stream's last update; an attach that sizes its
session is sent no repaint when another attach resizes it; an attach, as a table, types the line a
resume offers, once, unless its subscriber typed first; and an attach outlives its session's worker,
killed under it: its stream goes on with a repaint and what the session prints. What is sent to an
attach or a table is answered as `send` is: `done` once the program was given it, a worker that is
stopped holding up only sizes, and else in `send`'s words, as when a program ended before its
session took it all, which the attach is told before its end, and when the session was killed while
`serve` held the attach back, its client not reading. A program that reads nothing holds up only
what is typed to it past what its session keeps for it: of 64 inputs that wait none is answered, one
more is refused at once, and another session's are answered meanwhile, as is a detach, and all of it
reaches the program once it reads; past as many keys as may wait, sent as notifications, `serve`
reads no more input until then; and once its own input ended, it waits for such a program no longer
than a client's silence. A session on a host has its sizes and keys the same way, each answered with
its own answer in whatever order the host gives them. Sends made many at once while the workers of
their session are killed one after another are each answered `done`, and type once. A method `serve`
lacks, params it does not take and a line that is no JSON get JSON-RPC's errors, as ExactJSON's
JSON-RPC writes them; a request whose JSON is no canonical text, one with a space, keys out of
order, a raw line separator or an escape in uppercase, is read as any JSON text is and served, as is
one whose params have a member its method does not define; a request that is no JSON text gets
-32700, its data ExactJSON's message and the byte where reading stopped, and changes nothing, and
params with `1.0` for an integer get -32602, its data why, and change nothing; a batch gets one
array of its members' responses, in order, a subscription in a batch is refused, and a line performs
at most `maxAsks` requests; a request's id comes back as it gave it, null, or a decimal's value;
every line `serve` writes is canonical JSON; and `ls --porcelain` prints exactly the records
`sessions/list` returns, one canonical JSON line each, a flag a JSON boolean and a count a JSON
integer. A session `session/start` or a `session/attach` starts records the name the client gave as
its `started_by`, and one the command line starts `cli`; another client's attach and detach, and a
resume of the checkpoint a signal saved, keep it; the record names its daemon's wire level `wire`;
and a screen watch asked for again after `sessions/unsubscribe` answers with every row. A
connection holds one subscription to the sessions table at a time, never under a watch's id: while
one is open, another `sessions/subscribe` is answered `notDone` and changes nothing. A client
that reads slowly, while the session of the older of two screen watches prints without end, gets
the younger watch's update once it is due within the writer's next turns. While a line it read has
yet to be answered, `serve` writes `serve/pending` each time it wrote nothing for its interval,
never more often, and none once every line was answered, which a probe whose interval is short
shows, and `initialize` lists it among the notifications `serve` may send. Once its standard input
ends, `serve` ends its watches and writes the response of every line it read, an attach's that
waited on its stopped daemon among them, and the end of every watch, then exits 0, or 1 when its
output closed first. -/

namespace Linger.App.Suites.Serve

open Verify.Harness
open Os.Shell
open Linger.App.Serve hiding Json

/-- A `linger serve` child: its process, the handle of its standard input while the suite holds it
open, the lines it wrote so far, whether its output ended, and what its reader does before it reads
each line. -/
structure Peer where
  /-- The child, its standard input taken. -/
  child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }
  /-- Its standard input, until the suite closes it. -/
  input : IO.Ref (Option IO.FS.Handle)
  /-- The lines it wrote so far. -/
  lines : IO.Ref (Array String)
  /-- Whether its output ended, so that `lines` holds every line it wrote. -/
  ended : IO.Ref Bool
  /-- What its reader does before it reads each line: nothing, unless a check slows it down. -/
  pace : IO.Ref (IO Unit)

/-- The peer that `handle` writes to and whose lines `child` gives: the child itself, or the reader
of what it writes elsewhere; what it writes is read on a thread of its own, at the pace a check
sets. -/
def Peer.of (child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped })
    (handle : IO.FS.Handle) : IO Peer := do
  let input ← IO.mkRef (some handle)
  let lines ← IO.mkRef (#[] : Array String)
  let ended ← IO.mkRef false
  let pace ← IO.mkRef (pure () : IO Unit)
  let out := child.stdout
  discard <|
      IO.asTask
        (try
          let mut reading := true
          while reading do
            (← pace.get)
            let line ← out.getLine
            if line.isEmpty then
              reading := false
            else
              lines.modify (·.push (line.dropSuffix "\n").copy)
        finally
          ended.set true)
        Task.Priority.dedicated
  return { child, input, lines, ended, pace }

/-- Start `linger serve`, or the command `args` name, in the suite's namespace and its home with
the variables `extra` sets, reading what it writes on a thread of its own, at the pace a check
sets. -/
def Peer.start (e : Env) (args : Array String := #["serve"])
    (extra : Array (String × Option String) := #[]) : IO Peer := do
  let child0 ←
    spawnGuarded
        { cmd := e.bin, args, cwd := some e.home, env := e.procEnv ++ extra, stdin := .piped,
          stdout := .piped, stderr := .piped }
  let (handle, child) ← child0.takeStdin
  Peer.of child handle

/-- Write one line to the peer. -/
def Peer.say (p : Peer) (line : String) : IO Unit := do
  if let some handle← p.input.get then
    handle.putStr (line ++ "\n")
    handle.flush

/-- Write the lines `lines` to the peer, more than its pipe holds, on a thread of its own, since the
handle blocks while the peer reads nothing: the thread, which ends once the peer took the last of
them, or once the peer is gone. -/
def Peer.pour (p : Peer) (lines : List String) : IO (Task (Except IO.Error Unit)) :=
  IO.asTask (p.say ("\n".intercalate lines)) .dedicated

/-- A request, as JSON-RPC 2.0's object, in canonical text. -/
def request (id : Nat) (method : String) (params : Json) : String :=
  Json.render
    (.obj [("jsonrpc", .str "2.0"), ("id", .int id), ("method", .str method), ("params", params)])

/-- A notification, as JSON-RPC 2.0's object. -/
def notification (method : String) : String :=
  Json.render (.obj [("jsonrpc", .str "2.0"), ("method", .str method), ("params", .obj [])])

/-- The value at a path of members. -/
def at? : Json → List String → Option Json
  | value, [] => some value
  | value, key :: rest => (value.member? key).bind (at? · rest)

/-- A field's text: a string's, an integer's digits, and a boolean's `true` or `false`. -/
def fieldText : Json → Option String
  | .int n => some (toString n)
  | .str text => some text
  | .bool b => some (if b then "true" else "false")
  | _ => none

/-- The text of the integer, string or boolean at a path. -/
def textAt? (value : Json) (path : List String) : Option String := (at? value path).bind fieldText

/-- The message the peer wrote whose id is `id`, once it has written it, under the hang guard. -/
def Peer.answer (p : Peer) (id : Nat) : IO (Option Json) := do
  let found ← IO.mkRef (none : Option Json)
  discard <|
      await s!"serve's answer to request {id}" do
        for line in ← p.lines.get do
          if let .ok message := Json.parse line then
            if textAt? message ["id"] == some (toString id) then
              found.set (some message)
              return true
        return false
  found.get

/-- Close the peer's standard input and give its exit status, or none if it outlived `hangMs`. -/
def Peer.close (p : Peer) : IO (Option UInt32) := do
  p.input.set none
  waitOrKill p.child hangMs

/-- The answer of a result, by name and code. -/
def answerOf (message : Option Json) : Option (String × String) := do
  let message ← message
  let name ← textAt? message ["result", "answer"]
  let code ← textAt? message ["result", "code"]
  pure (name, code)

/-- The code of an error. -/
def errorOf (message : Option Json) : Option String := message.bind (textAt? · ["error", "code"])

/-- The names of a result's records. -/
def namesOf (message : Option Json) : List String :=
  match message.bind (at? · ["result", "records"]) with
  | some (.arr listed) => listed.filterMap (textAt? · ["name"])
  | _ => []

/-- The lines an update's `closed` says its request said. -/
def closedSaid (params : Json) : List String :=
  match at? params ["closed", "said"] with
  | some (.arr lines) =>
    lines.filterMap fun
      | .str line => some line
      | _ => none
  | _ => []

/-- The lines a result says its request said. -/
def resultSaid (message : Option Json) : List String :=
  match message.bind (at? · ["result", "said"]) with
  | some (.arr lines) => lines.filterMap fieldText
  | _ => []

/-- The params of a request for the session `name`, with `more` members. -/
def named (name : String) (more : List (String × Json) := []) : Json :=
  .obj (("name", .str name) :: more)

/-- The screen a capture's result shows, as text. -/
def screenOf (message : Option Json) : String :=
  match (message.bind (textAt? · ["result", "data"])).bind (Base64.decode ·.toList) with
  | some bytes => (String.fromUTF8? (ByteArray.mk bytes.toArray)).getD ""
  | none => ""

/-- The handshake, a request before it, a version mismatch and a request between `initialize`
and `initialized`, each refused and changing nothing. -/
private def handshake (e : Env) (p : Peer) : IO Unit := do
  p.say
      (request 1 "session/start"
        (.obj [("name", .str "early"), ("program", .str "/bin/sleep"), ("args", .arr [.str "30"])]))
  let early ← p.answer 1
  expect
      (errorOf early == some "-32002" &&
        early.bind (textAt? · ["error", "message"]) == some notInitialized.message &&
        (early.bind (at? · ["error", "data"])).isNone)
      s!"a request before initialize gets -32002, not initialized, with no data ({early.map Json.render})"
  p.say
      (request 2 "initialize"
        (.obj
          [("protocolVersion", .str "999"), ("clientInfo", .obj [("name", .str "serve-suite")]),
            ("capabilities", .obj [])]))
  let mismatch ← p.answer 2
  let speaks := mismatch.bind (textAt? · ["error", "data"])
  expect
      (errorOf mismatch == some "-32602" &&
        (mismatch.bind (at? · ["error"])).map Json.render ==
          some (ExactJSON.Value.render unsupported.value) &&
        speaks.any (·.endsWith (String.intercalate ", " versions)))
      s!"an initialize asking for a version serve does not speak gets -32602, its data the versions serve speaks ({speaks})"
  -- each on a connection of its own, so that one taken by mistake leaves the others as they were
  let refusedThenWelcomed (params : Json) : IO (Option Json × Bool) := do
    let q ← Peer.start e
    try
      q.say (request 1 "initialize" params)
      let refusal ← q.answer 1
      q.say
          (request 2 "initialize"
            (.obj
              [("protocolVersion", .str "1"), ("clientInfo", .obj [("name", .str "next")]),
                ("capabilities", .obj [])]))
      let welcomed := (← q.answer 2).bind (textAt? · ["result", "protocolVersion"]) == some "1"
      return (refusal, welcomed)
    finally
      discard <| q.close
  let (dirty, dirtyKept) ←
    refusedThenWelcomed
        (.obj
          [("protocolVersion", .str "1"), ("clientInfo", .obj [("name", .str "bad\x07name")]),
            ("capabilities", .obj [])])
  expect
      (errorOf dirty == some "-32602" &&
        dirty.bind (textAt? · ["error", "data"]) == some Linger.App.Serve.unclean &&
        dirtyKept)
      s!"an initialize whose client's name is not clean text gets -32602, its data why, and changes nothing ({errorOf dirty}, {dirtyKept})"
  let (nameless, namelessKept) ←
    refusedThenWelcomed (.obj [("protocolVersion", .str "1"), ("capabilities", .obj [])])
  expect (errorOf nameless == some "-32602" && namelessKept)
      s!"an initialize that gives no client's name gets -32602 and changes nothing ({errorOf nameless}, {namelessKept})"
  p.say
      (request 3 "initialize"
        (.obj
          [("protocolVersion", .str "1"), ("clientInfo", .obj [("name", .str "serve-suite")]),
            ("capabilities", .obj [])]))
  let welcome ← p.answer 3
  let methods :=
    match welcome.bind (at? · ["result", "capabilities", "methods"]) with
    | some (.arr items) => items.filterMap Json.text?
    | _ => []
  expect
      (welcome.bind (textAt? · ["result", "protocolVersion"]) == some "1" &&
        welcome.bind (textAt? · ["result", "serverInfo", "name"]) == some "linger" &&
        methods.contains "sessions/list" &&
        methods.contains "session/wait")
      s!"initialize answers the version asked for, the server linger and its methods ({methods})"
  let notes :=
    match welcome.bind (at? · ["result", "capabilities", "notifications"]) with
    | some (.arr items) => items.filterMap Json.text?
    | _ => []
  let welcomed := Welcome.of "1" Terminal.Mediation.versionNumber Linger.Session.Build.number
  expect (notes == welcomed.capabilities.notifications && notes.contains "serve/pending")
      s!"initialize lists the notifications serve may send, serve/pending, that it still works on a request, among them ({notes})"
  let server := welcome.bind (at? · ["result", "serverInfo"])
  let build :=
    match server.bind (at? · ["build"]) with
    | some (.int n) => some n
    | _ => none
  expect
      (build == some (Linger.Session.Build.number : Int) &&
        server.bind (textAt? · ["version"]) == some Terminal.Mediation.versionNumber &&
        server.bind (textAt? · ["name"]) == some "linger")
      s!"initialize's serverInfo names linger's version and this binary's build, a JSON integer, as --version does ({build})"
  p.say (request 4 "sessions/list" (.obj []))
  let between ← p.answer 4
  expect (errorOf between == some "-32002")
      s!"a request between initialize and initialized gets -32002 ({errorOf between})"
  let (rc, _, _) ← e.cli #["ls", "--porcelain", "early"]
  expect (rc == 127)
      s!"the requests refused before the handshake changed nothing: no session early (ls exit {rc})"

/-- Capture `name`'s screen through the peer until it shows `text`, requests numbered from
`first`; the last capture's result. -/
private def captureUntil (p : Peer) (name text : String) (first : Nat) : IO (Option Json) := do
  let next ← IO.mkRef first
  let last ← IO.mkRef (none : Option Json)
  discard <|
      await s!"a capture of {name} to show {text}" do
        let id ← next.modifyGet fun id => (id, id + 1)
        p.say (request id "session/capture" (named name))
        let captured ← p.answer id
        last.set captured
        return (screenOf captured).contains text
  last.get

/-- The `sessions/changed` notifications the peer wrote so far. -/
def Peer.changes (p : Peer) : IO (List Json) := do
  return (← p.lines.get).toList.filterMap fun line =>
      (Json.parse line).toOption.filter fun message =>
        textAt? message ["method"] == some "sessions/changed"

/-- The names of the records a notification carries. -/
def recordsOf (message : Json) : List String :=
  match at? message ["params", "records"] with
  | some (.arr listed) => listed.filterMap (textAt? · ["name"])
  | _ => []

/-- The records of a notification whose field `key` reads `value`, by name. -/
def recordsWith (message : Json) (key value : String) : List String :=
  match at? message ["params", "records"] with
  | some (.arr listed) =>
    listed.filterMap fun record =>
      if textAt? record [key] == some value then textAt? record ["name"] else none
  | _ => []

/-- The sessions table: a subscription's result lists the sessions; starting one sends a
`sessions/changed` that names the subscription and carries its record; once its program has
printed and gone quiet, the session sends none for three listings, though its record's `idle`
ticks each second and its `lastout` may read a second apart, three listings that another
session's titles mark, each set once the subscription told the last, so that each comes in a
listing of its own however long a loaded host takes over each; and once `sessions/unsubscribe`
closes the subscription, a session's ending sends none. -/
private def table (p : Peer) : IO Unit := do
  p.say (notification "initialized")
  p.say (request 20 "sessions/subscribe" (.obj []))
  let opened ← p.answer 20
  expect (answerOf opened == some ("done", "0") && !(namesOf opened).contains "watched")
      s!"sessions/subscribe answers done with the sessions' records ({answerOf opened})"
  -- the program prints once, then waits for a line that never comes, so from then on only its
  -- record's `idle` changes, each second
  p.say
      (request 21 "session/start"
        (.obj
          [("name", .str "watched"), ("program", .str "/bin/sh"),
            ("args", .arr [.str "-c", .str "printf 'watched-ready'; read line"])]))
  let started ← p.answer 21
  let told ←
    await "a sessions/changed to carry the record of watched" do
        return (← p.changes).any fun message =>
            match at? message ["params", "records"] with
            | some (.arr listed) =>
              listed.any fun record =>
                textAt? record ["name"] == some "watched" && (at? record ["idle"]).isSome
            | _ => false
  let allNamed :=
    (← p.changes).all fun message => textAt? message ["params", "subscription"] == some "20"
  expect (answerOf started == some ("done", "0") && told && allNamed)
      s!"a started session's record comes in a sessions/changed that names subscription 20 ({answerOf started}, {told}, {allNamed})"
  -- the ticker sets its title to each line it reads, which its record carries
  p.say
      (request 24 "session/start"
        (.obj
          [("name", .str "ticker"), ("program", .str "/bin/sh"),
            ("args",
              .arr [.str "-c", .str "while read t; do printf '\\033]2;%s\\007' \"$t\"; done"])]))
  let ticking ← p.answer 24
  let tickerTold ←
    await "a sessions/changed to carry the record of ticker" do
        return (← p.changes).any fun message => (recordsOf message).contains "ticker"
  let before := (← p.changes).length
  -- the record of watched has its output, and only `idle` and `lastout`, which an update does not
  -- read, read the clock, so a change would be an idle tick's: the window ends once three
  -- listings since it began told the ticker's titles, each set once the last was told
  let mut marked := answerOf ticking == some ("done", "0") && tickerTold
  let began ← Os.Shell.monotonicMs
  for (id, title) in [(25, "tick-1"), (26, "tick-2"), (27, "tick-3")] do
    p.say
        (request id "session/send"
          (named "ticker" [("data", .str (Base64.encode s!"{title}\r".toUTF8.toList))]))
    let sent ← p.answer id
    let shown ←
      await s!"a sessions/changed to carry the ticker's title {title}" do
          return ((← p.changes).drop before).any fun message =>
              (recordsWith message "title" title).contains "ticker"
    marked := marked && answerOf sent == some ("done", "0") && shown
  let listingsMs := (← Os.Shell.monotonicMs) - began
  let since := (← p.changes).drop before
  let restless := since.filter fun message => (recordsOf message).contains "watched"
  -- the ticker goes before the checks that follow list the sessions
  p.say (request 28 "session/kill" (named "ticker"))
  let stopped ← p.answer 28
  let gone ←
    await "a sessions/changed to remove ticker" do
        return (← p.changes).any fun message =>
            match at? message ["params", "removed"] with
            | some (.arr keys) => keys.any (fieldText · == some "ticker")
            | _ => false
  expect (marked && restless.isEmpty && answerOf stopped == some ("done", "0") && gone)
      s!"a quiet session sends no sessions/changed over three listings, which another session's titles mark, though its idle ticks ({marked}, {restless.length} of {since.length}, {gone})"
  p.say (request 22 "sessions/unsubscribe" (.obj [("subscription", .int 20)]))
  let closed ← p.answer 22
  let after := (← p.changes).length
  p.say (request 23 "session/kill" (named "watched"))
  let killed ← p.answer 23
  -- kept as a window: a closed subscription makes no listing, so nothing it does marks the one a
  -- subscription still open would make and tell the ending in; the window lasts as long as the
  -- three listings that marked the last took, at least three and a half sampler periods, so a
  -- host that slows the listings lengthens it, and load can only make it miss one
  let heard ←
    waitFor (max 3500 listingsMs) do
        return (← p.changes).length != after
  expect (answerOf closed == some ("done", "0") && answerOf killed == some ("done", "0") && !heard)
      s!"once sessions/unsubscribe closes it, a session's ending sends no sessions/changed ({answerOf closed}, {answerOf killed}, {heard})"

/-- A `session/kill` waits, as `kill` does, for a program that takes its time to end
(`kill_waits_for_program`), while serve answers what comes after it: a program that notes the
hang-up and runs on keeps the first unanswered until a second ends it by force, and both are then
answered `done`. -/
private def stubbornKills (e : Env) (p : Peer) : IO Unit := do
  let heard := s!"{e.dir}/stubborn.heard"
  let runs := s!"{e.dir}/stubborn.runs"
  let program :=
    s!"trap ': > {heard}' HUP; : > {runs}; printf 'stubborn-ready\\n'; {whileExists runs}"
  p.say
      (request 3930 "session/start"
        (.obj
          [("name", .str "stubborn"), ("program", .str "/bin/sh"),
            ("args", .arr [.str "-c", .str program])]))
  let started ← p.answer 3930
  let ready ← e.awaitCapture "stubborn" "stubborn-ready"
  p.say (request 3931 "session/kill" (named "stubborn"))
  let asked ← awaitPath heard
  p.say (request 3932 "session/capture" (named "stubborn"))
  let shown ← p.answer 3932
  let early :=
    (← p.lines.get).any fun line =>
      match Json.parse line with
      | .ok message => textAt? message ["id"] == some "3931"
      | .error _ => false
  p.say (request 3933 "session/kill" (named "stubborn"))
  let first ← p.answer 3931
  let second ← p.answer 3933
  let (rc, _, _) ← e.cli #["wait", "stubborn"]
  expect
      (answerOf started == some ("done", "0") && ready && asked && !early &&
        (screenOf shown).contains "stubborn-ready" &&
        answerOf first == some ("done", "0") &&
        answerOf second == some ("done", "0") &&
        rc == 137)
      s!"session/kill waits for a program that runs on once hung up, serve answering what comes \
        after it, and a second ends it by force, both answered done ({answerOf started}, early \
        {early}, {answerOf first}, {answerOf second}, wait exit {rc})"

/-- The operations, each as a request, and the errors. -/
private def operations (e : Env) (p : Peer) : IO Unit := do
  p.say (request 5 "sessions/list" (.obj []))
  let listed ← p.answer 5
  expect (answerOf listed == some ("done", "0") && !(namesOf listed).contains "early")
      s!"sessions/list answers done, code 0, with no session early ({answerOf listed})"
  let program := "printf 'serve-ready\\n'; read line; printf 'got %s\\n' \"$line\"; exit 3"
  p.say
      (request 6 "session/start"
        (.obj
          [("name", .str "echo"), ("program", .str "/bin/sh"),
            ("args", .arr [.str "-c", .str program])]))
  let started ← p.answer 6
  let ready ← captureUntil p "echo" "serve-ready" 100
  expect (answerOf started == some ("done", "0") && (screenOf ready).contains "serve-ready")
      s!"session/start runs the program, and session/capture's base64 data shows its screen ({answerOf started})"
  p.say
      (request 7 "session/send"
        (named "echo" [("data", .str (Base64.encode "hello\r".toUTF8.toList))]))
  let sent ← p.answer 7
  let got ← captureUntil p "echo" "got hello" 200
  expect (answerOf sent == some ("done", "0") && (screenOf got).contains "got hello")
      s!"session/send delivers its base64 data as the program's input ({answerOf sent})"
  p.say (request 8 "session/wait" (named "echo"))
  let waited ← p.answer 8
  expect
      (answerOf waited == some ("program", "3") &&
        waited.bind (textAt? · ["result", "ending", "exit"]) == some "3")
      s!"session/wait answers the program's ending, program 3, as wait exits ({answerOf waited})"
  p.say
      (request 9 "session/start"
        (.obj
          [("name", .str "doomed"), ("program", .str "/bin/sleep"), ("args", .arr [.str "300"])]))
  let doomed ← p.answer 9
  p.say (request 10 "session/kill" (named "doomed"))
  let killed ← p.answer 10
  let (rc, _, _) ← e.cli #["wait", "doomed"]
  expect
      (answerOf doomed == some ("done", "0") && answerOf killed == some ("done", "0") && rc == 129)
      s!"session/kill ends the session, which wait then answers was killed ({answerOf killed}, wait exit {rc})"
  p.say (request 11 "session/teleport" (named "echo"))
  let unknown ← p.answer 11
  expect (errorOf unknown == some "-32601")
      s!"a method serve does not answer gets -32601 ({errorOf unknown})"
  p.say (request 12 "session/kill" (.obj []))
  let invalid ← p.answer 12
  expect (errorOf invalid == some "-32602")
      s!"params a method does not take get -32602 ({errorOf invalid})"
  p.say "{\"jsonrpc\": \"2.0\", \"id\": 13, \"method\": "
  let unparsed ← IO.mkRef (none : Option Json)
  discard <|
      await "serve's -32700 error for a line cut short" do
        for line in ← p.lines.get do
          if let .ok message := Json.parse line then
            if errorOf (some message) == some "-32700" then
              unparsed.set (some message)
              return true
        return false
  expect ((← unparsed.get).bind (at? · ["id"]) matches some .null)
      "a line that is no JSON gets -32700, with no id"

/-- `sessions/list`'s answer to request `id`, and the status and text of `ls --porcelain`, both
taken again, the list then asked with `retry` and the ids after it, until neither holds a live
session whose daemon did not answer (`readThrough`, `recordsLate`): each listing has a deadline of
its own, which a loaded host can make a daemon miss in one and not the other. -/
private def listings (e : Env) (p : Peer) (id retry : Nat) : IO (Option Json × UInt32 × String) :=
  do
  let tries ← IO.mkRef 0
  let servedLate (listed : Option Json) : Bool :=
    match listed.bind (at? · ["result", "records"]) with
    | some (.arr items) =>
      items.any fun record =>
        textAt? record ["state"] == some "live" &&
          textAt? record ["status"] == some (Linger.Display.Status.name .unknown)
    | _ => false
  let (got, _) ←
    readThrough []
        (do
          let tried ← tries.modifyGet fun k => (k, k + 1)
          let ask := if tried == 0 then id else retry + tried
          p.say (request ask "sessions/list" (.obj []))
          let listed ← p.answer ask
          let (rc, printed, _) ← e.cli #["ls", "--porcelain"]
          return (listed, rc, printed))
        fun (listed, _, printed) => servedLate listed || recordsLate [] printed
  return got

/-- The chooser and a client read the same list: the records `sessions/list` sends are, under each
name and in order, what the chooser reads from `ls --porcelain`, as it reads the listing it runs,
read without `idle` and `lastout`, which a second listing may read a second later, and `lastsave`
and `savelate`, which a save that lands or runs late between the two listings changes, as the first
save of the session the check starts lands at once. -/
private def sameList (e : Env) (p : Peer) : IO Unit := do
  p.say
      (request 29 "session/start"
        (.obj
          [("name", .str "steady"), ("program", .str "/bin/sleep"), ("args", .arr [.str "300"])]))
  let _ ← p.answer 29
  let (listed, rc, printed) ← listings e p 30 4000
  let served : List (List (String × String)) :=
    match listed.bind (at? · ["result", "records"]) with
    | some (.arr items) =>
      items.filterMap fun record =>
        match record with
        | .obj members => members.mapM fun (key, value) => (fieldText value).map ((key, ·))
        | _ => none
    | _ => []
  let unticked (record : List (String × String)) :=
    record.filter fun field => !["idle", "lastout", "lastsave", "savelate"].contains field.1
  let name (record : List (String × String)) := (record.lookup "name").getD ""
  let read := Linger.Selector.Picker.parseSnapshot printed
  let same :=
    match read with
    | .ok snapshot =>
      rc == 0 && !served.isEmpty && snapshot.candidates == served.map name &&
        served.all fun record =>
          unticked (Linger.Selector.Picker.rowOf snapshot (name record)) == unticked record
    | .error _ => false
  expect same
      s!"the chooser reads from ls --porcelain, under each name and in order, the records sessions/list sends ({served.map name})"

/-- The `-32700` error the peer wrote since it had written `before` lines, under the hang guard. -/
def Peer.unparsed (p : Peer) (before : Nat) : IO (Option Json) := do
  let found ← IO.mkRef (none : Option Json)
  discard <|
      await s!"a -32700 error after serve's line {before}" do
        for line in (← p.lines.get).toList.drop before do
          if let .ok message := Json.parse line then
            if errorOf (some message) == some "-32700" then
              found.set (some message)
              return true
        return false
  found.get

/-- The first message the peer wrote after its first `before` lines that `pick` picks, read as
ExactJSON reads canonical text, under the hang guard: a suite's JSON reads a decimal as `null`. -/
def Peer.written (p : Peer) (before : Nat) (pick : ExactJSON.Value → Bool) :
    IO (Option ExactJSON.Value) := do
  let found ← IO.mkRef (none : Option ExactJSON.Value)
  discard <|
      await s!"the message serve writes after its line {before}" do
        for line in (← p.lines.get).toList.drop before do
          if let .ok message := readCanonical line.toUTF8 then
            if pick message then
              found.set (some message)
              return true
        return false
  found.get

/-- Requests whose JSON is no canonical text, each a request that starts a session: one with a
space after a member's colon, one whose keys are out of order, one with a line separator as itself
and one with an escape spelled in uppercase, each read as any JSON text is, answered with its id,
and starting its session; a request that is no JSON text, cut short, answered -32700, with no id,
its `data` ExactJSON's message and the byte where reading stopped, and changing nothing: no session
starts; a request whose params have `1.0` where an integer belongs, answered -32602, with its id,
its `data` why `Method`'s codec does not read them, changing nothing either: no session is resized;
and one whose params have a member its method does not define, read as its method's params, as
`Method`'s codec reads them, answered with its id, and starting its session. -/
private def refusals (e : Env) (p : Peer) : IO Unit := do
  p.say
      (request 35 "session/start"
        (.obj
          [("name", .str "fixed"), ("program", .str "/bin/sleep"), ("args", .arr [.str "300"])]))
  let started ← p.answer 35
  let cols ← e.info "fixed" "cols"
  let served (id : Nat) (name line : String) : IO (Option (String × String) × Option String) := do
    p.say line
    let answer ← p.answer id
    return (answerOf answer, ← e.info name "state")
  let (spaced, spacedState) ←
    served 46 "spaced"
        "{\"id\":46,\"jsonrpc\": \"2.0\",\"method\":\"session/start\",\"params\":{\"args\":[\"300\"],\"name\":\"spaced\",\"program\":\"/bin/sleep\"}}"
  expect
      (answerOf started == some ("done", "0") && spaced == some ("done", "0") &&
        spacedState == some "live")
      s!"a request with a space outside its strings is read as any JSON text is, answered with its id, and starts its session ({spaced}, {spacedState})"
  let (unsorted, unsortedState) ←
    served 47 "unsorted"
        "{\"jsonrpc\":\"2.0\",\"id\":47,\"method\":\"session/start\",\"params\":{\"program\":\"/bin/sleep\",\"name\":\"unsorted\",\"args\":[\"300\"]}}"
  expect (unsorted == some ("done", "0") && unsortedState == some "live")
      s!"a request whose keys are out of order is read as any JSON text is, answered with its id, and starts its session ({unsorted}, {unsortedState})"
  let (separated, separatedState) ←
    served 48 "separated"
        "{\"id\":48,\"jsonrpc\":\"2.0\",\"method\":\"session/start\",\"params\":{\"args\":[\"-c\",\"sleep 300\",\"a\u2028b\"],\"name\":\"separated\",\"program\":\"/bin/sh\"}}"
  expect (separated == some ("done", "0") && separatedState == some "live")
      s!"a request with a line separator as itself is read as any JSON text is, answered with its id, and starts its session ({separated}, {separatedState})"
  let (uppercase, uppercaseState) ←
    served 49 "uppercase"
        "{\"id\":49,\"jsonrpc\":\"2.0\",\"method\":\"session/start\",\"params\":{\"args\":[\"-c\",\"sleep 300\",\"\\u007F\"],\"name\":\"uppercase\",\"program\":\"/bin/sh\"}}"
  expect (uppercase == some ("done", "0") && uppercaseState == some "live")
      s!"a request with an escape in uppercase is read as any JSON text is, answered with its id, and starts its session ({uppercase}, {uppercaseState})"
  let cut :=
    "{\"id\":45,\"jsonrpc\":\"2.0\",\"method\":\"session/start\",\"params\":{\"args\":[\"300\"],\"name\":\"unread\",\"program\":\"/bin/sleep\"}"
  let before := (← p.lines.get).size
  p.say cut
  let unread ← p.unparsed before
  let unreadWhy := unread.bind (textAt? · ["error", "data", "message"])
  let unreadAt := unread.bind (textAt? · ["error", "data", "offset"])
  let (rc, _, _) ← e.cli #["ls", "--porcelain", "unread"]
  expect
      (unread.bind (at? · ["id"]) matches some .null &&
        unread.bind (textAt? · ["error", "message"]) == some "Parse error" &&
        unreadWhy == some "the text ends early" &&
        unreadAt == some (toString cut.utf8ByteSize) &&
        rc == 127)
      s!"a request that is no JSON text, cut short, gets -32700 with no id, its data ExactJSON's message and the byte where reading stopped, and starts nothing ({unreadWhy}, {unreadAt}, ls exit {rc})"
  let sized := "{\"cols\":1.0,\"name\":\"fixed\",\"rows\":1}"
  p.say s!"\{\"id\":38,\"jsonrpc\":\"2.0\",\"method\":\"session/resize\",\"params\":{sized}}"
  let fractional ← p.answer 38
  let after ← e.info "fixed" "cols"
  -- why `Method`'s codec does not read the params, as `serve` reads them
  let unread :=
    match (ExactJSON.Value.reader Linger.Display.Listing.depth).run sized.toUTF8 with
    | .ok params =>
      match Method.reader.fromValue? (.tableOf [("session/resize", params)]) with
      | .error why => some why
      | .ok _ => none
    | .error _ => none
  let why := fractional.bind (textAt? · ["error", "data"])
  expect
      (errorOf fractional == some "-32602" && unread.isSome && why == unread && cols.isSome &&
        after == cols)
      s!"a request with 1.0 for an integer gets -32602, its data why the method's codec does not read it, and resizes nothing ({why}, cols {cols} then {after})"
  let (extra, extraState) ←
    served 50 "extra"
        "{\"id\":50,\"jsonrpc\":\"2.0\",\"method\":\"session/start\",\"params\":{\"args\":[\"300\"],\"name\":\"extra\",\"program\":\"/bin/sleep\",\"x\":1}}"
  expect (extra == some ("done", "0") && extraState == some "live")
      s!"a request with a member its method does not define is read as its method's params, answered with its id, and starts its session ({extra}, {extraState})"
  for name in ["fixed", "spaced", "unsorted", "separated", "uppercase", "extra"] do
    let _ ← e.cli #["kill", name]

/-- A line that is a batch, JSON-RPC's array of calls: answered with one array of its members'
responses, in order, a member that is no request object an invalid request with no id, and none for
a notification; a subscription in a batch refused with -32600, since each subscription is a message
of its own; and a batch of more requests than a line performs, `maxAsks`, each answered but the
last, which is refused with -32600, saying so. -/
private def batches (p : Peer) : IO Unit := do
  let arrayAfter (before : Nat) : IO (Option Json) := do
    return (← p.written before (· matches .array _)).map Json.ofValue
  let before := (← p.lines.get).size
  p.say
      ("[" ++ request 51 "sessions/list" (.obj []) ++ "," ++
        request 52 "session/teleport" (.obj []) ++
        ",7," ++
        notification "session/teleport" ++
        "]")
  let answered ← arrayAfter before
  let inOrder :=
    match answered with
    | some (.arr [listed, unknown, invalid]) =>
      textAt? listed ["id"] == some "51" && answerOf (some listed) == some ("done", "0") &&
        textAt? unknown ["id"] == some "52" &&
        errorOf (some unknown) == some "-32601" &&
        (at? invalid ["id"] matches some .null) &&
        errorOf (some invalid) == some "-32600"
    | _ => false
  expect inOrder
      s!"a batch is answered with one array of its members' responses, in order, a value that is no request an invalid request, and nothing for its notification ({answered.map Json.render})"
  let before := (← p.lines.get).size
  p.say ("[" ++ request 53 "sessions/subscribe" (.obj []) ++ "]")
  let refused ← arrayAfter before
  let single :=
    match refused with
    | some (.arr [only]) =>
      textAt? only ["id"] == some "53" && errorOf (some only) == some "-32600" &&
        textAt? only ["error", "data"] == some alone
    | _ => false
  expect single
      s!"a subscription in a batch is refused with -32600, each subscription a message of its own ({refused.map Json.render})"
  let before := (← p.lines.get).size
  let asks :=
    (List.range (maxAsks + 1)).map fun n =>
      request (100 + n) "sessions/list" (.obj [("names", .arr [.str "absent"])])
  p.say ("[" ++ ",".intercalate asks ++ "]")
  let capped ← arrayAfter before
  let held :=
    match capped with
    | some (.arr responses) =>
      responses.length == maxAsks + 1 &&
        (responses.take maxAsks).all (fun response => (answerOf (some response)).isSome) &&
        (match responses.getLast? with
        | some last =>
          textAt? last ["id"] == some (toString (100 + maxAsks)) &&
            errorOf (some last) == some "-32600" &&
            textAt? last ["error", "data"] == some tooMany
        | none => false)
    | _ => false
  let counted :=
    match capped with
    | some (.arr responses) => responses.length
    | _ => 0
  expect held
      s!"a line performs at most {maxAsks} requests: of a batch of {maxAsks + 1}, each is answered but the last, which is refused with -32600, saying so ({counted} responses)"

/-- A request's id comes back as the request gave it: `null`, and a decimal as the value it holds,
as ExactJSON writes that value. -/
private def ids (p : Peer) : IO Unit := do
  let before := (← p.lines.get).size
  p.say "{\"id\":null,\"jsonrpc\":\"2.0\",\"method\":\"sessions/list\",\"params\":{}}"
  let nulled ←
    p.written before fun message =>
        (member? "id" message matches some .null) && (member? "result" message).isSome
  expect (answerOf (nulled.map Json.ofValue) == some ("done", "0"))
      s!"a request whose id is null is answered with id null ({nulled.map ExactJSON.Value.render})"
  let before := (← p.lines.get).size
  p.say "{\"id\":2.50,\"jsonrpc\":\"2.0\",\"method\":\"sessions/list\",\"params\":{}}"
  let decimal ←
    p.written before fun message => (member? "id" message).map ExactJSON.Value.render == some "2.5"
  expect (answerOf (decimal.map Json.ofValue) == some ("done", "0"))
      s!"a request whose id is a decimal is answered with that id, its value as ExactJSON writes it: 2.50 as 2.5 ({decimal.map ExactJSON.Value.render})"

/-- `ls --porcelain` prints exactly the records `sessions/list` returns: a line for each, in order,
each the record's canonical JSON text, read without `idle` and `lastout`, which a second listing may
read a second later, and `lastsave` and `savelate`, which a save that lands or runs late between the
two listings changes. -/
private def porcelainLines (e : Env) (p : Peer) : IO Unit := do
  let (listed, rc, printed) ← listings e p 39 4100
  let lines := (printed.splitOn "\n").filter (!·.isEmpty)
  let served : List Json :=
    match listed.bind (at? · ["result", "records"]) with
    | some (.arr items) => items
    | _ => []
  let unticked (record : Json) : String :=
    match record with
    | .obj members =>
      Json.render
        (.obj (members.filter fun m => !["idle", "lastout", "lastsave", "savelate"].contains m.1))
    | other => Json.render other
  let exact :=
    rc == 0 && printed.endsWith "\n" && !served.isEmpty && lines.length == served.length &&
      (lines.zip served).all fun (line, record) =>
        match Json.parse line with
        | .ok got => Json.render got == line && unticked got == unticked record
        | .error _ => false
  expect exact
      s!"ls --porcelain prints a canonical JSON line for each record sessions/list returns, in order, the same object ({lines.length} lines, {served.length} records)"
  -- a flag is a JSON boolean and a count a JSON integer, in every line, and a live session's record
  -- holds both
  let kinded (members : List (String × Json)) :=
    members.all fun (key, value) =>
      if Linger.Display.Listing.flagKeys.contains key then value matches .bool _
      else
        if Linger.Display.Listing.countKeys.contains key then value matches .int _
        else value matches .str _
  let records :=
    lines.filterMap fun line =>
      match Json.parse line with
      | .ok (.obj members) => some members
      | _ => none
  let typed :=
    records.length == lines.length && records.all kinded &&
      records.any fun members =>
        (members.lookup "pid" matches some (.int _)) &&
          (members.lookup "running" matches some (.bool _))
  expect typed
      s!"ls --porcelain writes a flag as a JSON boolean and a count as a JSON integer ({lines.take 1})"

/-- The notifications of `method` the peer wrote so far. -/
def Peer.notes (p : Peer) (method : String) : IO (List Json) := do
  return (← p.lines.get).toList.filterMap fun line =>
      (Json.parse line).toOption.filter fun message => textAt? message ["method"] == some method

/-- A screen as a client with no terminal keeps one: each line's row object under its number, the
cursor, and how many updates it applied, of which how many carried a line it held already. -/
structure Grid where
  /-- Each line's row object, under its number. -/
  rows : List (Nat × Json) := []
  /-- The cursor object. -/
  cursor : Json := .null
  /-- How many updates it applied. -/
  applied : Nat := 0
  /-- How many lines the updates carried that it held already, as they were. -/
  unchanged : Nat := 0

/-- The line number of a row object. -/
def lineOf (row : Json) : Option Nat := (textAt? row ["line"]).bind String.toNat?

/-- A grid with the rows of `rows` set under their numbers, counting each it held already. -/
def Grid.set (g : Grid) (rows : List Json) : Grid :=
  rows.foldl
    (fun g row =>
      match lineOf row with
      | some y =>
        { g with
          rows := (g.rows.filter (·.1 != y)) ++ [(y, row)]
          unchanged :=
            g.unchanged +
              if (g.rows.lookup y).map Json.render == some (Json.render row) then 1 else 0 }
      | none => g)
    g

/-- A grid after a `session/screen/changed`: its rows set, the lines it removes gone and its
cursor, when it carries one. -/
def Grid.apply (g : Grid) (note : Json) : Grid :=
  let rows :=
    match at? note ["params", "rows"] with
    | some (.arr rows) => rows
    | _ => []
  let gone :=
    match at? note ["params", "removed"] with
    | some (.arr items) => items.filterMap fun item => (textAt? item []).bind String.toNat?
    | _ => []
  let g := g.set rows
  { g with
    rows := g.rows.filter fun (y, _) => !gone.contains y
    cursor := (at? note ["params", "cursor"]).getD g.cursor
    applied := g.applied + 1 }

/-- A grid's lines as `capture` prints a screen: each line's text, top first, each with a line
feed. -/
def Grid.text (g : Grid) : String :=
  let ordered := (g.rows.map (·.1)).mergeSort (· ≤ ·)
  String.join (ordered.map fun y => (((g.rows.lookup y).bind (textAt? · ["text"])).getD "") ++ "\n")

/-- The cursor `info` reports for the session `name`, through `sessions/list`, request `id`. -/
private def infoCursor (p : Peer) (name : String) (id : Nat) : IO (Option (String × String)) := do
  p.say (request id "sessions/list" (.obj [("names", .arr [.str name])]))
  let listed ← p.answer id
  match listed.bind (at? · ["result", "records"]) with
  | some (.arr (record :: _)) =>
    return do
      let x ← textAt? record ["cursorx"]
      let y ← textAt? record ["cursory"]
      pure (x, y)
  | _ =>
    return none

/-- The screen's table: a client that keeps the screen as rows, with no terminal of its own, holds
after each step of the session's program the screen `capture` prints and the cursor `info`
reports; every update carries only lines that changed, a line printed in red carries a span of
foreground colour 1, and the last update closes the watch with how the session ended. -/
private def screenTable (p : Peer) : IO Unit := do
  let program :=
    "printf 'one\\ntwo\\n'; read a; printf '\\033[1;4H!\\033[2;5Hmid'; read b; " ++
      "printf '\\033[31mred\\033[0m\\n'; read c; exit 3"
  p.say
      (request 40 "session/start"
        (.obj
          [("name", .str "rows"), ("program", .str "/bin/sh"),
            ("args", .arr [.str "-c", .str program])]))
  let _ ← p.answer 40
  let _ ← captureUntil p "rows" "two" 30000
  p.say (request 41 "session/screen" (named "rows"))
  let opened ← p.answer 41
  let first :=
    match opened.bind (at? · ["result", "rows"]) with
    | some (.arr rows) => rows
    | _ => []
  let grid ←
    IO.mkRef
        (({ cursor := (opened.bind (at? · ["result", "cursor"])).getD .null } : Grid).set first)
  let seen ← IO.mkRef 0
  let next ← IO.mkRef 10000
  -- apply the updates that came since the last look, then compare the grid with a capture and
  -- the cursor with `info`, until they agree
  let agrees : IO Bool := do
    let notes ← p.notes "session/screen/changed"
    for note in notes.drop (← seen.get) do
      grid.modify (·.apply note)
    seen.set notes.length
    let id ← next.modifyGet fun id => (id, id + 2)
    p.say (request id "session/capture" (named "rows"))
    let captured ← p.answer id
    let cursor ← infoCursor p "rows" (id + 1)
    let g ← grid.get
    return screenOf captured == g.text && cursor.isSome &&
        cursor ==
          (do
            let x ← textAt? g.cursor ["x"]
            let y ← textAt? g.cursor ["y"]
            pure (x, y))
  let held ← await "the screen watch of rows to agree with its capture and cursor" agrees
  expect (answerOf opened == some ("done", "0") && held)
      s!"session/screen answers with the screen, the grid capture prints and the cursor info reports ({answerOf opened}, {(← grid.get).text.length})"
  let enter := Base64.encode "\r".toUTF8.toList
  p.say (request 42 "session/send" (named "rows" [("data", .str enter)]))
  let _ ← p.answer 42
  let moved ←
    await "the screen watch of rows to show one! and two mid as its capture does" do
        let lines := (← grid.get).text.splitOn "\n"
        return (← agrees) && lines.take 2 == ["one!", "two mid"]
  expect moved
      s!"after the program rewrites two rows at once, moving the cursor, the grid is what capture prints and its cursor info's ({(← grid.get).text.take 40})"
  p.say (request 43 "session/send" (named "rows" [("data", .str enter)]))
  let _ ← p.answer 43
  let red ←
    await "the screen watch of rows to show red in red as its capture does" do
        let agreed ← agrees
        let g ← grid.get
        return agreed &&
            g.rows.any fun (_, row) =>
              textAt? row ["text"] == some "red" &&
                (match at? row ["spans"] with
                | some (.arr [.arr [length, pen]]) =>
                  textAt? length [] == some "3" && textAt? pen ["fg"] == some "1"
                | _ => false)
  expect red
      s!"a line printed in red is what capture prints, its one span three characters of foreground colour 1 ({(← grid.get).rows.length} lines)"
  let g ← grid.get
  expect (g.applied ≥ 2 && g.unchanged == 0)
      s!"every update carried only lines that changed ({g.applied} updates, {g.unchanged} unchanged lines)"
  p.say (request 44 "session/send" (named "rows" [("data", .str enter)]))
  let _ ← p.answer 44
  let closed ←
    await "the screen watch 41 to close with program 3" do
        return (← p.notes "session/screen/changed").any fun note =>
            textAt? note ["params", "subscription"] == some "41" &&
              textAt? note ["params", "closed", "answer"] == some "program" &&
              textAt? note ["params", "closed", "code"] == some "3"
  expect closed "the watch's last update closes it with how the session ended, program 3"

/-- The history's log: the lines a client of `session/history` receives, with the count of those
it dropped, are exactly the lines that scrolled off the screen, as `capture --history` prints
them before the screen. -/
private def historyLog (p : Peer) : IO Unit := do
  let program :=
    "read a; i=1; while [ $i -le 40 ]; do printf 'scrolled %d\\n' $i; i=$((i+1)); done; read b"
  p.say
      (request 60 "session/start"
        (.obj
          [("name", .str "scroll"), ("program", .str "/bin/sh"),
            ("args", .arr [.str "-c", .str program])]))
  let _ ← p.answer 60
  p.say (request 61 "session/history" (named "scroll"))
  let opened ← p.answer 61
  p.say
      (request 62 "session/send"
        (named "scroll" [("data", .str (Base64.encode "\r".toUTF8.toList))]))
  let _ ← p.answer 62
  let got ← IO.mkRef (([] : List String), 0)
  let wanted ← IO.mkRef ([] : List String)
  let next ← IO.mkRef 20000
  let found ←
    await "the history watch of scroll to carry what capture --history prints" do
        let notes ← p.notes "session/history/changed"
        let lines :=
          notes.flatMap fun note =>
            match at? note ["params", "lines"] with
            | some (.arr lines) => lines.filterMap (textAt? · ["text"])
            | _ => []
        let dropped :=
          notes.foldl
            (fun n note => n + ((textAt? note ["params", "dropped"]).bind String.toNat?).getD 0) 0
        got.set (lines, dropped)
        let id ← next.modifyGet fun id => (id, id + 1)
        p.say (request id "session/capture" (named "scroll" [("history", .bool true)]))
        let captured := (screenOf (← p.answer id)).splitOn "\n"
        -- the history is what `capture --history` prints before the screen's 24 rows
        let history := captured.take (captured.length - 25)
        wanted.set history
        return history.any (· == "scrolled 17") && lines == history && dropped == 0
  let (lines, dropped) ← got.get
  expect (answerOf opened == some ("done", "0") && found)
      s!"session/history's lines and drops are the lines that scrolled off, as capture --history prints them ({lines.length} lines, {dropped} dropped, {(← wanted.get).length} wanted)"
  -- a burst far past what the log keeps between two looks: its lines and its counted gaps, in
  -- order, are each line that scrolled off, every line kept in its own place
  let count := 20000
  p.say
      (request 70 "session/start"
        (.obj
          [("name", .str "burst"), ("program", .str "/bin/sh"),
            ("args", .arr [.str "-c", .str s!"read a; seq 1 {count}; read b"])]))
  let _ ← p.answer 70
  p.say (request 71 "session/history" (named "burst"))
  let _ ← p.answer 71
  p.say
      (request 72 "session/send"
        (named "burst" [("data", .str (Base64.encode "\r".toUTF8.toList))]))
  let _ ← p.answer 72
  -- the echo's empty line, then each number but the last 23, which the 24-row screen still shows
  let expected := "" :: (List.range (count - 23)).map fun n => toString (n + 1)
  let places ← IO.mkRef ([] : List (Option String))
  let exact ←
    await "every line of the burst's history" do
        let read :=
          ((← p.notes "session/history/changed").filter fun note =>
                textAt? note ["params", "subscription"] == some "71").flatMap
            fun note =>
            let gaps := ((textAt? note ["params", "dropped"]).bind String.toNat?).getD 0
            let kept :=
              match at? note ["params", "lines"] with
              | some (.arr lines) => lines.map (textAt? · ["text"])
              | _ => []
            List.replicate gaps none ++ kept
        places.set read
        return read.length == expected.length &&
            (read.zip expected).all fun (place, line) => place.all (· == line)
  let read ← places.get
  expect exact
      s!"a burst's history, its lines and its counted drops in order, is each line that scrolled off, every line kept in its own place ({read.length} places of {expected.length}, {(read.filter (·.isNone)).length} dropped)"

/-- The `session/output` updates the peer wrote so far for the subscription `id`, each its params. -/
def Peer.outputs (p : Peer) (id : Nat) : IO (List Json) := do
  return (← p.notes "session/output").filterMap fun note =>
      (at? note ["params"]).filter fun params =>
        textAt? params ["subscription"] == some (toString id)

/-- The bytes the updates for the subscription `id` carry, each update's `data` decoded, in order. -/
def Peer.stream (p : Peer) (id : Nat) : IO ByteArray := do
  let chunks :=
    (← p.outputs id).map fun params =>
      ((textAt? params ["data"]).bind (Base64.decode ·.toList)).getD []
  return ByteArray.mk chunks.flatten.toArray

/-- The params of a conversation request on the attach `id`, with `more` members. -/
def onAttach (id : Nat) (more : List (String × Json) := []) : Json :=
  .obj (("subscription", .int id) :: more)

/-- The peer's answers so far to the requests `ids`, without waiting, each with its id, in the
order it wrote them, each as often as it wrote one. -/
private def Peer.answersTo (p : Peer) (ids : List Nat) : IO (List (Nat × Json)) := do
  return (← p.lines.get).toList.filterMap fun line =>
      match Json.parse line with
      | .ok message =>
        ((textAt? message ["id"]).bind String.toNat?).bind fun id =>
          if ids.contains id then some (id, message) else none
      | .error _ => none

/-- Wait, under the hang guard, for the peer to answer each of the requests `ids`, and give its
answers to them, as `Peer.answersTo` does. -/
private def Peer.answerAll (p : Peer) (what : String) (ids : List Nat) : IO (List (Nat × Json)) :=
  do
  discard <|
      await what do
        let heard := (← p.answersTo ids).map (·.1)
        return ids.all heard.contains
  p.answersTo ids

/-- The error a message carries, in canonical text. -/
private def errorText (message : Option Json) : Option String :=
  (message.bind (at? · ["error"])).map Json.render

/-- An error, in canonical text. -/
private def rendered (error : ExactJSON.RPC.Error) : Option String :=
  some (ExactJSON.Value.render error.value)

/-- The request `id`: `session/input` of `text` on the attach or the table `on`. -/
private def typeOn (on id : Nat) (text : String) : String :=
  request id "session/input" (onAttach on [("data", .str (Base64.encode text.toUTF8.toList))])

/-- The request `id`: `session/keys` of one press of the key `key` on the attach or the table
`on`. -/
private def pressOn (on id : Nat) (key : String) : String :=
  request id "session/keys"
    (onAttach on [("events", .arr [.obj [("key", .obj [("name", .str key)])]])])

/-- The request `id`: `session/resize` of the attach or the table `on` to `cols` by `rows`. -/
private def sizeOn (on id cols rows : Nat) : String :=
  request id "session/resize" (onAttach on [("cols", .int cols), ("rows", .int rows)])

/-- The error that answers a control that typed `total` bytes in the session `name`, of what `serve`
heard of the session's keyboard, in canonical text: `send`'s words, and none when it is `done`. -/
private def untyped (name : String) (total : Nat) (heard : Linger.App.Send.Heard) : Option String :=
  match Linger.App.Serve.here.answers name total heard with
  | .error error => rendered error
  | .ok _ => none

/-- The byte stream of a terminal client: `session/attach` answers done and its updates carry the
session's output as base64, the synchronized repaint first; `session/input` types into the session,
`session/resize` sizes it, and `session/detach` ends the stream, after which no update names it and
the session runs on with no client; and an attached session's end sends a last update that carries
`closed` with how it ended. -/
private def attachStream (e : Env) (p : Peer) : IO Unit := do
  p.say (request 80 "session/attach" (named "typed"))
  let opened ← p.answer 80
  let painted ←
    await "the stream of attach 80 to open with a synchronized repaint" do
        let bytes ← p.stream 80
        return startsWithBytes bytes Terminal.Render.syncBegin &&
            hasBytes bytes Terminal.Render.syncEnd
  expect (answerOf opened == some ("done", "0") && painted)
      s!"session/attach answers done, and its stream opens with the synchronized repaint ({answerOf opened}, {(← p.stream 80).size} bytes)"
  p.say
      (request 81 "session/input"
        (onAttach 80 [("data", .str (Base64.encode "echo hi-$((40+2))\r".toUTF8.toList))]))
  let typed ← p.answer 81
  let echoed ← await "stream 80 to show hi-42" (return hasText (← p.stream 80) "hi-42")
  expect (answerOf typed == some ("done", "0") && echoed)
      s!"session/input types into the session, and what it runs streams back: hi-42 ({answerOf typed})"
  p.say (request 82 "session/resize" (onAttach 80 [("cols", .int 100), ("rows", .int 30)]))
  let resized ← p.answer 82
  let sized ←
    await "typed to be 100 by 30" do
        return (← e.info "typed" "cols") == some "100" && (← e.info "typed" "rows") == some "30"
  p.say
      (request 83 "session/input"
        (onAttach 80 [("data", .str (Base64.encode "stty size\r".toUTF8.toList))]))
  let _ ← p.answer 83
  let told ← await "stream 80 to show 30 100" (return hasText (← p.stream 80) "30 100")
  expect (answerOf resized == some ("done", "0") && sized && told)
      s!"session/resize sizes the session: info says 100x30, and its program reads 30 100 ({answerOf resized}, {sized}, {told})"
  p.say (request 84 "session/detach" (onAttach 80))
  let detached ← p.answer 84
  let left ← await "typed to count 0 clients" (return (← e.info "typed" "clients") == some "0")
  let after := (← p.outputs 80).length
  let _ ← e.cli #["send", "typed", "echo still-$((20+3))\n"]
  let ran ←
    await "capture of typed to show still-23"
        (return has (← e.out #["capture", "--history", "typed"]) "still-23")
  let quiet := (← p.outputs 80).length == after
  expect (answerOf detached == some ("done", "0") && left && ran && quiet)
      s!"session/detach ends the stream: the session runs on with no client, and no update names it after ({answerOf detached}, {left}, {ran}, {quiet})"
  p.say (request 85 "session/attach" (named "typed"))
  let _ ← p.answer 85
  p.say
      (request 86 "session/input"
        (onAttach 85 [("data", .str (Base64.encode "exit 7\r".toUTF8.toList))]))
  let _ ← p.answer 86
  let closed ←
    await "the output of attach 85 to close with program 7" do
        return (← p.outputs 85).any fun params =>
            textAt? params ["closed", "answer"] == some "program" &&
              textAt? params ["closed", "code"] == some "7"
  expect closed "an attached session's end sends a last update that carries closed, program 7"

/-- Nothing sent to an attach whose session was killed while `serve` read it no further, its
subscriber not reading, is ever answered `done`: keys are answered in `send`'s words, that there is
no such session, and a size that no answer came. The subscriber stops reading once its keys start a
flood, which `serve` holds back, and the session is killed, so its daemon, which drains what it owes
for at most its drain timeout, reading nothing, goes and hangs up on the attach, whose end `serve`
has not read. Of the keys, some are sent while the daemon drains, once its program ended, which
writes each line it reads to a file, and some once the daemon is gone, as the size is. -/
private def hangUpChecks (e : Env) : IO Unit := do
  let got := s!"{e.dir}/cutoff.got"
  let script :=
    s!"read a; printf 'got:%s\\n' \"$a\" >> {shellQuote got}; " ++
      "yes cutoff-flood-cutoff-flood | head -n 20000; printf 'flood-done'; read b; " ++
      s!"printf 'got:%s\\n' \"$b\" >> {shellQuote got}; read c"
  let (rc, _, _) ← e.cli #["start", "cutoff", "/bin/sh", "-c", script]
  let daemon ← e.daemonPid "cutoff"
  let program := ((← e.info "cutoff" "pid").bind String.toNat?).map UInt32.ofNat
  let child0 ←
    launch <|
        spawnGuarded
          { cmd := e.bin, args := #["serve"], cwd := some e.home, env := e.procEnv, stdin := .piped,
            stdout := .piped, stderr := .null }
  let (handle, child) ← child0.takeStdin
  let input ← IO.mkRef (some handle)
  let say (line : String) : IO Unit := do
    if let some handle← input.get then
      handle.putStr (line ++ "\n")
      handle.flush
  let lines ← IO.mkRef (#[] : Array String)
  -- the reader stops at the answer to the keys that start the flood, so serve's output fills and
  -- the attach reads its connection no further, until the suite lets it go on
  let resume ← IO.Promise.new
  let out := child.stdout
  let reader ←
    IO.asTask
        (do
          let mut stopped := false
          repeat
            let line ← out.getLine
            if line.isEmpty then
              break
            let text := (line.dropSuffix "\n").copy
            lines.modify (·.push text)
            if !stopped && ((Json.parse text).toOption.bind (textAt? · ["id"])) == some "3" then
              stopped := true
              discard <| IO.wait resume.result?)
        .dedicated
  let answered (id : Nat) : IO (Option Json) := do
    let found ← IO.mkRef (none : Option Json)
    discard <|
        await s!"serve's answer to request {id}" do
          for line in ← lines.get do
            if let .ok message := Json.parse line then
              if textAt? message ["id"] == some (toString id) then
                found.set (some message)
                return true
          return false
    found.get
  try
    say
        (request 1 "initialize"
          (.obj
            [("protocolVersion", .str "1"), ("clientInfo", .obj [("name", .str "cutoff")]),
              ("capabilities", .obj [])]))
    say (notification "initialized")
    say (request 2 "session/attach" (named "cutoff"))
    let attached ← answered 2
    say (typeOn 2 3 "first\r")
    let flowing ← answered 3
    let flooded ←
      await "cutoff to show flood-done" (return has (← e.out #["capture", "cutoff"]) "flood-done")
    -- `kill` answers once the daemon ended, after its drain, so the key goes as it drains: once
    -- its program ended, when it reads no connection
    let killing ← IO.asTask (e.cli #["kill", "cutoff"]) .dedicated
    let stopped ←
      match program with
      | some pid =>
        await "the program of cutoff to end" (hasEnded pid)
      | none =>
        pure false
    say (typeOn 2 4 "during\r")
    let killed : UInt32 :=
      match ← IO.wait killing with
      | .ok (code, _, _) => code
      | .error _ => 1
    let gone ←
      match daemon with
      | some pid =>
        await "the daemon of cutoff to end" (hasEnded pid)
      | none =>
        pure false
    say (typeOn 2 5 "after-cut\r")
    say (sizeOn 2 6 100 30)
    -- a session the next line starts shows that serve stepped the three before it
    say
        (request 7 "session/start"
          (.obj
            [("name", .str "cutoff-mark"), ("program", .str "/bin/sleep"),
              ("args", .arr [.str "30"])]))
    let marked ← await "cutoff-mark to run" (return (← e.info "cutoff-mark" "pid").isSome)
    resume.resolve ()
    let during ← answered 4
    let typed ← answered 5
    let sized ← answered 6
    expect
        (rc == 0 && answerOf attached == some ("done", "0") &&
          answerOf flowing == some ("done", "0") &&
          flooded &&
          killed == 0 &&
          gone &&
          marked &&
          errorText typed == untyped "cutoff" 10 .gone &&
          errorText sized == rendered unconfirmed)
        s!"keys sent to an attach whose killed session's daemon hung up on it while serve held it \
          back are answered that there is no such session, and a size that no answer came \
          ({answerOf attached}, {answerOf flowing}, {flooded}, {killed}, {gone}, {marked}, \
          {typed.map Json.render}, {sized.map Json.render})"
    let lines ← readText got
    expect
        (stopped && errorText during == untyped "cutoff" 7 .gone && has lines "got:first\n" &&
          !has lines "got:during")
        s!"keys sent to an attach whose session was killed, while its daemon drains and reads \
          nothing, never reach the program and are answered that there is no such session \
          ({stopped}, {during.map Json.render}, {lines.trimAscii})"
  finally
    resume.resolve ()
    input.set none
    reapOrKill child 1000
    discard <| IO.wait reader
    discard <| e.cli #["kill", "cutoff-mark"]
    try
      IO.FS.removeFile got
    catch _ =>
      pure ()

/-- `session/attach` covers every session `attach` does: a saved session resumes and streams; an
ended one's stream shows its final screen, then closes with how it ended, and the session is
discarded; and a read-only attach of a saved one shows its screen until the subscriber detaches,
leaving it saved. -/
private def everySession (e : Env) (p : Peer) : IO Unit := do
  let saved (name text : String) : IO Unit :=
    IO.FS.writeBinFile s!"{e.dir}/{name}.ckpt"
      (Linger.Session.Checkpoint.saveBytes
        ⟨(Terminal.Vt.Vt.init 40 5).feed text.toUTF8.toList, e.dir, [], none⟩)
  saved "kept" "KEPT-MARK"
  p.say (request 90 "session/attach" (named "kept"))
  let resumed ← p.answer 90
  let shown ← await "stream 90 to show KEPT-MARK" (return hasText (← p.stream 90) "KEPT-MARK")
  p.say
      (request 91 "session/input"
        (onAttach 90 [("data", .str (Base64.encode "echo resumed-$((2+3))\r".toUTF8.toList))]))
  let typed ← await "stream 90 to show resumed-5" (return hasText (← p.stream 90) "resumed-5")
  p.say (request 92 "session/detach" (onAttach 90))
  let _ ← p.answer 92
  let live ← await "kept to run its program" (return (← e.info "kept" "pid").isSome)
  expect (answerOf resumed == some ("done", "0") && shown && typed && live)
      s!"session/attach of a saved session resumes it, as attach does, and streams it ({answerOf resumed})"
  -- `over` ends while the disk holds up its daemon's next end record, the one on disk saying that it
  -- runs: from then on a client learns how it ended from `sessions/list` of its name as from
  -- `ls --porcelain`, the row of its ending, a failure nobody saw, saved (`named_as_listed`,
  -- `saved_listed`)
  let (startRc, _, _) ←
    e.cli #["start", "over", "/bin/sh", "-c", "echo final-$((6*7)); read x; exit 7"]
  let fifo := s!"{e.dir}/over.end.tmp"
  let held := (← awaitPath s!"{e.dir}/over.end") && (← plantFifo fifo)
  -- pinned while its program runs, which leads to it
  let overDaemon ← e.daemon "over"
  let ended ←
    try
      let (sendRc, _, _) ← e.cli #["send", "over", "go\n"]
      let (waitRc, _, _) ← e.cli #["wait", "over"]
      p.say (request 96 "sessions/list" (.obj [("names", .arr [.str "over"])]))
      let overListed ← p.answer 96
      let overRecords :=
        match overListed.bind (at? · ["result", "records"]) with
        | some (.arr items) => items
        | _ => []
      expect
          (answerOf overListed == some ("done", "0") && overRecords.length == 1 &&
            overRecords.all fun record =>
              textAt? record ["name"] == some "over" &&
                textAt? record ["status"] == some (Linger.Display.Status.name .exitedBad) &&
                textAt? record ["attention"] ==
                  some (Linger.Display.Status.attentionName .unread) &&
                textAt? record ["state"] == some "resumable")
          s!"sessions/list of an ended session's name lists the row of its ending, as ls --porcelain does ({answerOf overListed}, {overRecords.length} records)"
      -- a write that has yet to open the FIFO would open a file in its place once it is moved
      -- aside, and the reader would wait for good
      let waits ←
        match overDaemon with
        | some daemon =>
          awaitOpen daemon.pid
        | none =>
          pure false
      -- its daemon answers an attach until its last writes land, and what the attach says once it
      -- ended comes too late for `closed` then, whose `ending` gives it: the attach finds the save
      let landed ← readFifo fifo fifo
      let gone ←
        await "over's daemon to be gone"
            (return !(← System.FilePath.pathExists s!"{e.dir}/over.sock"))
      pure (startRc == 0 && held && sendRc == 0 && waitRc == 7 && waits && landed == some 0 && gone)
    finally
      if let some daemon := overDaemon then
        daemon.close
      freeFifo fifo
  let kept ← System.FilePath.pathExists s!"{e.dir}/over.ckpt"
  p.say (request 93 "session/attach" (named "over"))
  let opened ← p.answer 93
  let final ← await "stream 93 to show final-42" (return hasText (← p.stream 93) "final-42")
  let closed ←
    await "the output of attach 93 to close with program 7" do
        return (← p.outputs 93).any fun params =>
            textAt? params ["closed", "answer"] == some "program" &&
              textAt? params ["closed", "code"] == some "7"
  let saidOver :=
    ((← p.outputs 93).filter fun params => (at? params ["closed"]).isSome).flatMap closedSaid
  -- an agent's attach discards nothing: a person at a terminal alone sees an ending as seen
  -- (`Recovery.visit`)
  let stillKept ← System.FilePath.pathExists s!"{e.dir}/over.ckpt"
  let (_, record, _) ← e.cli #["ls", "--porcelain", "over"]
  expect
      (ended && kept && answerOf opened == some ("done", "0") && final && closed &&
        saidOver.any (has · "session 'over' ended") &&
        stillKept &&
        has record "\"exit\":7")
      s!"session/attach of an ended session shows its final screen, closes with how it ended and what its request said, and keeps it ({answerOf opened}, {saidOver})"
  e.killAll #["over"]
  saved "glimpsed" "GLIMPSED-MARK"
  p.say (request 94 "session/attach" (named "glimpsed" [("readOnly", .bool true)]))
  let viewing ← p.answer 94
  let painted ←
    await "stream 94 to show GLIMPSED-MARK" (return hasText (← p.stream 94) "GLIMPSED-MARK")
  let stayed := !(← p.outputs 94).any fun params => (at? params ["closed"]).isSome
  p.say (request 95 "session/detach" (onAttach 94))
  let left ← p.answer 95
  let still ← System.FilePath.pathExists s!"{e.dir}/glimpsed.ckpt"
  let unstarted := (← e.info "glimpsed" "pid").isNone
  expect
      (answerOf viewing == some ("done", "0") && painted && stayed &&
        answerOf left == some ("done", "0") &&
        still &&
        unstarted)
      s!"a read-only session/attach of a saved session shows its screen until the subscriber detaches, and keeps it saved ({answerOf viewing})"

/-- Shake hands with the peer, giving the client's name `name`. -/
def Peer.greet (q : Peer) (name : String) : IO Unit := do
  q.say
      (request 1 "initialize"
        (.obj
          [("protocolVersion", .str "1"), ("clientInfo", .obj [("name", .str name)]),
            ("capabilities", .obj [])]))
  let _ ← q.answer 1
  q.say (notification "initialized")

/-- A second client of `serve` that has shaken hands, giving the client's name `name`. -/
def Peer.ready (e : Env) (name : String) : IO Peer := do
  let q ← Peer.start e
  q.greet name
  return q

/-- An attach of a resumed session whose directory is gone closes, once its program exits, with how
it ended and what its request said by then, that the session resumed in HOME since its directory is
gone: an attach that a read ends closes with what its request had said as of the read. In a
directory of its own (`Env.apart`), with a `serve` of its own whose HOME is there. -/
private def movedChecks (e : Env) : IO Unit := do
  let e ← e.apart "moved"
  let home := s!"{e.dir}/home"
  IO.FS.createDirAll home
  let gone := s!"{e.dir}/gone"
  IO.FS.writeBinFile s!"{e.dir}/moved.ckpt"
      (Linger.Session.Checkpoint.saveBytes
        ⟨(Terminal.Vt.Vt.init 40 5).feed "MOVED-MARK".toUTF8.toList, gone, [], none⟩)
  let q ← Peer.start e (extra := #[("HOME", some home)])
  try
    q.greet "moved-suite"
    q.say (request 2 "session/attach" (named "moved"))
    let resumed ← q.answer 2
    let shown ← await "stream 2 to show MOVED-MARK" (return hasText (← q.stream 2) "MOVED-MARK")
    q.say
        (request 3 "session/input"
          (onAttach 2 [("data", .str (Base64.encode "exit 3\r".toUTF8.toList))]))
    let closed ←
      await "the output of attach 2 to close with program 3" do
          return (← q.outputs 2).any fun params =>
              textAt? params ["closed", "answer"] == some "program" &&
                textAt? params ["closed", "code"] == some "3"
    let said :=
      ((← q.outputs 2).filter fun params => (at? params ["closed"]).isSome).flatMap closedSaid
    expect
        (answerOf resumed == some ("done", "0") && shown && closed &&
          said.any fun line => has line s!"resumed in {home}" && has line s!"{gone} is gone")
        s!"an attach of a resumed session whose directory is gone that its program's exit ends closes with what its request said, that it resumed in HOME ({answerOf resumed}, {shown}, {closed}, {said})"
  finally
    e.killAll #["moved"]
    reapOrKill q.child 1000

/-- Who started a session, its record's `started_by`: the name the client of `serve` gave, for its
`session/start` and for a `session/attach` that starts one, and `cli` for the command line. An
attach and a detach by another client keep it, and so does a resume from the command line of the
checkpoint a signal saved; the record names its daemon's wire level `wire`, and holds no
`protocol`. -/
private def starters (e : Env) (p : Peer) : IO Unit := do
  p.say
      (request 3001 "session/start"
        (.obj
          [("name", .str "began"), ("program", .str "/bin/sleep"), ("args", .arr [.str "600"])]))
  let began ← p.answer 3001
  let beganBy ← e.info "began" "started_by"
  expect (answerOf began == some ("done", "0") && beganBy == some "serve-suite")
      s!"session/start records the name the client gave as the session's started_by ({beganBy})"
  p.say
      (request 3002 "session/attach"
        (.obj [("name", .str "made"), ("command", .arr [.str "/bin/sleep", .str "600"])]))
  let made ← p.answer 3002
  let madeBy ←
    await "the record of made to name serve-suite as its starter"
        (return (← e.info "made" "started_by") == some "serve-suite")
  p.say (request 3003 "session/detach" (onAttach 3002))
  let _ ← p.answer 3003
  expect (answerOf made == some ("done", "0") && madeBy)
      s!"a session/attach that starts a session records the client's name as its started_by ({answerOf made}, {← e.info "made" "started_by"})"
  let (cliRc, _, _) ← e.cli #["start", "typed-in", "/bin/sleep", "600"]
  let cliBy ← e.info "typed-in" "started_by"
  expect (cliRc == 0 && cliBy == some "cli")
      s!"a start from the command line records cli as the session's started_by ({cliBy})"
  -- another client attaches to each session and leaves
  let q ← Peer.ready e "intruder"
  let mut visited := true
  try
    for (id, name) in [(11, "began"), (13, "typed-in")] do
      q.say (request id "session/attach" (named name))
      let opened ← q.answer id
      q.say (request (id + 1) "session/detach" (onAttach id))
      let left ← q.answer (id + 1)
      visited :=
        visited && answerOf opened == some ("done", "0") && answerOf left == some ("done", "0")
  finally
    discard <| q.close
  let keptBegan ← e.info "began" "started_by"
  let keptTyped ← e.info "typed-in" "started_by"
  expect (visited && keptBegan == some "serve-suite" && keptTyped == some "cli")
      s!"an attach and a detach by another client keep each session's started_by ({keptBegan}, {keptTyped})"
  -- a signal to the daemon saves the session, and the command line resumes it
  let daemon ← e.withDaemon "began" (·.signal 15)
  let saved ←
    await "began to list as resumable once its daemon is signalled"
        (return (← e.state "began") == .resumable)
  let (resumeRc, _, _) ← e.cli #["resume", "began"]
  let resumedBy ←
    await "the record of the resumed began to name serve-suite as its starter"
        (return (← e.info "began" "started_by") == some "serve-suite")
  expect (daemon == some true && saved && resumeRc == 0 && resumedBy)
      s!"a session a signal saved, resumed from the command line, keeps its started_by ({resumeRc}, {← e.info "began" "started_by"})"
  let wire ← e.info "began" "wire"
  let protocol ← e.info "began" "protocol"
  let line := (← e.reading "began" #["ls", "--porcelain", "--", "began"]).out
  let typed :=
    match Json.parse (line.trimAscii.toString) with
    | .ok record => (at? record ["wire"] matches some (.int _))
    | .error _ => false
  expect (wire == some (toString Linger.Session.Wire.protocol) && typed && protocol.isNone)
      s!"a session's record names its daemon's wire protocol level wire, a JSON integer, and holds no protocol ({wire}, {protocol})"
  e.killAll #["began", "made", "typed-in"]

/-- A screen watch asked for again after `sessions/unsubscribe` closed the first answers with the
whole screen, every row, as the first did: only the updates that follow a look carry changes. -/
private def resubscribe (e : Env) (p : Peer) : IO Unit := do
  p.say
      (request 3101 "session/start"
        (.obj
          [("name", .str "again"), ("program", .str "/bin/sh"),
            ("args", .arr [.str "-c", .str "printf 'first\\nsecond\\n'; read line"])]))
  let _ ← p.answer 3101
  let _ ← captureUntil p "again" "second" 31000
  let rowsOf (message : Option Json) : List Json :=
    match message.bind (at? · ["result", "rows"]) with
    | some (.arr rows) => rows
    | _ => []
  p.say (request 3102 "session/screen" (named "again"))
  let first ← p.answer 3102
  p.say (request 3103 "sessions/unsubscribe" (.obj [("subscription", .int 3102)]))
  let _ ← p.answer 3103
  p.say (request 3104 "session/screen" (named "again"))
  let second ← p.answer 3104
  let rows := ((← e.info "again" "rows").bind String.toNat?).getD 0
  let numbers := (rowsOf second).filterMap lineOf
  expect
      (answerOf second == some ("done", "0") && rows > 0 && (rowsOf second).length == rows &&
        numbers == List.range rows &&
        (rowsOf second).map Json.render == (rowsOf first).map Json.render)
      s!"a session/screen asked for again after sessions/unsubscribe answers with the whole screen, every row ({(rowsOf second).length} of {rows} rows)"
  p.say (request 3105 "sessions/unsubscribe" (.obj [("subscription", .int 3104)]))
  let _ ← p.answer 3105
  e.killAll #["again"]

/-- A daemon a linger from before 242 started, at `socketPath`: it names its wire level `protocol`,
at this linger's level, and holds no `wire`. It answers each connection's `info` with that field
and an 80 by 24 terminal, and an attach with a synchronized repaint of `PREVIOUS-SCREEN`, as such
a daemon repaints, until `stopPath` exists. -/
def previousDaemon (socketPath readyPath stopPath : String) : IO UInt32 := do
  let lfd ← Os.Shell.unixListen socketPath
  Os.Shell.setNonblock lfd
  let fields :=
    s!"pid\t1\ncmd\tprevious\nprotocol\t{Linger.Session.Wire.protocol}\ncols\t80\nrows\t24\n"
  let serveOne (fd : UInt32) : IO Unit := do
    let send (m : Linger.Session.Wire.Msg) : IO Unit := do
      try
        Linger.Session.Shell.Client.sendMsg fd m
      catch _ =>
        pure ()
    let mut dec : Linger.Session.Wire.Decoder := {}
    try
      repeat
        if ← System.FilePath.pathExists stopPath then
          break
        let revs ← Os.Shell.poll #[fd] #[Os.Shell.POLLIN] 100
        if revs[0]! &&& (Os.Shell.POLLIN ||| Os.Shell.POLLHUP ||| Os.Shell.POLLERR) == 0 then
          continue
        let received ←
          try
            Os.Shell.read fd 65536
          catch _ =>
            pure none
        let some bytes := received | break
        if bytes.isEmpty then
          break
        let (next, msgs) := dec.feed bytes.toList
        dec := next
        for m in msgs do
          match m with
          | .info =>
            send (.infoReply fields.toUTF8.toList)
            send .done
          | .attach _ _ _ =>
            send
                (.output
                  (Terminal.Render.syncBegin ++ "PREVIOUS-SCREEN".toUTF8.toList ++
                    Terminal.Render.syncEnd))
          | _ =>
            pure ()
    finally
      Os.Shell.close fd
  try
    IO.FS.writeFile readyPath "ready"
    while !(← System.FilePath.pathExists stopPath) do
      if let some fd← acceptWithin lfd 200 then
        discard <| IO.asTask (serveOne fd) .dedicated
    return 0
  finally
    Os.Shell.close lfd

/-- A daemon a linger from before 242 started names its wire level `protocol`, which this linger
reads as its `wire` (`formats_round_trip`): its record carries `wire`, a JSON integer, and no
`protocol`, and a read-only attach and a `session/screen` watch of it show its screen. -/
private def previousChecks (e : Env) (p : Peer) : IO Unit := do
  let name := "previous"
  let socketPath := s!"{e.dir}/{name}.sock"
  let readyPath := s!"{e.dir}/{name}.ready"
  let stopPath := s!"{e.dir}/{name}.stop"
  let server ←
    IO.Process.spawn
        { cmd := (← IO.appPath).toString,
          args := #["--previous-daemon", socketPath, readyPath, stopPath], stdout := .null,
          stderr := .null }
  try
    let ready ← await s!"{readyPath} to exist" (System.FilePath.pathExists readyPath)
    let line := (← e.reading name #["ls", "--porcelain", "--", name]).out
    let wired :=
      match Json.parse line.trimAscii.toString with
      | .ok record =>
        (at? record ["wire"] matches some (.int _)) &&
          textAt? record ["wire"] == some (toString Linger.Session.Wire.protocol) &&
          (at? record ["protocol"]).isNone
      | .error _ => false
    expect (ready && wired)
        s!"ls --porcelain gives a daemon from before wire, which names its level protocol, that level as wire, a JSON integer, and no protocol ({line.trimAscii})"
    let client ← e.spawn #["attach", "--read-only", name]
    let seen ← IO.mkRef ByteArray.empty
    let shown ← client.awaitText seen (hasText · "PREVIOUS-SCREEN")
    client.detach
    let code ← client.awaitExit
    expect (shown && code == 0)
        s!"a read-only attach to a daemon from before wire shows its screen and detaches (exit {code})"
    p.say (request 3201 "session/screen" (named name))
    let opened ← p.answer 3201
    let painted :=
      match opened.bind (at? · ["result", "rows"]) with
      | some (.arr rows) => rows.any fun row => (textAt? row ["text"]).any (has · "PREVIOUS-SCREEN")
      | _ => false
    p.say (request 3202 "sessions/unsubscribe" (.obj [("subscription", .int 3201)]))
    let _ ← p.answer 3202
    expect (answerOf opened == some ("done", "0") && painted)
        s!"a session/screen watch of a daemon from before wire answers with its screen ({answerOf opened})"
  finally
    IO.FS.writeFile stopPath ""
    reapOrKill server hangMs
    for path in [socketPath, readyPath, stopPath] do
      try
        IO.FS.removeFile path
      catch _ =>
        pure ()

/-- Start the session `name`, whose program is the shell script `script`, which prints `program-up`,
and attach to it under the id `on`: whether the attach is answered `done` and its stream shows what
the program printed, in a whole repaint or after it. -/
private def attachUp (e : Env) (q : Peer) (on : Nat) (name script : String) : IO Bool := do
  let (started, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
  q.say (request on "session/attach" (named name))
  let opened ← q.answer on
  let shown ←
    await s!"the stream of attach {on} to show program-up" do
        let bytes ← q.stream on
        return hasBytes bytes Terminal.Render.syncEnd && hasText bytes "program-up"
  return started == 0 && answerOf opened == some ("done", "0") && shown

/-- `act` with the worker of the session `name` stopped (SIGSTOP), and whether it was stopped from
before `act` to after it; then the worker goes on. -/
private def withWorkerStopped {α : Type} (e : Env) (name : String) (act : IO α) : IO (Bool × α) :=
  do
  let held ←
    e.withDaemon name fun worker => do
        try
          let halted ←
            if ← worker.signal sigstop then
              await s!"the worker of {name} to stop" (stopped worker.pid)
            else
              pure false
          let did ← act
          return (halted && (← stopped worker.pid), did)
        finally
          discard <| worker.signal sigcont
  let some held := held | throw (IO.userError s!"no daemon answered for '{name}'")
  return held

/-- An attach outlives its session's worker, as the command line's does: with the worker killed
under it, a line its subscriber types next is answered `done` and reaches the program, and its
stream goes on, with a repaint and then what the program prints, never saying that the attach
closed. -/
private def killedWorker (e : Env) : IO Unit := do
  let name := "outlasting"
  let q ← Peer.ready e "outlasting-suite"
  try
    let up ←
      attachUp e q 2 name
          "stty -echo; echo program-up; while read -r line; do echo \"heard $line\"; done"
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let before := (← q.stream 2).size
    let killed ← Linger.Session.Suites.Crash.killWorker e holder
    q.say (typeOn 2 3 "go\r")
    let typed ← q.answer 3
    let heard ←
      await "the stream of attach 2 to show heard go" do
          return hasText (← q.stream 2) "heard go"
    let all ← q.stream 2
    let repainted := hasBytes (all.extract before all.size) Terminal.Render.syncBegin
    let closed := (← q.outputs 2).any fun params => (at? params ["closed"]).isSome
    expect
        (up && killed.isSome && answerOf typed == some ("done", "0") && heard && repainted &&
          !closed)
        s!"an attach whose session's worker is killed goes on: what is typed next is answered done, \
          and its stream shows a repaint and what the program printed ({up}, {killed.isSome}, \
          {answerOf typed}, {heard}, {repainted}, closed={closed})"
  finally
    e.killAll #[name]
    reapOrKill q.child 1000

/-- What is typed into an attach or a table goes to its session's keyboard, so that a worker that a
signal stopped holds up none of it: bytes and a key event of an attach, and of a table, reach the
program, each answered `done`, while the worker is stopped. A size waits for the worker: as many as
may wait (`awaitCap`) go unanswered, the next is refused at once, and once the worker goes on, each
that waited is answered `done`, in order, and the session has the size of the last. -/
private def stoppedWorker (e : Env) : IO Unit := do
  let name := "unhurried"
  let got := s!"{e.dir}/{name}.typed"
  let done := some ("done", "0")
  let q ← Peer.ready e "unhurried-suite"
  try
    let up ← attachUp e q 2 name s!"stty raw -echo; echo program-up; exec cat > {shellQuote got}"
    q.say (request 3 "session/table" (named name))
    let tabled ← q.answer 3
    let keys := [typeOn 2 4 "a", pressOn 2 5 "b", typeOn 3 6 "c", pressOn 3 7 "d"]
    let sizes := (List.range awaitCap).map (100 + ·)
    let next := 100 + awaitCap
    let (held, typed, reached, over, early) ←
      withWorkerStopped e name do
          let mut typed := []
          for (line, i) in keys.zipIdx do
            q.say line
            typed := typed ++ [answerOf (← q.answer (4 + i))]
          let reached ←
            await s!"the program of {name} to read abcd" do
                return (← readText got) == "abcd"
          q.say ("\n".intercalate ((sizes ++ [next]).map fun id => sizeOn 2 id id 30))
          let over ← q.answer next
          return (typed, reached, over, (← q.answersTo sizes).length)
    expect (up && answerOf tabled == done && held && typed.all (· == done) && reached)
        s!"bytes and a key event of an attach, and of a table, reach the program, each answered done, \
          while the session's worker is stopped ({up}, {answerOf tabled}, {held}, {typed}, \
          {(← readText got).quote})"
    let answers ← q.answerAll s!"the answers to {sizes.length} sizes" sizes
    let sized ←
      await s!"{name} to be {next - 1} by 30" do
          return (← e.info name "cols") == some (toString (next - 1)) &&
              (← e.info name "rows") == some "30"
    expect
        (held && errorText over == rendered nearFull && early == 0 && answers.map (·.1) == sizes &&
          answers.all (fun (_, m) => answerOf (some m) == done) &&
          sized)
        s!"an attach's sizes wait for a worker that is stopped, one more than may wait refused at \
          once, and each is answered done, in order, once it goes on ({held}, {errorText over}, \
          {early} answered before, {answers.length} after, {sized})"
  finally
    e.killAll #[name]
    reapOrKill q.child 1000

/-- A client that reads nothing of what `serve` writes still has what it types typed. Its attach's
program floods the attach (`flooding`) while the client's reader waits, until the program has
written more than its session keeps for a client that falls behind (`stallRuns`), far more than a
pipe holds, so that `serve`'s standard output takes nothing: a line the client types then reaches the
program, the client having read no line meanwhile. Once the flood has ended and the client reads
again, the line is answered `done` and the attach's stream shows the mark the program wrote after
the flood. -/
private def unreadOutput (e : Env) : IO Unit := do
  let name := "unread"
  let file (kind : String) : String := s!"{e.dir}/{name}.{kind}"
  let (mark, typed) := ("flood-over", "typed-unread")
  let reads ← IO.mkRef true
  for kind in ["hold", "flood"] do
    IO.FS.writeFile (file kind) ""
  let q ← Peer.ready e "unread-suite"
  try
    let up ← attachUp e q 2 name (flooding file mark s!"echo program-up; exec cat > {file "typed"}")
    reads.set false
    q.pace.set (discard <| waitFor outlastMs reads.get)
    discard <| (IO.FS.removeFile (file "hold")).toBaseIO
    let stalled ←
      await s!"the program of {name} to write more than a client that falls behind is kept" do
          return stallRuns Linger.Session.Shell.Daemon.outbufCap ≤ (← floodRuns file)
    let read := (← q.lines.get).size
    q.say (typeOn 2 3 typed)
    let reached ←
      await s!"the program of {name} to read what a client that reads nothing types" do
          return has (← readText (file "typed")) typed
    let unread := (← q.lines.get).size == read
    discard <| (IO.FS.removeFile (file "flood")).toBaseIO
    reads.set true
    q.pace.set (pure ())
    let answered ← q.answer 3
    let marked ←
      await "the stream of attach 2 to show the mark its program wrote after the flood" do
          return hasText (← q.stream 2) mark
    expect (up && stalled && reached && unread && answerOf answered == some ("done", "0") && marked)
        s!"a client that reads nothing of what serve writes, its attach's program flooding it, still \
          has what it types typed, and once it reads again the line is answered done and its \
          attach shows what the program wrote last ({up}, {stalled}, {reached}, read nothing: \
          {unread}, {answerOf answered}, {marked})"
  finally
    endFlood file
    reads.set true
    q.pace.set (pure ())
    e.killAll #[name]
    reapOrKill q.child 1000

/-- How much each of `fill`'s requests types: near the most that a line of `serve`'s input
carries. -/
private def filling : Nat := 780000

/-- Type more into the attach `on` than its session keeps for a program that has yet to read it
(`Session.Hold.typeAhead`), in requests numbered from `first`: what they type, the number of the
last, which waits for the program, and whether each before it was answered `done`. -/
private def fill (q : Peer) (on first : Nat) : IO (String × Nat × Bool) := do
  let kept := Linger.Session.Hold.typeAhead / filling
  let texts := (List.range (kept + 1)).map fun i => "".pushn (Char.ofNat (97 + i)) filling
  q.say ("\n".intercalate ((texts.zipIdx first).map fun (text, id) => typeOn on id text))
  let taken ← q.answerAll s!"what attach {on} types first to be answered" (List.range' first kept)
  return (String.join texts, first + kept,
      taken.length == kept && taken.all fun (_, m) => answerOf (some m) == some ("done", "0"))

/-- A control whose program ended before its session took it whole is answered as `send` is, with
how many of its bytes the program was given, before the attach's last update says how the session
ended. -/
private def endedUnread (e : Env) : IO Unit := do
  let name := "curt"
  let gate := s!"{e.dir}/{name}.gate"
  let q ← Peer.ready e "curt-suite"
  try
    let up ←
      attachUp e q 2 name s!"stty raw -echo; echo program-up; {untilExists e.dir gate}; exit 3"
    let (_, last, filled) ← fill q 2 100
    -- the path: the session took what it keeps of the last
    discard <| nap ((← monotonicMs) + 500) 500
    let early := (← q.answersTo [last]).isEmpty
    IO.FS.writeFile gate ""
    let typed ← q.answer last
    let closes (message : Json) : Bool :=
      textAt? message ["params", "subscription"] == some "2" &&
        textAt? message ["params", "closed", "answer"] == some "program" &&
        textAt? message ["params", "closed", "code"] == some "3"
    let closed ←
      await "the output of attach 2 to close with program 3" do
          return (← q.notes "session/output").any closes
    let first := ((← q.lines.get).toList.filterMap (Json.parse · |>.toOption)).takeWhile (!closes ·)
    let said := (typed.bind (textAt? · ["error", "message"])).getD ""
    -- none, when the session had yet to take any of it as the program ended
    let given := (((said.splitOn " ").filterMap String.toNat?).head?).getD 0
    let told := given < filling && errorText typed == untyped name filling (.typed given)
    expect
        (up && filled && early && told && closed &&
          first.any (textAt? · ["id"] == some (toString last)))
        s!"a control whose program ended before its session took it whole is answered in send's \
          words, before the attach's end says how the session ended ({up}, {filled}, {early}, \
          {errorText typed}, {closed})"
  finally
    e.killAll #[name]
    reapOrKill q.child 1000

/-- A program that reads nothing holds up only what is typed to it. Once its session keeps as much
of that as it does (`fill`), as many inputs as may wait (`awaitCap`) go unanswered and the next is
refused at once; an input to another session on the same connection is answered `done`, and so is
the attach's detach, which answers each input that waits that no answer came; and the program, once
it reads, reads all that was typed, in order. -/
private def idleProgram (e : Env) : IO Unit := do
  let (name, other) := ("idle", "beside-idle")
  let (got, gate) := (s!"{e.dir}/{name}.typed", s!"{e.dir}/{name}.gate")
  let done := some ("done", "0")
  let text (id : Nat) : String := s!"<{id}>"
  let q ← Peer.ready e "idle-suite"
  try
    let up ←
      attachUp e q 2 name
          s!"stty raw -echo; echo program-up; {untilExists e.dir gate}; exec cat > {shellQuote got}"
    let beside ← attachUp e q 3 other "stty raw -echo; echo program-up; exec cat > /dev/null"
    let (large, last, filled) ← fill q 2 100
    let ids := List.range' last awaitCap
    let next := last + awaitCap
    q.say ("\n".intercalate ((ids.drop 1 ++ [next]).map fun id => typeOn 2 id (text id)))
    let over ← q.answer next
    q.say (typeOn 3 4 "go")
    let typed ← q.answer 4
    let early ← q.answersTo ids
    q.say (request 5 "session/detach" (onAttach 2))
    let left ← q.answer 5
    let settled ← q.answerAll s!"the answers to {ids.length} inputs" ids
    expect
        (up && beside && filled && errorText over == rendered nearFull && answerOf typed == done &&
          early.isEmpty &&
          answerOf left == done &&
          settled.length == ids.length &&
          settled.all fun (_, m) => errorText (some m) == rendered unconfirmed)
        s!"while a program reads none of what waits for it, one more input than may wait is refused, \
          an input to another session is answered done, and so is the attach's detach, which answers \
          the others that no answer came ({up}, {beside}, {filled}, {errorText over}, \
          {answerOf typed}, {early.length} answered before, {answerOf left}, {settled.length} after)"
    let expected := large ++ String.join ((ids.drop 1).map text)
    IO.FS.writeFile gate ""
    let whole ←
      await s!"the program of {name} to read what waited for it" do
          return (← (System.FilePath.metadata got).toBaseIO).toOption.any
              (·.byteSize.toNat == expected.utf8ByteSize)
    let same := (← (readText got).toBaseIO).toOption == some expected
    expect same
        s!"a program that reads at last reads all that was typed to it, in order, though its attach \
          left ({whole}, {same})"
  finally
    e.killAll #[name, other]
    reapOrKill q.child 1000

/-- A connection holds one subscription to the sessions table at a time, never under a watch's id:
while one is open, a `sessions/subscribe` under another id or its own is answered `notDone`, and so
is one under the id of an open screen watch, each changing nothing, so that nothing opens under the
other id and every `sessions/changed` names the open subscription: the one that tells it a session
started, which the check waits for before it kills the session, since a session that starts and
ends between two of the sampler's listings changes nothing the subscriber was told, and, once the
session is killed, the one that tells it the session went; once `sessions/unsubscribe` closed it, a
`sessions/subscribe` under the id refused before opens. -/
private def subscribeOnce (e : Env) (p : Peer) : IO Unit := do
  let refused := some (answerName Api.Found.refused.answer, toString Api.Found.refused.answer.code)
  let done := some ("done", "0")
  let before := (← p.changes).length
  p.say (request 3801 "sessions/subscribe" (.obj []))
  let opened ← p.answer 3801
  p.say
      (request 3802 "session/start"
        (.obj
          [("name", .str "once"), ("program", .str "/bin/sh"),
            ("args", .arr [.str "-c", .str "printf 'once-ready'; read line"])]))
  let started ← p.answer 3802
  let _ ← captureUntil p "once" "once-ready" 38000
  let told ←
    await "a sessions/changed to tell once's record" do
        return ((← p.changes).drop before).any fun message => (recordsOf message).contains "once"
  p.say (request 3803 "session/screen" (named "once"))
  let watched ← p.answer 3803
  p.say (request 3804 "sessions/subscribe" (.obj []))
  p.say (request 3801 "sessions/subscribe" (.obj []))
  p.say (request 3803 "sessions/subscribe" (.obj []))
  let heard ←
    await "the subscriptions asked for again to be answered" do
        return (← p.answersTo [3801, 3803, 3804]).length == 5
  let again :=
    ((← p.answersTo [3801, 3803, 3804]).drop 2).map fun (id, message) => (id, answerOf message)
  p.say (request 3805 "sessions/unsubscribe" (.obj [("subscription", .int 3804)]))
  let unopened ← p.answer 3805
  let killing ← Os.Shell.monotonicMs
  p.say (request 3806 "session/kill" (named "once"))
  let killed ← p.answer 3806
  let gone ←
    await "a sessions/changed to remove once" do
        return ((← p.changes).drop before).any fun message =>
            match at? message ["params", "removed"] with
            | some (.arr keys) => keys.any (fieldText · == some "once")
            | _ => false
  let goneMs := (← Os.Shell.monotonicMs) - killing
  let since := (← p.changes).drop before
  let allNamed := since.all fun message => textAt? message ["params", "subscription"] == some "3801"
  p.say (request 3807 "sessions/unsubscribe" (.obj [("subscription", .int 3801)]))
  let closed ← p.answer 3807
  p.say (request 3804 "sessions/subscribe" (.obj []))
  let reopened ←
    await "the subscription under the id 3804 again to be answered" do
        return (← p.answersTo [3804]).length == 2
  let later := ((← p.answersTo [3804]).drop 1).head?.map (·.2)
  p.say (request 3808 "sessions/unsubscribe" (.obj [("subscription", .int 3804)]))
  let last ← p.answer 3808
  expect
      (answerOf opened == done && answerOf started == done && told && answerOf watched == done &&
        heard &&
        again == [(3804, refused), (3801, refused), (3803, refused)] &&
        errorText unopened == rendered noSuchSubscription &&
        answerOf killed == done &&
        gone &&
        allNamed &&
        answerOf closed == done &&
        reopened &&
        answerOf later == done &&
        answerOf last == done)
      s!"while a subscription is open, a sessions/subscribe under another id, its own or an open screen watch's is answered notDone and opens nothing, every sessions/changed naming the open one, which tells a session's start and, once it is killed, its end, and once it closed, one under the id refused opens ({answerOf opened}, {told}, {answerOf watched}, {again}, {errorText unopened}, {answerOf killed}, {gone} in {goneMs} ms, {since.length} sessions/changed, {allNamed}, {answerOf later})"
  e.killAll #["once"]

/-- `serve` reads no more input while as many keys as may wait, which no request awaits, wait for a
program that reads nothing (`maxInFlight`), and reads on once the program does: once the session
keeps as much for its program as it does (`fill`), of a burst of keys sent as notifications, twice
as many as may wait, with a mark among those that may, which `serve` answers once it stepped every
line before it, a mark after them all goes unanswered while the program reads nothing; once it
reads, every key reaches it, in order, and the mark is answered. -/
private def roomChecks (e : Env) : IO Unit := do
  let name := "roomy"
  let (got, gate) := (s!"{e.dir}/{name}.typed", s!"{e.dir}/{name}.gate")
  let q ← Peer.ready e "room-suite"
  -- a key of the attach 2, as a notification
  let key (text : String) : String :=
    Json.render
      (.obj
        [("jsonrpc", .str "2.0"), ("method", .str "session/input"),
          ("params", onAttach 2 [("data", .str (Base64.encode text.toUTF8.toList))])])
  -- a method serve does not have, answered at once
  let mark (id : Nat) : String := request id "session/zoom" (.obj [])
  let keys := (List.range (2 * maxInFlight)).map fun i => s!"k{i}."
  try
    let up ←
      attachUp e q 2 name
          s!"stty raw -echo; echo program-up; {untilExists e.dir gate}; exec cat > {shellQuote got}"
    let (large, _, filled) ← fill q 2 100
    let expected := large ++ String.join keys
    -- the first mark has room after the keys before it
    let (first, rest) := keys.splitAt (maxInFlight - 1)
    let pouring ← q.pour (first.map key ++ [mark 3] ++ rest.map key ++ [mark 4])
    let marked ← q.answer 3
    -- the path: serve, which would answer the last mark at once, reads no line that far
    discard <| nap ((← monotonicMs) + 500) 500
    let held := (← q.answersTo [4]).isEmpty
    IO.FS.writeFile gate ""
    let after ← q.answer 4
    let whole ←
      await s!"the program of {name} to read the burst" do
          return (← (System.FilePath.metadata got).toBaseIO).toOption.any
              (·.byteSize.toNat == expected.utf8ByteSize)
    let same := (← (readText got).toBaseIO).toOption == some expected
    discard <| IO.wait pouring
    expect
        (up && filled && errorOf marked == some "-32601" && held &&
          errorOf after == some "-32601" &&
          same)
        s!"serve reads no more input while more keys than may wait are sent to a program that reads \
          nothing, and once it reads, every key reaches it, in order, and serve answers the request \
          after them ({up}, {filled}, {errorOf marked}, held={held}, {errorOf after}, {whole}, \
          {same})"
  finally
    e.killAll #[name]
    reapOrKill q.child 1000

/-- Once its input ended, `serve` waits no longer than `Client.replySilenceMs` for a program that
reads nothing: the control that waits for it is answered that no answer came, the attach's last
update says that it closed, and `serve` exits 0, while the session runs on. -/
private def deafProgram (e : Env) : IO Unit := do
  let name := "deaf"
  let q ← Peer.ready e "deaf-suite"
  try
    let up ← attachUp e q 2 name "stty raw -echo; echo program-up; exec sleep 600"
    let (_, last, filled) ← fill q 2 100
    q.input.set none
    let rc ← waitOrKill q.child hangMs
    let _ ← await "the output of serve to end" q.ended.get
    let typed := (← q.answersTo [last]).head?.map (·.2)
    let closed := (← q.outputs 2).any fun params => (at? params ["closed"]).isSome
    let runs := (← e.info name "pid").isSome
    expect
        (up && filled && rc == some 0 && errorText typed == rendered unconfirmed && closed && runs)
        s!"once its input ended, serve gives up on a program that reads nothing: it answers the \
          control that waits for it that no answer came, closes the attach and exits 0, the session \
          running on ({up}, {filled}, {rc}, {errorText typed}, {closed}, {runs})"
  finally
    e.killAll #[name]
    reapOrKill q.child 1000

/-- An attach to a session on a host takes each of the host's answers for the control it is of, in
whatever order they come: a size and a line typed at once, as the host lets the attach in, both
reach the far session, and each has its own answer, though the host gives that of the line first and
then, for the size, an error of its own; and the attach goes on. The host is a transport that runs
this checkout's `linger` in a directory of its own and gives the answers of the requests 4 and 5,
the first two controls the bridge writes it, so. -/
private def swappedAnswers (e : Env) : IO Unit := do
  let far : Env := { e with dir := s!"{e.dir}/far" }
  let (home, transport) := (s!"{e.dir}/home", s!"{e.dir}/transport")
  let own : ExactJSON.RPC.Error := { code := -32803, message := "the size alone" }
  let late := "{\"error\":" ++ ExactJSON.Value.render own.value ++ ",\"id\":4,\"jsonrpc\":\"2.0\"}"
  makeClosed far.dir
  IO.FS.createDirAll s!"{home}/.config/linger"
  writeProgram transport
      (s!"#!/bin/sh\nshift\nLINGER_DIR={shellQuote far.dir} {shellQuote e.bin} \"$@\" |\n" ++
        "while IFS= read -r line; do\n" ++
        "  case \"$line\" in\n" ++
        "    '{\"id\":4,'*) ;;\n" ++
        "    '{\"id\":5,'*) printf '%s\\n%s\\n' \"$line\" " ++
        shellQuote late ++
        " ;;\n" ++
        "    *) printf '%s\\n' \"$line\" ;;\n" ++
        "  esac\n" ++
        "done\n")
  IO.FS.writeFile s!"{home}/.config/linger/remotes" s!"far {transport}\n"
  let done := some ("done", "0")
  let q ← Peer.start e (extra := #[("HOME", some home)])
  try
    q.greet "host-suite"
    let (started, _, _) ←
      far.cli
          #["start", "wide", "/bin/sh", "-c",
            "stty -echo; echo program-up; while read -r line; do echo \"heard $line\"; done"]
    q.say (request 2 "session/attach" (named "wide@far"))
    let opened ← q.answer 2
    q.say ("\n".intercalate [sizeOn 2 10 100 30, typeOn 2 11 "one\r"])
    let line ← q.answer 11
    let size ← q.answer 10
    let heard ←
      await "the stream of attach 2 to show heard one" do
          return hasText (← q.stream 2) "heard one"
    let sized ←
      await "wide to be 100 by 30" do
          return (← far.info "wide" "cols") == some "100" && (← far.info "wide" "rows") == some "30"
    expect (started == 0 && answerOf opened == done && heard && sized)
        s!"a size and a line sent at once as a host lets an attach in both reach the far session \
          ({started}, {answerOf opened}, {heard}, {sized})"
    q.say (typeOn 2 12 "two\r")
    let next ← q.answer 12
    let on ←
      await "the stream of attach 2 to show heard two" do
          return hasText (← q.stream 2) "heard two"
    let closed := (← q.outputs 2).any fun params => (at? params ["closed"]).isSome
    expect
        (answerOf line == done && errorText size == rendered own && answerOf next == done && on &&
          !closed)
        s!"an attach to a session on a host gives each control its own answer, whichever the host \
          gives first, and goes on ({answerOf line}, {errorText size}, {answerOf next}, {on}, \
          closed={closed})"
  finally
    far.killAll #["wide"]
    reapOrKill q.child 1000

/-- Sends made many at once while the workers of their session are killed one after another, each as
soon as another number of them was answered: each is answered `done`, and the program reads what each
typed once. -/
private def sendsAcross (e : Env) : IO Unit := do
  let name := "sends"
  let typed := s!"{e.dir}/{name}.typed"
  let script := s!"stty raw -echo; echo up; exec cat > {shellQuote typed}"
  let word (id : Nat) : String := s!"<{id}>"
  let sorted (words : List String) : Array String := words.toArray.qsort (· < ·)
  let q ← Peer.ready e "sends-suite"
  try
    let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let up ← e.awaitCapture name "up"
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let killed ← IO.mkRef 0
    let mut sent : List String := []
    let mut refused : List (Nat × Option (String × String)) := []
    for k in [0:8] do
      let ids := List.range' (100 * (k + 1)) 50
      let before := (← q.lines.get).size
      q.pace.set do
          if (← q.lines.get).size == before + 6 * k + 1 then
            if (← Linger.Session.Suites.Crash.killWorker e holder).isSome then
              killed.modify (· + 1)
      discard <|
          q.pour
            (ids.map fun id =>
              request id "session/send"
                (named name [("data", .str (Base64.encode (word id).toUTF8.toList))]))
      let answers ← q.answerAll s!"serve's answers to {ids.length} sends made at once" ids
      refused :=
        refused ++
          ids.filterMap fun id =>
            let answer := answerOf (answers.lookup id)
            if answer == some ("done", "0") then none else some (id, answer)
      sent := sent ++ ids.map word
    let came ←
      await s!"the program of {name} to read what {sent.length} sends typed" do
          return (← readText typed).length ≥ (String.join sent).length
    let got :=
      ((← readText typed).splitOn ">").filterMap fun word =>
        if word.isEmpty then none else some (word ++ ">")
    expect
        (startRc == 0 && up && (← killed.get) == 8 && refused.isEmpty && came &&
          sorted got == sorted sent)
        s!"sends made many at once while the workers of their session are killed one after another \
          are each answered done, and the program reads what each typed once ({sent.length} sends, \
          {← killed.get} killed, answered {refused}, the same: {sorted got == sorted sent})"
  finally
    e.killAll #[name]
    reapOrKill q.child 1000

/-- The `session/screen/changed` notifications of the watch `id` the peer wrote after its line
`first`. -/
def Peer.screenUpdates (p : Peer) (id : Nat) (first : Nat) : IO (List Json) := do
  return ((← p.lines.get).toList.drop first).filterMap fun line =>
      (Json.parse line).toOption.filter fun message =>
        textAt? message ["method"] == some "session/screen/changed" &&
          textAt? message ["params", "subscription"] == some (toString id)

/-- Whether an update carries a row whose text is `text`. -/
def carries (text : String) (update : Json) : Bool :=
  match at? update ["params", "rows"] with
  | some (.arr rows) => rows.any fun row => textAt? row ["text"] == some text
  | _ => false

/-- Updates in turn: a client that reads slowly, while the session of the older of two screen
watches prints without end, so that the older watch has an update due at each of the writer's
turns, gets the younger watch's update once it is due within the writer's next turns, behind no
more of the older watch's updates than its pipe held. Each of the older watch's updates holds more
bytes than one read of the client's takes from its pipe, so that the writer takes its next turn only
once the client read most of the last. -/
private def turnsChecks (e : Env) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let count := (dir / "busy.count").toString
    -- a line of 35 runs of two letters, each in colours of its own, then four lines of it each
    -- with the count so far, and the count, then a hundredth of a second, without end
    let busy :=
      "L=$(j=0; while [ $j -lt 35 ]; do printf '\\033[38;5;%d;48;5;%dmab' $((16+j)) " ++
        "$((232+j%24)); j=$((j+1)); done); i=0; while :; do for k in 0 1 2 3; do i=$((i+1)); " ++
        s!"printf '%s\\033[0m%08d\\n' \"$L\" $i; done; echo $i > '{count}'; sleep 0.01; done"
    let quiet := "printf 'ready\\n'; read a; printf 'MARK\\n'; exec sleep 600"
    let start (id : Nat) (name program : String) : String :=
      request id "session/start"
        (.obj
          [("name", .str name), ("program", .str "/bin/sh"),
            ("args", .arr [.str "-c", .str program])])
    let q ← Peer.ready e "turns-suite"
    try
      q.say (start 2 "busy" busy)
      let _ ← q.answer 2
      q.say (start 3 "quiet" quiet)
      let _ ← q.answer 3
      let _ ← captureUntil q "quiet" "ready" 100
      q.say (request 4 "session/screen" (named "busy"))
      let older ← q.answer 4
      q.say (request 5 "session/screen" (named "quiet"))
      let younger ← q.answer 5
      -- the client reads its next line only once busy printed two more runs of lines since it
      -- last read
      let printed : IO (Option Nat) := do
        try
          return (← IO.FS.readFile count).trimAscii.toString.toNat?
        catch _ =>
          return none
      let mark ← IO.mkRef 0
      q.pace.set do
          let last ← mark.get
          discard <|
              waitFor 2000 do
                match ← printed with
                | some n =>
                  if n ≥ last + 8 then
                    mark.set n
                    return true
                  else
                    return false
                | none =>
                  return false
      -- the writer, ahead of the client, fills the client's pipe with busy's updates
      let reading := (← q.lines.get).size
      let filled ←
        await "4 of busy's updates while the client reads slowly" do
            return (← q.screenUpdates 4 reading).length ≥ 4
      let before := (← q.lines.get).size
      q.say
          (request 6 "session/send"
            (named "quiet" [("data", .str (Base64.encode "\r".toUTF8.toList))]))
      let sent ← q.answer 6
      let settled ←
        await "quiet's MARK, or 25 of busy's updates after it was typed" do
            return (← q.screenUpdates 5 before).any (carries "MARK") ||
                (← q.screenUpdates 4 before).length ≥ 25
      let after := ((← q.lines.get).toList.drop before).filterMap (Json.parse · |>.toOption)
      let ahead :=
        (after.takeWhile fun message =>
              !(textAt? message ["params", "subscription"] == some "5" &&
                  carries "MARK" message)).filter
          fun message =>
          textAt? message ["method"] == some "session/screen/changed" &&
            textAt? message ["params", "subscription"] == some "4"
      let marked := (← q.screenUpdates 5 before).any (carries "MARK")
      expect
          (answerOf older == some ("done", "0") && answerOf younger == some ("done", "0") &&
            filled &&
            answerOf sent == some ("done", "0") &&
            settled &&
            marked &&
            ahead.length < 25)
          s!"a younger watch's update, due, comes within the writer's next turns though the older watch has another due at each and the client reads slowly ({answerOf older}, {answerOf younger}, {filled}, {answerOf sent}, {marked}, {ahead.length} of busy's updates ahead)"
    finally
      q.pace.set (pure ())
      e.killAll #["busy", "quiet"]
      discard <| q.close

/-- A history watch that falls behind its session through a burst past what its daemon holds for
it, `outbufCap`, its `serve` stopped meanwhile, so that the daemon drops the output it owes the
watch and repaints the session once `serve` reads again: its lines and its counted gaps, in order,
are still each line that scrolled off, every line it reports in its own place and none twice. The
watch is a `serve` of its own, which the check stops (SIGSTOP) before the session's program
prints and continues (SIGCONT) once the session's screen shows the burst's last line. -/
private def stoppedWatch (e : Env) : IO Unit := do
  let name := "stopped-watch"
  let count := 80000
  -- each line of the burst is its number, zero-padded to 79 digits, a row of the 80-column screen
  let line (k : Nat) : String :=
    String.ofList (List.replicate (79 - (toString k).length) '0') ++ toString k
  let q ← Peer.ready e "stopped-suite"
  let halted ← IO.mkRef false
  try
    let (started, _, _) ←
      e.cli #["start", name, "/bin/sh", "-c", s!"read a; seq -f '%079g' 1 {count}; read b"]
    q.say (request 2 "session/history" (named name))
    let opened ← q.answer 2
    let held ←
      if ← Os.Shell.signalChild q.child.pid Os.Shell.sigstop then
        halted.set true
        await "the watch's serve to stop" (stopped q.child.pid)
      else
        pure false
    let (sent, _, _) ← e.cli #["send", name, "\r"]
    let printed ←
      await s!"the screen of {name} to show its burst's last line"
          (return has (← e.out #["capture", name]) (line count))
    if ← halted.get then
      discard <| Os.Shell.signalChild q.child.pid Os.Shell.sigcont
      halted.set false
    -- the echo's empty line, then each line but the last 23, which the 24-row screen still shows
    let places := count - 22
    let judged ← IO.mkRef (0, true, 0, false)
    let ended ←
      await s!"every line of {name}'s history, or its watch's end" do
          let notes :=
            (← q.notes "session/history/changed").filter fun note =>
              textAt? note ["params", "subscription"] == some "2"
          let (place, inPlace, gaps) :=
            notes.foldl
              (fun (place, inPlace, gaps) note =>
                let dropped := ((textAt? note ["params", "dropped"]).bind String.toNat?).getD 0
                let lines :=
                  match at? note ["params", "lines"] with
                  | some (.arr lines) => lines.map (textAt? · ["text"])
                  | _ => []
                let (place, inPlace) :=
                  lines.foldl
                    (fun (p, ok) text =>
                      (p + 1, ok && text == some (if p == 0 then "" else line p)))
                    (place + dropped, inPlace)
                (place, inPlace, gaps + dropped))
              (0, true, 0)
          let closed := notes.any fun note => (at? note ["params", "closed"]).isSome
          judged.set (place, inPlace, gaps, closed)
          return closed || place ≥ places
    let (place, inPlace, gaps, closed) ← judged.get
    expect
        (started == 0 && answerOf opened == some ("done", "0") && held && sent == 0 && printed &&
          ended &&
          !closed &&
          place == places &&
          inPlace &&
          gaps > 0)
        s!"a history watch whose serve stopped through a burst past its daemon's cap still carries each line that scrolled off, every line it reports in its own place and none twice ({answerOf opened}, {held}, {sent}, {printed}, {place} places of {places}, {gaps} dropped, {inPlace}, {closed})"
  finally
    if ← halted.get then
      discard <| Os.Shell.signalChild q.child.pid Os.Shell.sigcont
    e.killAll #[name]
    discard <| q.close

/-- A screen's watch outlives its session's worker, and a history's ends with it: with the worker
killed under both, no update closes the screen's watch, an update after the kill carries the line
the program prints next, and the grid its updates keep is then the screen `capture` prints; the
history's last update closes it, not done, since a new worker's repaint does not say how many rows
entered the history. -/
private def killedWatches (e : Env) : IO Unit := do
  let name := "watched-on"
  let q ← Peer.ready e "watched-suite"
  try
    let (started, _, _) ←
      e.cli
          #["start", name, "/bin/sh", "-c",
            "stty -echo; echo program-up; while read -r line; do echo \"heard $line\"; done"]
    let up ← e.awaitCapture name "program-up"
    q.say (request 2 "session/screen" (named name))
    let screen ← q.answer 2
    q.say (request 3 "session/history" (named name))
    let history ← q.answer 3
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let before := (← q.lines.get).size
    let killed ← Linger.Session.Suites.Crash.killWorker e holder
    let (sent, _, _) ← e.cli #["send", name, "go\r"]
    let closes (note : Json) : Bool := (at? note ["params", "closed"]).isSome
    let first : Grid :=
      ({} : Grid).set
        (match screen.bind (at? · ["result", "rows"]) with
        | some (.arr rows) => rows
        | _ => [])
    let agreed ←
      await s!"the screen watch of {name} to show heard go as its capture does, or to close" do
          let updates ← q.screenUpdates 2 0
          let grid := updates.foldl Grid.apply first
          return updates.any closes ||
              (has grid.text "heard go" && grid.text == (← e.out #["capture", name]))
    let shown := (← q.screenUpdates 2 before).any (carries "heard go")
    let closed := (← q.screenUpdates 2 0).any closes
    expect
        (started == 0 && up && answerOf screen == some ("done", "0") && killed.isSome &&
          sent == 0 &&
          agreed &&
          shown &&
          !closed)
        s!"a screen watch whose session's worker is killed goes on: an update after the kill carries what the program printed next, its grid is then what capture prints, and none closes it ({started}, {up}, {answerOf screen}, {killed.isSome}, {sent}, {agreed}, {shown}, closed={closed})"
    let logged : IO (List Json) := do
      return (← q.notes "session/history/changed").filter fun note =>
          textAt? note ["params", "subscription"] == some "3"
    let ended ← await s!"the history watch of {name} to close" (return (← logged).any closes)
    let answer := (← logged).getLast?.bind (textAt? · ["params", "closed", "answer"])
    expect (answerOf history == some ("done", "0") && ended && answer == some "notDone")
        s!"a history watch whose session's worker is killed ends with it: its last update closes it, not done ({answerOf history}, {ended}, {answer})"
  finally
    e.killAll #[name]
    reapOrKill q.child 1000

/-- A history watch through its session's resizes, its rows grown, then shrunk, then its columns
shrunk and grown, each by an attach that sizes the session, with 40 lines printed after each: its
lines and its counted gaps, in order, are still each line that scrolled off, as `capture --history`
prints them, every line it reports in its own place and none twice. The watch follows its session's
terminal at its size, so that the daemon restarts it at each resize, from the counts of the output
it was sent; the shrink pushes rows of the screen into the history that the watch was never sent as
output, which its restart reports, and none that a look reported before. -/
private def resizedWatch (e : Env) : IO Unit := do
  let name := "resized-watch"
  let script :=
    "stty -echo; echo resized-ready; i=0; while read a; do j=0; " ++
      "while [ $j -lt 40 ]; do i=$((i+1)); echo \"line $i\"; j=$((j+1)); done; done"
  let q ← Peer.ready e "resized-suite"
  try
    let (started, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let ready ← e.awaitCapture name "resized-ready"
    q.say (request 2 "session/history" (named name))
    let opened ← q.answer 2
    q.say (request 3 "session/attach" (named name))
    let attached ← q.answer 3
    let mut followed := true
    for (cols, rows, k) in
      ([(80, 30, 1), (80, 20, 2), (50, 20, 3), (80, 20, 4)] : List (Nat × Nat × Nat)) do
      q.say
          (request (10 + k) "session/resize"
            (onAttach 3 [("cols", .int cols), ("rows", .int rows)]))
      let resized ← q.answer (10 + k)
      let sized ←
        await s!"{name} to be {cols} by {rows}" do
            return (← e.info name "cols") == some (toString cols) &&
                (← e.info name "rows") == some (toString rows)
      q.say
          (request (20 + k) "session/send"
            (named name [("data", .str (Base64.encode "\r".toUTF8.toList))]))
      let sent ← q.answer (20 + k)
      let printed ← e.awaitCapture name s!"line {40 * k}"
      followed :=
        followed && answerOf resized == some ("done", "0") && sized &&
          answerOf sent == some ("done", "0") &&
          printed
    let places ← IO.mkRef ([] : List (Option String))
    let wanted ← IO.mkRef ([] : List String)
    let carried ←
      await s!"the history watch of {name} to carry what capture --history prints" do
          let read :=
            ((← q.notes "session/history/changed").filter fun note =>
                  textAt? note ["params", "subscription"] == some "2").flatMap
              fun note =>
              let gaps := ((textAt? note ["params", "dropped"]).bind String.toNat?).getD 0
              let kept :=
                match at? note ["params", "lines"] with
                | some (.arr lines) => lines.map (textAt? · ["text"])
                | _ => []
              List.replicate gaps none ++ kept
          places.set read
          let captured := (← e.out #["capture", "--history", name]).splitOn "\n"
          -- the history is what `capture --history` prints before the screen's 20 rows
          let history := captured.take (captured.length - 21)
          wanted.set history
          return history.any (· == "line 120") && read.length == history.length &&
              (read.zip history).all fun (place, line) => place.all (· == line)
    let read ← places.get
    let history ← wanted.get
    expect
        (started == 0 && ready && answerOf opened == some ("done", "0") &&
          answerOf attached == some ("done", "0") &&
          followed &&
          carried)
        s!"a history watch through its session's resizes, its rows grown and shrunk and its columns shrunk and grown, still carries each line that scrolled off, every line it reports in its own place and none twice ({answerOf opened}, {answerOf attached}, {followed}, {read.length} places of {history.length}, {(read.filter (·.isNone)).length} dropped)"
  finally
    e.killAll #[name]
    discard <| q.close

/-- An attach that sizes its session is sent no repaint when another attach resizes the session:
no synchronized update and no erasure of the saved lines (`ED 3`), only the output that follows,
since its own terminal lays the screen out and keeps its own history; nor is the attach whose size
the session takes. -/
private def sizedTypists (e : Env) : IO Unit := do
  let name := "sized-typists"
  let script := "seq -f 'row %g' 1 40; while read a; do echo \"typed $a\"; done"
  let q ← Peer.ready e "typists-suite"
  try
    let (started, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
    let ready ← e.awaitCapture name "row 40"
    q.say (request 2 "session/attach" (named name))
    let first ← q.answer 2
    q.say (request 3 "session/resize" (onAttach 2 [("cols", .int 80), ("rows", .int 24)]))
    let ownSize ← q.answer 3
    q.say (request 4 "session/attach" (named name))
    let second ← q.answer 4
    let painted ←
      await "each attach's stream to hold its repaint" do
          return hasBytes (← q.stream 2) Terminal.Render.syncEnd &&
              hasBytes (← q.stream 4) Terminal.Render.syncEnd
    let firstBefore := (← q.stream 2).size
    let secondBefore := (← q.stream 4).size
    q.say (request 5 "session/resize" (onAttach 4 [("cols", .int 100), ("rows", .int 30)]))
    let resized ← q.answer 5
    let sized ←
      await s!"{name} to be 100 by 30" do
          return (← e.info name "cols") == some "100" && (← e.info name "rows") == some "30"
    q.say
        (request 6 "session/input"
          (onAttach 4 [("data", .str (Base64.encode "mark\r".toUTF8.toList))]))
    let typed ← q.answer 6
    let seen ←
      await "each attach's stream to show typed mark" do
          return hasText (← q.stream 2) "typed mark" && hasText (← q.stream 4) "typed mark"
    let firstAll ← q.stream 2
    let secondAll ← q.stream 4
    let firstAfter := firstAll.extract firstBefore firstAll.size
    let secondAfter := secondAll.extract secondBefore secondAll.size
    let quiet (bytes : ByteArray) : Bool :=
      !hasBytes bytes Terminal.Render.syncBegin && !hasBytes bytes (Terminal.Render.csiNum 3 0x4A)
    expect
        (started == 0 && ready && answerOf first == some ("done", "0") &&
          answerOf ownSize == some ("done", "0") &&
          answerOf second == some ("done", "0") &&
          painted &&
          answerOf resized == some ("done", "0") &&
          sized &&
          answerOf typed == some ("done", "0") &&
          seen &&
          quiet firstAfter &&
          quiet secondAfter)
        s!"an attach that sizes its session is sent no repaint and no erasure of the saved lines when another attach resizes the session, only the output after, and nor is the attach that resized ({answerOf ownSize}, {painted}, {answerOf resized}, {sized}, {seen}, {quiet firstAfter}, {quiet secondAfter})"
  finally
    e.killAll #[name]
    discard <| q.close

/-- The line a resume offers, through `serve`, once the resumed shell comes to its prompt, for which
it waits until the suite lets it (`Env.resumeKeeping`): an attach whose subscriber sized the session
types it once, and so does a table, once its subscriber did, before which it is given none; and an
attach whose subscriber typed a key first types none of it. -/
private def offeredAttaches (e : Env) : IO Unit := do
  let line := "make -C 'a b'"
  let names := ["offered", "offered-table", "offered-typed"]
  let q ← Peer.ready e "offered-suite"
  let input (id on : Nat) (text : String) : IO Bool := do
    q.say
        (request id "session/input"
          (onAttach on [("data", .str (Base64.encode text.toUTF8.toList))]))
    return answerOf (← q.answer id) == some ("done", "0")
  try
    let kept ←
      names.mapM fun name => do
          IO.FS.writeBinFile s!"{e.dir}/{name}.ckpt"
              (Linger.Session.Checkpoint.saveBytes
                ⟨Terminal.Vt.Vt.init 80 24, e.dir, [("ran", line)], none⟩)
          return (← e.resumeKeeping name (waits := true)).2
    q.say (request 2 "session/attach" (named "offered"))
    q.say (request 3 "session/table" (named "offered-table"))
    q.say (request 4 "session/attach" (named "offered-typed"))
    let opened ← [2, 3, 4].allM fun id => return answerOf (← q.answer id) == some ("done", "0")
    q.say (request 5 "session/resize" (onAttach 2 [("cols", .int 90), ("rows", .int 30)]))
    let sized := answerOf (← q.answer 5) == some ("done", "0")
    let before ← input 6 4 "z"
    q.say (request 12 "session/resize" (onAttach 4 [("cols", .int 90), ("rows", .int 30)]))
    let before := before && answerOf (← q.answer 12) == some ("done", "0")
    for path in kept do
      IO.FS.removeFile s!"{path}.gate"
    let given (nth : Nat) (text : String) : IO Bool := awaitKept (kept.getD nth "") text
    let offered ← given 0 (pasted line)
    let waits := (← e.awaitCapture "offered-table" "up$") && (← keptText (kept.getD 1 "")).isEmpty
    q.say (request 11 "session/resize" (onAttach 3 [("cols", .int 90), ("rows", .int 30)]))
    let tabled := answerOf (← q.answer 11) == some ("done", "0") && (← given 1 (pasted line))
    let typed := (← input 7 2 "x") && (← input 8 3 "x")
    let once := (← given 0 (pasted line ++ "x")) && (← given 1 (pasted line ++ "x"))
    expect (opened && sized && offered && waits && tabled && typed && once)
        s!"through serve, an attach whose subscriber sized the session types the line a resume \
          offers once, and so does a table, once its subscriber sized it ({opened}, {sized}, \
          {waits}, {(← kept.mapM keptText).map String.quote})"
    let prompted ← await "stream 4 to show the prompt" (return hasText (← q.stream 4) "up$")
    let after := (← input 9 4 "x") && (← given 2 "zx") && (← input 10 4 "y") && (← given 2 "zxy")
    expect (opened && before && prompted && after)
        s!"through serve, an attach whose subscriber typed first types none of the line a resume offers ({opened}, {before}, {prompted}, {(← keptText (kept.getD 2 "")).quote})"
  finally
    e.killAll names.toArray
    discard <| q.close

/-- Once its input ends, `serve` writes the response of every line it read, each once its requests
answer, then exits: two waits on a session that ends only once the suite types a line, input ending
while both wait, each get the session's ending, program 4, and `serve` exits 0. -/
private def owedChecks (e : Env) : IO Unit := do
  let q ← Peer.ready e "owed-suite"
  let answered (id : Nat) : IO Bool := do
    return (← q.lines.get).any fun line =>
        match Json.parse line with
        | .ok message => textAt? message ["id"] == some (toString id)
        | .error _ => false
  try
    q.say
        (request 2 "session/start"
          (.obj
            [("name", .str "owed"), ("program", .str "/bin/sh"),
              ("args", .arr [.str "-c", .str "read line; exit 4"])]))
    let started ← q.answer 2
    q.say (request 3 "session/wait" (named "owed"))
    q.say (request 4 "session/wait" (named "owed"))
    q.input.set none
    -- the path: input ended while both waits were owed
    let owed := !(← answered 3) && !(← answered 4)
    let (sent, _, _) ← e.cli #["send", "owed", "go\n"]
    let first ← q.answer 3
    let second ← q.answer 4
    let rc ← waitOrKill q.child hangMs
    expect
        (answerOf started == some ("done", "0") && owed && sent == 0 &&
          answerOf first == some ("program", "4") &&
          answerOf second == some ("program", "4") &&
          rc == some 0)
        s!"once its input ends, serve writes the response of every line it read, each once its requests answer, then exits 0 ({answerOf started}, {owed}, {sent}, {answerOf first}, {answerOf second}, {rc})"
  finally
    e.killAll #["owed"]
    reapOrKill q.child 1000

/-- How long the clock's probe writes nothing before its clock ticks (`noticeProbe`): short, so
that a check sees the clock tick without waiting `Patience.noticeMs` for each tick. -/
private def probeQuietMs : Nat := 200

/-- The clock's probe: `serve` on the probe's standard streams, as `Shell.run` serves, in the
namespace `dir` with the linger executable `bin`, but with a clock that ticks once the connection
wrote nothing for `ms` (`run`'s `noticeMs`) rather than `Patience.noticeMs`; it exits with the
code of what serving found. -/
def noticeProbe (dir bin ms : String) : IO UInt32 := do
  let some ms := ms.toNat? | return 98
  let env : Linger.App.Api.Env :=
    { dirs := { sockets := dir, state := dir }, client := "notice-probe", exe := bin }
  return Linger.App.cli.code (Linger.App.cli.answer (← Linger.App.Serve.Shell.run env ms))

/-- `serve`'s clock, in the probe whose clock ticks once its connection wrote nothing for
`probeQuietMs` (`noticeProbe`), as the program's does for `Patience.noticeMs` (`Shell.run`): while
the lines it read have yet to be answered, a session's start and then a wait for the session,
which ends once the suite sends it a line, the connection writes the notice `Effect.pending`
writes, again and again but never twice within the probe's interval, then the wait's answer
(`pending_noticed`); once every line it read was answered it writes none, over five of the probe's
intervals; and once its input ends it exits 0, its clock ended with it. -/
private def noticeChecks (e : Env) : IO Unit := do
  let child0 ←
    spawnGuarded
        { cmd := (← IO.appPath).toString,
          args := #["--notice-probe", e.dir, e.bin, toString probeQuietMs], cwd := some e.home,
          env := e.procEnv, stdin := .piped, stdout := .piped, stderr := .piped }
  let (handle, child) ← child0.takeStdin
  let q ← Peer.of child handle
  let notice := (Effect.line? Effect.pending).map ExactJSON.Value.render
  -- the numbers of the probe's lines that are the notice, so far
  let notices : IO (List Nat) := do
    return (← q.lines.get).toList.zipIdx.filterMap fun (line, n) =>
        if some line == notice then some n else none
  try
    q.greet "notice-suite"
    let began ← Os.Shell.monotonicMs
    q.say
        (request 2 "session/start"
          (.obj
            [("name", .str "noticed"), ("program", .str "/bin/sh"),
              ("args", .arr [.str "-c", .str "read line; exit 5"])]))
    let started ← q.answer 2
    q.say (request 3 "session/wait" (named "noticed"))
    let heard ←
      await "two serve/pending notices while a wait awaits its answer" do
          return (← notices).length ≥ 2
    let (sent, _, _) ← e.cli #["send", "noticed", "go\n"]
    let waited ← q.answer 3
    let took := (← Os.Shell.monotonicMs) - began
    let answers (line : String) : Bool :=
      match Json.parse line with
      | .ok message => textAt? message ["id"] == some "3"
      | .error _ => false
    let answeredAt := ((← q.lines.get).toList.findIdx? answers).getD 0
    let before := (← notices).length
    expect
        (answerOf started == some ("done", "0") && heard && sent == 0 &&
          answerOf waited == some ("program", "5") &&
          before ≤ took / probeQuietMs + 1)
        s!"while a wait awaits its answer, serve writes serve/pending each time it wrote nothing for its interval, never more often, then the wait's answer ({answerOf started}, {heard}, {sent}, {answerOf waited}, {before} notices in {took} ms)"
    -- kept as a window: once every line was answered, nothing marks the tick that would write a
    -- notice, and the window lasts five of the probe's intervals, so load can only make it miss one
    let late ←
      waitFor (5 * probeQuietMs) do
          return (← notices).any (· > answeredAt)
    expect (!late) s!"once every line serve read was answered, it writes no serve/pending ({late})"
    q.input.set none
    let rc ← waitOrKill child hangMs
    expect (rc == some 0) s!"once its standard input ends, serve with its clock exits 0 ({rc})"
  finally
    e.killAll #["noticed"]
    reapOrKill child 1000

/-- Once its input ends, `serve` ends its watches and writes the response of every line it read and
the end of every watch, then exits. In the check, input ends while an attach waits on its stopped
daemon for its answer, and while a screen and a history are open on another session. Once the
daemon resumes, the attach is answered `done`; the attach, the screen and the history each send
their last update, with `closed`; and `serve` exits 0. -/
private def endedChecks (e : Env) : IO Unit := do
  let q ← Peer.ready e "ended-suite"
  let watched := "ended-watched"
  let asked := "ended-asked"
  let daemon ← IO.mkRef (none : Option Os.Shell.Pin)
  let message? (id : Nat) : IO (Option Json) := do
    return (← q.lines.get).findSome? fun line =>
        (Json.parse line).toOption.filter fun message =>
          textAt? message ["id"] == some (toString id)
  let closedOf (method : String) (id : Nat) : IO Bool := do
    return (← q.notes method).any fun note =>
        textAt? note ["params", "subscription"] == some (toString id) &&
          (at? note ["params", "closed"]).isSome
  try
    let (startedWatched, _, _) ←
      e.cli #["start", watched, "/bin/sh", "-c", "printf ENDED-WATCHED; read line"]
    let (startedAsked, _, _) ← e.cli #["start", asked, "/bin/sh", "-c", "read line"]
    q.say (request 2 "session/screen" (named watched))
    q.say (request 3 "session/history" (named watched))
    let screen ← q.answer 2
    let history ← q.answer 3
    daemon.set (← e.daemon asked)
    let halted ←
      match ← daemon.get with
      | some held =>
        if ← held.signal Os.Shell.sigstop then
          await s!"the daemon of {asked} to stop" (stopped held.pid)
        else
          pure false
      | none =>
        pure false
    q.say (request 4 "session/attach" (named asked))
    q.input.set none
    -- the path: input ended, and `serve` runs on, while the attach waits on its daemon, which
    -- cannot answer it stopped
    discard <| Os.Shell.nap ((← Os.Shell.monotonicMs) + 1000) 1000
    let owed := (← message? 4).isNone && (← q.child.tryWait).isNone
    if let some held← daemon.get then
      discard <| held.signal Os.Shell.sigcont
    let rc ← waitOrKill q.child hangMs
    let _ ← await "the output of serve to end" q.ended.get
    let attached ← message? 4
    let attachClosed ← closedOf "session/output" 4
    let screenClosed ← closedOf "session/screen/changed" 2
    let historyClosed ← closedOf "session/history/changed" 3
    expect
        (startedWatched == 0 && startedAsked == 0 && answerOf screen == some ("done", "0") &&
          answerOf history == some ("done", "0") &&
          halted &&
          owed &&
          answerOf attached == some ("done", "0") &&
          attachClosed &&
          screenClosed &&
          historyClosed &&
          rc == some 0)
        s!"once its input ends, serve answers an attach that waited on its daemon, sends the last update of the attach, a screen and a history, each with closed, then exits 0 ({answerOf screen}, {answerOf history}, {halted}, {owed}, {answerOf attached}, {attachClosed}, {screenClosed}, {historyClosed}, {rc})"
  finally
    if let some held← daemon.get then
      try
        discard <| held.signal Os.Shell.sigcont
      catch _ =>
        pure ()
      held.close
    e.killAll #[watched, asked]
    reapOrKill q.child 1000

/-- What a client opened on a session ends as the client closes it, and `serve` as its input ends,
though the session's daemon answers nothing all the while, as one that a signal stopped: each wait
of a follow on its session's daemon ends as its watch does. In the check, a screen, a history, an
attach and a table are opened twice over on a session, its daemon is stopped (SIGSTOP), and one more
of each is asked for, which waits for the daemon's answer; closing each of the second and the third
four, by `sessions/unsubscribe`, is answered `done`, and so are the requests that waited; and once
the input ends, with the first four open, each of them sends its last update, with `closed`, and
`serve` exits 0, as it does only once nothing follows a session, the daemon stopped still. -/
private def frozenChecks (e : Env) : IO Unit := do
  let q ← Peer.ready e "frozen-suite"
  let name := "frozen"
  let done := some ("done", "0")
  let kinds :=
    [("session/screen", "session/screen/changed"), ("session/history", "session/history/changed"),
      ("session/attach", "session/output"), ("session/table", "session/table/changed")]
  -- the four, asked for under the ids from `first` on
  let ask (first : Nat) : IO Unit :=
    for ((method, _), i) in kinds.zipIdx do
      q.say (request (first + i) method (named name))
  let answers (first count : Nat) : IO (List (Option (String × String))) :=
    (List.range' first count).mapM fun id => answerOf <$> q.answer id
  let (kept, closed, late, closing) := (10, 20, 30, 40)
  try
    let (started, _, _) ← e.cli #["start", name, "/bin/sh", "-c", "printf FROZEN; read line"]
    ask kept
    ask closed
    let opened := (← answers kept 4) ++ (← answers closed 4)
    let judged ←
      e.withDaemon name fun held => do
          try
            let halted ←
              if ← held.signal sigstop then
                await s!"the daemon of {name} to stop" (stopped held.pid)
              else
                pure false
            ask late
            -- the path: the last four wait for the answer of a daemon that gives none
            discard <| nap ((← monotonicMs) + 500) 500
            let waited :=
              (← q.lines.get).all fun line =>
                match Json.parse line with
                | .ok message =>
                  (List.range' late 4).all fun id => textAt? message ["id"] != some (toString id)
                | .error _ => true
            for (id, i) in (List.range' closed 4 ++ List.range' late 4).zipIdx do
              q.say
                  (request (closing + i) "sessions/unsubscribe" (.obj [("subscription", .int id)]))
            let closes ← answers closing 8
            let lates ← answers late 4
            q.input.set none
            let rc ← waitOrKill q.child hangMs
            let still ← stopped held.pid
            return (halted && waited, closes ++ lates, rc, still)
          finally
            discard <| held.signal sigcont
    let _ ← await "the output of serve to end" q.ended.get
    let updates ←
      kinds.zipIdx.mapM fun ((_, method), i) => do
          return (← q.notes method).any fun note =>
              textAt? note ["params", "subscription"] == some (toString (kept + i)) &&
                textAt? note ["params", "closed", "answer"] == some "done"
    let (waited, answered, rc, still) := judged.getD (false, [], none, false)
    expect
        (started == 0 && opened.length == 8 && opened.all (· == done) && waited &&
          answered.length == 12 &&
          answered.all (· == done) &&
          updates.all id &&
          rc == some 0 &&
          still)
        s!"what follows a session whose daemon answers nothing ends as its client closes it, and, \
          once the input ends, sends its last update, closed, and serve exits 0, the daemon \
          stopped still ({opened}, waited={waited}, {answered}, updates {updates}, {rc}, \
          stopped={still})"
  finally
    e.killAll #[name]
    reapOrKill q.child 1000

/-- A `session/kill` of a session that a signal to its daemon ended waits, as `kill` does, for the
program, which ignores that signal and the hang-up and runs on (`kill_waits_for_program`): it is
unanswered once the daemon says in its log that it holds the name until the program has ended, as it
does five seconds after the signal (`Session.Disk.lateMs`), the program running on; and once a
second ends the program by force, both are answered `done`. -/
private def outlivedKills (e : Env) : IO Unit := do
  let q ← Peer.ready e "outlived-suite"
  let name := "outlived"
  let done := some ("done", "0")
  try
    let (startRc, _, _) ←
      e.cli #["start", name, "/bin/sh", "-c", "trap '' HUP TERM; echo up; exec sleep 1000"]
    let up ← e.awaitCapture name "up"
    let some served ← e.served name | throw (IO.userError s!"no daemon answered for '{name}'")
    try
      let some program ← e.program name | throw (IO.userError s!"no program of '{name}'")
      try
        let sent ← served.holder.signal 15
        let saved ←
          await s!"the daemon of {name} to say that a signal saved it"
              (return sent && (← e.info name "saved") == some "15")
        q.say (request 10 "session/kill" (named name))
        let answered : IO Bool :=
          return
            (← q.lines.get).any fun line =>
              match Json.parse line with
              | .ok message => textAt? message ["id"] == some "10"
              | .error _ => false
        let held ←
          await s!"the daemon of {name} to say that it holds the name for the program" do
              return (← answered) || has (← e.log name) "holds its name until its program has ended"
        let early ← answered
        let runs := (← program.alive) && !(← hasEnded program.pid)
        q.say (request 11 "session/kill" (named name))
        let first ← q.answer 10
        let second ← q.answer 11
        let ended := !(← program.alive) || (← hasEnded program.pid)
        expect
            (startRc == 0 && up && saved && held && !early && runs && answerOf first == done &&
              answerOf second == done &&
              ended)
            s!"session/kill of a session that a signal ended waits for the program, which runs \
              on, until a second ends that by force, and both are answered done (saved={saved}, \
              early={early}, ran={runs}, {answerOf first}, {answerOf second}, ended={ended})"
      finally
        program.close
    finally
      served.close
  finally
    e.killAll #[name]
    reapOrKill q.child 1000

/-- Once its input ends after its output closed, `serve` exits all the same, finding `refused`, as
once writing failed. In the check, `serve` writes to a fifo, which `cat` reads for the check; a
screen and a history are open on a session when `cat` goes, and then the input ends, so that the
first of the two last updates fails to be written and the other waits for a writer that stopped;
`serve` exits with the code of `refused`. -/
private def closedChecks (e : Env) : IO Unit := do
  let watched := "closed-watched"
  IO.FS.withTempDir fun dir => do
      let fifo := (dir / "output").toString
      let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
      let server0 ←
        spawnGuarded
            { cmd := "/bin/sh", args := #["-c", "exec \"$0\" serve > \"$1\"", e.bin, fifo],
              env := e.procEnv, stdin := .piped, stdout := .null, stderr := .null }
      let (handle, server) ← server0.takeStdin
      let reader ←
        IO.Process.spawn
            { cmd := "cat", args := #[fifo], stdin := .null, stdout := .piped, stderr := .piped }
      let q ← Peer.of reader handle
      try
        q.greet "closed-suite"
        let (started, _, _) ←
          e.cli #["start", watched, "/bin/sh", "-c", "printf CLOSED-WATCHED; read line"]
        q.say (request 2 "session/screen" (named watched))
        q.say (request 3 "session/history" (named watched))
        let screen ← q.answer 2
        let history ← q.answer 3
        -- the path: the reader of serve's output went before its input ended
        let killed ← Os.Shell.signalChild reader.pid 9
        let gone := killed && (← waitOrKill reader hangMs).isSome
        q.input.set none
        let rc ← waitOrKill server hangMs
        let refused := Linger.App.cli.code (Linger.App.cli.answer .refused)
        expect
            (made.exitCode == 0 && started == 0 && answerOf screen == some ("done", "0") &&
              answerOf history == some ("done", "0") &&
              gone &&
              rc == some refused)
            s!"once its input ends after its output closed, with a screen and a history open, serve exits {refused}, the code of refused ({made.exitCode}, {started}, {answerOf screen}, {answerOf history}, {gone}, {rc})"
      finally
        e.killAll #[watched]
        reapOrKill server 1000
        reapOrKill reader 1000

/-- `serve` reads HOME for the tmux-resurrect save its listings hold, and refuses at start one
that is not UTF-8, which names no path linger can open, on one line that names it, having written
nothing to its output: answering without the save would list less than there is. A shell sets the
variable, since no Lean string holds its bytes. -/
private def unreadableChecks (e : Env) : IO Unit := do
  let (rc, out, err) ← e.cliBytes #[] #[("HOME", "/nonexistent/\\377")] #["serve"]
  expect (rc == 1 && out.isEmpty && err == s!"linger: {Linger.Os.Env.unreadableWhy "HOME"}\n")
      s!"serve refuses a HOME that is not UTF-8 at start, writing nothing to its output \
        (rc={rc}: {err.trimAscii})"

/-- `serve` whose standard input cannot be read, a directory, ends as one whose input ended does,
finding `refused` and saying why, and waits on no read; and `serve` whose client takes nothing of
an answer longer than a pipe holds waits for it while its input is open, cutting no client that
reads slowly, and once its input ended gives up on its output after `Client.replySilenceMs` of
taking nothing, finding `refused`. -/
private def stalledChecks (e : Env) : IO Unit := do
  let refused := Linger.App.cli.code (Linger.App.cli.answer .refused)
  let unread ←
    spawnGuarded
        { cmd := "/bin/sh", args := #["-c", "exec \"$0\" serve < /", e.bin], cwd := some e.home,
          env := e.procEnv, stdin := .null, stdout := .null, stderr := .piped }
  let rc ← waitOrKill unread hangMs
  let said ← unread.stderr.readToEnd
  expect (rc == some refused && has said "standard input could not be read")
      s!"serve whose standard input cannot be read ends, finding refused, and says why ({rc}, {said.trimAscii})"
  let silence := Linger.Session.Shell.Client.replySilenceMs.toNatClampNeg
  let slow0 ←
    spawnGuarded
        { cmd := e.bin, args := #["serve"], cwd := some e.home, env := e.procEnv, stdin := .piped,
          stdout := .piped, stderr := .null }
  let (handle, slow) ← slow0.takeStdin
  let input ← IO.mkRef (some handle)
  try
    -- a request whose answer, which carries its id, is longer than a pipe holds
    let id := "".pushn 'i' 262144
    if let some handle← input.get then
      handle.putStr s!"\{\"jsonrpc\":\"2.0\",\"id\":\"{id}\",\"method\":\"no/such\"}\n"
      handle.flush
    let held ← waitProcess slow (silence + 2000)
    let closedAt ← Os.Shell.monotonicMs
    input.set none
    let rc ← waitOrKill slow (silence + hangMs)
    let took := (← Os.Shell.monotonicMs) - closedAt
    expect (held.isNone && rc == some refused && silence ≤ took + 1000)
        s!"serve whose client takes nothing of a long answer waits for it while its input is open, and once its input ended gives up after {silence} ms of taking nothing, finding refused ({held}, {rc}, {took} ms)"
  finally
    input.set none
    reapOrKill slow 1000

/-- A call of `serve` for which no thread can start, as under a limit of processes (RLIMIT_NPROC)
below what the user runs, is answered at once that linger failed, 125 (`cli.noThread`), saying
why, and `serve` lives on: once the limit is back, the next call is answered as ever, and the end
of its input ends it, 0. Linux's `prlimit` sets the limit of a running `serve` of the check's own;
a host without it measures no limit and skips the check (`expectMeasured`). -/
private def threadlessChecks (e : Env) : IO Unit := do
  let what :=
    "a call of serve for which no thread can start is answered at once that linger failed, \
      saying why, and serve answers the next call once one can, and ends 0"
  unless ← System.FilePath.pathExists prlimitPath do
    expectMeasured false true what
    return
  let q ← Peer.start e
  try
    q.greet "threadless-suite"
    let limits ← lowerNproc q.child.pid
    q.say (request 2 "sessions/list" (.obj []))
    let refused ← q.answer 2
    let restored ←
      match limits with
      | some (soft, hard) =>
        setNproc q.child.pid soft hard
      | none =>
        pure false
    q.say (request 3 "sessions/list" (.obj []))
    let listed ← q.answer 3
    let rc ← q.close
    let refusal := Linger.App.cli.answer Linger.App.cli.noThread
    let said := resultSaid refused
    expect
        (limits.isSome && restored &&
          answerOf refused == some (answerName refusal, toString refusal.code) &&
          said.any (has · "serve's answer: no thread can start now") &&
          answerOf listed == some ("done", "0") &&
          rc == some 0)
        s!"{what} ({answerOf refused}, said {said}, then {answerOf listed}, rc {rc})"
  finally
    reapOrKill q.child 1000

/-- The checks one `serve`, the peer, answers, in order, and its exit once its input ends. -/
private def peerChecks (e : Env) : IO Unit := do
  let p ← Peer.start e
  try
    handshake e p
    table p
    operations e p
    stubbornKills e p
    sameList e p
    refusals e p
    batches p
    ids p
    porcelainLines e p
    screenTable p
    historyLog p
    attachStream e p
    everySession e p
    movedChecks e
    starters e p
    resubscribe e p
    previousChecks e p
    killedWorker e
    stoppedWorker e
    unreadOutput e
    endedUnread e
    idleProgram e
    subscribeOnce e p
    roomChecks e
    sendsAcross e
    turnsChecks e
    stoppedWatch e
    killedWatches e
    resizedWatch e
    sizedTypists e
    offeredAttaches e
    owedChecks e
    noticeChecks e
    endedChecks e
    closedChecks e
    unreadableChecks e
    let rc ← p.close
    expect (rc == some 0) s!"once its standard input ends, serve exits 0 ({rc})"
  finally
    reapOrKill p.child 1000

/-- The suite: the peer's checks, and beside them (`together`) the hang-up checks, which wait out a
daemon's drain, the checks of an input that cannot be read and an output that takes nothing
(`stalledChecks`), which wait out a client's silence, the check of a call for which no thread can
start (`threadlessChecks`), that of a session whose daemon answers nothing (`frozenChecks`), that of
a kill of a session whose program outlives it (`outlivedKills`), that of a program that reads nothing
as input ends (`deafProgram`), which waits out the silence as well, and those of a session on a host
(`swappedAnswers`), each in a directory of their own (`Env.apart`), whose sessions no listing or
subscription of the peer's sees. -/
def run : IO UInt32 :=
  Env.suite "serve" fun e => do
    let hangUp ← e.apart "hangup"
    let stalled ← e.apart "stalled"
    let threadless ← e.apart "threadless"
    let frozen ← e.apart "frozen"
    let outlived ← e.apart "outlived"
    let deaf ← e.apart "deaf"
    let host ← e.apart "host"
    try
      together
          [hangUpChecks hangUp, peerChecks e, stalledChecks stalled, threadlessChecks threadless,
            frozenChecks frozen, outlivedKills outlived, deafProgram deaf, swappedAnswers host]
    finally
      e.endSessions

end Linger.App.Suites.Serve
