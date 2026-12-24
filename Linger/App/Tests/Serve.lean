module

import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Json
import Linger.App.CoreCode.Peer
import Linger.App.CoreCode.RemoteClient
import Linger.App.CoreCode.Serve
import Linger.Display.CoreCode.Listing
import ExactJSON.Solution.Read
import ExactJSON.Solution.Render
meta import Lean.Compiler.IR.CompilerM
meta import Lean.Compiler.IR.EmitUtil
meta import Lean.Elab.Command
meta import Linger.App.CoreCode.Codec
meta import Linger.App.CoreCode.Json
meta import Linger.App.CoreCode.Peer
meta import Linger.App.CoreCode.RemoteClient
meta import Linger.App.CoreCode.Serve
meta import Linger.Display.CoreCode.Listing
meta import ExactJSON.Solution.Read
meta import ExactJSON.Solution.Render

/-! Fixtures of the JSON `serve` reads and writes, through ExactJSON and its JSON-RPC: its base64,
what a connection answers each line, however it is spelled, the parse error's data, ExactJSON's
reason and where it stopped, the ids it echoes, a batch's one array, the handshake and a
subscription each a message of its own, a method's params as its codec reads them, and the lines it
writes, which hold no control character but their newline, nor a line or paragraph separator, and
are canonical; `ls --porcelain`'s records, whose flags are JSON booleans and counts JSON integers; a
control's keys, which go on as input frames and await their daemon's confirmation as keys; an
`info`'s answer to the controls it confirms, `done` to those of keys only when their daemon told no
more of their keys dropped than at its last answer, and else how many it dropped since, a count
split from its `done` kept for it, and `done` to those of no keys, sizes, whatever it told; what a
subscribe and each watch's call open, the watch of its kind, and when each is refused: a subscribe
while a subscription is open or under a watch's id, and a watch under the id of either or past
`maxWatches`, each answered `refused` and changing nothing; the writer's turns, first come, first
served: the update that came due first goes first, though its watch is the younger, another look
keeps a waiting turn's place, a turn taken leaves the one that waited longest, and a younger watch's
update goes within two turns though an older one has another due at each, the sessions table taking
its turn as a watch does; a table's turn, which each look queues whether or not it found another
grid, so that the writer reads no grid, and whose flush sends nothing when the table's two grids are
one; a table's look, which draws anew only the rows its terminal changed and whose grid is the one
`Table.render` draws whole; the most rows a frame says its history holds, as many as the emulator's
scrollback keeps; a table's colours, pens, cells, rows and grids compared with direct
calls, each one exactly when its derived equality finds them one; and the compiled code of those
calls, which makes and applies no closure, allocates no cell and changes no reference count, and
through which a frame and its flush compare rows and grids, calling no derived equality; and
serve-table 2's peer, which reads `serve`'s messages as JSON-RPC 2.0 states a response and a
notification: it answers the pane's control once `serve` answered the request it handed it, and
does nothing with a message with no `jsonrpc`, an answer of its table's request whose error is no
error object or a request of `serve`'s, though it is of `session/table/changed`. -/

namespace Linger.App.Tests.Serve

open ExactJSON.RPC (request notification)
open Linger.App.Serve

-- base64: what `encode` writes `decode` reads back, at every length mod 3
#guard
  (List.range 7).all fun n =>
    let bytes := (List.range n).map fun i => UInt8.ofNat (i * 97 + 251)
    Base64.decode (Base64.encode bytes).toList == some bytes

#guard Base64.encode "hello\r".toUTF8.toList == "aGVsbG8N"

#guard Base64.decode "aGVsbG8K".toList == some "hello\n".toUTF8.toList

#guard ["a", "ab=", "a===", "ab!c", "=AAA"].all fun text => (Base64.decode text.toList).isNone

/-- The lines a connection at `s` writes when it reads `text` as a line, as `serve` reads it. -/
def answers (s : State) (text : String) : List String :=
  (step s (.received (json.readLine text.toUTF8))).2.filterMap fun e =>
    e.line?.map ExactJSON.Value.render

/-- The methods of the requests a connection at `s` performs when it reads `text` as a line. -/
def performed (s : State) (text : String) : List String :=
  (step s (.received (json.readLine text.toUTF8))).2.filterMap fun
    | .perform _ method .. => some method
    | _ => none

/-- A connection that is ready: its handshake is done. -/
def ready : State := { stage := .ready "1" }

/-- The response to a request with this id, in this text, whose error is this error object. -/
def refusal (id error : String) : String :=
  "{\"error\":" ++ error ++ ",\"id\":" ++ id ++ ",\"jsonrpc\":\"2.0\"}"

/-- The error of a request before the handshake ends. -/
def early : String := "{\"code\":-32002,\"message\":\"not initialized\"}"

/-- JSON-RPC's invalid request, -32600. -/
def invalid : String := "{\"code\":-32600,\"message\":\"Invalid Request\"}"

/-- JSON-RPC's method not found, -32601. -/
def unknown : String := "{\"code\":-32601,\"message\":\"Method not found\"}"

/-- JSON-RPC's parse error, -32700, whose data says why reading stopped and at which byte. -/
def unparsed (why : String) (offset : Nat) : String :=
  refusal "null"
    ("{\"code\":-32700,\"data\":{\"message\":\"" ++ why ++ "\",\"offset\":" ++ toString offset ++
      "},\"message\":\"Parse error\"}")

-- a request before the handshake is answered as early, with its id
#guard
  answers State.init "{\"id\":7,\"jsonrpc\":\"2.0\",\"method\":\"sessions/list\"}" ==
    [refusal "7" early]

-- a line is the value ExactJSON reads it as, however it is spelled: with whitespace, its keys out
-- of order, a line separator as itself or an escape in uppercase
#guard
  ["{\"id\":7,\"jsonrpc\":\"2.0\",\"method\":\"sessions/list\"}",
        "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"sessions/list\"}",
        "{\"id\": 7,\"jsonrpc\":\"2.0\",\"method\":\"sessions/list\"}",
        " {\"id\":7,\"jsonrpc\":\"2.0\",\"method\":\"sessions/list\"}\r",
        "{\"id\":7,\"jsonrpc\":\"2.0\",\"method\":\"sessions\\u002Flist\"}"].all
    fun text => performed ready text == ["sessions/list"]

#guard
  ["{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"a\u2028b\"}",
        "{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"\\u007F\"}"].all
    fun text => answers ready text == [refusal "1" unknown]

-- a notification gets no response
#guard answers State.init "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\"}" == []

/-- `n` arrays, each in the one before. -/
def nested (n : Nat) : String :=
  String.join (List.replicate n "[") ++ String.join (List.replicate n "]")

-- a line that is no JSON text gets the parse error, with id null, and its data ExactJSON's reason
-- and where it stopped: a blank line, whitespace alone, a key twice, text after the value, and
-- arrays nested deeper than linger reads
#guard answers ready "" == [unparsed "the text ends early" 0]

#guard answers ready "  \t\r" == [unparsed "the text ends early" 4]

#guard
  answers ready "{\"id\":1,\"id\":2,\"jsonrpc\":\"2.0\",\"method\":\"m\"}" ==
    [unparsed "the table already has this name" 11]

#guard
  answers ready "{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"m\"} x" ==
    [unparsed "no JSON text goes on with this byte" 38]

#guard
  answers ready (nested (Linger.Display.Listing.depth + 1)) ==
    [unparsed s!"values nested deeper than {Linger.Display.Listing.depth} are refused"
        Linger.Display.Listing.depth]

-- a value that is no request object is an invalid request, with id null: no `jsonrpc`, an id that
-- is an array, and the empty batch
#guard
  ["{\"id\":3,\"method\":\"m\"}", "{\"id\":[1],\"jsonrpc\":\"2.0\",\"method\":\"m\"}", "[]"].all
    fun text => answers ready text == [refusal "null" invalid]

-- arrays nested as deep as linger reads are read: a batch of one value that is no request
#guard answers ready (nested Linger.Display.Listing.depth) == ["[" ++ refusal "null" invalid ++ "]"]

-- a request's id comes back as it gave it: null, a string, an integer, or a decimal of its exact
-- value; a member JSON-RPC does not define is ignored
#guard
  answers ready "{\"id\":null,\"jsonrpc\":\"2.0\",\"method\":\"m\"}" == [refusal "null" unknown]

#guard
  answers ready "{\"id\":\"x\",\"jsonrpc\":\"2.0\",\"method\":\"m\"}" == [refusal "\"x\"" unknown]

#guard answers ready "{\"id\":1.0,\"jsonrpc\":\"2.0\",\"method\":\"m\"}" == [refusal "1.0" unknown]

#guard answers ready "{\"id\":1.50,\"jsonrpc\":\"2.0\",\"method\":\"m\"}" == [refusal "1.5" unknown]

#guard
  answers ready "{\"extra\":1,\"id\":4,\"jsonrpc\":\"2.0\",\"method\":\"m\"}" ==
    [refusal "4" unknown]

-- a batch gets one array of its members' responses, in order, and none of its notifications
#guard
  answers ready
      "[{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"m\"},2,{\"jsonrpc\":\"2.0\",\"method\":\"n\"}]" ==
    ["[" ++ refusal "1" unknown ++ "," ++ refusal "null" invalid ++ "]"]

-- the handshake and a subscription are each a message of its own, and a batch's is refused
#guard
  answers ready "[{\"id\":5,\"jsonrpc\":\"2.0\",\"method\":\"sessions/subscribe\"}]" ==
    ["[" ++
        refusal "5"
          ("{\"code\":-32600,\"data\":\"" ++ alone ++ "\",\"message\":\"Invalid Request\"}") ++
        "]"]

-- params the method's codec does not read are invalid params, its reason their data; a member the
-- method does not define is ignored, and the request is performed
#guard
  answers ready
      "{\"id\":4,\"jsonrpc\":\"2.0\",\"method\":\"session/resize\",\"params\":{\"cols\":80.0,\"name\":\"x\",\"rows\":24}}" ==
    [refusal "4"
        "{\"code\":-32602,\"data\":\"session/resize: cols: expected a natural number, found decimal 8e1\",\"message\":\"Invalid params\"}"]

#guard
  performed ready
      "{\"id\":4,\"jsonrpc\":\"2.0\",\"method\":\"session/kill\",\"params\":{\"force\":true,\"name\":\"x\"}}" ==
    ["session/kill"]

/-- The command line a method's params are a call of, as text; its codec's reason when it reads
none, and `none` for a call that is no command line's. -/
def called (method : String) (params : String) : Option String :=
  match (ExactJSON.Value.reader Linger.Display.Listing.depth).run params.toUTF8 with
  | .ok value =>
    match Method.reader.fromValue? (.tableOf [(method, value)]) with
    | .ok m => m.call?.map fun call => String.intercalate " " call.words
    | .error why => some why
  | .error _ => none

-- a method's params read as its codec reads them: its members, in any order, each of its type
#guard called "session/kill" "{\"name\":\"x\"}" == some "kill -- x"

#guard
  called "session/attach" "{\"command\":[\"vi\"],\"name\":\"x\",\"readOnly\":true}" ==
    some "attach --read-only -- x vi"

#guard
  called "session/attach" "{\"readOnly\":true, \"name\":\"x\", \"command\":[\"vi\"]}" ==
    some "attach --read-only -- x vi"

#guard called "sessions/list" "{}" == some "ls --porcelain --"

#guard called "session/kill" "{\"force\":true,\"name\":\"x\"}" == some "kill -- x"

-- `null` for a member left out and a member of another type are no params of the method; a
-- detach by subscription is no command line's
#guard
  called "sessions/list" "{\"names\":null}" ==
    some "sessions/list: names: expected an array, found null"

#guard
  called "session/resize" "{\"cols\":\"80\",\"name\":\"x\",\"rows\":24}" ==
    some "session/resize: cols: expected a natural number, found string \"80\""

#guard called "session/detach" "{\"subscription\":1}" == none

-- a call says why its params do not read as `Method.params` states them: the first key it must
-- give that it lacks, and else the first member that does not read, a table by its key
#guard called "session/kill" "{}" == some "session/kill: missing key \"name\""

#guard
  called "initialize" "{\"clientInfo\":1,\"protocolVersion\":\"1\"}" ==
    some "initialize: clientInfo: expected a table (clientInfo), found integer 1"

#guard
  called "initialize" "{\"clientInfo\":null,\"protocolVersion\":\"1\"}" ==
    some "initialize: clientInfo: expected a table (clientInfo), found null"

#guard
  called "initialize"
      "{\"capabilities\":[],\"clientInfo\":{\"name\":\"x\"},\"protocolVersion\":\"1\"}" ==
    some "initialize: capabilities: expected a table (capabilities), found array []"

#guard
  called "initialize" "{\"clientInfo\":{\"name\":1},\"protocolVersion\":\"1\"}" ==
    some "initialize: clientInfo: name: expected a string, found integer 1"

#guard
  called "initialize" "{\"clientInfo\":{},\"protocolVersion\":\"1\"}" ==
    some "initialize: clientInfo: missing key \"name\""

/-- The lines `chunks` end, as `serve` reads them (`json`), as text or `overlong`. -/
def ended (chunks : List String) : List String :=
  (chunks.foldl
      (fun (acc : json.L × List String) chunk =>
        let (next, got) := json.feed acc.1 chunk.toUTF8.toList
        (next,
          acc.2 ++
            got.map fun
              | .text bytes => (String.fromUTF8? (ByteArray.mk bytes.toArray)).getD "?"
              | .overlong => "overlong"))
      (json.start, [])).2

-- a line may come in pieces, and a chunk may end several
#guard ended ["{\"a\"", ":1}\n[]\n", "x"] == ["{\"a\":1}", "[]"]

-- a line past the cap is one overlong line, and the next one reads
#guard ended [String.ofList (List.replicate (lineCap + 5) 'a') ++ "\nok\n"] == ["overlong", "ok"]

#guard
  ended [String.ofList (List.replicate lineCap 'a') ++ "\n"] ==
    [String.ofList (List.replicate lineCap 'a')]

-- every line `serve` writes ends with its one newline and holds no control character, and no line
-- or paragraph separator, which ExactJSON escapes
#guard
  let out :=
    ExactJSON.RPC.response (.integer 1)
      (.ok
        (ExactJSON.toValue
          ({ answer := "done", code := 0,
             text? := some (String.ofList ((List.range 0xA0).map Char.ofNat) ++ "\u2028\u2029") } :
            Result)))
  (line out).endsWith "\n" &&
    (line out).toList.dropLast.all fun c =>
      0x20 ≤ c.toNat && !(0x7F ≤ c.toNat && c.toNat ≤ 0x9F) && c.toNat != 0x2028 &&
        c.toNat != 0x2029

-- `serve`'s lines are canonical: each is the canonical text of the value ExactJSON reads of it
#guard
  let out := ExactJSON.RPC.response (.integer 4) (.error (ExactJSON.RPC.parseError ⟨0, "x"⟩))
  let text := ((line out).dropEnd 1).copy
  match (ExactJSON.Value.reader Linger.Display.Listing.depth).run text.toUTF8 with
  | .ok value => ExactJSON.Value.render value == text
  | .error _ => false

-- `ls --porcelain`: a flag is a JSON boolean, a count a JSON integer, and other fields strings
#guard
  Linger.Display.Listing.porcelain
      [[("name", "w"), ("pid", "42"), ("running", "true"), ("cmd", "sh"), ("exit", "x")]] ==
    "{\"cmd\":\"sh\",\"name\":\"w\",\"pid\":42,\"running\":true}\n"

/-- A grid of one blank row, titled `title`. -/
def grid (title : String) : Table.Grid :=
  { rows := 1, cols := 1, lines := [[]], cursor := ⟨0, 0, true⟩, title }

/-- A ready connection that holds one table, read-only, which sent a frame of `grid ""` and whose
latest look found `latest`, with no turn queued. -/
def tableAt (latest : Table.Grid) : State :=
  { stage := .ready "2025-06-18"
    watches := [(.integer 1, .table true 1 (some (grid "")) latest {} {} (.near {}))] }

/-- The turn the writer takes next at `s`, when nothing else waits: the first queued. -/
def next (s : State) : Option Turn := (impl.turns s).head?

-- the writer reads a table's turn, not its grids: a table that took no look since the writer last
-- flushed it has no turn, whether or not its latest grid is the one its subscriber holds, and a
-- look queues its turn, whether or not the look found another grid
#guard [grid "", grid "t"].all fun latest => impl.turns (tableAt latest) == []

#guard
  [grid "", grid "t"].all fun latest =>
    impl.turns (step (tableAt (grid "")) (.tabled (.integer 1) { grid := latest })).1 ==
      [.watch (.integer 1)]

-- each path that gives a table a look queues its turn: a look, and the parting of its
-- conversation, which carries the last grid its session's program left; the flush that sends the
-- table its latest grid takes the turn, and so does its end
#guard
  [(step (tableAt (grid "")) (.tabled (.integer 1) { grid := grid "t" })).1,
        (step (tableAt (grid "")) (.parted (.integer 1) (some { grid := grid "t" }))).1].all
    fun s =>
    next s == some (.watch (.integer 1)) && impl.turns (step s (.flush (.integer 1))).1 == []

#guard
  impl.turns
      (step (step (tableAt (grid "t")) (.tabled (.integer 1) { grid := grid "t" })).1
          (.unwatched (.integer 1) .done {})).1 ==
    []

-- the flush of a table whose two grids are one takes its turn and sends nothing
#guard
  let looked := (step (tableAt (grid "")) (.tabled (.integer 1) { grid := grid "" })).1
  (step looked (.flush (.integer 1))).2.isEmpty &&
    impl.turns (step looked (.flush (.integer 1))).1 == []

/-- A screen of no lines, its cursor at the column `x` of the first row, and of no title. -/
def screenAt (x : Nat) : Screen := { lines := [], cursor := ⟨x, 0, true⟩, title := "" }

/-- A ready connection that holds two screen watches, 2 then 3, each told what it found last, a
blank screen, with no turn queued. -/
def twoScreens : State :=
  { stage := .ready "2025-06-18"
    watches :=
      [(.integer 2, .screen (screenAt 0) (screenAt 0)),
        (.integer 3, .screen (screenAt 0) (screenAt 0))] }

/-- `twoScreens` after a look of 3, then one of 2, each finding its cursor moved. -/
def bothDue : State :=
  reach twoScreens step
    [.watched (.integer 3) (screenAt 1) {}, .watched (.integer 2) (screenAt 1) {}]

/-- The turns the writer takes in `n` rounds from `s`, each giving watch 2 another look, which
moves its cursor, before the writer's turn. -/
def busyRounds : Nat → State → List Turn
  | 0, _ => []
  | n + 1, s =>
    let looked := (step s (.watched (.integer 2) (screenAt (n + 2)) {})).1
    match next looked with
    | some t => t :: busyRounds n (step looked t.event).1
    | none => busyRounds n looked

/-- A ready connection with the sessions table open and told the records it found, which hold
none, and a screen watch 2, told what it found, with no turn queued. -/
def tableAndWatch : State :=
  { stage := .ready "2025-06-18", open? := some (.integer 5), toldRecords := some [],
    latestRecords := some [], watches := [(.integer 2, .screen (screenAt 0) (screenAt 0))] }

/-- `tableAndWatch` after a look of watch 2, then a listing that found the session `w`. -/
def tableAfter : State :=
  reach tableAndWatch step
    [.watched (.integer 2) (screenAt 1) {}, .sampled (records [[("name", "w")]])]

-- first come, first served: the update that came due first is sent first, though its watch is
-- the younger
#guard next bothDue == some (.watch (.integer 3))

-- another look of a watch whose update waits keeps its place
#guard next (step bothDue (.watched (.integer 3) (screenAt 2) {})).1 == some (.watch (.integer 3))

-- taking a turn takes it off, and the next is the one that waited longest
#guard next (step bothDue (.flush (.integer 3))).1 == some (.watch (.integer 2))

-- every turn taken, none waits
#guard next (step (step bothDue (.flush (.integer 3))).1 (.flush (.integer 2))).1 == none

-- a younger watch's update is sent within two turns though the older has another due at each
#guard (busyRounds 4 bothDue).take 2 |>.contains (.watch (.integer 3))

-- the sessions table takes its turn as a watch does: its update, due after the watch's, waits
-- for it, then goes
#guard next tableAfter == some (.watch (.integer 2))

#guard next (step tableAfter (.flush (.integer 2))).1 == some .table

/-- A ready connection that holds a writable attach of this host's session under the id 1, whose
daemon has yet to confirm the controls `near` holds. -/
def attachAt (near : Near) : State :=
  { stage := .ready "2025-06-18"
    watches := [(.integer 1, .stream false {} [] (.near near))] }

/-- `session/resize` of the attach 1 to 80 columns and 24 rows, as the request `n`. -/
def resizing (n : Nat) : String :=
  "{\"id\":" ++ toString n ++ ",\"jsonrpc\":\"2.0\",\"method\":\"session/resize\",\"params\":" ++
    "{\"cols\":80,\"rows\":24,\"subscription\":1}}"

/-- What a connection at `s` hands the attach 1's connection when it reads `text` as a line: each
relay's messages, after whether a request awaits its daemon's confirmation of them. -/
def handed (s : State) (text : String) : List (Bool × List Session.Wire.Msg) :=
  (step s (.received (json.readLine text.toUTF8))).2.filterMap fun
    | .relay _ asker messages => some (asker.isSome, messages)
    | _ => none

/-- `session/input` of the attach 1 of the key `x`, as the request `n`. -/
def keying (n : Nat) : String :=
  "{\"id\":" ++ toString n ++ ",\"jsonrpc\":\"2.0\",\"method\":\"session/input\",\"params\":" ++
    "{\"data\":\"eA==\",\"subscription\":1}}"

/-- The controls the attach 1 at `s` awaits its daemon's confirmation of, each with whether it
carries keys: those the `info` in flight covers, then those after it. -/
def awaited (s : State) : Option (List (Id × Bool) × List (Id × Bool)) :=
  ((s.watching (.integer 1)).bind Watch.near?).map fun near =>
    (near.fenced.map fun c => (c.asker, c.keys), near.waiting.map fun c => (c.asker, c.keys))

/-- The control of the request `n`, a size, which carries no keys. -/
def resized (n : Nat) : Confirming := { asker := .integer n, keys := false }

/-- What a connection at `s` does when the attach 1's connection reads `msgs`. -/
def reading (s : State) (msgs : List Session.Wire.Msg) : State × List Effect :=
  step s (.read (.integer 1) (msgs.flatMap Session.Wire.encode) {})

/-- The lines a connection at `s` writes when the attach 1's connection reads `msgs`. -/
def heard (s : State) (msgs : List Session.Wire.Msg) : List String :=
  (reading s msgs).2.filterMap fun e => e.line?.map ExactJSON.Value.render

/-- What a connection at `s` hands the attach 1's connection when that connection reads `msgs`. -/
def refenced (s : State) (msgs : List Session.Wire.Msg) : List (List Session.Wire.Msg) :=
  (reading s msgs).2.filterMap fun
    | .relay _ _ messages => some messages
    | _ => none

/-- The line that answers the request `n` `done`. -/
def doneLine (n : Int) : String :=
  ExactJSON.Value.render (ExactJSON.RPC.response (.integer n) (.ok (result .done {})))

/-- The line that answers the request `n` with the error `e`. -/
def errorLine (n : Int) (e : ExactJSON.RPC.Error) : String :=
  ExactJSON.Value.render (ExactJSON.RPC.response (.integer n) (.error e))

-- a control of a writable attach of this host's session goes on its connection, followed by an
-- `info` when none is in flight, and is not answered yet
#guard answers (attachAt {}) (resizing 3) == []

#guard handed (attachAt {}) (resizing 3) == [(true, [.resize 80 24, .info])]

#guard
  awaited (step (attachAt {}) (.received (json.readLine (resizing 3).toUTF8))).1 ==
    some ([(.integer 3, false)], [])

-- keys go on as input frames, and the control awaits its daemon's confirmation as one of keys
#guard handed (attachAt {}) (keying 3) == [(true, [.input [120], .info])]

#guard
  awaited (step (attachAt {}) (.received (json.readLine (keying 3).toUTF8))).1 ==
    some ([(.integer 3, true)], [])

-- while an `info` is in flight, the next control goes on alone and waits for the next one
#guard handed (attachAt { fenced := [resized 3] }) (resizing 4) == [(true, [.resize 80 24])]

#guard
  awaited
      (step (attachAt { fenced := [resized 3] })
          (.received (json.readLine (resizing 4).toUTF8))).1 ==
    some ([(.integer 3, false)], [(.integer 4, false)])

-- the daemon's `done`, its answer to the `info`, answers the controls before it `done`, and an
-- `info` goes on to cover those after it
#guard
  heard (attachAt { fenced := [resized 3], waiting := [resized 4] }) [.infoReply [], .done] ==
    [doneLine 3]

#guard
  refenced (attachAt { fenced := [resized 3], waiting := [resized 4] }) [.infoReply [], .done] ==
    [[.info]]

#guard
  awaited
      (reading (attachAt { fenced := [resized 3], waiting := [resized 4] })
          [.infoReply [], .done]).1 ==
    some ([(.integer 4, false)], [])

-- a read without the `done` answers nothing, and an ending before it answers the controls that their
-- daemon did not confirm them
#guard heard (attachAt { fenced := [resized 3] }) [.output [65]] == []

#guard
  (heard (attachAt { fenced := [resized 3] }) [.exited 0, .done]).head? ==
    some (errorLine 3 unconfirmed)

-- at the cap, a control is refused and nothing goes on the connection
#guard
  answers
      (attachAt { fenced := [resized 0], waiting := (List.range 63).map fun n => resized (n + 1) })
      (resizing 99) ==
    [errorLine 99 nearFull]

#guard
  handed
      (attachAt { fenced := [resized 0], waiting := (List.range 63).map fun n => resized (n + 1) })
      (resizing 99) ==
    []

-- in a batch, a control is refused, since the batch's response would wait on its daemon
#guard
  answers (attachAt {}) ("[" ++ resizing 3 ++ "]") ==
    ["[" ++ errorLine 3 (refused controlAlone) ++ "]"]

#guard handed (attachAt {}) ("[" ++ resizing 3 ++ "]") == []

-- a notification goes on the connection and awaits nothing
#guard
  handed (attachAt {})
      ("{\"jsonrpc\":\"2.0\",\"method\":\"session/resize\",\"params\":" ++
        "{\"cols\":80,\"rows\":24,\"subscription\":1}}") ==
    [(false, [.resize 80 24])]

/-- What a connection at `s` comes to when it reads `text` as a line. -/
def after (s : State) (text : String) : State := (step s (.received (json.readLine text.toUTF8))).1

/-- `sessions/subscribe`, as the request `n`. -/
def subscribing (n : Nat) : String :=
  "{\"id\":" ++ toString n ++ ",\"jsonrpc\":\"2.0\",\"method\":\"sessions/subscribe\"}"

/-- `sessions/unsubscribe` of the subscription `key`, as the request `n`. -/
def unsubscribing (n key : Nat) : String :=
  "{\"id\":" ++ toString n ++ ",\"jsonrpc\":\"2.0\",\"method\":\"sessions/unsubscribe\"," ++
    "\"params\":{\"subscription\":" ++
    toString key ++
    "}}"

/-- A request `n` of the method `method` for the session `target`, read-only when `readOnly`. -/
def asking (n : Nat) (method target : String) (readOnly : Bool := false) : String :=
  "{\"id\":" ++ toString n ++ ",\"jsonrpc\":\"2.0\",\"method\":\"" ++ method ++
    "\",\"params\":{\"name\":\"" ++
    target ++
    "\"" ++
    (if readOnly then ",\"readOnly\":true}}" else "}}")

/-- The line that answers the request `n` `refused`. -/
def refusedLine (n : Int) : String :=
  ExactJSON.Value.render (ExactJSON.RPC.response (.integer n) (.ok (result .refused {})))

/-- What a connection at `s` holds, as its machine reads it: its subscription, the ids of its
watches, its turns, its next ticket and how many lines wait for their responses. -/
def holding (s : State) : Option Id × List Id × List Turn × Nat × Nat :=
  (impl.subscription s, s.watches.map (·.1), impl.turns s, s.nextTicket, s.pending.length)

/-- The watch a connection at `s` holds under `n`, while it is asked for: a screen's or a
history's, or an attach or a table, read-only or not, of which host; `open` once it is open. -/
def kindAt (s : State) (n : Int) : Option String :=
  (impl.watching s (.integer n)).map fun
    | .asked history => s!"asked {history}"
    | .attaching readOnly host => s!"attaching {readOnly} {host}"
    | .tabling readOnly host _ => s!"tabling {readOnly} {host}"
    | _ => "open"

/-- A ready connection with the subscription 5 open. -/
def subscribed : State := after ready (subscribing 5)

/-- A ready connection that asked for a screen watch under the id 6. -/
def screening : State := after ready (asking 6 "session/screen" "a")

-- a subscribe opens the sessions table under its id, and asks for its listing
#guard performed ready (subscribing 5) == ["sessions/subscribe"]

#guard impl.subscription subscribed == some (.integer 5)

-- a subscribe while a subscription is open, under another id or its own, and one under a watch's
-- id are answered `refused`, perform nothing and change nothing: the subscription and the watches
-- stay as they were
#guard
  [(subscribed, 6), (subscribed, 5), (screening, 6)].all fun (s, n) =>
    answers s (subscribing n) == [refusedLine n] && performed s (subscribing n) == [] &&
      holding (after s (subscribing n)) == holding s

-- once the subscription closed, a subscribe under the id refused opens
#guard
  impl.subscription (after (after subscribed (unsubscribing 7 5)) (subscribing 6)) ==
    some (.integer 6)

-- each watch's call opens the watch of its kind, under its id: a screen's and a history's asked
-- for, and an attach and a table, read-only as the request is, of the host its target names
#guard
  [("session/screen", "a", false, "asked false"), ("session/history", "a", false, "asked true"),
        ("session/attach", "a", true, "attaching true none"),
        ("session/attach", "a@h", false, "attaching false (some h)"),
        ("session/table", "a@h", true, "tabling true (some h)")].all
    fun (method, target, readOnly, kind) =>
    kindAt (after ready (asking 2 method target readOnly)) 2 == some kind &&
      performed ready (asking 2 method target readOnly) == [method]

-- a watch under the subscription's id or a watch's is answered `refused`, performs nothing and
-- changes nothing
#guard
  [(subscribed, 5), (screening, 6)].all fun (s, n) =>
    answers s (asking n "session/history" "a") == [refusedLine n] &&
      performed s (asking n "session/history" "a") == [] &&
      holding (after s (asking n "session/history" "a")) == holding s

-- a connection holds at most `maxWatches` watches: past them, a watch is refused
#guard
  let full :=
    (List.range maxWatches).foldl (fun s k => after s (asking (k + 10) "session/screen" "a")) ready
  full.watches.length == maxWatches &&
    answers full (asking 2 "session/screen" "a") == [refusedLine 2] &&
    performed full (asking 2 "session/screen" "a") == []

-- a frame's history holds at most the rows the emulator's scrollback keeps
example : Table.lengthCap = Terminal.Vt.sbCap := rfl

/-- A terminal of 4 columns and 3 rows after `text`. -/
def term (text : String) : Terminal.Vt.Vt := (Terminal.Vt.Vt.init 4 3).observe text.toUTF8.toList

/-- The rows of a terminal, top first. -/
def rowsOf (v : Terminal.Vt.Vt) : List Terminal.Vt.Row := (List.range v.rowCount).map v.getRow

/-- A row's runs drawn as a mark, which no row's own runs are. -/
def mark (_ : Terminal.Vt.Row) : List Table.Span := [⟨⟨.own, .own, 64⟩, []⟩]

/-- Which rows of `now` a look draws anew after a look at `was`, top first: each row's runs drawn as
a mark, so that a row the look draws reads as one and a row it keeps reads as the last look's. -/
def drawnAnew (was now : Terminal.Vt.Vt) : List Bool :=
  (Table.redraw mark (rowsOf now) (Table.look [] was).1).map (·.2 == mark default)

-- a look draws only the rows the terminal holds otherwise than the last look found them: none of a
-- terminal unchanged, the one row printed on, the rows of a cleared screen that held text, and
-- every row of a terminal of another size
#guard drawnAnew (term "a") (term "a") == [false, false, false]

#guard drawnAnew (term "a") (term "a\r\nb") == [false, true, false]

#guard drawnAnew (term "a\r\nb") (term "a\r\nb\x1b[2J") == [true, true, false]

#guard
  (Table.redraw mark (rowsOf ((Terminal.Vt.Vt.init 5 3).observe "a".toUTF8.toList))
          (Table.look [] (term "a")).1).map
      (·.2 == mark default) ==
    [true, true, true]

-- whatever the last look found, a look's grid is the one `Table.render` draws whole
#guard
  [term "", term "a", term "a\r\nb", term "x\x1b[2J", (Terminal.Vt.Vt.init 5 2).observe [0x62]].all
    fun was =>
    [term "a\r\nb", term "a\r\nc\x1b[1;31md", term "\x1b]0;t\x07a"].all fun now =>
      (Table.look (Table.look [] was).1 now).2 == Table.render now

/-- Colours of each kind, and 24-bit ones that differ in one component. -/
def colors : List Table.Color :=
  [.own, .index 1, .index 2, .rgb 1 2 3, .rgb 9 2 3, .rgb 1 9 3, .rgb 1 2 9]

/-- Pens that differ in their foreground, their background or their attributes alone. -/
def pens : List Table.Pen :=
  colors.flatMap fun c =>
    [{ fg := c, bg := .own, attrs := 0 }, { fg := .own, bg := c, attrs := 0 },
      { fg := c, bg := c, attrs := 1 }]

/-- Cells that differ in their width, their base or their marks, and the right half of a wide
character. -/
def cells : List Table.Cell :=
  [{ width := 1, scalars := ['a'] }, { width := 1, scalars := ['b'] },
    { width := 2, scalars := ['a'] }, { width := 1, scalars := ['a', '\u0301'] },
    { width := 0, scalars := [] }, { width := 1, scalars := [] }]

-- colours, pens and cells, as `Table.Color.same`, `Table.Pen.same` and `Table.Cell.same` compare
-- them, are one exactly when they are
#guard colors.all fun a => colors.all fun b => a.same b == decide (a = b)

#guard pens.all fun a => pens.all fun b => a.same b == decide (a = b)

#guard cells.all fun a => cells.all fun b => a.same b == decide (a = b)

/-- Rows of tables that differ in their text, in a pen's attributes, its palette colours or its
24-bit colour alone, in a cell's width or its marks, or in their number of runs, and blank rows. -/
def rows : List (List Table.Span) :=
  ["", "a", "ab", "b", "\x1b[1ma", "\x1b[4ma", "\x1b[31ma", "\x1b[32ma", "\x1b[41ma", "\x1b[42ma",
        "\x1b[38;2;1;2;3ma", "\x1b[38;2;1;2;4ma", "a\u0301", "\u4e00", "a\x1b[1mb"].flatMap
    fun text => (Table.render (term text)).lines

-- two rows of a table are one, as `Table.sameRow` compares them, exactly when they are, and so is
-- a row a frame starts from, when there is one
#guard rows.all fun a => rows.all fun b => Table.sameRow a b == decide (a = b)

#guard
  (none :: rows.map some).all fun was =>
    rows.all fun line => Table.heldRow was line == decide (was = some line)

-- the grid a pane holds, none before the first frame, is the latest grid, as `Table.Grid.held`
-- compares them, exactly when it is: grids that differ in their rows, their columns, their text,
-- their cursor, whether it shows, or their title
#guard
  let grids :=
    [term "", term "a", term "a\r\nb", term "\x1b]0;t\x07a", term "\x1b[?25la",
          (Terminal.Vt.Vt.init 5 3).observe "a".toUTF8.toList,
          (Terminal.Vt.Vt.init 4 2).observe "a".toUTF8.toList].map
      Table.render
  (none :: grids.map some).all fun told =>
    grids.all fun latest => Table.Grid.held told latest == decide (told = some latest)

open Lean in
/-- The compiled functions reached from `roots`: each root, and each function the code of one
reached calls or makes a closure of, followed where `follow` holds. -/
meta def reachedFrom (env : Environment) (follow : Name → Bool) (roots : List Name) : NameSet :=
  Id.run do
    let mut seen : NameSet := {}
    let mut todo := roots.toArray
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then
        continue
      seen := seen.insert n
      if let some d := IR.findEnvDecl env n then
        for c in IR.collectUsedDecls env [d] do
          if follow c then
            todo := todo.push c
    return seen

/-- Linger's serve code as the compiler emits it: its functions, and those the compiler
specialized for one of them. -/
meta def serveCode (n : Lean.Name) : Bool :=
  (`Linger.App.Serve).isPrefixOf n || n.toString.contains "._at_.Linger.App.Serve."

-- compiled, a table's frame and the flush that sends it call no derived equality of a table's
-- colours, pens, cells, runs or grids, which compares the elements of a list through a closure
-- that takes them owned
open Lean in
run_cmd
  do
    let reached := reachedFrom (← getEnv) serveCode [``Table.changes, ``flushed]
    unless reached.contains ``Table.changes && reached.contains ``flushed && 2 < reached.size do
      throwError m!"no compiled code of a table's frame or its flush: {reached.toList}"
    let derived :=
      reached.toList.filter fun n =>
        (`Linger.App.Serve.Table).isPrefixOf n &&
          n.components.any fun c => c.toString.startsWith "instDecidableEq"
    unless derived.isEmpty do
      throwError m!"a table's frame or its flush calls a derived equality: {derived}"
    unless reached.contains ``Table.heldRow && reached.contains ``Table.Grid.held do
      throwError m!"a table's frame or its flush compares its rows otherwise than by Table.heldRow \
      and Table.Grid.held"

open Lean in
/-- What compiled code does that a comparison which reads its arguments borrowed and only calls
does not: each closure it makes or applies, each cell it allocates, reuses or frees and each
reference count it changes. -/
meta def flaws (body : IR.FnBody) : Array String :=
  Id.run do
    let mut todo := #[body]
    let mut found := #[]
    while !todo.isEmpty do
      let b := todo.back!
      todo := todo.pop
      match b with
      | .vdecl _ _ e rest =>
        match e with
        | .ap .. =>
          found := found.push "applies a closure"
        | .pap f _ =>
          found := found.push s!"makes a closure of {f}"
        | .ctor i _ =>
          if i.isRef then
            found := found.push s!"allocates a {i.name}"
        | .reset .. | .reuse .. =>
          found := found.push "reuses a cell"
        | _ =>
          pure ()
        todo := todo.push rest
      | .jdecl _ _ v rest =>
        todo := (todo.push v).push rest
      | .case _ _ _ alts =>
        todo := alts.foldl (fun t alt => t.push alt.body) todo
      | .inc .. | .dec .. =>
        found := found.push "changes a reference count"
        todo := todo.push b.body
      | .del .. =>
        found := found.push "frees a cell"
        todo := todo.push b.body
      | b =>
        unless b.isTerminal do
          todo := todo.push b.body
    return found

/-- The lines a read of the messages `ms` writes of what `link` awaits, for the attach `9`. -/
def heardLines (link : Link) (ms : List Linger.Session.Wire.Msg) : List String :=
  ((link.heard (result .done {}) (.integer 9) ms).2.filterMap Effect.line?).map
    ExactJSON.Value.render

/-- The line that answers the control `n` with `answer`. -/
def replyLine (n : Int) (answer : Except ExactJSON.RPC.Error ExactJSON.Value) : String :=
  ExactJSON.Value.render (ExactJSON.RPC.response (.integer n) answer)

/-- A link that awaits its daemon's answer to the `info` after the control `1`, of keys, its daemon
having told it of `answered` bytes of its keys dropped as of its last answer. -/
def awaiting (answered : Nat) : Link :=
  .near { fenced := [{ asker := .integer 1, keys := true }], answered, told := answered }

/-- The line that answers the control `1` `done`. -/
def confirmed : String := replyLine 1 (.ok (result .done {}))

-- an `info`'s answer confirms its controls `done` when their daemon told no more of the
-- connection's keys dropped than at its last answer, telling none or the same count
#guard heardLines (awaiting 0) [.done] == [confirmed]

#guard heardLines (awaiting 5) [.dropped 5, .infoReply [], .done] == [confirmed]

-- and answers them that it dropped keys, how many since its last answer, when it told more
#guard heardLines (awaiting 0) [.dropped 3, .done] == [replyLine 1 (.error (droppedKeys 0 3))]

#guard
  heardLines (awaiting 5) [.dropped 7, .infoReply [], .done] ==
    [replyLine 1 (.error (droppedKeys 5 7))]

#guard (droppedKeys 5 7).message.startsWith "the session's daemon dropped 2 bytes of the keys"

-- a control of no keys, a size, is answered `done` whatever its daemon told dropped, alone or
-- answered with keys, which are answered that it dropped them
#guard
  heardLines (.near { fenced := [resized 2] }) [.dropped 3, .done] ==
    [replyLine 2 (.ok (result .done {}))]

#guard
  heardLines (.near { fenced := [{ asker := .integer 1, keys := true }, resized 2] })
      [.dropped 3, .done] ==
    [replyLine 1 (.error (droppedKeys 0 3)), replyLine 2 (.ok (result .done {}))]

-- a count a read ends before the `done` that follows it is kept for that `done`, which another
-- read brings
#guard heardLines (awaiting 0) [.dropped 3] == []

#guard
  heardLines ((awaiting 0).heard (result .done {}) (.integer 9) [.dropped 3]).1 [.done] ==
    [replyLine 1 (.error (droppedKeys 0 3))]

-- once its daemon told the most it counts, no answer confirms a control: the first says that it
-- dropped at least as many since, and every later one that it cannot tell
#guard
  heardLines (awaiting 0) [.dropped Linger.Session.Peer.droppedCap.toUInt32, .done] ==
    [replyLine 1 (.error (droppedKeys 0 Linger.Session.Peer.droppedCap))]

#guard
  (droppedKeys 0 Linger.Session.Peer.droppedCap).message.startsWith
    "the session's daemon dropped at least 4294967295 bytes of the keys"

#guard
  heardLines (awaiting Linger.Session.Peer.droppedCap)
      [.dropped Linger.Session.Peer.droppedCap.toUInt32, .done] ==
    [replyLine 1
        (.error (droppedKeys Linger.Session.Peer.droppedCap Linger.Session.Peer.droppedCap))]

#guard
  ((droppedKeys Linger.Session.Peer.droppedCap Linger.Session.Peer.droppedCap).message.splitOn
        "cannot tell").length ==
    2

/-! ## serve-table 2's peer -/

/-- The lines serve-table 2's peer at `s` writes the pane when it hears this message of
`serve`'s. -/
def peerWrites (s : Table.Peer.State) (message : ExactJSON.Value) : List String :=
  (Table.Peer.writes (Table.Peer.step s (.serve message)).2).map ExactJSON.Value.render

/-- A writable peer of the session `x` as it starts. -/
def peerStart : Table.Peer.State := (Table.Peer.start "x" false).1

/-- The peer after the pane's `ui/input` of no text, by the id 1, which it handed `serve` under
the id 2. -/
def typed : Table.Peer.State :=
  (Table.Peer.step peerStart
      (.pane (.ok (request (.integer 1) "ui/input" (.tableOf [("bytes", .string "")]))))).1

/-- The table's first update, of an empty grid. -/
def firstUpdate : ExactJSON.Value :=
  Table.update Table.Peer.table
    { version := 1, rows := 0, cols := 0, changed := [],
      cursor := { x := 0, y := 0, visible := true }, title := "" }
    none

#guard typed.asked == [(.integer 2, .integer 1)]

-- `serve`'s answer of the request the peer handed it is the pane's answer, by the pane's id
#guard
  peerWrites typed (ExactJSON.RPC.response (.integer 2) (.ok .null)) ==
    ["{\"id\":1,\"jsonrpc\":\"2.0\",\"result\":{\"version\":0}}"]

-- a message with no `jsonrpc` is no response: the peer writes nothing and still waits
#guard peerWrites typed (.tableOf [("id", .integer 2), ("result", .null)]) == []

#guard
  (Table.Peer.step typed (.serve (.tableOf [("id", .integer 2), ("result", .null)]))).1 == typed

-- an answer of the table's request whose error is no error object is no response: the table
-- stays open, and the peer as it was
#guard
  [.tableOf [("error", .integer 5), ("id", .integer 1)],
        .tableOf [("error", .integer 5), ("id", .integer 1), ("jsonrpc", .string "2.0")]].all
    fun message => (Table.Peer.step peerStart (.serve message)).1 == peerStart

-- a refusal of the table's request ends the table
#guard
  Table.Peer.State.ended
    (Table.Peer.step peerStart
        (.serve (ExactJSON.RPC.response Table.Peer.table (.error ExactJSON.RPC.invalidRequest)))).1

-- an update of the table is written as its frame, and a request of `serve`'s of the same method
-- and params is not
#guard (peerWrites peerStart (notification "session/table/changed" firstUpdate)).length == 1

#guard peerWrites peerStart (request (.integer 5) "session/table/changed" firstUpdate) == []

-- compiled, a table's rows and grids are compared with calls only: each comparison, and each
-- function it calls in turn, makes and applies no closure, allocates, reuses and frees no cell
-- and changes no reference count, reading every argument borrowed, and the only primitives they
-- call compare two naturals, two strings, two bytes or two scalars
open Lean in
run_cmd
  do
    let env ← getEnv
    let primitives := [``Nat.decEq, ``String.decEq, ``UInt8.decEq, ``UInt32.decEq]
    let reached := reachedFrom env (!primitives.contains ·) [``Table.heldRow, ``Table.Grid.held]
    for n in reached do
      match IR.findEnvDecl env n with
      | some (.fdecl _ _ _ body _) =>
        let found := flaws body
        unless found.isEmpty do
          throwError m!"{n}, which a table's comparisons call: {found}"
      | some _ =>
        throwError m!"a table's comparisons call the primitive {n}"
      | none =>
        throwError m!"{n}, which a table's comparisons call, has no compiled code"
    unless reached.contains ``Table.Pen.same && reached.contains ``Table.sameScalars do
      throwError m!"no compiled code of a table's comparisons: {reached.toList}"

-- the bridge of `serve`'s attach or table writes each control the step forwarded, a key, a size or
-- key events, as the step forwarded it, taking its kind, and any other message as the client's own
#guard
  [Linger.Session.Wire.Msg.input [0x61], .resize 80 24, .keys [.event (.key (.char 'a') {})],
        .keys [.piece "ab", .event (.paste "c")]].all
    Linger.App.Serve.Remote.isControl

#guard
  ![Linger.Session.Wire.Msg.attach .writable 80 24, .info, .detachAll, .kill, .history].any
      Linger.App.Serve.Remote.isControl

end Linger.App.Tests.Serve
