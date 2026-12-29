module

import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Json
import Linger.App.CoreCode.Peer
import Linger.App.CoreCode.RemoteClient
import Linger.App.CoreCode.Serve
import Linger.Display.CoreCode.Listing
import Terminal.CoreSpec.Modes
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

namespace Linger.App.Tests.Serve

open ExactJSON.RPC (request notification)
open Linger.App.Serve

#guard
  (List.range 7).all fun n =>
    let bytes := (List.range n).map fun i => UInt8.ofNat (i * 97 + 251)
    Base64.decode (Base64.encode bytes).toList == some bytes

#guard Base64.encode "hello\r".toUTF8.toList == "aGVsbG8N"

#guard Base64.decode "aGVsbG8K".toList == some "hello\n".toUTF8.toList

#guard ["a", "ab=", "a===", "ab!c", "=AAA"].all fun text => (Base64.decode text.toList).isNone

def answers (s : State) (text : String) : List String :=
  (step s (.received (json.readLine text.toUTF8))).2.filterMap fun e =>
    e.line?.map ExactJSON.Value.render

def performed (s : State) (text : String) : List String :=
  (step s (.received (json.readLine text.toUTF8))).2.filterMap fun
    | .perform _ method .. => some method
    | _ => none

def ready : State := { stage := .ready "1" }

def refusal (id error : String) : String :=
  "{\"error\":" ++ error ++ ",\"id\":" ++ id ++ ",\"jsonrpc\":\"2.0\"}"

def early : String := "{\"code\":-32002,\"message\":\"not initialized\"}"

def invalid : String := "{\"code\":-32600,\"message\":\"Invalid Request\"}"

def unknown : String := "{\"code\":-32601,\"message\":\"Method not found\"}"

def unparsed (why : String) (offset : Nat) : String :=
  refusal "null"
    ("{\"code\":-32700,\"data\":{\"message\":\"" ++ why ++ "\",\"offset\":" ++ toString offset ++
      "},\"message\":\"Parse error\"}")

#guard
  answers State.init "{\"id\":7,\"jsonrpc\":\"2.0\",\"method\":\"sessions/list\"}" ==
    [refusal "7" early]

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

#guard answers State.init "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\"}" == []

def nested (n : Nat) : String :=
  String.join (List.replicate n "[") ++ String.join (List.replicate n "]")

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

#guard
  ["{\"id\":3,\"method\":\"m\"}", "{\"id\":[1],\"jsonrpc\":\"2.0\",\"method\":\"m\"}", "[]"].all
    fun text => answers ready text == [refusal "null" invalid]

#guard answers ready (nested Linger.Display.Listing.depth) == ["[" ++ refusal "null" invalid ++ "]"]

#guard
  answers ready "{\"id\":null,\"jsonrpc\":\"2.0\",\"method\":\"m\"}" == [refusal "null" unknown]

#guard
  answers ready "{\"id\":\"x\",\"jsonrpc\":\"2.0\",\"method\":\"m\"}" == [refusal "\"x\"" unknown]

#guard answers ready "{\"id\":1.0,\"jsonrpc\":\"2.0\",\"method\":\"m\"}" == [refusal "1.0" unknown]

#guard answers ready "{\"id\":1.50,\"jsonrpc\":\"2.0\",\"method\":\"m\"}" == [refusal "1.5" unknown]

#guard
  answers ready "{\"extra\":1,\"id\":4,\"jsonrpc\":\"2.0\",\"method\":\"m\"}" ==
    [refusal "4" unknown]

#guard
  answers ready
      "[{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"m\"},2,{\"jsonrpc\":\"2.0\",\"method\":\"n\"}]" ==
    ["[" ++ refusal "1" unknown ++ "," ++ refusal "null" invalid ++ "]"]

#guard
  answers ready "[{\"id\":5,\"jsonrpc\":\"2.0\",\"method\":\"sessions/subscribe\"}]" ==
    ["[" ++
        refusal "5"
          ("{\"code\":-32600,\"data\":\"" ++ alone ++ "\",\"message\":\"Invalid Request\"}") ++
        "]"]

#guard
  answers ready
      "{\"id\":4,\"jsonrpc\":\"2.0\",\"method\":\"session/resize\",\"params\":{\"cols\":80.0,\"name\":\"x\",\"rows\":24}}" ==
    [refusal "4"
        "{\"code\":-32602,\"data\":\"session/resize: cols: expected a natural number, found decimal 8e1\",\"message\":\"Invalid params\"}"]

#guard
  performed ready
      "{\"id\":4,\"jsonrpc\":\"2.0\",\"method\":\"session/kill\",\"params\":{\"force\":true,\"name\":\"x\"}}" ==
    ["session/kill"]

def called (method : String) (params : String) : Option String :=
  match (ExactJSON.Value.reader Linger.Display.Listing.depth).run params.toUTF8 with
  | .ok value =>
    match Method.reader.fromValue? (.tableOf [(method, value)]) with
    | .ok m => m.call?.map fun call => String.intercalate " " call.words
    | .error why => some why
  | .error _ => none

#guard called "session/kill" "{\"name\":\"x\"}" == some "kill -- x"

#guard
  called "session/attach" "{\"command\":[\"vi\"],\"name\":\"x\",\"readOnly\":true}" ==
    some "attach --read-only -- x vi"

#guard
  called "session/attach" "{\"readOnly\":true, \"name\":\"x\", \"command\":[\"vi\"]}" ==
    some "attach --read-only -- x vi"

#guard called "sessions/list" "{}" == some "ls --porcelain --"

#guard called "session/kill" "{\"force\":true,\"name\":\"x\"}" == some "kill -- x"

#guard
  called "sessions/list" "{\"names\":null}" ==
    some "sessions/list: names: expected an array, found null"

#guard
  called "session/resize" "{\"cols\":\"80\",\"name\":\"x\",\"rows\":24}" ==
    some "session/resize: cols: expected a natural number, found string \"80\""

#guard called "session/detach" "{\"subscription\":1}" == none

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

#guard ended ["{\"a\"", ":1}\n[]\n", "x"] == ["{\"a\":1}", "[]"]

#guard ended [String.ofList (List.replicate (lineCap + 5) 'a') ++ "\nok\n"] == ["overlong", "ok"]

#guard
  ended [String.ofList (List.replicate lineCap 'a') ++ "\n"] ==
    [String.ofList (List.replicate lineCap 'a')]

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

#guard
  let out := ExactJSON.RPC.response (.integer 4) (.error (ExactJSON.RPC.parseError ⟨0, "x"⟩))
  let text := ((line out).dropEnd 1).copy
  match (ExactJSON.Value.reader Linger.Display.Listing.depth).run text.toUTF8 with
  | .ok value => ExactJSON.Value.render value == text
  | .error _ => false

#guard
  Linger.Display.Listing.porcelain
      [[("name", "w"), ("pid", "42"), ("running", "true"), ("cmd", "sh"), ("exit", "x")]] ==
    "{\"cmd\":\"sh\",\"name\":\"w\",\"pid\":42,\"running\":true}\n"

def grid (title : String) : Table.Grid :=
  { rows := 1, cols := 1, lines := [[]], cursor := ⟨0, 0, true⟩, title }

def tableAt (latest : Table.Grid) : State :=
  { stage := .ready "2025-06-18"
    watches := [(.integer 1, .table true 1 (some (grid "")) latest {} {})] }

def next (s : State) : Option Turn := (impl.turns s).head?

#guard [grid "", grid "t"].all fun latest => impl.turns (tableAt latest) == []

#guard
  [grid "", grid "t"].all fun latest =>
    impl.turns (step (tableAt (grid "")) (.tabled (.integer 1) { grid := latest })).1 ==
      [.watch (.integer 1)]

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

#guard
  let looked := (step (tableAt (grid "")) (.tabled (.integer 1) { grid := grid "" })).1
  (step looked (.flush (.integer 1))).2.isEmpty &&
    impl.turns (step looked (.flush (.integer 1))).1 == []

def screenAt (x : Nat) : Screen := { lines := [], cursor := ⟨x, 0, true⟩, title := "" }

def twoScreens : State :=
  { stage := .ready "2025-06-18"
    watches :=
      [(.integer 2, .screen (screenAt 0) (screenAt 0)),
        (.integer 3, .screen (screenAt 0) (screenAt 0))] }

def bothDue : State :=
  reach twoScreens step
    [.watched (.integer 3) (screenAt 1) {}, .watched (.integer 2) (screenAt 1) {}]

def busyRounds : Nat → State → List Turn
  | 0, _ => []
  | n + 1, s =>
    let looked := (step s (.watched (.integer 2) (screenAt (n + 2)) {})).1
    match next looked with
    | some t => t :: busyRounds n (step looked t.event).1
    | none => busyRounds n looked

def tableAndWatch : State :=
  { stage := .ready "2025-06-18", open? := some (.integer 5), toldRecords := some [],
    latestRecords := some [], watches := [(.integer 2, .screen (screenAt 0) (screenAt 0))] }

def tableAfter : State :=
  reach tableAndWatch step
    [.watched (.integer 2) (screenAt 1) {}, .sampled (records [[("name", "w")]])]

#guard next bothDue == some (.watch (.integer 3))

#guard next (step bothDue (.watched (.integer 3) (screenAt 2) {})).1 == some (.watch (.integer 3))

#guard next (step bothDue (.flush (.integer 3))).1 == some (.watch (.integer 2))

#guard next (step (step bothDue (.flush (.integer 3))).1 (.flush (.integer 2))).1 == none

#guard (busyRounds 4 bothDue).take 2 |>.contains (.watch (.integer 3))

#guard next tableAfter == some (.watch (.integer 2))

#guard next (step tableAfter (.flush (.integer 2))).1 == some .table

def attachAt (awaiting : List Awaiting) : State :=
  { stage := .ready "2025-06-18"
    watches := [(.integer 1, .stream false [] { awaiting })] }

def resizing (n : Nat) : String :=
  "{\"id\":" ++ toString n ++ ",\"jsonrpc\":\"2.0\",\"method\":\"session/resize\",\"params\":" ++
    "{\"cols\":80,\"rows\":24,\"subscription\":1}}"

def after (s : State) (text : String) : State := (step s (.received (json.readLine text.toUTF8))).1

def handed (s : State) (text : String) : List (Bool × List Handed) :=
  (step s (.received (json.readLine text.toUTF8))).2.filterMap fun
    | .forward _ asker handed => some (asker.isSome, handed)
    | _ => none

def keying (n : Nat) : String :=
  "{\"id\":" ++ toString n ++ ",\"jsonrpc\":\"2.0\",\"method\":\"session/input\",\"params\":" ++
    "{\"data\":\"eA==\",\"subscription\":1}}"

def awaited (s : State) : Option (List (Id × Nat)) :=
  ((s.watching (.integer 1)).bind Watch.link?).map fun link =>
    link.awaiting.map fun a => (a.asker, a.owed)

def owing (n : Nat) : Awaiting := { asker := .integer n, owed := 1 }

def replying (s : State) (n : Nat) (answer : Except ExactJSON.RPC.Error ExactJSON.Value) :
    State × List Effect := step s (.replied (.integer 1) (.integer n) answer)

def written (effects : List Effect) : List String :=
  effects.filterMap fun e => e.line?.map ExactJSON.Value.render

def doneLine (n : Int) : String :=
  ExactJSON.Value.render (ExactJSON.RPC.response (.integer n) (.ok (result .done {})))

def errorLine (n : Int) (e : ExactJSON.RPC.Error) : String :=
  ExactJSON.Value.render (ExactJSON.RPC.response (.integer n) (.error e))

example (m : Terminal.Vt.Modes) : Session.keyModes m.ofKeys = Session.keyModes m := rfl

#guard answers (attachAt []) (resizing 3) == []

#guard handed (attachAt []) (resizing 3) == [(true, [.size 80 24])]

#guard awaited (after (attachAt []) (resizing 3)) == some [(.integer 3, 1)]

#guard handed (attachAt []) (keying 3) == [(true, [.type [120]])]

#guard awaited (after (attachAt []) (keying 3)) == some [(.integer 3, 1)]

#guard handed (attachAt [owing 3]) (resizing 4) == [(true, [.size 80 24])]

#guard awaited (after (attachAt [owing 3]) (resizing 4)) == some [(.integer 3, 1), (.integer 4, 1)]

#guard written (replying (attachAt [owing 3, owing 4]) 4 (.ok (result .done {}))).2 == [doneLine 4]

#guard
  awaited (replying (attachAt [owing 3, owing 4]) 4 (.ok (result .done {}))).1 ==
    some [(.integer 3, 1)]

#guard
  written (replying (attachAt [owing 3]) 3 (.error readOnlyRefused)).2 ==
    [errorLine 3 readOnlyRefused]

def heard (owed : Nat) (answers : List (Except ExactJSON.RPC.Error ExactJSON.Value)) :
    List String :=
  written
    (answers.foldl
        (fun (acc : State × List Effect) answer =>
          let next := replying acc.1 3 answer
          (next.1, acc.2 ++ next.2))
        (attachAt [{ asker := .integer 3, owed }], [])).2

#guard heard 2 [.ok (result .done {})] == []

#guard heard 2 [.ok (result .done {}), .ok (result .done {})] == [doneLine 3]

#guard
  heard 3 [.ok (result .done {}), .error readOnlyRefused, .error nearFull] ==
    [errorLine 3 readOnlyRefused]

#guard heard 1 [.ok .null] == [errorLine 3 unconfirmed]

#guard written (step (attachAt [owing 3]) (.read (.integer 1) [65])).2 == []

#guard
  (written (step (attachAt [owing 3]) (.unwatched (.integer 1) .done {})).2).head? ==
    some (errorLine 3 unconfirmed)

#guard answers (attachAt ((List.range awaitCap).map owing)) (resizing 99) == [errorLine 99 nearFull]

#guard handed (attachAt ((List.range awaitCap).map owing)) (resizing 99) == []

#guard
  answers (attachAt []) ("[" ++ resizing 3 ++ "]") ==
    ["[" ++ errorLine 3 (refused controlAlone) ++ "]"]

#guard handed (attachAt []) ("[" ++ resizing 3 ++ "]") == []

#guard
  handed (attachAt [])
      ("{\"jsonrpc\":\"2.0\",\"method\":\"session/resize\",\"params\":" ++
        "{\"cols\":80,\"rows\":24,\"subscription\":1}}") ==
    [(false, [.size 80 24])]

def subscribing (n : Nat) : String :=
  "{\"id\":" ++ toString n ++ ",\"jsonrpc\":\"2.0\",\"method\":\"sessions/subscribe\"}"

def unsubscribing (n key : Nat) : String :=
  "{\"id\":" ++ toString n ++ ",\"jsonrpc\":\"2.0\",\"method\":\"sessions/unsubscribe\"," ++
    "\"params\":{\"subscription\":" ++
    toString key ++
    "}}"

def asking (n : Nat) (method target : String) (readOnly : Bool := false) : String :=
  "{\"id\":" ++ toString n ++ ",\"jsonrpc\":\"2.0\",\"method\":\"" ++ method ++
    "\",\"params\":{\"name\":\"" ++
    target ++
    "\"" ++
    (if readOnly then ",\"readOnly\":true}}" else "}}")

def refusedLine (n : Int) : String :=
  ExactJSON.Value.render (ExactJSON.RPC.response (.integer n) (.ok (result .refused {})))

def holding (s : State) : Option Id × List Id × List Turn × Nat × Nat :=
  (impl.subscription s, s.watches.map (·.1), impl.turns s, s.nextTicket, s.pending.length)

def kindAt (s : State) (n : Int) : Option String :=
  (impl.watching s (.integer n)).map fun
    | .asked history => s!"asked {history}"
    | .attaching readOnly host => s!"attaching {readOnly} {host}"
    | .tabling readOnly host => s!"tabling {readOnly} {host}"
    | _ => "open"

def subscribed : State := after ready (subscribing 5)

def screening : State := after ready (asking 6 "session/screen" "a")

#guard performed ready (subscribing 5) == ["sessions/subscribe"]

#guard impl.subscription subscribed == some (.integer 5)

#guard
  [(subscribed, 6), (subscribed, 5), (screening, 6)].all fun (s, n) =>
    answers s (subscribing n) == [refusedLine n] && performed s (subscribing n) == [] &&
      holding (after s (subscribing n)) == holding s

#guard
  impl.subscription (after (after subscribed (unsubscribing 7 5)) (subscribing 6)) ==
    some (.integer 6)

#guard
  [("session/screen", "a", false, "asked false"), ("session/history", "a", false, "asked true"),
        ("session/attach", "a", true, "attaching true none"),
        ("session/attach", "a@h", false, "attaching false (some h)"),
        ("session/table", "a@h", true, "tabling true (some h)")].all
    fun (method, target, readOnly, kind) =>
    kindAt (after ready (asking 2 method target readOnly)) 2 == some kind &&
      performed ready (asking 2 method target readOnly) == [method]

#guard
  [(subscribed, 5), (screening, 6)].all fun (s, n) =>
    answers s (asking n "session/history" "a") == [refusedLine n] &&
      performed s (asking n "session/history" "a") == [] &&
      holding (after s (asking n "session/history" "a")) == holding s

#guard
  let full :=
    (List.range maxWatches).foldl (fun s k => after s (asking (k + 10) "session/screen" "a")) ready
  full.watches.length == maxWatches &&
    answers full (asking 2 "session/screen" "a") == [refusedLine 2] &&
    performed full (asking 2 "session/screen" "a") == []

example : Table.lengthCap = Terminal.Vt.sbCap := rfl

def term (text : String) : Terminal.Vt.Vt := (Terminal.Vt.Vt.init 4 3).observe text.toUTF8.toList

def rowsOf (v : Terminal.Vt.Vt) : List Terminal.Vt.Row := (List.range v.rowCount).map v.getRow

def mark (_ : Terminal.Vt.Row) : List Table.Span := [⟨⟨.own, .own, 64⟩, []⟩]

def drawnAnew (was now : Terminal.Vt.Vt) : List Bool :=
  (Table.redraw mark (rowsOf now) (Table.look [] was).1).map (·.2 == mark default)

#guard drawnAnew (term "a") (term "a") == [false, false, false]

#guard drawnAnew (term "a") (term "a\r\nb") == [false, true, false]

#guard drawnAnew (term "a\r\nb") (term "a\r\nb\x1b[2J") == [true, true, false]

#guard
  (Table.redraw mark (rowsOf ((Terminal.Vt.Vt.init 5 3).observe "a".toUTF8.toList))
          (Table.look [] (term "a")).1).map
      (·.2 == mark default) ==
    [true, true, true]

#guard
  [term "", term "a", term "a\r\nb", term "x\x1b[2J", (Terminal.Vt.Vt.init 5 2).observe [0x62]].all
    fun was =>
    [term "a\r\nb", term "a\r\nc\x1b[1;31md", term "\x1b]0;t\x07a"].all fun now =>
      (Table.look (Table.look [] was).1 now).2 == Table.render now

def colors : List Table.Color :=
  [.own, .index 1, .index 2, .rgb 1 2 3, .rgb 9 2 3, .rgb 1 9 3, .rgb 1 2 9]

def pens : List Table.Pen :=
  colors.flatMap fun c =>
    [{ fg := c, bg := .own, attrs := 0 }, { fg := .own, bg := c, attrs := 0 },
      { fg := c, bg := c, attrs := 1 }]

def cells : List Table.Cell :=
  [{ width := 1, scalars := ['a'] }, { width := 1, scalars := ['b'] },
    { width := 2, scalars := ['a'] }, { width := 1, scalars := ['a', '\u0301'] },
    { width := 0, scalars := [] }, { width := 1, scalars := [] }]

#guard colors.all fun a => colors.all fun b => a.same b == decide (a = b)

#guard pens.all fun a => pens.all fun b => a.same b == decide (a = b)

#guard cells.all fun a => cells.all fun b => a.same b == decide (a = b)

def rows : List (List Table.Span) :=
  ["", "a", "ab", "b", "\x1b[1ma", "\x1b[4ma", "\x1b[31ma", "\x1b[32ma", "\x1b[41ma", "\x1b[42ma",
        "\x1b[38;2;1;2;3ma", "\x1b[38;2;1;2;4ma", "a\u0301", "\u4e00", "a\x1b[1mb"].flatMap
    fun text => (Table.render (term text)).lines

#guard rows.all fun a => rows.all fun b => Table.sameRow a b == decide (a = b)

#guard
  (none :: rows.map some).all fun was =>
    rows.all fun line => Table.heldRow was line == decide (was = some line)

#guard
  let grids :=
    [term "", term "a", term "a\r\nb", term "\x1b]0;t\x07a", term "\x1b[?25la",
          (Terminal.Vt.Vt.init 5 3).observe "a".toUTF8.toList,
          (Terminal.Vt.Vt.init 4 2).observe "a".toUTF8.toList].map
      Table.render
  (none :: grids.map some).all fun told =>
    grids.all fun latest => Table.Grid.held told latest == decide (told = some latest)

open Lean in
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

meta def serveCode (n : Lean.Name) : Bool :=
  (`Linger.App.Serve).isPrefixOf n || n.toString.contains "._at_.Linger.App.Serve."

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

def peerWrites (s : Table.Peer.State) (message : ExactJSON.Value) : List String :=
  (Table.Peer.writes (Table.Peer.step s (.serve message)).2).map ExactJSON.Value.render

def peerStart : Table.Peer.State := (Table.Peer.start "x" false).1

def typed : Table.Peer.State :=
  (Table.Peer.step peerStart
      (.pane (.ok (request (.integer 1) "ui/input" (.tableOf [("bytes", .string "")]))))).1

def firstUpdate : ExactJSON.Value :=
  Table.update Table.Peer.table
    { version := 1, rows := 0, cols := 0, changed := [],
      cursor := { x := 0, y := 0, visible := true }, title := "" }
    none

#guard typed.asked == [(.integer 2, .integer 1)]

#guard
  peerWrites typed (ExactJSON.RPC.response (.integer 2) (.ok .null)) ==
    ["{\"id\":1,\"jsonrpc\":\"2.0\",\"result\":{\"version\":0}}"]

#guard peerWrites typed (.tableOf [("id", .integer 2), ("result", .null)]) == []

#guard
  (Table.Peer.step typed (.serve (.tableOf [("id", .integer 2), ("result", .null)]))).1 == typed

#guard
  [.tableOf [("error", .integer 5), ("id", .integer 1)],
        .tableOf [("error", .integer 5), ("id", .integer 1), ("jsonrpc", .string "2.0")]].all
    fun message => (Table.Peer.step peerStart (.serve message)).1 == peerStart

#guard
  Table.Peer.State.ended
    (Table.Peer.step peerStart
        (.serve (ExactJSON.RPC.response Table.Peer.table (.error ExactJSON.RPC.invalidRequest)))).1

#guard (peerWrites peerStart (notification "session/table/changed" firstUpdate)).length == 1

#guard peerWrites peerStart (request (.integer 5) "session/table/changed" firstUpdate) == []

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

end Linger.App.Tests.Serve
