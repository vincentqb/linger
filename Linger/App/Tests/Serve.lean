module

import Linger.App.CoreCode.Base64
import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Serve
import Linger.Display.CoreCode.Listing
meta import Linger.App.CoreCode.Base64
meta import Linger.App.CoreCode.Codec
meta import Linger.App.CoreCode.Serve
meta import Linger.Display.CoreCode.Listing

/-! Fixtures of the JSON `serve` reads and writes, through ExactJSON and its JSON-RPC: its base64,
what a connection answers each line, however it is spelled, the parse error's data, ExactJSON's
reason and where it stopped, the ids it echoes, a batch's one array, the handshake and a
subscription each a message of its own, a method's params as its codec reads them, and the lines it
writes, which hold no control character but their newline, nor a line or paragraph separator, and
are canonical; `ls --porcelain`'s records, whose flags are JSON booleans and counts JSON
integers; the writer's finding a table due by its looks, without reading its grids; and a table's
look, which draws anew only the rows its terminal changed and whose grid is the one `Table.render`
draws whole. -/

namespace Linger.App.Tests.Serve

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
  (step s (.received (readLine text.toUTF8))).2.filterMap fun e =>
    e.line?.map ExactJSON.Value.render

/-- The methods of the requests a connection at `s` performs when it reads `text` as a line. -/
def performed (s : State) (text : String) : List String :=
  (step s (.received (readLine text.toUTF8))).2.filterMap fun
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
    [unparsed "no JSON text within the depth limit goes on with this character" 11]

#guard
  answers ready "{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"m\"} x" ==
    [unparsed "no JSON text within the depth limit goes on with this character" 38]

#guard
  answers ready (nested (Linger.Display.Listing.depth + 1)) ==
    [unparsed "no JSON text within the depth limit goes on with this character"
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
        "{\"code\":-32602,\"data\":\"session/resize: cols: expected a natural number, found decimal 80.0\",\"message\":\"Invalid params\"}"]

#guard
  performed ready
      "{\"id\":4,\"jsonrpc\":\"2.0\",\"method\":\"session/kill\",\"params\":{\"force\":true,\"name\":\"x\"}}" ==
    ["session/kill"]

/-- The command line a method's params are a call of, as text; its codec's reason when it reads
none, and `none` for a call that is no command line's. -/
def called (method : String) (params : String) : Option String :=
  match ExactJSON.Value.read Linger.Display.Listing.depth params.toUTF8 with
  | .ok value =>
    match Method.reader.fromValue? (.table #[(method, value)]) with
    | .ok m => m.call?.map fun call => String.intercalate " " call.words
    | .error why => some why
  | .error _ => none

-- a method's params read as its codec reads them: its members, in any order, each of its type
#guard called "session/kill" "{\"name\":\"x\"}" == some "kill x"

#guard
  called "session/attach" "{\"command\":[\"vi\"],\"name\":\"x\",\"readOnly\":true}" ==
    some "attach --read-only -- x vi"

#guard
  called "session/attach" "{\"readOnly\":true, \"name\":\"x\", \"command\":[\"vi\"]}" ==
    some "attach --read-only -- x vi"

#guard called "sessions/list" "{}" == some "ls --porcelain --"

#guard called "session/kill" "{\"force\":true,\"name\":\"x\"}" == some "kill x"

-- `null` for a member left out and a member of another type are no params of the method; a
-- detach by subscription is no command line's
#guard
  called "sessions/list" "{\"names\":null}" ==
    some "sessions/list: names: expected an array, found null"

#guard
  called "session/resize" "{\"cols\":\"80\",\"name\":\"x\",\"rows\":24}" ==
    some "session/resize: cols: expected a natural number, found string \"80\""

#guard called "session/detach" "{\"subscription\":1}" == none

/-- The lines `chunks` end, as text or `overlong`. -/
def ended (chunks : List String) : List String :=
  (chunks.foldl
      (fun (acc : Lines × List String) chunk =>
        let (next, got) := acc.1.feed chunk.toUTF8.toList
        (next,
          acc.2 ++
            got.map fun
              | .text bytes => (String.fromUTF8? (ByteArray.mk bytes.toArray)).getD "?"
              | .overlong => "overlong"))
      ({}, [])).2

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

-- `serve`'s lines are canonical: a strict reader reads them
#guard
  let out := ExactJSON.RPC.response (.integer 4) (.error (ExactJSON.RPC.parseError ⟨0, "x"⟩))
  (ExactJSON.Value.readCanonical Linger.Display.Listing.depth
      ((line out).dropEnd 1).copy.toUTF8).isOk

-- `ls --porcelain`: a flag is a JSON boolean, a count a JSON integer, and other fields strings
#guard
  Linger.Display.Listing.porcelain
      [[("name", "w"), ("pid", "42"), ("running", "true"), ("cmd", "sh"), ("exit", "x")]] ==
    "{\"cmd\":\"sh\",\"name\":\"w\",\"pid\":42,\"running\":true}\n"

/-- A grid of one blank row, titled `title`. -/
def grid (title : String) : Table.Grid :=
  { rows := 1, cols := 1, lines := [[]], cursor := ⟨0, 0, true⟩, title }

/-- A ready connection that holds one table, read-only, which sent a frame of `grid ""` and whose
latest look found `latest`. -/
def tableAt (latest : Table.Grid) : State :=
  { stage := .ready "2025-06-18", watches := [(.integer 1, .table true 1 (some (grid "")) latest)] }

-- the writer finds a table due without reading its grids: a table that took no look since the
-- writer last flushed it is not due, whether or not its latest grid is the one its subscriber
-- holds, and one that took a look is due, whether or not the look found another grid
#guard [grid "", grid "t"].all fun latest => (tableAt latest).watchDue == none

#guard
  [grid "", grid "t"].all fun latest =>
    ((tableAt latest).look (.integer 1)).watchDue == some (.integer 1)

-- each path that gives a table a look marks it, so that the writer finds it due: a look, and the
-- parting of its conversation, which carries the last grid its session's program left; the flush
-- that sends the table its latest grid drops the mark, and so does its end
#guard
  [(step (tableAt (grid "")) (.tabled (.integer 1) (grid "t"))).1,
        (step (tableAt (grid "")) (.parted (.integer 1) (some (grid "t")))).1].all
    fun s => s.watchDue == some (.integer 1) && (step s (.flush (.integer 1))).1.watchDue == none

#guard
  ((step ((tableAt (grid "t")).look (.integer 1)) (.unwatched (.integer 1) .done {})).1).looked ==
    []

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

end Linger.App.Tests.Serve
