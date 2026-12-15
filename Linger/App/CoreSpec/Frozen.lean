module

public import Linger.App.CoreSpec.Remote
public import Linger.App.CoreSpec.Screen

public section

/-! # The lines older hosts' `serve` wrote, frozen

The lines that `Linger.App.CoreSpec` states linger, as a remote host's client, reads as what they
are (`Remote.Older`): of the `serve` of builds 243, 245 and 257, its welcome, its result of a
listing, its refusal of a call whose params it does not take and an update of an attach, and of
257, the first to write one, an update of a table. Each is a line the build's own binary wrote, as
its text and as the value ExactJSON reads of it (`Value.read`), which `Linger.App.Tests.Frozen`
checks; an update holds its bytes in base64 (`Base64.encode`). Build 242 is the first whose
`serve` names its build in its welcome, and so the first linger shakes hands with
(`Remote.Shook`); 243's writes what 242's does but for its build, and stands for it. 245 is the
first whose `serve` answers as ExactJSON's JSON-RPC does, and refuses params with the text of why.
A later host's format adds its lines here, from the build that writes them. -/

namespace Linger.App.Serve.Frozen

open ExactJSON (Value)

/-- The welcome the `serve` of linger build 243 wrote, its answer of `initialize`, request 1, as its
text. -/
@[expose]
def welcome243Text : String :=
  "{\"id\":1,\"jsonrpc\":\"2.0\",\"result\":{\"capabilities\":{\"methods\":[\"initialize\"\
    ,\"sessions/list\",\"sessions/subscribe\",\"session/screen\",\
    \"session/history\",\"session/attach\",\"session/start\",\"session/resume\",\
    \"session/send\",\"session/detach\",\"session/kill\",\"session/rename\",\
    \"session/capture\",\"session/resize\",\"session/wait\",\"session/upgrade\",\
    \"sessions/unsubscribe\",\"session/input\"],\"notifications\":[\"sessions/changed\",\
    \"session/screen/changed\",\"session/history/changed\",\"session/output\"]},\
    \"protocolVersion\":\"1\",\"serverInfo\":{\"build\":243,\"name\":\"linger\",\
    \"version\":\"0.1.0\"}}}"

/-- The welcome the `serve` of linger build 243 wrote, its answer of `initialize`, request 1
(`welcome243Text`), as ExactJSON reads it. -/
@[expose]
def welcome243 : Value :=
  .table
    #[("id", .integer 1), ("jsonrpc", .string "2.0"),
      ("result",
        .table
          #[("capabilities",
              .table
                #[("methods",
                    .array
                      #[.string "initialize", .string "sessions/list", .string "sessions/subscribe",
                        .string "session/screen", .string "session/history",
                        .string "session/attach", .string "session/start", .string "session/resume",
                        .string "session/send", .string "session/detach", .string "session/kill",
                        .string "session/rename", .string "session/capture",
                        .string "session/resize", .string "session/wait", .string "session/upgrade",
                        .string "sessions/unsubscribe", .string "session/input"]),
                  ("notifications",
                    .array
                      #[.string "sessions/changed", .string "session/screen/changed",
                        .string "session/history/changed", .string "session/output"])]),
            ("protocolVersion", .string "1"),
            ("serverInfo",
              .table
                #[("build", .integer 243), ("name", .string "linger"),
                  ("version", .string "0.1.0")])])]

/-- The welcome the `serve` of build 245 wrote, its answer of `initialize`, request 1, as its text.
-/
@[expose]
def welcome245Text : String :=
  "{\"id\":1,\"jsonrpc\":\"2.0\",\"result\":{\"capabilities\":{\"methods\":[\"initialize\"\
    ,\"sessions/list\",\"sessions/subscribe\",\"session/screen\",\
    \"session/history\",\"session/attach\",\"session/start\",\"session/resume\",\
    \"session/send\",\"session/detach\",\"session/kill\",\"session/rename\",\
    \"session/capture\",\"session/resize\",\"session/wait\",\"session/upgrade\",\
    \"sessions/unsubscribe\",\"session/input\"],\"notifications\":[\"sessions/changed\",\
    \"session/screen/changed\",\"session/history/changed\",\"session/output\"]},\
    \"protocolVersion\":\"1\",\"serverInfo\":{\"build\":245,\"name\":\"linger\",\
    \"version\":\"0.1.0\"}}}"

/-- The welcome the `serve` of build 245 wrote, its answer of `initialize`, request 1
(`welcome245Text`), as ExactJSON reads it. -/
@[expose]
def welcome245 : Value :=
  .table
    #[("id", .integer 1), ("jsonrpc", .string "2.0"),
      ("result",
        .table
          #[("capabilities",
              .table
                #[("methods",
                    .array
                      #[.string "initialize", .string "sessions/list", .string "sessions/subscribe",
                        .string "session/screen", .string "session/history",
                        .string "session/attach", .string "session/start", .string "session/resume",
                        .string "session/send", .string "session/detach", .string "session/kill",
                        .string "session/rename", .string "session/capture",
                        .string "session/resize", .string "session/wait", .string "session/upgrade",
                        .string "sessions/unsubscribe", .string "session/input"]),
                  ("notifications",
                    .array
                      #[.string "sessions/changed", .string "session/screen/changed",
                        .string "session/history/changed", .string "session/output"])]),
            ("protocolVersion", .string "1"),
            ("serverInfo",
              .table
                #[("build", .integer 245), ("name", .string "linger"),
                  ("version", .string "0.1.0")])])]

/-- The welcome the `serve` of build 257 wrote, its answer of `initialize`, request 1, the first to
list `session/table`, as its text. -/
@[expose]
def welcome257Text : String :=
  "{\"id\":1,\"jsonrpc\":\"2.0\",\"result\":{\"capabilities\":{\"methods\":[\"initialize\"\
    ,\"sessions/list\",\"sessions/subscribe\",\"session/screen\",\
    \"session/history\",\"session/attach\",\"session/table\",\"session/start\",\
    \"session/resume\",\"session/send\",\"session/detach\",\"session/kill\",\
    \"session/rename\",\"session/capture\",\"session/resize\",\"session/wait\",\
    \"session/upgrade\",\"sessions/unsubscribe\",\"session/input\"],\
    \"notifications\":[\"sessions/changed\",\"session/screen/changed\",\
    \"session/history/changed\",\"session/output\",\"session/table/changed\"]},\
    \"protocolVersion\":\"1\",\"serverInfo\":{\"build\":257,\"name\":\"linger\",\
    \"version\":\"0.1.0\"}}}"

/-- The welcome the `serve` of build 257 wrote, its answer of `initialize`, request 1, the first to
list `session/table` (`welcome257Text`), as ExactJSON reads it. -/
@[expose]
def welcome257 : Value :=
  .table
    #[("id", .integer 1), ("jsonrpc", .string "2.0"),
      ("result",
        .table
          #[("capabilities",
              .table
                #[("methods",
                    .array
                      #[.string "initialize", .string "sessions/list", .string "sessions/subscribe",
                        .string "session/screen", .string "session/history",
                        .string "session/attach", .string "session/table", .string "session/start",
                        .string "session/resume", .string "session/send", .string "session/detach",
                        .string "session/kill", .string "session/rename", .string "session/capture",
                        .string "session/resize", .string "session/wait", .string "session/upgrade",
                        .string "sessions/unsubscribe", .string "session/input"]),
                  ("notifications",
                    .array
                      #[.string "sessions/changed", .string "session/screen/changed",
                        .string "session/history/changed", .string "session/output",
                        .string "session/table/changed"])]),
            ("protocolVersion", .string "1"),
            ("serverInfo",
              .table
                #[("build", .integer 257), ("name", .string "linger"),
                  ("version", .string "0.1.0")])])]

/-- The result of `sessions/list`, request 2, of a host with no session, as the `serve` of builds
243, 245 and 257 each wrote it, as its text. -/
@[expose]
def listedText : String :=
  "{\"id\":2,\"jsonrpc\":\"2.0\",\"result\":{\"answer\":\"done\",\
    \"code\":0,\"records\":[],\"said\":[],\"saidDropped\":0}}"

/-- The result of `sessions/list`, request 2, of a host with no session, as the `serve` of builds
243, 245 and 257 each wrote it (`listedText`), as ExactJSON reads it. -/
@[expose]
def listed : Value :=
  .table
    #[("id", .integer 2), ("jsonrpc", .string "2.0"),
      ("result",
        .table
          #[("answer", .string "done"), ("code", .integer 0), ("records", .array #[]),
            ("said", .array #[]), ("saidDropped", .integer 0)])]

/-- The refusal of `session/kill`, request 2, with no name, as the `serve` of build 243 wrote it: an
error whose data is an object, the answer and its code, as its text. -/
@[expose]
def refused243Text : String :=
  "{\"error\":{\"code\":-32602,\"data\":{\"answer\":\"usage\",\"code\":2},\
    \"message\":\"invalid params\"},\"id\":2,\"jsonrpc\":\"2.0\"}"

/-- The refusal of `session/kill`, request 2, with no name, as the `serve` of build 243 wrote it: an
error whose data is an object, the answer and its code (`refused243Text`), as ExactJSON reads it. -/
@[expose]
def refused243 : Value :=
  .table
    #[("error",
        .table
          #[("code", .integer (-32602)),
            ("data", .table #[("answer", .string "usage"), ("code", .integer 2)]),
            ("message", .string "invalid params")]),
      ("id", .integer 2), ("jsonrpc", .string "2.0")]

/-- The refusal of `session/kill`, request 2, with no name, as the `serve` of builds 245 and 257
each wrote it: an error whose data is text, why, as its text. -/
@[expose]
def refused245Text : String :=
  "{\"error\":{\"code\":-32602,\"data\":\"session/kill: missing key \\\"name\\\"\",\
    \"message\":\"Invalid params\"},\"id\":2,\"jsonrpc\":\"2.0\"}"

/-- The refusal of `session/kill`, request 2, with no name, as the `serve` of builds 245 and 257
each wrote it: an error whose data is text, why (`refused245Text`), as ExactJSON reads it. -/
@[expose]
def refused245 : Value :=
  .table
    #[("error",
        .table
          #[("code", .integer (-32602)), ("data", .string "session/kill: missing key \"name\""),
            ("message", .string "Invalid params")]),
      ("id", .integer 2), ("jsonrpc", .string "2.0")]

/-- An update of an attach, request 2, as the `serve` of build 243 wrote it: `session/output` of
`shown243`, as its text. -/
@[expose]
def output243Text : String :=
  "{\"jsonrpc\":\"2.0\",\"method\":\"session/output\",\"params\":{\"data\":\"G1s/MjAyNmgb\
    XBtbPzEwNDlsG1s0bBtbPzZsG1s/N2gbWzE7MXIbKEIbKUIPG1swbRtbMkobWzNKG1swbRtbSGhpIA0KICAgDQ\
    ogICANCiAgIA0KICAgDQogICANCiAgIA0KICAgDQogICANCiAgIA0KICAgDQogICANCiAgIA0KICAgDQogICAN\
    CiAgIA0KICAgDQogICANCiAgIA0KICAgDQogICANCiAgIA0KICAgDQobWzRsG1s/NmwbWz83aBtbMG0bW0ggIC\
    AbWzBtG1sxOzFIGzcbWzNnG10yOwcbWz83aBtbPzFsGz4bWz8yNWgbWzAgcRtbPzIwMDRsG1s/MTAwMGwbWz8x\
    MDAybBtbPzEwMDNsG1s/MTAwNmwbWz8xMDA0bBtbPzZsG1s0bBsoQhspQhtbMG0bWzE7M0gbWz8yMDI2bA==\"\
    ,\"subscription\":2}}"

/-- The bytes the update of an attach the `serve` of build 243 wrote carries (`output243`). -/
@[expose]
def shown243 : List UInt8 :=
  [27, 91, 63, 50, 48, 50, 54, 104, 27, 92, 27, 91, 63, 49, 48, 52, 57, 108, 27, 91, 52, 108, 27,
    91, 63, 54, 108, 27, 91, 63, 55, 104, 27, 91, 49, 59, 49, 114, 27, 40, 66, 27, 41, 66, 15, 27,
    91, 48, 109, 27, 91, 50, 74, 27, 91, 51, 74, 27, 91, 48, 109, 27, 91, 72, 104, 105, 32, 13, 10,
    32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 32, 32, 32, 13,
    10, 32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 32, 32, 32,
    13, 10, 32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 32, 32,
    32, 13, 10, 32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 32,
    32, 32, 13, 10, 32, 32, 32, 13, 10, 32, 32, 32, 13, 10, 27, 91, 52, 108, 27, 91, 63, 54, 108,
    27, 91, 63, 55, 104, 27, 91, 48, 109, 27, 91, 72, 32, 32, 32, 27, 91, 48, 109, 27, 91, 49, 59,
    49, 72, 27, 55, 27, 91, 51, 103, 27, 93, 50, 59, 7, 27, 91, 63, 55, 104, 27, 91, 63, 49, 108,
    27, 62, 27, 91, 63, 50, 53, 104, 27, 91, 48, 32, 113, 27, 91, 63, 50, 48, 48, 52, 108, 27, 91,
    63, 49, 48, 48, 48, 108, 27, 91, 63, 49, 48, 48, 50, 108, 27, 91, 63, 49, 48, 48, 51, 108, 27,
    91, 63, 49, 48, 48, 54, 108, 27, 91, 63, 49, 48, 48, 52, 108, 27, 91, 63, 54, 108, 27, 91, 52,
    108, 27, 40, 66, 27, 41, 66, 27, 91, 48, 109, 27, 91, 49, 59, 51, 72, 27, 91, 63, 50, 48, 50,
    54, 108]

/-- An update of an attach, request 2, as the `serve` of build 243 wrote it: `session/output` of
`shown243` (`output243Text`), as ExactJSON reads it. -/
@[expose]
def output243 : Value :=
  .table
    #[("jsonrpc", .string "2.0"), ("method", .string "session/output"),
      ("params",
        .table #[("data", .string (Base64.encode shown243)), ("subscription", .integer 2)])]

/-- An update of an attach, request 2, as the `serve` of build 245 wrote it: `session/output` of
`shown245`, as its text. -/
@[expose]
def output245Text : String :=
  "{\"jsonrpc\":\"2.0\",\"method\":\"session/output\",\"params\":{\"data\":\"BxtbPzdoG1s/\
    MWwbPhtbPzI1aBtbMCBxG1s/MjAwNGwbWz8xMDAwbBtbPzEwMDJsG1s/MTAwM2wbWz8xMDA2bBtbPzEwMDRsG1\
    s/NmwbWzRsGyhCGylCG1swbRtbMTszSBtbPzIwMjZs\",\"subscription\":2}}"

/-- The bytes the update of an attach the `serve` of build 245 wrote carries (`output245`). -/
@[expose]
def shown245 : List UInt8 :=
  [7, 27, 91, 63, 55, 104, 27, 91, 63, 49, 108, 27, 62, 27, 91, 63, 50, 53, 104, 27, 91, 48, 32,
    113, 27, 91, 63, 50, 48, 48, 52, 108, 27, 91, 63, 49, 48, 48, 48, 108, 27, 91, 63, 49, 48, 48,
    50, 108, 27, 91, 63, 49, 48, 48, 51, 108, 27, 91, 63, 49, 48, 48, 54, 108, 27, 91, 63, 49, 48,
    48, 52, 108, 27, 91, 63, 54, 108, 27, 91, 52, 108, 27, 40, 66, 27, 41, 66, 27, 91, 48, 109, 27,
    91, 49, 59, 51, 72, 27, 91, 63, 50, 48, 50, 54, 108]

/-- An update of an attach, request 2, as the `serve` of build 245 wrote it: `session/output` of
`shown245` (`output245Text`), as ExactJSON reads it. -/
@[expose]
def output245 : Value :=
  .table
    #[("jsonrpc", .string "2.0"), ("method", .string "session/output"),
      ("params",
        .table #[("data", .string (Base64.encode shown245)), ("subscription", .integer 2)])]

/-- An update of an attach, request 2, as the `serve` of build 257 wrote it: `session/output` of
`shown257`, as its text. -/
@[expose]
def output257Text : String :=
  "{\"jsonrpc\":\"2.0\",\"method\":\"session/output\",\"params\":{\"data\":\"G1s/MjAyNmg=\
    \",\"subscription\":2}}"

/-- The bytes the update of an attach the `serve` of build 257 wrote carries (`output257`). -/
@[expose]
def shown257 : List UInt8 := [27, 91, 63, 50, 48, 50, 54, 104]

/-- An update of an attach, request 2, as the `serve` of build 257 wrote it: `session/output` of
`shown257` (`output257Text`), as ExactJSON reads it. -/
@[expose]
def output257 : Value :=
  .table
    #[("jsonrpc", .string "2.0"), ("method", .string "session/output"),
      ("params",
        .table #[("data", .string (Base64.encode shown257)), ("subscription", .integer 2)])]

/-- An update of a table, request 2, as the `serve` of build 257, the first to write one, wrote it:
`session/table/changed` of `frame257`, as its text. -/
@[expose]
def changed257Text : String :=
  "{\"jsonrpc\":\"2.0\",\"method\":\"session/table/changed\",\"params\":{\"cursor\":[0,\
    2,true],\"rows\":[[0,[[[null,null,0],[[1,32],[1,32],[1,32]]]]]],\
    \"size\":[1,3],\"subscription\":2,\"title\":[],\"version\":1}}"

/-- An update of a table, request 2, as the `serve` of build 257, the first to write one, wrote it:
`session/table/changed` of `frame257` (`changed257Text`), as ExactJSON reads it. -/
@[expose]
def changed257 : Value :=
  .table
    #[("jsonrpc", .string "2.0"), ("method", .string "session/table/changed"),
      ("params",
        .table
          #[("cursor", .array #[.integer 0, .integer 2, .boolean true]),
            ("rows",
              .array
                #[.array
                    #[.integer 0,
                      .array
                        #[.array
                            #[.array #[.null, .null, .integer 0],
                              .array
                                #[.array #[.integer 1, .integer 32],
                                  .array #[.integer 1, .integer 32],
                                  .array #[.integer 1, .integer 32]]]]]]),
            ("size", .array #[.integer 1, .integer 3]), ("subscription", .integer 2),
            ("title", .array #[]), ("version", .integer 1)])]

/-- The frame of the update of a table the `serve` of build 257 wrote (`changed257`): its first,
of the session's screen of one row of three columns, three blank cells drawn with the pane's own
colours, the cursor at the third. -/
@[expose]
def frame257 : Table.Frame :=
  { version := 1, rows := 1, cols := 3,
    changed :=
      [(0,
          [{ pen := { fg := .own, bg := .own, attrs := 0 },
             cells :=
               [{ width := 1, scalars := [' '] }, { width := 1, scalars := [' '] },
                 { width := 1, scalars := [' '] }] }])],
    cursor := { x := 2, y := 0, visible := true }, title := "" }

/-- What the `serve` of an older build wrote, frozen. -/
structure Host where
  /-- Its welcome, its answer of `initialize`, request 1. -/
  welcome : Value
  /-- Its result of `sessions/list`, request 2, of a host with no session. -/
  listed : Value
  /-- Its refusal of `session/kill`, request 2, with no name. -/
  refused : Value
  /-- An update of an attach, request 2. -/
  output : Value
  /-- The bytes the update carries. -/
  shown : List UInt8

/-- The older hosts: the `serve` of builds 243, 245 and 257. -/
@[expose]
def hosts : List Host :=
  [{ welcome := welcome243, listed, refused := refused243, output := output243, shown := shown243 },
    { welcome := welcome245, listed, refused := refused245, output := output245,
      shown := shown245 },
    { welcome := welcome257, listed, refused := refused245, output := output257,
      shown := shown257 }]

end Linger.App.Serve.Frozen
