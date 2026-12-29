module

public import Linger.App.CoreSpec.Remote
public import Linger.App.CoreSpec.Screen

public section

/-! # The lines an older host's `serve` wrote, frozen

The lines that `Linger.App.CoreSpec` states linger, as a remote host's client, reads as what they
are (`Remote.Older`): of the `serve` of build 619, the oldest linger speaks with (`Remote.floor`),
its welcome, its result of a listing, its refusal of a call whose params it does not take, an
update of an attach and one of a table. Each is a line the build's own binary wrote, as its text and
as the value ExactJSON reads of it (`Value.reader`), which `Linger.App.Tests.Frozen` checks; an
update of an attach holds its bytes in base64 (`Base64.encode`). A later host's format adds its
lines here, from the build that writes them. -/

namespace Linger.App.Serve.Frozen

open ExactJSON (Value)

/-- The welcome the `serve` of build 619 wrote, its answer of `initialize`, request 1, as its text.
-/
@[expose]
def welcome619Text : String :=
  "{\"id\":1,\"jsonrpc\":\"2.0\",\"result\":{\"capabilities\":{\"methods\":[\"initialize\",\"\
    sessions/list\",\"sessions/subscribe\",\"session/screen\",\"session/history\",\"session/at\
    tach\",\"session/table\",\"session/start\",\"session/resume\",\"session/send\",\"session/d\
    etach\",\"session/kill\",\"session/rename\",\"session/capture\",\"session/resize\",\"sessi\
    on/wait\",\"sessions/unsubscribe\",\"session/input\",\"session/keys\"],\"notifications\":[\
    \"sessions/changed\",\"session/screen/changed\",\"session/history/changed\",\"session/outp\
    ut\",\"session/table/changed\",\"serve/pending\"]},\"protocolVersion\":\"1\",\"serverInfo\
    \":{\"build\":619,\"name\":\"linger\",\"version\":\"0.1.0\"}}}"

/-- The welcome the `serve` of build 619 wrote, its answer of `initialize`, request 1
(`welcome619Text`), as ExactJSON reads it. -/
@[expose]
def welcome619 : Value :=
  .tableOf
    [("id", .integer 1), ("jsonrpc", .string "2.0"),
      ("result",
        .tableOf
          [("capabilities",
              .tableOf
                [("methods",
                    .array
                      #[.string "initialize", .string "sessions/list", .string "sessions/subscribe",
                        .string "session/screen", .string "session/history",
                        .string "session/attach", .string "session/table", .string "session/start",
                        .string "session/resume", .string "session/send", .string "session/detach",
                        .string "session/kill", .string "session/rename", .string "session/capture",
                        .string "session/resize", .string "session/wait",
                        .string "sessions/unsubscribe", .string "session/input",
                        .string "session/keys"]),
                  ("notifications",
                    .array
                      #[.string "sessions/changed", .string "session/screen/changed",
                        .string "session/history/changed", .string "session/output",
                        .string "session/table/changed", .string "serve/pending"])]),
            ("protocolVersion", .string "1"),
            ("serverInfo",
              .tableOf
                [("build", .integer 619), ("name", .string "linger"),
                  ("version", .string "0.1.0")])])]

/-- The result of `sessions/list`, request 2, of a host with no session, as the `serve` of build 619
wrote it, as its text. -/
@[expose]
def listed619Text : String :=
  "{\"id\":2,\"jsonrpc\":\"2.0\",\"result\":{\"answer\":\"done\",\"code\":0,\"records\":[],\"\
    said\":[],\"saidDropped\":0}}"

/-- The result of `sessions/list`, request 2, of a host with no session, as the `serve` of build 619
wrote it (`listed619Text`), as ExactJSON reads it. -/
@[expose]
def listed619 : Value :=
  .tableOf
    [("id", .integer 2), ("jsonrpc", .string "2.0"),
      ("result",
        .tableOf
          [("answer", .string "done"), ("code", .integer 0), ("records", .array #[]),
            ("said", .array #[]), ("saidDropped", .integer 0)])]

/-- The refusal of `session/kill`, request 2, with no name, as the `serve` of build 619 wrote it: an
error whose data is text, why, as its text. -/
@[expose]
def refused619Text : String :=
  "{\"error\":{\"code\":-32602,\"data\":\"session/kill: missing key \\\"name\\\"\",\"message\
    \":\"Invalid params\"},\"id\":2,\"jsonrpc\":\"2.0\"}"

/-- The refusal of `session/kill`, request 2, with no name, as the `serve` of build 619 wrote it: an
error whose data is text, why (`refused619Text`), as ExactJSON reads it. -/
@[expose]
def refused619 : Value :=
  .tableOf
    [("error",
        .tableOf
          [("code", .integer (-32602)), ("data", .string "session/kill: missing key \"name\""),
            ("message", .string "Invalid params")]),
      ("id", .integer 2), ("jsonrpc", .string "2.0")]

/-- An update of an attach, request 2, as the `serve` of build 619 wrote it: `session/output` of
`shown619`, as its text. -/
@[expose]
def output619Text : String :=
  "{\"jsonrpc\":\"2.0\",\"method\":\"session/output\",\"params\":{\"data\":\"G1s/MjAyNmgbXBtb\
    PzY5bBtbPzEwNDlsG104OzsbXBtbPjRtG1s8OTl1G1s0bBtbPzZsG1s/N2gbWzE7MXIbKEIbKUIPG1swbRtbOTk5OT\
    s5OTk5SBtbMUobW0gbWzRsG1s/NmwbWz83aBtbPzQ3aBtbMG0bWzk5OTk7OTk5OUgbWzFKG1tIG1swbRtbSCAgIBtb\
    MG0bWzE7MUgbNxtbPzQ3bBtbMG0bW0hhYhtbMDsxbWMbWzBtG1sxOzFIGzcbWzNnG10yO3Q2MTkHG1s/N2gbWz8xbB\
    s+G1s/NWwbWz8yNWgbWzAgcRtbPzEybBtbPzIwMDRsG1s/OWwbWz8xMDAwbBtbPzEwMDFsG1s/MTAwMmwbWz8xMDAz\
    bBtbPzEwMDVsG1s/MTAwNmwbWz8xMDE1bBtbPzEwMTZsG1s/MTAwNGwbWz82bBtbNGwbKEIbKUIbWzA7MW0bWzE7M0\
    gbWz8yMDI2bA==\",\"subscription\":2}}"

/-- The bytes the update of an attach the `serve` of build 619 wrote carries (`output619`). -/
@[expose]
def shown619 : List UInt8 :=
  [27, 91, 63, 50, 48, 50, 54, 104, 27, 92, 27, 91, 63, 54, 57, 108, 27, 91, 63, 49, 48, 52, 57,
    108, 27, 93, 56, 59, 59, 27, 92, 27, 91, 62, 52, 109, 27, 91, 60, 57, 57, 117, 27, 91, 52, 108,
    27, 91, 63, 54, 108, 27, 91, 63, 55, 104, 27, 91, 49, 59, 49, 114, 27, 40, 66, 27, 41, 66, 15,
    27, 91, 48, 109, 27, 91, 57, 57, 57, 57, 59, 57, 57, 57, 57, 72, 27, 91, 49, 74, 27, 91, 72, 27,
    91, 52, 108, 27, 91, 63, 54, 108, 27, 91, 63, 55, 104, 27, 91, 63, 52, 55, 104, 27, 91, 48, 109,
    27, 91, 57, 57, 57, 57, 59, 57, 57, 57, 57, 72, 27, 91, 49, 74, 27, 91, 72, 27, 91, 48, 109, 27,
    91, 72, 32, 32, 32, 27, 91, 48, 109, 27, 91, 49, 59, 49, 72, 27, 55, 27, 91, 63, 52, 55, 108,
    27, 91, 48, 109, 27, 91, 72, 97, 98, 27, 91, 48, 59, 49, 109, 99, 27, 91, 48, 109, 27, 91, 49,
    59, 49, 72, 27, 55, 27, 91, 51, 103, 27, 93, 50, 59, 116, 54, 49, 57, 7, 27, 91, 63, 55, 104,
    27, 91, 63, 49, 108, 27, 62, 27, 91, 63, 53, 108, 27, 91, 63, 50, 53, 104, 27, 91, 48, 32, 113,
    27, 91, 63, 49, 50, 108, 27, 91, 63, 50, 48, 48, 52, 108, 27, 91, 63, 57, 108, 27, 91, 63, 49,
    48, 48, 48, 108, 27, 91, 63, 49, 48, 48, 49, 108, 27, 91, 63, 49, 48, 48, 50, 108, 27, 91, 63,
    49, 48, 48, 51, 108, 27, 91, 63, 49, 48, 48, 53, 108, 27, 91, 63, 49, 48, 48, 54, 108, 27, 91,
    63, 49, 48, 49, 53, 108, 27, 91, 63, 49, 48, 49, 54, 108, 27, 91, 63, 49, 48, 48, 52, 108, 27,
    91, 63, 54, 108, 27, 91, 52, 108, 27, 40, 66, 27, 41, 66, 27, 91, 48, 59, 49, 109, 27, 91, 49,
    59, 51, 72, 27, 91, 63, 50, 48, 50, 54, 108]

/-- An update of an attach, request 2, as the `serve` of build 619 wrote it: `session/output` of
`shown619` (`output619Text`), as ExactJSON reads it. -/
@[expose]
def output619 : Value :=
  .tableOf
    [("jsonrpc", .string "2.0"), ("method", .string "session/output"),
      ("params",
        .tableOf [("data", .string (Base64.encode shown619)), ("subscription", .integer 2)])]

/-- An update of a table, request 2, as the `serve` of build 619 wrote it: `session/table/changed`
of the first frame of the screen `look619` holds, as its text. -/
@[expose]
def changed619Text : String :=
  "{\"jsonrpc\":\"2.0\",\"method\":\"session/table/changed\",\"params\":{\"clipboard\":{\"dro\
    pped\":0,\"writes\":[]},\"cursor\":[0,2,true],\"history\":{\"back\":0,\"dropped\":0,\"eras\
    e\":true,\"length\":0,\"rows\":[]},\"modes\":{\"appCursor\":false,\"appKeypad\":false,\"br\
    acketedPaste\":false,\"cursorBlink\":false,\"cursorShape\":0,\"focus\":false,\"mouse\":0,\
    \"mouseEncoding\":0,\"reverseVideo\":false},\"rows\":[[0,[[[null,null,0],[[1,97],[1,98]]],\
    [[null,null,1],[[1,99]]]]]],\"size\":[1,3],\"subscription\":2,\"title\":[116,54,49,57],\"v\
    ersion\":1}}"

/-- An update of a table, request 2, as the `serve` of build 619 wrote it: `session/table/changed`
of the first frame of the screen `look619` holds (`changed619Text`), as ExactJSON reads it. -/
@[expose]
def changed619 : Value :=
  .tableOf
    [("jsonrpc", .string "2.0"), ("method", .string "session/table/changed"),
      ("params",
        .tableOf
          [("clipboard", .tableOf [("dropped", .integer 0), ("writes", .array #[])]),
            ("cursor", .array #[.integer 0, .integer 2, .boolean true]),
            ("history",
              .tableOf
                [("back", .integer 0), ("dropped", .integer 0), ("erase", .boolean true),
                  ("length", .integer 0), ("rows", .array #[])]),
            ("modes",
              .tableOf
                [("appCursor", .boolean false), ("appKeypad", .boolean false),
                  ("bracketedPaste", .boolean false), ("cursorBlink", .boolean false),
                  ("cursorShape", .integer 0), ("focus", .boolean false), ("mouse", .integer 0),
                  ("mouseEncoding", .integer 0), ("reverseVideo", .boolean false)]),
            ("rows",
              .array
                #[.array
                    #[.integer 0,
                      .array
                        #[.array
                            #[.array #[.null, .null, .integer 0],
                              .array
                                #[.array #[.integer 1, .integer 97],
                                  .array #[.integer 1, .integer 98]]],
                          .array
                            #[.array #[.null, .null, .integer 1],
                              .array #[.array #[.integer 1, .integer 99]]]]]]),
            ("size", .array #[.integer 1, .integer 3]), ("subscription", .integer 2),
            ("title", .array #[.integer 116, .integer 54, .integer 49, .integer 57]),
            ("version", .integer 1)])]

/-- The look the update of a table the `serve` of build 619 wrote gives (`changed619`): `abc` on one
row of three columns, `c` bold, the cursor at the third column, the title `t619`, and a history
erased and empty. -/
@[expose]
def look619 : Table.Look :=
  {
    grid :=
      { rows := 1, cols := 3,
        lines :=
          [[{ pen := { fg := .own, bg := .own, attrs := 0 },
              cells := [{ width := 1, scalars := ['a'] }, { width := 1, scalars := ['b'] }] },
              { pen := { fg := .own, bg := .own, attrs := 1 },
                cells := [{ width := 1, scalars := ['c'] }] }]],
        cursor := { x := 2, y := 0, visible := true }, title := "t619" },
    passed := { history := { erase := true } } }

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
  /-- An update of a table, request 2. -/
  changed : Value
  /-- The look the update carries. -/
  look : Table.Look

/-- The older hosts linger speaks with: the `serve` of build 619. -/
@[expose]
def hosts : List Host :=
  [{ welcome := welcome619, listed := listed619, refused := refused619, output := output619,
     shown := shown619, changed := changed619, look := look619 }]

end Linger.App.Serve.Frozen
