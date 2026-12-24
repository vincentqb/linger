module

public import Linger.App.CoreSpec.Serve
import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Serve
import ExactJSON.Solution.Read

public section

/-! # Linger.App.Serve.json — how `serve` reads its lines, and its JSON, one bundle

How `serve` reads its lines and what it reads and writes as JSON, as the headlines state it: how it
reads a method's call (`Method.reader`), the lines of its input (`Lines`, `Lines.feed`), a line
(`readLine`) and a call's request and input (`Call.request?`), the result it gives of what a
request found and what it shows (`result`), and the records it gives of a listing's rows, which
`ls --porcelain` prints (`records`). The reader of lines and of a line's text is private to this
module, so that the program reaches it only through the bundle. -/

namespace Linger.App.Serve

/-- The line being read: its bytes so far, last first, how many, and whether it has passed
`lineCap`, after which its bytes are dropped. -/
private structure Lines where
  /-- The line's bytes so far, last first. -/
  pending : List UInt8 := []
  /-- How many bytes `pending` holds. -/
  size : Nat := 0
  /-- Whether the line has passed `lineCap`. -/
  over : Bool := false

/-- The line being read after one more byte, and the line it ends, at a newline. -/
private def Lines.push (l : Lines) (b : UInt8) : Lines × Option Received :=
  if b = 10 then ({}, some (if l.over then .overlong else .text l.pending.reverse))
  else
    if l.over then (l, none)
    else
      if l.size < lineCap then
        ({ l with
            pending := b :: l.pending, size := l.size + 1 },
          none)
      else ({ over := true }, none)

/-- The line being read after `bytes`, and the lines they end, in order. -/
private def Lines.feed (l : Lines) (bytes : List UInt8) : Lines × List Received :=
  let (last, ended) :=
    bytes.foldl
      (fun (acc : Lines × List Received) b =>
        match acc.1.push b with
        | (next, some ended) => (next, ended :: acc.2)
        | (next, none) => (next, acc.2))
      (l, [])
  (last, ended.reverse)

/-- **How `serve` reads a line**: as ExactJSON reads JSON, any RFC 8259 text, nested at most
`Listing.depth` deep (`Value.reader`), however it is spelled. -/
private def readLine (bytes : ByteArray) : Except ExactJSON.ReadError ExactJSON.Value :=
  (ExactJSON.Value.reader Linger.Display.Listing.depth).run bytes

/-- How `serve` reads its lines and what it reads and writes as JSON, the bundle `one_request`,
`serve_is_jsonrpc`, `subscriptions_exact`, `writes_clean` and `listing_exact` state: each field is
the function of its name, which the pure code calls by that name and the `WorldCode` modules
through the bundle, and the reader of lines, from the empty line, and of a line's text, which only
the bundle reaches. -/
def json : Json where
  reader := Method.reader
  L := Lines
  start := {}
  feed := Lines.feed
  readLine := readLine
  request? := Call.request?
  result := Serve.result
  records := Serve.records

end Linger.App.Serve
