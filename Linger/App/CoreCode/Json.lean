module

public import Linger.App.CoreSpec.Serve
import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Serve

public section

/-! # Linger.App.Serve.json — what `serve` reads and writes as JSON, one bundle

What `serve` reads and writes as JSON, as the headlines state it: how it reads a method's call
(`Method.reader`), a line (`readLine`) and a call's request and input (`Call.request?`), the result
it gives of what a request found and what it shows (`result`), and the records it gives of a
listing's rows, which `ls --porcelain` prints (`records`). -/

namespace Linger.App.Serve

/-- What `serve` reads and writes as JSON, the bundle `one_request`, `serve_is_jsonrpc`,
`subscriptions_exact`, `writes_clean` and `listing_exact` state: each field is the function of its
name, which the pure code calls by that name and the `WorldCode` modules through the bundle. -/
def json : Json where
  reader := Method.reader
  readLine := Serve.readLine
  request? := Call.request?
  result := Serve.result
  records := Serve.records

end Linger.App.Serve
