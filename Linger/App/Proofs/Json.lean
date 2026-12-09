module

import all Linger.App.CoreCode.Json
import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Serve

/-! # What `serve` reads and writes as JSON

Each field of what `serve` reads and writes as JSON, `Linger.App.Serve.json`, is the function of
its name, by which simp and the proofs of the headlines that state it read the bundle.
-/

namespace Linger.App.Serve

/-- `serve` reads a method's call as `Method.reader` reads it. -/
@[simp]
theorem json_reader : json.reader = Method.reader := rfl

/-- `serve` reads a line as `readLine` reads it. -/
@[simp]
theorem json_readLine : json.readLine = readLine := rfl

/-- `serve` reads a call's request and input as `Call.request?` reads them. -/
@[simp]
theorem json_request? : json.request? = Call.request? := rfl

/-- `serve` gives of what a request found and what it shows the result `result` gives. -/
@[simp]
theorem json_result : json.result = result := rfl

/-- `serve` gives of a listing's rows the records `records` gives. -/
@[simp]
theorem json_records : json.records = records := rfl

end Linger.App.Serve
