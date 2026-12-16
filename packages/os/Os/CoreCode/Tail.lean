module

public section

/-! # Os.Tail — the last lines of a stream linger reads only to tell how it ends

A transport's standard error tells why the transport failed, and tells it last, after whatever it
wrote before, as ssh writes its banner and its warnings first. linger reads such a stream as it
comes, so that its writer never waits on a full pipe, and keeps only its end (`Tail.add`), at most
twice a cap of bytes whatever the stream's length, of which it tells the last lines, at most the
cap (`Tail.lines`). -/

namespace Os

/-- The end of a stream read so far: its last bytes, at most twice the cap they are read with, and
whether bytes before them were dropped. -/
structure Tail where
  /-- The stream's last bytes. -/
  bytes : ByteArray := .empty
  /-- Whether bytes before them were dropped. -/
  cut : Bool := false

/-- The end of the stream after `chunk`: once it would hold more than twice `cap` bytes, its last
`cap` alone, the bytes before them dropped. -/
def Tail.add (cap : Nat) (t : Tail) (chunk : ByteArray) : Tail :=
  let bytes := t.bytes ++ chunk
  if bytes.size ≤ 2 * cap then { t with bytes }
  else { bytes := bytes.extract (bytes.size - cap) bytes.size, cut := true }

/-- The last lines of the stream: its last `cap` bytes, and when bytes before them were dropped,
only those after the first newline within them, so that no line it tells is cut short at its
start, and none when no newline is within them. -/
def Tail.lines (cap : Nat) (t : Tail) : ByteArray :=
  let last := t.bytes.extract (t.bytes.size - cap) t.bytes.size
  if t.cut || cap < t.bytes.size then
    match last.findIdx? (· == 10) with
    | some i => last.extract (i + 1) last.size
    | none => .empty
  else last

end Os
