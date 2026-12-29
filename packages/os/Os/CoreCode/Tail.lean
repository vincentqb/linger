module

public section

namespace Os

structure Tail where
  bytes : ByteArray := .empty
  cut : Bool := false

def Tail.add (cap : Nat) (t : Tail) (chunk : ByteArray) : Tail :=
  let bytes := t.bytes ++ chunk
  if bytes.size ≤ 2 * cap then { t with bytes }
  else { bytes := bytes.extract (bytes.size - cap) bytes.size, cut := true }

def Tail.lines (cap : Nat) (t : Tail) : ByteArray :=
  let last := t.bytes.extract (t.bytes.size - cap) t.bytes.size
  if t.cut || cap < t.bytes.size then
    match last.findIdx? (· == 10) with
    | some i => last.extract (i + 1) last.size
    | none => .empty
  else last

end Os
