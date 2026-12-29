module

public import Os.CoreSpec

public section

namespace Os.Listen

structure Row where
  inode : Nat
  endpoint : Option Endpoint
  deriving Repr, DecidableEq

private def digit (base : Nat) (b : UInt8) : Option Nat :=
  let lower := if 0x41 ≤ b ∧ b ≤ 0x46 then b + 0x20 else b
  let value :=
    if 0x30 ≤ b ∧ b ≤ 0x39 then b.toNat - 0x30
    else if 0x61 ≤ lower ∧ lower ≤ 0x66 then lower.toNat - 0x57 else base
  if value < base then some value else none

private def number (base : Nat) (bytes : List UInt8) : Option Nat :=
  if bytes.isEmpty then none
  else bytes.foldlM (fun n b => (fun d => n * base + d) <$> digit base b) 0

private def text (bytes : List UInt8) : String :=
  (String.fromUTF8? (ByteArray.mk bytes.toArray)).getD
    (String.ofList (bytes.map fun b => if b < 0x80 then Char.ofNat b.toNat else '\uFFFD'))

def socketInode (link : String) : Option Nat :=
  match link.toUTF8.toList with
  | 0x73 :: 0x6F :: 0x63 :: 0x6B :: 0x65 :: 0x74 :: 0x3A :: 0x5B :: rest =>
    if rest.getLast? == some 0x5D then number 10 rest.dropLast else none
  | _ => none

private def takeWords : Nat → List UInt8 → List (List UInt8) × List UInt8
  | 0, rest => ([], rest)
  | n + 1, line =>
    let start := line.dropWhile (· == 0x20)
    let (more, rest) := takeWords n (start.dropWhile (· != 0x20))
    (start.takeWhile (· != 0x20) :: more, rest)

private def body (table : ByteArray) : List (List UInt8) :=
  let pieces := table.toList.splitOn 0x0A
  ((if pieces.getLast? == some [] then pieces.dropLast else pieces).drop 1)

private structure UnixLine where
  flags : Nat
  type : Nat
  inode : Nat
  path : Option (List UInt8)

private def unixLine? (line : List UInt8) : Option UnixLine :=
  match takeWords 7 line with
  | ([slot, count, protocol, flags, type, state, inode], rest) =>
    let hex := [slot.dropLast, count, protocol, state].all fun word => (number 16 word).isSome
    if slot.getLast? == some 0x3A && hex then
      match number 16 flags, number 16 type, number 10 inode, rest with
      | some flags, some type, some inode, [] => some { flags, type, inode, path := none }
      | some flags, some type, some inode, 0x20 :: path =>
        some { flags, type, inode, path := some path }
      | _, _, _, _ => none
    else none
  | _ => none

private def unixEndpoint (flags type : Nat) : Option String → Option Endpoint
  | none => none
  | some path =>
    let listens := (type == 1 || type == 5) && (flags &&& 0x10000) != 0
    if type == 2 then some (.unix path false) else if listens then some (.unix path true) else none

def unixRows (table : ByteArray) : List Row :=
  let read :=
    (body table).foldl
      (fun (read : List UnixLine) line =>
        match unixLine? line, read with
        | some row, _ => row :: read
        | none, ⟨flags, type, inode, some path⟩ :: rest =>
          ⟨flags, type, inode, some (path ++ 0x0A :: line)⟩ :: rest
        | none, _ => read)
      []
  read.reverse.map fun row =>
    { inode := row.inode, endpoint := unixEndpoint row.flags row.type (row.path.map text) }

private def ipRows (table : ByteArray) (endpoint : Nat → Nat → Option Endpoint) : List Row :=
  (body table).filterMap fun line =>
    match takeWords 10 line with
    | ([_, address, _, state, _, _, _, _, _, inode], _) =>
      match address.splitOn 0x3A, number 16 state, number 10 inode with
      | [_, port], some state, some inode =>
        (fun port => { inode, endpoint := endpoint state port }) <$> number 16 port
      | _, _, _ => none
    | _ => none

def tcpRows (table : ByteArray) : List Row :=
  ipRows table fun state port => if state == 0x0A then some (.tcp port) else none

def udpRows (table : ByteArray) : List Row :=
  ipRows table fun _ port => if port == 0 then none else some (.udp port)

def report (held : List Nat) (rows : List Row) : List Endpoint :=
  (rows.filterMap fun row => if held.contains row.inode then row.endpoint else none).eraseDups

def ofReport (entry : String) : Option Endpoint :=
  let bytes := entry.toUTF8.toList
  match text (bytes.takeWhile (· != 0x20)), bytes.dropWhile (· != 0x20) with
  | "tcp", 0x20 :: rest => Endpoint.tcp <$> number 10 rest
  | "udp", 0x20 :: rest => Endpoint.udp <$> number 10 rest
  | "stream", 0x20 :: rest => some (.unix (text rest) true)
  | "dgram", 0x20 :: rest => some (.unix (text rest) false)
  | _, _ => none

end Os.Listen
