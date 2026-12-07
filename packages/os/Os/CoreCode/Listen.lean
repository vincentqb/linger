module

public import Os.CoreSpec

public section

/-! # What a process listens on, read from the system's words

On Linux, `Os.Shell.listening` reads which sockets a process holds by the inode the link of each of
its descriptors names, `socket:[INODE]`, and the tables of its network namespace's sockets,
`/proc/<pid>/net/unix`, `tcp`, `tcp6`, `udp` and `udp6`, each a line of headings and then a line for
each socket. This module reads those words: a link's inode (`socketInode`), each table's rows, a
socket's inode and the endpoint it listens on or is bound to, if any (`unixRows`, `tcpRows`,
`udpRows`), and the report, the endpoints of the rows of the sockets held, each once (`report`). On
macOS the system tells each endpoint in a word of its own (`ofReport`). -/

namespace Os.Listen

/-- One socket of a table: its inode, and the endpoint it listens on or is bound to, `none` for one
that does neither, as a connection's socket. -/
structure Row where
  /-- The socket's inode number, which the link of a descriptor that holds it names. -/
  inode : Nat
  /-- What it listens on or is bound to, if anything. -/
  endpoint : Option Endpoint
  deriving Repr, DecidableEq

/-- The value of one digit, in base `base`, 10 or 16, upper or lower case; `none` for a byte that
is no digit of it. -/
private def digit (base : Nat) (b : UInt8) : Option Nat :=
  let lower := if 0x41 ≤ b ∧ b ≤ 0x46 then b + 0x20 else b
  let value :=
    if 0x30 ≤ b ∧ b ≤ 0x39 then b.toNat - 0x30
    else if 0x61 ≤ lower ∧ lower ≤ 0x66 then lower.toNat - 0x57 else base
  if value < base then some value else none

/-- The number the bytes spell in base `base`, 10 or 16; `none` for no bytes or a byte that is no
digit. -/
private def number (base : Nat) (bytes : List UInt8) : Option Nat :=
  if bytes.isEmpty then none
  else bytes.foldlM (fun n b => (fun d => n * base + d) <$> digit base b) 0

/-- Text of bytes that should be UTF-8, as the system writes a path: a byte of a sequence that is
not shows as U+FFFD. -/
private def text (bytes : List UInt8) : String :=
  (String.fromUTF8? (ByteArray.mk bytes.toArray)).getD
    (String.ofList (bytes.map fun b => if b < 0x80 then Char.ofNat b.toNat else '\uFFFD'))

/-- The inode of the socket a descriptor's link names, `socket:[INODE]`; `none` for a link to
anything else. -/
def socketInode (link : String) : Option Nat :=
  match link.toUTF8.toList with
  | 0x73 :: 0x6F :: 0x63 :: 0x6B :: 0x65 :: 0x74 :: 0x3A :: 0x5B :: rest =>
    if rest.getLast? == some 0x5D then number 10 rest.dropLast else none
  | _ => none

/-- The first `n` words of a line, each after the spaces before it, and the rest of the line after
the last of them, as it is. -/
private def takeWords : Nat → List UInt8 → List (List UInt8) × List UInt8
  | 0, rest => ([], rest)
  | n + 1, line =>
    let start := line.dropWhile (· == 0x20)
    let (more, rest) := takeWords n (start.dropWhile (· != 0x20))
    (start.takeWhile (· != 0x20) :: more, rest)

/-- The lines of a table after its line of headings: the system ends each line with a newline, so
the piece after the last is none. -/
private def body (table : ByteArray) : List (List UInt8) :=
  let pieces := table.toList.splitOn 0x0A
  ((if pieces.getLast? == some [] then pieces.dropLast else pieces).drop 1)

/-- A line of the Unix table as its words read: the socket's flags, type and inode, and the bytes
of the path it is bound to, after a space, if it is bound. -/
private structure UnixLine where
  flags : Nat
  type : Nat
  inode : Nat
  path : Option (List UInt8)

/-- A line of the Unix table, if it reads as one: the slot, which ends with a colon, then the
reference count, the protocol, the flags, the type and the state, in hexadecimal, and the inode, in
decimal; then nothing, or a space and the path. -/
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

/-- What a Unix socket is, from its flags, type and path: one that listens, a stream (`1`) or
sequenced-packet (`5`) socket whose flags hold `0x10000`, as the system marks one, by its path,
and a datagram socket (`2`) bound to a path by it; nothing for an unbound socket or any other. -/
private def unixEndpoint (flags type : Nat) : Option String → Option Endpoint
  | none => none
  | some path =>
    let listens := (type == 1 || type == 5) && (flags &&& 0x10000) != 0
    if type == 2 then some (.unix path false) else if listens then some (.unix path true) else none

/-- The rows of the Unix table, `/proc/<pid>/net/unix`: each line that reads as one (`unixLine?`)
is a socket's, and every other goes on with the path of the line before it, since the system writes
a path as it is, a newline included, so a path whose next line reads as a row is cut short there.
A path in the abstract namespace begins with `@`, as the system spells it, and so does each NUL in
it. -/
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

/-- The rows of an IP table, whose lines read, word by word: the slot, the local address and port,
in hexadecimal and apart at a colon, the remote ones, the state, in hexadecimal, four words more,
the user and the timeout, and the inode, in decimal. `endpoint state port` is the endpoint of a
socket in that state bound to that port, if any. -/
private def ipRows (table : ByteArray) (endpoint : Nat → Nat → Option Endpoint) : List Row :=
  (body table).filterMap fun line =>
    match takeWords 10 line with
    | ([_, address, _, state, _, _, _, _, _, inode], _) =>
      match address.splitOn 0x3A, number 16 state, number 10 inode with
      | [_, port], some state, some inode =>
        (fun port => { inode, endpoint := endpoint state port }) <$> number 16 port
      | _, _, _ => none
    | _ => none

/-- The rows of a TCP table, `/proc/<pid>/net/tcp` or `tcp6`: a socket that listens, in state
`0A`, listens on its port, and no other socket of the table listens on anything. -/
def tcpRows (table : ByteArray) : List Row :=
  ipRows table fun state port => if state == 0x0A then some (.tcp port) else none

/-- The rows of a UDP table, `/proc/<pid>/net/udp` or `udp6`: a socket bound to a port, any but
`0`, is bound to it, whatever its state. -/
def udpRows (table : ByteArray) : List Row :=
  ipRows table fun _ port => if port == 0 then none else some (.udp port)

/-- The endpoints of the rows whose sockets a process holds, by their inodes, `held`, each once, in
the order of the first row that has it. -/
def report (held : List Nat) (rows : List Row) : List Endpoint :=
  (rows.filterMap fun row => if held.contains row.inode then row.endpoint else none).eraseDups

/-- An endpoint as the system tells it on macOS, a word for each: `tcp` or `udp` and a port, in
decimal, or `stream` or `dgram` and a Unix socket's path, each after one space. -/
def ofReport (entry : String) : Option Endpoint :=
  let bytes := entry.toUTF8.toList
  match text (bytes.takeWhile (· != 0x20)), bytes.dropWhile (· != 0x20) with
  | "tcp", 0x20 :: rest => Endpoint.tcp <$> number 10 rest
  | "udp", 0x20 :: rest => Endpoint.udp <$> number 10 rest
  | "stream", 0x20 :: rest => some (.unix (text rest) true)
  | "dgram", 0x20 :: rest => some (.unix (text rest) false)
  | _, _ => none

end Os.Listen
