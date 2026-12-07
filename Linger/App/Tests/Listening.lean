module

import Os.CoreCode.Listen
meta import Os.CoreCode.Listen

/-! Fixtures of the words `Linger.App.Api.listening` reads through `Os.Shell.listening`: a
descriptor's link, the socket tables of `/proc/<pid>/net`, as Linux writes them, and the words
the shim makes of libproc's report on macOS. A Unix socket that listens is a stream one with the
flag `0x10000`, a connection accepted from it carries its path without the flag, a path goes on
past a newline, and a TCP socket listens only in state `0A`. -/

namespace Linger.App.Tests.Listening

open Os.Listen

-- a descriptor's link names a socket by its inode, and nothing else
#guard socketInode "socket:[12345]" == some 12345

#guard ["pipe:[12]", "socket:[]", "socket:[1a]", "socket:[12"].all (socketInode · == none)

/-- The Unix table: a listener whose path holds a newline, a connection it accepted, a datagram
socket bound to a path, a listener in the abstract namespace and an unbound socket. -/
def unixTable : ByteArray :=
  ("Num       RefCount Protocol Flags    Type St Inode Path\n" ++
      "0000000000000000: 00000002 00000000 00010000 0001 01 12345 /tmp/t/listen here\nnow.sock\n" ++
      "ffff8881a0b1c2d3: 00000003 00000000 00000000 0001 03 12346 /tmp/t/listen here\nnow.sock\n" ++
      "0000000000000000: 00000002 00000000 00000000 0002 01 12347 /tmp/t/notify\n" ++
      "0000000000000000: 00000002 00000000 00010000 0005 01 12348 @abstract@\n" ++
      "0000000000000000: 00000003 00000000 00000000 0001 03 12349\n").toUTF8

#guard
  unixRows unixTable ==
    [{ inode := 12345, endpoint := some (.unix "/tmp/t/listen here\nnow.sock" true) },
      { inode := 12346, endpoint := none },
      { inode := 12347, endpoint := some (.unix "/tmp/t/notify" false) },
      { inode := 12348, endpoint := some (.unix "@abstract@" true) },
      { inode := 12349, endpoint := none }]

/-- A TCP table: a socket that listens on 8080 and a connection to it. -/
def tcpTable : ByteArray :=
  ("  sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout " ++
      "inode\n" ++
      "   0: 0100007F:1F90 00000000:0000 0A 00000000:00000000 00:00000000 00000000  1000        0 " ++
      "22222 1 0000000000000000 100 0 0 10 0\n" ++
      "   1: 0100007F:1F90 0100007F:D431 01 00000000:00000000 00:00000000 00000000  1000        0 " ++
      "22223 1 0000000000000000 20 4 30 10 -1\n").toUTF8

#guard
  tcpRows tcpTable ==
    [{ inode := 22222, endpoint := some (.tcp 8080) }, { inode := 22223, endpoint := none }]

/-- A UDP table: a socket bound to port 53 and one bound to none. -/
def udpTable : ByteArray :=
  ("   sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout " ++
      "inode ref pointer drops\n" ++
      "  100: 0100007F:0035 00000000:0000 07 00000000:00000000 00:00000000 00000000  1000        0 " ++
      "33333 2 0000000000000000 0\n" ++
      "  101: 00000000:0000 00000000:0000 07 00000000:00000000 00:00000000 00000000  1000        0 " ++
      "33334 2 0000000000000000 0\n").toUTF8

#guard
  udpRows udpTable ==
    [{ inode := 33333, endpoint := some (.udp 53) }, { inode := 33334, endpoint := none }]

-- a report names the endpoints of the sockets held alone, each once
#guard
  report [22222, 12346, 12347, 33333, 33334, 99999]
      (unixRows unixTable ++ tcpRows tcpTable ++ tcpRows tcpTable ++ udpRows udpTable) ==
    [.unix "/tmp/t/notify" false, .tcp 8080, .udp 53]

#guard report [] (unixRows unixTable) == []

-- macOS: a word for each endpoint
#guard
  ["tcp 8080", "udp 53", "stream /tmp/t/a b", "dgram /tmp/t/notify"].map ofReport ==
    [some (.tcp 8080), some (.udp 53), some (.unix "/tmp/t/a b" true),
      some (.unix "/tmp/t/notify" false)]

#guard ["tcp", "tcp ", "tcp 80x", "raw 1", "", "stream"].all fun entry => (ofReport entry).isNone

end Linger.App.Tests.Listening
