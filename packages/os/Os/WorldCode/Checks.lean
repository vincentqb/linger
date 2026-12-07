module

public import Os.WorldSpec
import Os.WorldCode
import Std.Async.TCP
import Std.Async.UDP
meta import SoftwareChallenge.Attributes -- shake: keep

/-! # The checks of the OS boundary's world claims

`Os.Wait.Lasts` says that a sleep lasts at least as long as it was asked to, `Os.Exec.Keeps`
that an exec keeps the process, its children and the descriptors it does not close,
`Os.Place.NoReplace` that a link or a rename that may not replace never replaces a name, and
`Os.Lock.Tells` that `fstat` and `stat` tell the file a descriptor holds from the one a path
names, `Os.Signal.Group` that a signal to a process group reaches every member, `Os.Dgram.Whole`
that datagrams sent to a Unix socket's path arrive whole and in order, and `Os.Listen.Reports` that
what `Os.Shell.listening` reports a process listens on is exactly what it holds. Each claim takes
the behaviour it constrains as a parameter, which no Lean term computes, so its check, a test marked
`@[tests claim]`, observes it: by sleeping and reading the monotonic clock around each sleep, by
running a process that execs, by placing names in a directory of their own, eight at once onto
one, by locking, deleting and creating lock files, by signalling a process group whose members note
the signal, by sending datagrams to a socket of its own, and by holding sockets of every kind the
claim names, and connections, and closing them. Only this module of the boundary's imports Lean's
TCP and UDP sockets, which it binds to the loopback address alone. No program module imports this
one; `Os.Checks.Main` runs its tests. -/

namespace Os.Checks

/-- A sleep lasts at least as long as asked: around sleeps of 0, 1, 7 and 20 milliseconds, the
monotonic clock advances by at least as much. -/
@[tests Os.Wait.Lasts]
public def checkWaitLasts : IO Unit := do
  for ms in [0, 1, 7, 20] do
    let before ← IO.monoMsNow
    IO.sleep ms.toUInt32
    let after ← IO.monoMsNow
    unless before + ms ≤ after do
      throw (IO.userError s!"a sleep of {ms} ms returned {after - before} ms after it began")

/-- An exec keeps the process: a shell that started a child and holds the check's pipe at descriptor
3 alone execs a second shell, which reads the same process id, finds the child's parent is still
that process, and writes through descriptor 3 to the pipe the check reads. -/
@[tests Os.Exec.Keeps]
public def checkExecKeeps : IO Unit := do
  let script :=
    "sleep 30 >/dev/null 2>&1 & child=$!\n" ++ "exec 3>&1 1>/dev/null\n" ++
      "echo \"before $$ $child\" >&3\n" ++
      "exec /bin/sh -c 'echo \"after $$ $(ps -o ppid= -p \"$1\" | tr -d \" \")\" >&3; " ++
      "kill \"$1\"' sh \"$child\"\n"
  let out ← IO.Process.output { cmd := "/bin/sh", args := #["-c", script] }
  match (out.stdout.splitOn "\n").map (·.splitOn " ") with
  | ["before", pid, _] :: ["after", pid', parent] :: _ =>
    unless pid == pid' do
      throw (IO.userError s!"a shell that was process {pid} reads {pid'} once it has exec'd")
    unless parent == pid do
      throw (IO.userError s!"the child of process {pid} has parent {parent} once it has exec'd")
  | _ =>
    throw
        (IO.userError
          s!"the exec'd shell wrote nothing through the descriptor it kept: {out.stdout} {out.stderr}")

/-- A name is never replaced: in a directory of its own, a link and a rename onto a name that names
a file both fail and leave both names as they were; onto a free name, a link leaves both names
naming the file and a rename only the new one; and of eight renames at once onto one free name, from
eight files, exactly one succeeds, and the name names that one's file. -/
@[tests Os.Place.NoReplace]
public def checkPlaceNoReplace : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let at_ (name : String) := (dir / name).toString
      let read (name : String) : IO (Option String) := do
        if ← (dir / name).pathExists then
          return some (← IO.FS.readFile (dir / name))
        return none
      IO.FS.writeFile (dir / "a") "a"
      IO.FS.writeFile (dir / "b") "b"
      for rename in [false, true] do
        let placed ←
          if rename then
            Os.Shell.renameNew (at_ "a") (at_ "b")
          else
            Os.Shell.linkNew (at_ "a") (at_ "b")
        unless !placed && (← read "a") == some "a" && (← read "b") == some "b" do
          throw
              (IO.userError
                s!"a {if rename then "rename" else "link"} onto a name that names a \
          file replaced it or moved its source")
      unless
        (← Os.Shell.linkNew (at_ "a") (at_ "c")) && (← read "a") == some "a" &&
          (← read "c") == some "a" do
        throw (IO.userError "a link onto a free name did not leave both names naming the file")
      unless
        (← Os.Shell.renameNew (at_ "c") (at_ "d")) && (← read "c") == none &&
          (← read "d") == some "a" do
        throw (IO.userError "a rename onto a free name did not move the name alone")
      let sources := (List.range 8).map fun i => s!"src{i}"
      for source in sources do
        IO.FS.writeFile (dir / source) source
      let tasks ←
        sources.mapM fun source =>
            IO.asTask (Os.Shell.renameNew (at_ source) (at_ "target")) Task.Priority.dedicated
      let mut winners := []
      for (source, task) in sources.zip tasks do
        if ← IO.ofExcept (← IO.wait task) then
          winners := winners ++ [source]
      match winners with
      | [winner] =>
        unless (← read "target") == some winner do
          throw
              (IO.userError
                s!"the name eight renames raced onto names {← read "target"}, \
          not the file of {winner}, whose rename alone succeeded")
      | _ =>
        throw (IO.userError s!"of eight renames at once onto one free name, {winners} succeeded")

/-- `fstat` and `stat` tell a held file from the one a path names, round after round: a locked file
the path names reads true; once its holder deleted it the path names none, and once another file is
created there, another, and both read false while the descriptor holds the first; the path's new
file, locked, reads true, and while it is held no second lock of the path is granted. -/
@[tests Os.Lock.Tells]
public def checkLockTells : IO Unit := do
  let dir ← IO.FS.createTempDir
  try
    let path := (dir / "check.lock").toString
    for round in [0:16] do
      let first ← Os.Shell.flock path
      unless first ≥ 0 do
        throw (IO.userError s!"round {round}: a fresh lock file was not granted")
      let held := first.toUInt64.toUInt32
      try
        unless ← Os.Shell.namesHeld held path do
          throw (IO.userError s!"round {round}: a locked file the path names reads as another")
        Os.Shell.unlinkHeld held path
        if ← Os.Shell.namesHeld held path then
          throw (IO.userError s!"round {round}: a deleted lock file reads as the path's")
        let second ← Os.Shell.flock path
        unless second ≥ 0 do
          throw (IO.userError s!"round {round}: the path's new file was not granted")
        let fresh := second.toUInt64.toUInt32
        try
          if ← Os.Shell.namesHeld held path then
            throw
                (IO.userError
                  s!"round {round}: a file created after a delete reads as the held one")
          unless ← Os.Shell.namesHeld fresh path do
            throw (IO.userError s!"round {round}: the path's new file reads as another")
          let third ← Os.Shell.flock path
          if third ≥ 0 then
            Os.Shell.close third.toUInt64.toUInt32
            throw (IO.userError s!"round {round}: a second lock of a held path was granted")
        finally
          Os.Shell.unlinkHeld fresh path
          Os.Shell.close fresh
      finally
        Os.Shell.close held
  finally
    IO.FS.removeDirAll dir

/-- A signal to a process group reaches every member: a shell that leads a terminal session and a
process group of its own starts two jobs in its group, each of which, like the shell, notes SIGTERM
in a file of its own; one SIGTERM to the group, and each of the three notes it. -/
@[tests Os.Signal.Group]
public def checkSignalGroup : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let note (who : String) := s!"trap ': > {dir}/{who}; exit 0' TERM"
      let member (who : String) :=
        s!"({note who}; : > {dir}/{who}.ready; while :; do sleep 0.05; done) &"
      -- the group is announced once each job has set its trap, so the signal finds them set
      let script :=
        s!"{member "first"} {member "second"} {note "leader"}; " ++
          s!"while [ ! -e {dir}/first.ready ] || [ ! -e {dir}/second.ready ]; do sleep 0.05; done; " ++
          s!"ps -o pgid= -p $! > {dir}/group.part && mv {dir}/group.part {dir}/group; " ++
          "while :; do sleep 0.05; done"
      let (pid, master) ← Os.Shell.spawnPty 80 24 "" "/bin/sh" #["-c", script] #[]
      try
        let deadline := (← Os.Shell.monotonicMs) + 10000
        let mut started := false
        repeat
          if ← (dir / "group").pathExists then
            started := true
            break
          unless ← Os.Shell.nap deadline 20 do
            break
        unless started do
          throw (IO.userError "the group's leader did not start its jobs")
        let pgid := (← IO.FS.readFile (dir / "group")).trimAscii.toString
        unless pgid == toString pid do
          throw (IO.userError s!"a job of the leader {pid} is in the process group {pgid}")
        unless ← Os.Shell.signalGroup pid 15 do
          throw (IO.userError s!"the process group {pid} had no process to signal")
        let noted : IO Bool := do
          return (← (dir / "leader").pathExists) && (← (dir / "first").pathExists) &&
              (← (dir / "second").pathExists)
        let notedBy := (← Os.Shell.monotonicMs) + 5000
        let mut all := false
        repeat
          if ← noted then
            all := true
            break
          unless ← Os.Shell.nap notedBy 20 do
            break
        unless all do
          throw (IO.userError "a member of the process group did not note the SIGTERM sent to it")
      finally
        discard <| (Os.Shell.signalGroup pid 9).toBaseIO
        let reapBy := (← Os.Shell.monotonicMs) + 2000
        repeat
          match ← Os.Shell.reapNohang pid with
          | .running =>
            unless ← Os.Shell.nap reapBy 20 do
              break
          | _ =>
            break
        Os.Shell.close master

/-- Datagrams sent to a Unix socket's path arrive whole and in order: four of different sizes, one
of them 4000 bytes long, sent one after another to a socket bound in a directory of its own, read
back one read each of at most 4096 bytes, are those four, in order, and then none waits. -/
@[tests Os.Dgram.Whole]
public def checkDgramWhole : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let path := (dir / "notify").toString
      let fd ← Os.Shell.dgramBind path
      try
        let sent : List (List UInt8) :=
          ["READY=1".toUTF8.toList, "STATUS=one\nX=2".toUTF8.toList, List.replicate 4000 0x41,
            "STATUS=last".toUTF8.toList]
        for d in sent do
          unless ← Os.Shell.dgramSend path (ByteArray.mk d.toArray) do
            throw (IO.userError s!"a datagram of {d.length} bytes was not sent whole")
        let mut read : List (List UInt8) := []
        for _ in sent do
          match ← Os.Shell.read fd 4096 with
          | some bytes =>
            read := read ++ [bytes.toList]
          | none =>
            read := read ++ [[]]
        unless read == sent do
          throw
              (IO.userError
                s!"datagrams of {sent.map (·.length)} bytes read back as {read.map (·.length)}")
        match ← Os.Shell.read fd 4096 with
        | some bytes =>
          unless bytes.isEmpty do
            throw (IO.userError "a socket read more datagrams than were sent to it")
        | none =>
          throw (IO.userError "a socket read an empty datagram nobody sent")
      finally
        Os.Shell.close fd

/-- Whether two reports name the same endpoints. -/
def sameEndpoints (a b : List Os.Listen.Endpoint) : Bool :=
  a.all (b.contains ·) && b.all (a.contains ·)

/-- Wait until `Os.Shell.listening` reports exactly `want` of this process, under a guard of a
minute, which only a hang outlasts, since a socket Lean holds closes once nothing refers to it. -/
def awaitListening (pid : UInt32) (want : List Os.Listen.Endpoint) (what : String) : IO Unit := do
  let deadline := (← Os.Shell.monotonicMs) + 60000
  repeat
    let got ← Os.Shell.listening pid
    if sameEndpoints got want then
      return
    unless ← Os.Shell.nap deadline 20 do
      throw (IO.userError s!"{what}: the report is {reprStr got}, not {reprStr want}, after 60 s")

/-- The sockets of `checkListenReports`, each with the descriptors of Unix ones in `fds` until it
closes them, and what the report says as each kind closes. The TCP and UDP sockets are Lean's,
held here alone, so that each closes once its last use here has passed. -/
def listenIn (dir : System.FilePath) (fds : IO.Ref (List UInt32)) : IO Unit := do
  let pid ← Os.Shell.getpid
  let before ← Os.Shell.listening pid
  -- the loopback address alone, which nothing off this host reaches
  let loopback (port : UInt16) : Std.Net.SocketAddress :=
    .v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port }
  let server ← Std.Async.TCP.Socket.Server.mk
  server.bind (loopback 0)
  server.listen 8
  let tcpPort := (← server.getSockName).port
  let udp ← Std.Async.UDP.Socket.mk
  udp.bind (loopback 0)
  let udpPort := (← udp.getSockName).port
  let client ← Std.Async.TCP.Socket.Client.mk
  Std.Async.Async.block (client.connect (loopback tcpPort))
  let served ← Std.Async.Async.block server.accept
  let held (fd : UInt32) : IO UInt32 := do
    fds.modify (fd :: ·)
    return fd
  let closed (fd : UInt32) : IO Unit := do
    fds.modify (·.erase fd)
    Os.Shell.close fd
  let listenPath := (dir / "listen here\nnow.sock").toString
  let dgramPath := (dir / "notify").toString
  let listener ← held (← Os.Shell.unixListen listenPath)
  let dgram ← held (← Os.Shell.dgramBind dgramPath)
  let caller ← Os.Shell.unixConnect listenPath
  unless 0 ≤ caller do
    throw (IO.userError s!"a connection to {listenPath} failed: {caller}")
  let caller ← held caller.toNatClampNeg.toUInt32
  let accepted ← Os.Shell.accept listener
  unless 0 ≤ accepted do
    throw (IO.userError s!"the listener at {listenPath} accepted nothing: {accepted}")
  let accepted ← held accepted.toNatClampNeg.toUInt32
  let (left, right) ← Os.Shell.socketPair
  let left ← held left
  let right ← held right
  let all :=
    before ++ [.tcp tcpPort.toNat, .udp udpPort.toNat, .unix listenPath true, .unix dgramPath false]
  let got ← Os.Shell.listening pid
  unless sameEndpoints got all do
    throw (IO.userError s!"holding sockets, the report is {reprStr got}, not {reprStr all}")
  -- the listeners close, the TCP one once its last use here has passed
  closed listener
  discard <| server.getSockName
  awaitListening pid (before ++ [.udp udpPort.toNat, .unix dgramPath false])
      "the listeners closed, the connections held"
  -- then every socket
  discard <| client.getSockName
  discard <| served.getSockName
  discard <| udp.getSockName
  for fd in [dgram, caller, accepted, left, right] do
    closed fd
  awaitListening pid before "every socket closed"

/-- What a process listens on is reported exactly: holding, beyond what it held before, a TCP
socket that listens and a UDP socket bound, each on the loopback address and a port the system
picks, a TCP connection to the first, a Unix stream socket that listens at a path with a space and a
newline in it and a connection to it, a Unix datagram socket bound to a path and a connected pair of
Unix sockets, the checking process is reported to hold exactly those four endpoints more than
before; once both sockets that listen are closed, neither of theirs, the connections still held,
which a connection's socket, bound to the listener's port or path, would name; and once every
socket is closed, what it held before. -/
@[tests Os.Listen.Reports]
public def checkListenReports : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let fds ← IO.mkRef []
      try
        listenIn dir fds
      finally
        for fd in ← fds.get do
          Os.Shell.close fd

end Os.Checks
