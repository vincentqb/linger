module

public import Os.WorldSpec
import Os.WorldCode
import Os.WorldCode.Checks.Guard
import Std.Async.TCP
import Std.Async.UDP
meta import SoftwareChallenge.Attributes -- shake: keep

/-! # The checks of the OS boundary's world claims

`Os.Wait.Lasts` says that a sleep lasts at least as long as it was asked to, `Os.Exec.Keeps` that an
exec keeps the process, its children and the descriptors it does not close, `Os.Exec.Within` that an
exec takes at most `Os.Exec.argCap` bytes of words and environment, `Os.Env.Lists` that a program
lists the environment its exec was given, byte for byte, `Os.Place.NoReplace` that a link or a
rename that may not replace never replaces a name, `Os.Place.Durable` that a directory keeps what
linger placed in it, or removed, through a crash once linger flushed it, `Os.Dir.Whole` that a
listing that reports no error holds every name its directory holds throughout it, and
`Os.Lock.Tells` that `fstat` and `stat` tell the file a descriptor holds from the one a path names,
`Os.Signal.Group` that a signal to a process group reaches every member, `Os.Signal.Piped` that the
signal pipe tells each kind of signal that came, none twice in a read, `Os.Dgram.Whole` that
datagrams sent to a Unix socket's path arrive whole and in order, `Os.Channel.Kept` that a connected
pair of sockets gives what was written to it whatever became of the writer, and `Os.Listen.Reports`
that what `Os.Shell.listening` reports a process listens on is exactly what it holds. Each claim
takes the behaviour it constrains as a parameter, which no Lean term computes, so its check, a test
marked `@[tests claim]`, observes it: by sleeping and reading the monotonic clock around each sleep,
by running a process that execs, by starting a shell with more environment than an exec takes, by
starting this driver with an environment no Lean string holds, which it lists back
(`environHelper`), by placing names in a directory of their own, eight at once onto one, by flushing
what it placed and removed there and reading it back from a process started after, by listing a
directory of thousands of files while a task of its own adds and removes others, by locking,
deleting and creating lock files, by signalling a process group whose members note the signal, by
signalling this driver, which reads its signal pipe, and makes one and execs itself (`pipedHelper`,
`pipedExec`, `pipedAdopted`), by sending datagrams to a socket of its own, by starting this driver
to fill a pair of sockets and kill itself (`channelHelper`), by filling a connection and closing it
before the other end reads, and by holding sockets of every kind the claim names, and connections,
and closing them. Only this module of the boundary's imports Lean's TCP and UDP sockets, which it
binds to the loopback address alone. No program module imports this one; the package's test driver,
`oschecks`, runs its tests, and the programs its checks start. -/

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
that process, and writes through descriptor 3 to the pipe the check reads. The check runs the shell
to its end under the hang guard alone (`Os.Checks.run`). -/
@[tests Os.Exec.Keeps]
public def checkExecKeeps : IO Unit := do
  let script :=
    "sleep 30 >/dev/null 2>&1 & child=$!\n" ++ "exec 3>&1 1>/dev/null\n" ++
      "echo \"before $$ $child\" >&3\n" ++
      "exec /bin/sh -c 'echo \"after $$ $(ps -o ppid= -p \"$1\" | tr -d \" \")\" >&3; " ++
      "kill \"$1\"' sh \"$child\"\n"
  let ran ← run "the shell that execs another to end" { cmd := "/bin/sh", args := #["-c", script] }
  let out := (String.fromUTF8? ran.stdout).getD ""
  match (out.splitOn "\n").map (·.splitOn " ") with
  | ["before", pid, _] :: ["after", pid', parent] :: _ =>
    unless pid == pid' do
      throw (IO.userError s!"a shell that was process {pid} reads {pid'} once it has exec'd")
    unless parent == pid do
      throw (IO.userError s!"the child of process {pid} has parent {parent} once it has exec'd")
  | _ =>
    throw
        (IO.userError
          s!"the exec'd shell wrote nothing through the descriptor it kept: {out} \
          {(String.fromUTF8? ran.stderr).getD ""}")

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

/-- What a directory names once linger flushed a change of it is what a fresh reader finds, as far
as a check can see it, which cuts no power: in a directory of its own, a file whose bytes were
flushed is linked at a free name, as an entry is created, then flushed and renamed to another free
name, as an entry moves, and then removed, as an entry goes, the directory flushed after each; each
flush succeeds, and a process started after each change finds the bytes at the new name and nothing
at the old one, and nothing once the file was removed. -/
@[tests Os.Place.Durable]
public def checkPlaceDurable : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let at_ (name : String) := (dir / name).toString
      -- what a process started now finds at the name: its bytes, or nothing
      let fresh (name : String) : IO (Option String) := do
        let ran ←
          run s!"a fresh reader of {name}"
              { cmd := "/bin/sh",
                args := #["-c", "[ -e \"$1\" ] || exit 3; exec cat \"$1\"", "sh", at_ name] }
        match ran.exitCode with
        | 0 =>
          return some ((String.fromUTF8? ran.stdout).getD "")
        | 3 =>
          return none
        | code =>
          throw
              (IO.userError
                s!"a fresh reader of {name} failed, {code}: \
                  {(String.fromUTF8? ran.stderr).getD ""}")
      let flushed (what path : String) (directory : Bool) : IO Unit := do
        unless ← Os.Shell.fsyncPath path directory do
          throw (IO.userError s!"the flush of {what} did not succeed")
      let finds (change : String) (expected : List (String × Option String)) : IO Unit := do
        for (name, bytes) in expected do
          let found ← fresh name
          unless found == bytes do
            throw
                (IO.userError
                  s!"once {change} and the directory were flushed, a fresh reader finds {found} at \
                  {name}, not {bytes}")
      Os.Shell.writeFile 0o600 (at_ "a.new") "durable".toUTF8 (fresh := true)
      flushed "the file's bytes" (at_ "a.new") false
      unless ← Os.Shell.linkNew (at_ "a.new") (at_ "a") do
        throw (IO.userError "a link onto a free name did not place it")
      IO.FS.removeFile (at_ "a.new")
      flushed "the directory" dir.toString true
      finds "a link placed the name" [("a", some "durable"), ("a.new", none)]
      flushed "the file's bytes" (at_ "a") false
      unless ← Os.Shell.renameNew (at_ "a") (at_ "b") do
        throw (IO.userError "a rename onto a free name did not place it")
      flushed "the directory" dir.toString true
      finds "a rename moved the name" [("b", some "durable"), ("a", none)]
      IO.FS.removeFile (at_ "b")
      flushed "the directory" dir.toString true
      finds "a removal took the name" [("b", none)]

/-- A listing that reports no error holds every name its directory holds throughout it, as far as a
check can see it, which makes no device fail: in a directory of its own, a listing of 5000 files,
which takes readdir(3) many calls, reports each of them and nothing else, `.` and `..` aside; each
of 20 listings made while a task of the check creates and removes 2000 other files there reports
each of the 5000; a path where nothing is reports no directory; and a file, a path below a file
and a directory this process may not read, unless it runs as root, which reads any, each report a
failure, never names and never no directory. -/
@[tests Os.Dir.Whole]
public def checkDirWhole : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let held := ((List.range 5000).map fun i => s!"f{i}").toArray.qsort (· < ·)
      for name in held do
        IO.FS.writeFile (dir / name) ""
      let listed (what : String) : IO (Array String) := do
        match ← Os.Shell.listFound dir.toString with
        | .found names =>
          return names.toArray.qsort (· < ·)
        | found =>
          throw (IO.userError s!"{what} of a directory of its own found {repr found}")
      unless (← listed "a listing") == held do
        throw (IO.userError "a listing of 5000 files did not report exactly those files")
      let churn ←
        IO.asTask
            (do
              for i in [0:2000] do
                IO.FS.writeFile (dir / s!"g{i}") ""
                IO.FS.removeFile (dir / s!"g{i}"))
            Task.Priority.dedicated
      for _ in [0:20] do
        let names ← listed "a listing made as others came and went"
        unless names.filter (·.startsWith "f") == held do
          throw
              (IO.userError
                "a listing made while other files came and went missed a file held throughout it")
      IO.ofExcept (← IO.wait churn)
      match ← Os.Shell.listFound (dir / "absent").toString with
      | .missing =>
        pure ()
      | found =>
        throw (IO.userError s!"a listing of a path where nothing is found {repr found}")
      for (what, path) in [("a file", dir / "f0"), ("a path below a file", dir / "f0" / "x")] do
        unless (← Os.Shell.listFound path.toString) matches .failed _ do
          throw (IO.userError s!"a listing of {what} did not fail")
      let closed := dir / "closed"
      IO.FS.createDir closed
      IO.Prim.setAccessRights closed 0
      try
        let found ← Os.Shell.listFound closed.toString
        unless (← Os.Shell.getuid) == 0 || found matches .failed _ do
          throw (IO.userError s!"a listing of a directory it may not read found {repr found}")
      finally
        IO.Prim.setAccessRights closed 0o700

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
      let first ← Os.Shell.flock 0o600 path
      unless first ≥ 0 do
        throw (IO.userError s!"round {round}: a fresh lock file was not granted")
      let held := first.toUInt64.toUInt32
      try
        unless ← Os.Shell.namesHeld held path do
          throw (IO.userError s!"round {round}: a locked file the path names reads as another")
        Os.Shell.unlinkHeld held path
        if ← Os.Shell.namesHeld held path then
          throw (IO.userError s!"round {round}: a deleted lock file reads as the path's")
        let second ← Os.Shell.flock 0o600 path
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
          let third ← Os.Shell.flock 0o600 path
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
in a file of its own and keeps running; one SIGTERM to the group, and each of the three notes it. -/
@[tests Os.Signal.Group]
public def checkSignalGroup : IO Unit := do
  IO.FS.withTempDir fun dir => do
      -- No process ends on the signal: a leader that ended would hang up its terminal, whose SIGHUP
      -- to the group would end a job that had not yet run its trap, as one between two `sleep`s
      -- runs it only once the next has ended.
      let note (who : String) := s!"trap ': > {dir}/{who}' TERM"
      let member (who : String) :=
        s!"({note who}; : > {dir}/{who}.ready; while :; do sleep 0.05; done) &"
      -- the group is announced once each job has set its trap, so the signal finds them set
      let script :=
        s!"{member "first"} {member "second"} {note "leader"}; " ++
          s!"while [ ! -e {dir}/first.ready ] || [ ! -e {dir}/second.ready ]; do sleep 0.05; done; " ++
          s!"ps -o pgid= -p $! > {dir}/group.part && mv {dir}/group.part {dir}/group; " ++
          "while :; do sleep 0.05; done"
      let (pid, master) ← Os.Shell.spawnPty 80 24 "" "/bin/sh" #["-c", script]
      try
        await "the group's leader to start its jobs" (dir / "group").pathExists
        let pgid := (← IO.FS.readFile (dir / "group")).trimAscii.toString
        unless pgid == toString pid do
          throw (IO.userError s!"a job of the leader {pid} is in the process group {pgid}")
        unless ← Os.Shell.signalGroup pid 15 do
          throw (IO.userError s!"the process group {pid} had no process to signal")
        await "each member of the process group to note the SIGTERM sent to it" do
            return (← (dir / "leader").pathExists) && (← (dir / "first").pathExists) &&
                (← (dir / "second").pathExists)
      finally
        discard <| (Os.Shell.signalGroup pid 9).toBaseIO
        discard <|
            settle s!"the group's leader {pid}, killed, to be reaped" do
              return (← Os.Shell.reapNohang pid) != .running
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

/-- Wait until `Os.Shell.listening` reports exactly `want` of this process once `what`, under the
hang guard alone (`awaitSome`), since a socket Lean holds closes once nothing refers to it. -/
def awaitListening (pid : UInt32) (want : List Os.Listen.Endpoint) (what : String) : IO Unit :=
  awaitSome
    (fun got => s!"the report, once {what}, to be {reprStr want} (the last was {reprStr got})")
    (Os.Shell.listening pid) fun got => if sameEndpoints got want then some () else none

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
  let caller ←
    match ← Os.Shell.unixConnect listenPath with
    | .ok fd =>
      held fd
    | .error why =>
      throw (IO.userError s!"a connection to {listenPath} failed: {reprStr why}")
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

/-- End the program `pid` that `spawnPty` started and let its terminal go: SIGKILL it, as a child
not yet reaped (`Os.Shell.signalChild`), wait under the hang guard alone for its reap, in a check's
cleanup (`settle`), and close its master. -/
def stopStarted (pid master : UInt32) : IO Unit := do
  discard <| (Os.Shell.signalChild pid 9).toBaseIO
  discard <|
      settle s!"the started program {pid}, killed, to be reaped" do
        return (← Os.Shell.reapNohang pid) != .running
  Os.Shell.close master

/-- Write `text` to the file `name` in `dir` whole, as a sibling renamed over it, so that a
reader that finds the file finds all of it. -/
def put (dir : System.FilePath) (name text : String) : IO Unit := do
  IO.FS.writeFile (dir / (name ++ ".part")) text
  IO.FS.rename (dir / (name ++ ".part")) (dir / name)

/-- The text of the file `name` in `dir` once a process writes it whole there (`put`), waiting
under the hang guard alone for `what`. -/
def awaitText (dir : System.FilePath) (name what : String) : IO String := do
  await what (dir / name).pathExists
  IO.FS.readFile (dir / name)

/-- What this driver does as the program `checkEnvLists` starts: write the environment it lists
(`Os.Shell.environ`) to the file at `out`, each entry and then a NUL, whole. -/
public def environHelper (out : String) : IO Unit := do
  let listed := (← Os.Shell.environ).foldl (fun bytes entry => (bytes ++ entry).push 0) .empty
  IO.FS.writeBinFile (out ++ ".part") listed
  IO.FS.rename (out ++ ".part") out

/-- A program lists the environment its exec was given, byte for byte: this driver, started in a
new terminal with exactly the entries an environment holds, among them one that is not UTF-8, one
with no `=`, one with nothing before its `=`, one whose value holds `=` and an empty one, lists
them (`environHelper`), in order and byte for byte. -/
@[tests Os.Env.Lists]
public def checkEnvLists : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let out := (dir / "listed").toString
      let entries : Array ByteArray :=
        #["BAD=".toUTF8 ++ ⟨#[0xFF, 0xFE, 0x80, 0xC3]⟩, "NOEQUALS".toUTF8, "=value".toUTF8,
          "KEY=a=b".toUTF8, ByteArray.empty, "LANG=C.UTF-8".toUTF8, "Z=last".toUTF8]
      let (pid, master) ←
        Os.Shell.spawnPty 80 24 "" (← IO.appPath).toString #["--environ", out] (env := some entries)
      try
        await "the started driver to write the environment it lists"
            (System.FilePath.pathExists out)
        let listed := (← IO.FS.readBinFile out).toList
        let given := entries.toList.flatMap (·.toList ++ [0])
        unless listed == given do
          throw
              (IO.userError
                s!"a program started with the {given.length} bytes {given} of environment lists \
                the {listed.length} bytes {listed}")
      finally
        stopStarted pid master

/-- An exec takes at most `Os.Exec.argCap` bytes of words and environment: a shell asked to start
with an environment of entries each shorter than the most an exec takes of one, Linux's 128 KiB,
and together more than `Os.Exec.argCap` bytes, fails with E2BIG (`SpawnFailure.tooBig`) and
starts nothing, and the same shell with one of those entries starts. -/
@[tests Os.Exec.Within]
public def checkExecWithin : IO Unit := do
  let entry (i : Nat) : ByteArray := s!"V{i}=".toUTF8 ++ ⟨Array.replicate 120000 0x78⟩
  let entries := (Array.range (Os.Exec.argCap / 120000 + 1)).map entry
  let size := (entries.toList.map (·.size + 1)).sum
  unless Os.Exec.argCap < size do
    throw (IO.userError s!"the check's environment of {size} bytes fits an exec")
  match ← Os.Shell.trySpawnPty 80 24 "" "/bin/sh" #["-c", "exit 0"] {} (env := some entries) with
  | .error (.tooBig _) =>
    pure ()
  | .error failure =>
    throw
        (IO.userError
          s!"an exec of {size} bytes of environment failed otherwise than with E2BIG: \
          {reprStr failure}")
  | .ok (pid, master) =>
    stopStarted pid master
    throw (IO.userError s!"an exec of {size} bytes of environment started its program")
  match ← Os.Shell.trySpawnPty 80 24 "" "/bin/sh" #["-c", "exit 0"] {} (env := some #[entry 0]) with
  | .ok (pid, master) =>
    stopStarted pid master
  | .error failure =>
    throw
        (IO.userError
          s!"an exec of one entry of {(entry 0).size} bytes did not start: {reprStr failure}")

/-- `n` bytes that tell where each stands: none is the same as the one 256 before it. -/
def channelBytes (n : Nat) : ByteArray := ⟨(Array.range n).map fun i => UInt8.ofNat (i % 251)⟩

/-- What this driver does as the program `checkChannelKept` starts, with the end `fd` of a pair of
sockets: it writes to it until it takes no more, says in the file `out` how many bytes it took, and
kills itself. -/
public def channelHelper (fd : UInt32) (out : String) : IO Unit := do
  Os.Shell.setNonblock fd
  let bytes := channelBytes (4 * 1024 * 1024)
  let mut sent := 0
  repeat
    match ← Os.Shell.write fd bytes (USize.ofNat sent) with
    | .wrote 0 | .full | .gone =>
      break
    | .wrote n =>
      sent := sent + n
  IO.FS.writeFile out (toString sent)
  Os.Shell.kill (← Os.Shell.getpid) Os.Shell.sigkill

/-- A pair of sockets gives what was written to it whatever became of the writer: this driver,
started with one end of a pair, writes to it until it takes no more, and kills itself; once the
check reaped it, and closed its own copy of that end, the reads of the other hold every byte that
the writes took, in order, and then the end. -/
@[tests Os.Channel.Kept]
public def checkChannelKept : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let out := (dir / "sent").toString
      let (mine, theirs) ← Os.Shell.socketPair
      try
        let (pid, report) ←
          try
            Os.Shell.spawnKeeping (← IO.appPath).toString #["--channel", toString theirs, out]
                #[theirs]
          finally
            Os.Shell.close theirs
        Os.Shell.close report
        let deadline := (← IO.monoMsNow) + hangMs
        let mut ended := Os.Shell.Reaped.running
        while ended == .running && (← IO.monoMsNow) < deadline do
          IO.sleep 5
          ended ← Os.Shell.reapNohang pid
        unless ended == .signaled 9 do
          throw (IO.userError s!"the writer {pid} did not end killed: {repr ended}")
        let some sent := (← IO.FS.readFile out).toNat?
          | throw (IO.userError "the writer said no number")
        unless 0 < sent do
          throw (IO.userError "the writer wrote nothing")
        let mut read := ByteArray.empty
        repeat
          match ← Os.Shell.read mine 65536 with
          | some bytes =>
            read := read ++ bytes
          | none =>
            break
        unless read == channelBytes sent do
          throw
              (IO.userError
                s!"of {sent} bytes a killed process wrote, {read.size} were read, or others")
      finally
        Os.Shell.close mine

/-- A connection gives what was written to it, and then the end, once its writer closed it, whatever
was unread then: this process connects to a socket of its own, writes to the connection until it
takes no more and closes it, and the reads of the socket that then takes the connection hold every
byte that the writes took, in order, and then the end. -/
@[tests Os.Channel.Kept]
public def checkConnectionKept : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let path := (dir / "line").toString
      let listener ← Os.Shell.unixListen path
      try
        let .ok caller ←
          Os.Shell.unixConnect path true | throw (IO.userError "the connection was refused")
        let bytes := channelBytes (4 * 1024 * 1024)
        let mut sent := 0
        try
          repeat
            match ← Os.Shell.write caller bytes (USize.ofNat sent) with
            | .wrote 0 | .full | .gone =>
              break
            | .wrote n =>
              sent := sent + n
        finally
          Os.Shell.close caller
        unless 0 < sent do
          throw (IO.userError "the connection took nothing")
        let taken ← Os.Shell.accept listener
        unless 0 ≤ taken do
          throw (IO.userError s!"the listener accepted nothing: {taken}")
        let taken := taken.toNatClampNeg.toUInt32
        let mut read := ByteArray.empty
        try
          repeat
            match ← Os.Shell.read taken 65536 with
            | some more =>
              read := read ++ more
            | none =>
              break
        finally
          Os.Shell.close taken
        unless read == channelBytes sent do
          throw (IO.userError s!"of {sent} bytes written, {read.size} were read, or others")
      finally
        Os.Shell.close listener

/-- The number of SIGCHLD, which tells a process that a child ended and which the signal pipe tells
as 0: 17 on Linux, 20 on macOS. -/
def sigchld : UInt32 := if System.Platform.isOSX then 20 else 17

/-- Read the signal pipe whose read end is `r`, at waits on it, until `done` holds and the reads
have heard each of `kinds`, or the hang guard has expired, and then once more after a wait of
200 ms, in which nothing more may come, which load can make miss a byte but never invent one:
each read that held a byte, in order (`Os.Shell.signalRead`). -/
def hearAll (r : UInt32) (kinds : List UInt8) (done : IO Bool := pure true) :
    IO (List (List UInt8)) := do
  let deadline := (← IO.monoMsNow) + hangMs
  let mut reads : List (List UInt8) := []
  repeat
    let heard := reads.flatten
    if (kinds.all heard.contains && (← done)) || deadline ≤ (← IO.monoMsNow) then
      break
    discard <| Os.Shell.poll #[r] #[Os.Shell.POLLIN] 100
    let got := (← Os.Shell.signalRead r).toList
    unless got.isEmpty do
      reads := reads ++ [got]
  discard <| Os.Shell.poll #[r] #[Os.Shell.POLLIN] 200
  let got := (← Os.Shell.signalRead r).toList
  return if got.isEmpty then reads else reads ++ [got]

/-- The reads `reads`, one to a line, each as its bytes in decimal separated by spaces. -/
def readsText (reads : List (List UInt8)) : String :=
  "\n".intercalate (reads.map fun read => " ".intercalate (read.map toString))

/-- The reads a file written by `readsText` tells. -/
def readsOf (text : String) : List (List Nat) :=
  ((text.splitOn "\n").filter (· ≠ "")).map fun line => (line.splitOn " ").filterMap String.toNat?

/-- What `Os.Signal.Piped` says the reads `text` tells (`readsText`) may not hold, of a pipe whose
kinds `held` were held at an adopt, `came` came after it, and at least one came: a read that holds
a kind twice, a byte of a kind that neither was held nor came, or a kind that was held or came and
that no read holds; `none` when they hold none of these. -/
def pipedWrong (text : String) (held came : List UInt8) : Option String :=
  let reads := readsOf text
  let sent := (held ++ came).map (·.toNat)
  if let some read := reads.find? fun read => read.any fun b => read.count b > 1 then
    some s!"the read {read} holds a kind twice"
  else
    if let some b := reads.flatten.find? fun b => !sent.contains b then
      some s!"a read holds {b}, which neither was held nor came"
    else
      if let some b := sent.find? fun b => !reads.flatten.contains b then some s!"no read holds {b}"
      else none

/-- What this driver does as the program `checkSignalPiped` starts first, in `dir`: it makes its
signal pipe (`Os.Shell.signalPipe`) and says so; then waits, reading nothing, until told to, and
reads what the signals the check sent meanwhile came to (`hearAll`), and says so; and then reads
in a loop while the check sends a burst, until told the burst is over, and says what it read. -/
public def pipedHelper (dir : System.FilePath) : IO Unit := do
  let (r, _) ← Os.Shell.signalPipe
  put dir "ready-a" (toString (← Os.Shell.getpid))
  await "the check to send its first signals" (dir / "go-a").pathExists
  put dir "heard-a" (readsText (← hearAll r Os.Signal.kinds))
  put dir "ready-b" ""
  put dir "heard-b" (readsText (← hearAll r Os.Signal.kinds (dir / "go-b").pathExists))

/-- What this driver does as the program `checkSignalPiped` starts second, in `dir`: it makes its
signal pipe, writes to it a SIGHUP twice and a SIGTERM, one byte for each, as a build whose
handler wrote one byte for each signal left them unread, and execs this driver as
`--piped-adopted`, keeping the pipe. -/
public def pipedExec (dir : System.FilePath) : IO Unit := do
  let (r, w) ← Os.Shell.signalPipe
  Os.Shell.writeAll w ⟨#[1, 1, 15]⟩
  Os.Shell.execImage (← IO.appPath).toString
      #["--piped-adopted", dir.toString, toString r, toString w] #[r, w]

/-- What this driver does as the image `pipedExec` execs, in `dir`, with the signal pipe whose ends
are `r` and `w`: before it adopts the pipe, with the pipe's signals blocked in every thread as the
exec left them, it says which process it is and waits until told to; then it adopts the pipe
(`Os.Shell.adoptSignalPipe`) and says so, waits until told to, and reads what the pipe held and
what the signals the check sent came to (`hearAll`), and says so. -/
public def pipedAdopted (dir : System.FilePath) (r w : UInt32) : IO Unit := do
  put dir "pre-adopt" (toString (← Os.Shell.getpid))
  await "the check to send signals the exec holds" (dir / "go-c").pathExists
  Os.Shell.adoptSignalPipe r w
  put dir "adopted" ""
  await "the check to send a signal after the adopt" (dir / "go-d").pathExists
  put dir "heard-c" (readsText (← hearAll r [1, 2, 15]))

/-- The signal pipe tells each kind of signal that came, none twice in a read: this driver,
started in a new terminal, makes its pipe and reads nothing while the check sends each kind of
signal, some twice or three times, a pause between each two, so that each signal's handler runs
before the next comes; then reads in a loop while the check sends a burst of twenty of each kind;
and each read holds no kind twice, and the reads of each run every kind sent and nothing else.
Then the driver, started again, writes a SIGHUP twice and a SIGTERM to its pipe, as an older build
left them, and execs itself, keeping the pipe; the new image, every thread of which blocks the
pipe's signals, takes a SIGHUP, a SIGINT and a SIGTERM the check sends, which wait pending, adopts
the pipe and unblocks them, and after one more SIGHUP the check sends reads each of the three, and
no read holds one twice. SIGCHLD, a child's end, is sent by its number (`sigchld`). -/
@[tests Os.Signal.Piped]
public def checkSignalPiped : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let kinds := Os.Signal.kinds
      let number (kind : UInt8) : UInt32 := if kind == 0 then sigchld else kind.toUInt32
      let (pid, master) ←
        Os.Shell.spawnPty 80 24 "" (← IO.appPath).toString #["--piped", dir.toString]
      try
        let ready ← awaitText dir "ready-a" "the driver to make its signal pipe"
        unless ready == toString pid do
          throw (IO.userError s!"the driver {pid} says it is {ready}")
        let sent : List UInt8 := [1, 1, 2, 3, 15, 15, 15, 0, 0]
        for kind in sent do
          discard <| Os.Shell.signalChild pid (number kind)
          IO.sleep 20
        put dir "go-a" ""
        let heard ← awaitText dir "heard-a" "the driver to read the signals sent while it waited"
        if let some wrong := pipedWrong heard [] sent then
          throw (IO.userError s!"of signals sent while the driver read nothing, {wrong}")
        discard <| awaitText dir "ready-b" "the driver to read in a loop"
        let burst := (List.range 20).flatMap fun _ => kinds
        for kind in burst do
          discard <| Os.Shell.signalChild pid (number kind)
        put dir "go-b" ""
        let heard ← awaitText dir "heard-b" "the driver to read a burst"
        if let some wrong := pipedWrong heard [] burst then
          throw (IO.userError s!"of a burst of twenty of each kind, {wrong}")
      finally
        stopStarted pid master
      let (pid, master) ←
        Os.Shell.spawnPty 80 24 "" (← IO.appPath).toString #["--piped-exec", dir.toString]
      try
        let ready ← awaitText dir "pre-adopt" "the driver's new image to start"
        unless ready == toString pid do
          throw (IO.userError s!"the driver {pid} says, after its exec, it is {ready}")
        for kind in [1, 2, 15] do
          discard <| Os.Shell.signalChild pid (number kind)
        put dir "go-c" ""
        discard <| awaitText dir "adopted" "the new image to adopt the pipe"
        discard <| Os.Shell.signalChild pid 1
        put dir "go-d" ""
        let heard ← awaitText dir "heard-c" "the new image to read what the pipe and the exec held"
        if let some wrong := pipedWrong heard [1, 1, 15, 1, 2, 15] [1] then
          throw
              (IO.userError
                s!"of a SIGHUP twice and a SIGTERM left in the pipe, and a SIGHUP, a SIGINT and a \
                SIGTERM held across the adopt, {wrong}")
      finally
        stopStarted pid master

end Os.Checks
