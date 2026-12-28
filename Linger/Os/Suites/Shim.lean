module

import Os.WorldCode
import Os.WorldCode.Command
import Os.WorldCode.Checks.Guard
import Verify.Environment

/-! # lingertest — IO smoke tests for the Posix shim

Pure code is tested in `Tests/` at elaboration time; things that spawn
processes and poll fds need a real process. Each check prints PASS/FAIL;
exit code is the count of failures. Run via `./lake exe lingertest`.
Every check runs on the allowlist and the scratch settings of `Verify.Harness.onAllowlist`
(`allChecks`), and a probe, this executable started again by a check, on the environment that
check gives it.
-/

open Os.Shell
-- every wait for an event gives up at the hang guard of the checks of world claims, a hang
open Os.Checks (hangMs)

/-- The checks that have printed `FAIL` in this run. -/
initialize failed : IO.Ref Nat ←
  IO.mkRef 0

/-- One check: print its `PASS` or `FAIL` line, whole, as a suite's check does
(`Verify.Harness.printLine`), counting a `FAIL` in `failed`. -/
def check (name : String) (cond : Bool) : IO Unit := do
  Verify.Harness.printLine s!"{if cond then "PASS" else "FAIL"} {name}"
  unless cond do
    failed.modify (· + 1)

def throws {α : Type} (action : IO α) : IO Bool := do
  try
    let _ ← action
    return false
  catch _ =>
    return true

/-- `action`'s answer, or `false` if asking threw — a path too long even to
stat is not a usable path. -/
def orFalse (action : IO Bool) : IO Bool := do
  try
    action
  catch _ =>
    return false

/-- Drain a pty until what it shows holds `needle`, until EOF or until the deadline, via poll. -/
def drainUntil (fd : UInt32) (needle : String) (deadlineMs : Nat) : IO ByteArray := do
  let mut out := ByteArray.empty
  while !((String.fromUTF8? out).getD "").contains needle && (← monotonicMs) < deadlineMs do
    let revs ← poll #[fd] #[POLLIN] 200
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
      match ← read fd 65536 with
      | none =>
        return out
      | some bs =>
        out := out ++ bs
  return out

/-- Drain a pty until EOF or deadline, via poll — the daemon's read shape. -/
def drain (fd : UInt32) (deadlineMs : Nat) (acc : ByteArray) : IO ByteArray := do
  let mut out := acc
  while (← monotonicMs) < deadlineMs do
    let revs ← poll #[fd] #[POLLIN] 200
    let r := revs[0]!
    if r &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
      match ← read fd 65536 with
      | none =>
        return out -- EOF: child gone
      | some bs =>
        out := out ++ bs
  return out

/-- Poll-wait until the child is reaped or the hang guard passes. -/
def reap (pid : UInt32) : IO Int64 := do
  let deadline := (← monotonicMs) + hangMs
  let mut status : Int64 := -1
  while status == -1 && (← monotonicMs) < deadline do
    status ← waitpidNohang pid
    if status == -1 then
      IO.sleep 20
  return status

def testPtyEcho : IO Unit := do
  let (pid, master) ← spawnPty 80 24 "" "sh" #["-c", "echo hi-from-pty"]
  let out ← drain master ((← monotonicMs) + hangMs) .empty
  Os.Shell.close master
  check "pty spawn+echo roundtrip" ((String.fromUTF8! out).contains "hi-from-pty")
  check "child reaped with status 0" ((← reap pid) == 0)

def testPtyEnvAndInput : IO Unit := do
  -- the shell must see the environment it is given, and input written to the master
  -- must reach its stdin; an interactive shell keeps its history in its home, so it is given a
  -- scratch one and, of this process's environment, only PATH
  IO.FS.withTempDir fun home => do
      let path := (← IO.getEnv "PATH").getD "/usr/bin:/bin"
      let env := #[s!"PATH={path}", s!"HOME={home}", "LINGERTEST=marker42"].map (·.toUTF8)
      let (pid, master) ← spawnPty 80 24 "/" "sh" #[] (env := some env)
      let _ ← write master "echo $LINGERTEST; pwd; exit\n".toUTF8 0
      let out ← drain master ((← monotonicMs) + hangMs) .empty
      Os.Shell.close master
      let txt := String.fromUTF8! out
      check "the given environment visible in child" (txt.contains "marker42")
      check "cwd honored" (txt.contains "\n/\r")
      check "shell exited cleanly" ((← reap pid) == 0)

/-- The descriptor a connect to the socket at `path` connected, or a throw that says why none did
(`unixConnect`). -/
def connected (path : String) : IO UInt32 := do
  match ← unixConnect path with
  | .ok fd =>
    return fd
  | .error why =>
    throw (IO.userError s!"connect to {path}: {reprStr why}")

def testUnixSocket : IO Unit := do
  let dir ← IO.FS.createTempDir
  try
    let path := s!"{dir}/t.sock"
    let lfd ← unixListen path
    setNonblock lfd
    -- nothing pending yet
    check "accept on idle socket returns -1" ((← accept lfd) == -1)
    -- connect and pass bytes both ways
    let cfd ← connected path
    let revs ← poll #[lfd] #[POLLIN] 2000
    check "listen fd readable after connect" (revs[0]! &&& POLLIN != 0)
    let afd := (← accept lfd).toUInt64.toUInt32
    let _ ← write cfd "ping".toUTF8 0
    let revs2 ← poll #[afd] #[POLLIN] 2000
    check "accepted fd readable" (revs2[0]! &&& POLLIN != 0)
    let got := (← read afd 100).getD .empty
    check "bytes cross the socket" (String.fromUTF8! got == "ping")
    -- peer-gone detection: close client, write from server side
    Os.Shell.close cfd
    let w1 ← write afd "x".toUTF8 0
    let w2 ← write afd "x".toUTF8 0
    check "write to a dead peer reports it gone (not a crash)" (w1 == .gone || w2 == .gone)
    Os.Shell.close afd
    Os.Shell.close lfd
    -- a connect to a path where nothing is says so, and throws nothing
    let r ← unixConnect s!"{dir}/absent.sock"
    check "connect to absent socket is missing" (r matches .error .missing)
  finally
    IO.FS.removeDirAll dir

/-- A connected socket on which no more is written (`shutWrite`) is read to its end at the other end,
and still reads what that end writes. -/
def testShutWrite : IO Unit := do
  let (mine, theirs) ← Os.Shell.socketPair
  try
    setNonblock mine
    setNonblock theirs
    let _ ← write mine "typed".toUTF8 0
    shutWrite mine
    let typed ← read theirs 100
    let ended ← read theirs 100
    let _ ← write theirs "heard".toUTF8 0
    let heard ← read mine 100
    check "a socket on which no more is written is read to its end, and still reads its other end"
        (typed == some "typed".toUTF8 && ended.isNone && heard == some "heard".toUTF8)
  finally
    Os.Shell.close mine
    Os.Shell.close theirs

/-- Whether `result` is the failure the setups of `testListenThen` throw. -/
def setupFailed {α : Type} (result : Except IO.Error α) : Bool :=
  match result with
  | .error err => toString err == "setup failed"
  | .ok _ => false

/-- `listenThen` runs its setup of the listener it takes, holding it, and gives back the listener,
still listening, and what the setup returned; when the setup throws, it closes the listener and
throws what the setup threw, so that a connect to the path, where the socket stays, is refused, as
`holdThen` does with a listener its caller took, as a daemon is handed one or takes one over. -/
def testListenThen : IO Unit := do
  let dir ← Verify.Harness.makeOwn (Verify.Harness.socketRoot / s!"linger-listen-{← getpid}")
  try
    let kept := s!"{dir}/kept.sock"
    let (lfd, given) ← listenThen kept fun fd => pure (fd, 7)
    let cfd ← unixConnect kept
    check "listenThen gives back its listener, still listening, and what its setup returned"
        (given == (lfd, 7) && cfd matches .ok _)
    if let .ok fd := cfd then
      Os.Shell.close fd
    Os.Shell.close lfd
    let ran ← IO.mkRef false
    let setup : IO Unit := do
      ran.set true
      throw (IO.userError "setup failed")
    let thrown := s!"{dir}/thrown.sock"
    let said ← (listenThen thrown fun _ => setup).toBaseIO
    check "listenThen throws what its setup threw, once the setup ran"
        ((← ran.get) && setupFailed said)
    let after ← unixConnect thrown
    check "listenThen closes its listener when its setup throws: a connect to the socket is refused"
        ((← System.FilePath.pathExists thrown) && after matches .error .refused)
    if let .ok fd := after then
      Os.Shell.close fd
    let handed := s!"{dir}/handed.sock"
    let hfd ← unixListen handed
    let held ← (holdThen hfd setup).toBaseIO
    let later ← unixConnect handed
    check "holdThen closes the listener it holds when its setup throws, and throws what it threw"
        (setupFailed held && (← System.FilePath.pathExists handed) && later matches .error .refused)
    if let .ok fd := later then
      Os.Shell.close fd
  finally
    IO.FS.removeDirAll dir

/-- A listener that accepts nothing takes connections until its queue of connections is full, and
then a nonblocking connect fails at once and says that the listener is busy, as Linux tells a full
queue from a socket no process listens on, which XNU refuses alike, so that on macOS it says
refused (`Os.Connect.Failure`). -/
def testBusyListener : IO Unit := do
  let dir ← Verify.Harness.makeOwn (Verify.Harness.socketRoot / s!"linger-busy-{← getpid}")
  let fds ← IO.mkRef (#[] : Array UInt32)
  try
    let path := s!"{dir}/busy.sock"
    let lfd ← unixListen path
    let mut failure : Option Os.Connect.Failure := none
    for _ in [0:512] do
      match ← unixConnect path true with
      | .ok fd =>
        fds.modify (·.push fd)
      | .error why =>
        failure := some why
        break
    Os.Shell.close lfd
    let told := if System.Platform.isOSX then [Os.Connect.Failure.busy, .refused] else [.busy]
    check
        s!"a nonblocking connect to a listener whose queue is full fails at once, busy, as Linux \
        says, or refused on macOS ({reprStr failure})"
        (!(← fds.get).isEmpty && failure.any told.contains)
  finally
    for fd in ← fds.get do
      Os.Shell.close fd
    IO.FS.removeDirAll dir

/-- A write to a nonblocking descriptor that takes no more reports it full, a value of its own:
not as bytes written, nor as a reader that is gone, which `writeAll` would give up on. -/
def testFullWrite : IO Unit := do
  let dir ← IO.FS.createTempDir
  try
    let path := s!"{dir}/fill.sock"
    let lfd ← unixListen path
    let cfd ← connected path
    let afd := (← accept lfd).toUInt64.toUInt32
    setNonblock cfd
    let chunk := ByteArray.mk (Array.replicate 65536 0x78)
    let mut seen : List Os.Write.Result := []
    for _ in List.range 1000 do
      let result ← write cfd chunk 0
      seen := result :: seen
      unless result matches .wrote _ do
        break
    check "write reports a full nonblocking descriptor as full, not as bytes or a gone reader"
        (seen.head? == some .full && seen.tail.all (· matches .wrote (_ + 1)))
    Os.Shell.close cfd
    Os.Shell.close afd
    Os.Shell.close lfd
  finally
    IO.FS.removeDirAll dir

/-- `writeAll` to a nonblocking descriptor that fills waits for its reader and goes on: a reader
that reads nothing for 100 ms and then 16 KiB at a time gets every byte, in order, and the full
descriptor is never taken for a reader that is gone. -/
def testFullWriteAll : IO Unit := do
  let dir ← IO.FS.createTempDir
  try
    let path := s!"{dir}/full.sock"
    let lfd ← unixListen path
    let cfd ← connected path
    let afd := (← accept lfd).toUInt64.toUInt32
    setNonblock cfd
    let bytes := ByteArray.mk ((List.range (1024 * 1024)).map (fun i => (i % 251).toUInt8)).toArray
    let reader ←
      IO.asTask
          (do
            -- pacing only, here and below: a slow reader keeps the descriptor full for the writer;
            -- load can make it full less often, and no timing decides the check
            IO.sleep 100
            let mut got := ByteArray.empty
            while got.size < bytes.size do
              match ← read afd 16384 with
              | none =>
                break
              | some bs =>
                got := got ++ bs
                IO.sleep 1
            return got)
          Task.Priority.dedicated
    let wrote ← (writeAll cfd bytes).toBaseIO
    -- a failed write leaves the reader waiting for bytes that never come: closing ends it
    Os.Shell.close cfd
    let got ← IO.wait reader
    check "writeAll waits for a full nonblocking descriptor and delivers every byte"
        ((wrote matches .ok _) && (got.toOption.map (·.data) == some bytes.data))
    Os.Shell.close afd
    Os.Shell.close lfd
  finally
    IO.FS.removeDirAll dir

def testWinsize : IO Unit := do
  let (pid, master) ← spawnPty 121 43 "" "sh" #["-c", "stty size; exit"]
  let out ← drain master ((← monotonicMs) + hangMs) .empty
  Os.Shell.close master
  let _ ← reap pid
  -- stty prints "rows cols"
  check "pty spawned with requested winsize" ((String.fromUTF8! out).contains "43 121")

/-- The foreground binding reports a pty's foreground leader, its words and its directory, and
nothing on a host without `/proc` (`Os.Lack.words`); a pty whose program ended has none, and
`cmdlineOf` rejects a selector. -/
def testForeground : IO Unit := do
  let measured ← procfs
  let (pid, master) ← spawnPty 80 24 "/" "sleep" #["30"]
  let deadline := (← monotonicMs) + hangMs
  let mut report ← foreground master
  while measured && (report.map (·.2.1)) != some ["sleep", "30"] && (← monotonicMs) < deadline do
    IO.sleep 20
    report ← foreground master
  discard <| Os.Shell.signalChild pid 9
  let _ ← reap pid
  if measured then
    check "foreground reports a pty's program, its words and its directory"
        (report == some (pid, ["sleep", "30"], "/"))
  else
    check "foreground reports nothing on a host without /proc" report.isNone
  check "foreground of a pty whose program ended is none" ((← foreground master).isNone)
  Os.Shell.close master
  check "cmdlineOf rejects pid 0" (← throws (cmdlineOf 0))

/-- A process's words are read up to their first 4096 bytes, the word those bytes cut short as far
as they hold it: of a shell whose words take 5033 bytes, those of the first 4096. On a host without
`/proc` none are read (`Os.Lack.words`). -/
def testWords : IO Unit := do
  let measured ← procfs
  let long := String.ofList (List.replicate 1000 'w')
  let args := #["-c", "read line", "sh"] ++ (List.range 5).toArray.map (s!"{·}{long}")
  let joined := String.intercalate "\x00" ("/bin/sh" :: args.toList)
  let expected := (joined.take 4096).toString.splitOn "\x00"
  let (pid, master) ← spawnPty 80 24 "/" "/bin/sh" args
  let deadline := (← monotonicMs) + hangMs
  -- until its exec, the child runs with this process's words
  let mut seen ← cmdlineOf pid
  while measured && seen.head? != some "/bin/sh" && (← monotonicMs) < deadline do
    IO.sleep 20
    seen ← cmdlineOf pid
  discard <| Os.Shell.signalChild pid 9
  let _ ← reap pid
  Os.Shell.close master
  if measured then
    check "a process's words are read up to their first 4096 bytes" (seen == expected)
  else
    check "a host without /proc reads no process's words" seen.isEmpty

/-- A directory this user may not read reads as none, not as an error: the directory of pid 1,
unless this user is root or the real owner of pid 1, who may read it. -/
def testUnreadableDir : IO Unit := do
  let uid ← getuid
  let owner ←
    try
      let status ← IO.FS.readFile "/proc/1/status"
      pure ((status.splitOn "\n").any (·.startsWith s!"Uid:\t{uid}\t"))
    catch _ =>
      pure false
  check "a directory this user may not read reads as none" (uid == 0 || owner || (← dirOf 1) == "")

/-- A tool runs to its end and gives its exit status and both its outputs; one that outlives its
patience is given up long before it would end, killed and reaped, so that no process of it is
left; and a tool is named by an absolute path. It runs first, while this process has no other
child. -/
def testTool : IO Unit := do
  let ran ← Tool.run "/bin/sh" #["-c", "printf out; printf err >&2; exit 3"]
  check "a tool gives its exit status and both its outputs"
      (ran.any fun r =>
        r.status == 3 && r.out.toList == "out".toUTF8.toList && r.err.toList == "err".toUTF8.toList)
  let before ← monotonicMs
  let late ← Tool.run "/bin/sleep" #["5"] (patienceMs := 100)
  let took := (← monotonicMs) - before
  let me := toString (← getpid)
  let ps ← IO.Process.output { cmd := "ps", args := #["-A", "-o", "ppid=", "-o", "comm="] }
  let children :=
    (ps.stdout.splitOn "\n").filterMap fun line =>
      match (line.splitOn " ").filter (· != "") with
      | ppid :: comm :: _ => if ppid == me && !comm.endsWith "ps" then some comm else none
      | _ => none
  check s!"a tool that outlives its patience is given up, killed and reaped ({took} ms, {children})"
      (late.isNone && took < 4000 && ps.exitCode == 0 && children.isEmpty)
  check "a tool is named by an absolute path" (← throws (Tool.run "sleep" #["0"]))

/-- The process wrappers must reject values POSIX reads as process-group or
"any child" selectors, and a wait status must only be read for a completed
requested child. Without this boundary, `waitpid(0, …, WNOHANG)` can report
another child of this process group and its status is inspected uninitialized. -/
def testProcessSelectors : IO Unit := do
  check "kill rejects pid 0" (← throws (kill 0 15))
  check "alive rejects pid 0" (← throws (alive 0))
  check "waitpidNohang rejects pid 0" (← throws (waitpidNohang 0))
  -- Out-of-range for `pid_t`: these become negative selectors after the cast.
  let overflow : UInt32 := 0x80000000
  check "kill rejects out-of-range pid" (← throws (kill overflow 15))
  check "alive rejects out-of-range pid" (← throws (alive overflow))
  check "waitpidNohang rejects out-of-range pid" (← throws (waitpidNohang overflow))
  -- A live child of our own is still answered normally.
  let (pid, master) ← spawnPty 80 24 "" "sh" #["-c", "exit 3"]
  let _ ← drain master ((← monotonicMs) + hangMs) .empty
  Os.Shell.close master
  check "waitpidNohang reports a real child's status" ((← reap pid) == 3)

/-- How a child ended, once `reapNohang` reaps it or the deadline passes. -/
def reapEnding (script : String) : IO Reaped := do
  let (pid, master) ← spawnPty 80 24 "" "sh" #["-c", script]
  let _ ← drain master ((← monotonicMs) + hangMs) .empty
  Os.Shell.close master
  let deadline := (← monotonicMs) + hangMs
  let mut got ← reapNohang pid
  while got == .running && (← monotonicMs) < deadline do
    IO.sleep 20
    got ← reapNohang pid
  return got

/-- A shell reports `exit 143` and a death by SIGTERM with the same status, 143; a reap keeps
them apart, so linger can report each ending as the OS gave it. -/
def testReapEnding : IO Unit := do
  check "reapNohang reports an exit code" ((← reapEnding "exit 143") == .exited 143)
  check "reapNohang reports the killing signal" ((← reapEnding "kill -TERM $$") == .signaled 15)

/-- A peek leaves an ended child waitable, so its zombie keeps its pid until a reap. -/
def testPeekKeepsChild : IO Unit := do
  let (pid, master) ← spawnPty 80 24 "" "sh" #["-c", "exit 5"]
  let _ ← drain master ((← monotonicMs) + hangMs) .empty
  Os.Shell.close master
  let deadline := (← monotonicMs) + hangMs
  let mut seen ← peekNohang pid
  while seen == .running && (← monotonicMs) < deadline do
    IO.sleep 20
    seen ← peekNohang pid
  let again ← peekNohang pid
  let reaped ← reapNohang pid
  let gone ← reapNohang pid
  check "peekNohang leaves an ended child waitable"
      (seen == .exited 5 && again == .exited 5 && reaped == .exited 5 && gone == .unreapable)

/-- The pid a session's shell printed as `job=<pid>`, read from its terminal. -/
def readJob (master : UInt32) : IO (Option UInt32) := do
  let deadline := (← monotonicMs) + hangMs
  let mut out := ""
  while (← monotonicMs) < deadline do
    let revs ← poll #[master] #[POLLIN] 200
    if revs[0]! &&& POLLIN != 0 then
      match ← read master 4096 with
      | some bs =>
        out := out ++ (String.fromUTF8? bs).getD ""
      | none =>
        break
    if let [_, rest] := out.splitOn "job=" then
      if let [digits, _] := rest.splitOn "\r\n" then
        return digits.toNat?.map UInt32.ofNat
  return none

/-- How the child `pid` ended, once `reapNohang` reaps it or the hang guard passes. -/
def ending (pid : UInt32) : IO Reaped := do
  let deadline := (← monotonicMs) + hangMs
  let mut got ← reapNohang pid
  while got == .running && (← monotonicMs) < deadline do
    IO.sleep 20
    got ← reapNohang pid
  return got

/-- Whether the child `pid` is still running once `ms` have passed, or ended before. -/
def runsFor (pid : UInt32) (ms : Nat) : IO Bool := do
  let deadline := (← monotonicMs) + ms
  while (← monotonicMs) < deadline do
    if (← peekNohang pid) != .running then
      return false
    IO.sleep 20
  return (← peekNohang pid) == .running

/-- `signalChild` signals this process's own child until it is reaped, and no process that is not
its child: the job of a shell this process started, its grandchild, gets no signal, so the shell
still waits for it a second later; the shell takes the signal; and once the shell is reaped its pid
gets none. -/
def testSignalChild : IO Unit := do
  let (leader, master) ← spawnPty 80 24 "" "sh" #["-c", "sleep 60 & echo job=$!; wait"]
  try
    let job ← readJob master
    let refused ←
      match job with
      | some pid =>
        do
          pure (!(← signalChild pid 9) && (← runsFor leader 1000))
      | none =>
        pure false
    let sent ← signalChild leader 9
    -- the job, whose group's id the unreaped leader keeps, ends with it
    discard <| signalGroup leader 9
    let ended ← ending leader
    let after ← signalChild leader 0
    check "signalChild signals this process's own child until it is reaped, and no other process"
        (job.isSome && refused && sent && ended == .signaled 9 && !after)
  finally
    Os.Shell.close master
    -- only while the leader is not reaped is its group's id its own
    if (← peekNohang leader) != .unreapable then
      discard <| signalGroup leader 9
      discard <| ending leader

/-- A pin (`pin`) signals the process its judgement accepted until that process is reaped, and
never after, and gives none for a process its judgement refuses or one reaped while it was judged,
as one whose pid another process takes then would be. -/
def testPin : IO Unit := do
  let (pid, master) ← spawnPty 80 24 "" "sleep" #["60"]
  let (other, otherMaster) ← spawnPty 80 24 "" "sleep" #["60"]
  try
    let refused := (← pin pid (pure false)).isNone
    let vanished ←
      pin other do
          discard <| signalChild other 9
          return (← ending other) == .signaled 9
    let ours : IO Bool := do
      return (← peekNohang pid) != .unreapable
    let (sent, ended, after, gone) ←
      match ← pin pid ours with
      | some held =>
        try
          let sent ← held.signal 9
          let ended ← ending pid
          pure (sent, ended, ← held.signal 0, !(← held.alive))
        finally
          held.close
      | none =>
        pure (false, Reaped.running, true, false)
    check "a pin signals the process its judgement accepted until it is reaped, and none it refuses"
        (refused && vanished.isNone && sent && ended == .signaled 9 && !after && gone)
  finally
    Os.Shell.close master
    Os.Shell.close otherMaster
    for child in [pid, other] do
      discard <| signalChild child 9
      discard <| ending child

/-- What `/bin/stty -g` prints of the terminal on this process's standard input, through Lean's
spawn rather than the code under test: `""` when it fails. -/
def sttySettings : IO String := do
  let child ←
    IO.Process.spawn
        { cmd := "/bin/stty", args := #["-g"], stdin := .inherit, stdout := .piped,
          stderr := .null }
  let out ← child.stdout.readToEnd
  let status ← child.wait
  return if status == 0 then out.trimAscii.toString else ""

/-- What follows the first `key` in `text`, up to the end of its line. -/
def lineAfter (text key : String) : Option String :=
  match text.splitOn key with
  | _ :: rest :: _ => some ((((rest.splitOn "\n").headD "").splitOn "\r").headD "")
  | _ => none

/-- The bytes typed at a raw terminal: a letter, CR, NL, ^C, ^Z, ^\, ^S and a byte with its high bit
set, each of which a terminal that is not raw translates, acts on or strips. -/
def rawTyped : List UInt8 := [97, 13, 10, 3, 26, 28, 19, 195]

/-- How the child of a raw terminal reports the bytes typed at it: their numbers, by commas. -/
def typedText (bytes : List UInt8) : String := ",".intercalate (bytes.map (toString ·.toNat))

/-- The child of `testTermRaw` and `testTermBackground`, on a pty: put the terminal in raw mode,
say so, read what is typed then, put the terminal back, and say what came, whether `stty -g` then
prints what it printed before, whether `termRaw` found the settings tcgetattr(3) read before
(`termGet`), and whether `termRaw` of standard output and `termRestore` of bytes that are no
terminal's settings both throw. -/
def termRawProbe : IO UInt32 := do
  try
    let before ← sttySettings
    let found ← termGet stdinFd
    let state ← termRaw stdinFd
    writeAll stdoutFd "RAW-READY\n".toUTF8
    let mut got : List UInt8 := []
    while got.length < rawTyped.length do
      match ← read stdinFd 64 with
      | none =>
        break
      | some bytes =>
        got := got ++ bytes.toList
    termRestore stdinFd state
    let after ← sttySettings
    let refused :=
      (← throws (termRaw stdoutFd)) &&
        (← throws (termRestore stdinFd { saved := ByteArray.mk #[0] }))
    let said :=
      s!"GOT:{typedText got}\nRESTORED:{!before.isEmpty && after == before}\n" ++
        s!"SAVED:{found.data == state.saved.data}\nREFUSED:{refused}\n"
    writeAll stdoutFd said.toUTF8
    return 0
  catch err =>
    writeAll stdoutFd s!"THREW:{err}\n".toUTF8
    return 1

/-- A terminal `termRaw` sets is raw as cfmakeraw(3) makes one: what is typed reaches the program
byte by byte as it was typed, unechoed, and what the program writes reaches the terminal as it was
written; `termRestore` puts back the settings `termRaw` found, tcgetattr(3)'s, so that `stty -g`
prints what it printed before; and neither sets a descriptor other than standard input, or bytes
that are no terminal's settings. -/
def testTermRaw : IO Unit := do
  let (pid, master) ← spawnPty 80 24 "/" (← IO.appPath).toString #["--term-raw"]
  let deadline := (← monotonicMs) + hangMs
  let ready ← drainUntil master "RAW-READY" deadline
  let _ ← write master (ByteArray.mk rawTyped.toArray) 0
  let out ← drain master deadline ready
  Os.Shell.close master
  let _ ← reap pid
  let text := (String.fromUTF8? out).getD ""
  check "raw mode shows what a program writes as written and echoes nothing typed"
      (text.contains "RAW-READY\nGOT:")
  check "raw mode passes each byte typed as typed: CR, NL, ^C, ^Z, ^\\, ^S and a high byte"
      (lineAfter text "GOT:" == some (typedText rawTyped))
  check "termRestore puts back what termRaw found, so that stty -g prints what it printed before"
      (lineAfter text "RESTORED:" == some "true" && lineAfter text "SAVED:" == some "true")
  check
      "termRaw sets standard input alone, and termRestore no bytes that are no terminal's settings"
      (lineAfter text "REFUSED:" == some "true")

/-- The state `ps` shows of the process `pid`, by its first letter, `T` while it is stopped: a
test's view, which Linux and macOS both give. -/
def psState (pid : UInt32) : IO String := do
  let out ← IO.Process.output { cmd := "ps", args := #["-o", "stat=", "-p", toString pid] }
  return (out.stdout.trimAscii.toString.take 1).toString

/-- The processes whose parent is `pid`, as `ps` lists them. -/
def childrenOf (pid : UInt32) : IO (List String) := do
  let out ← IO.Process.output { cmd := "ps", args := #["-A", "-o", "ppid=", "-o", "pid="] }
  return (out.stdout.splitOn "\n").filterMap fun line =>
      match (line.splitOn " ").filter (· != "") with
      | parent :: child :: _ => if parent == toString pid then some child else none
      | _ => none

/-- End the job `job` of a shell this process started, which a failed check left running and which
no process but that shell or init reaps, through a pin (`withPin`): its pid gets a signal only
while `ps` says that the process it names runs this executable's child `mark`. -/
def endJob (job : Option UInt32) (mark : String) : IO Unit := do
  if let some job := job then
    let runs : IO Bool := do
      let out ← IO.Process.output { cmd := "ps", args := #["-o", "args=", "-p", toString job] }
      return out.stdout.contains mark
    discard <| withPin job runs (·.signal 9)

/-- A job in its terminal's background that sets the terminal stops itself, as tcsetattr(3) would
have stopped it, before it runs `stty`: the background job of a shell with job control, on a pty,
is seen stopped with no child, and once the shell has brought it to the foreground its terminal is
raw as `testTermRaw` sees one. -/
def testTermBackground : IO Unit := do
  let script := "set -m; \"$0\" --term-raw & echo \"job=$!\"; read go; fg %1 > /dev/null"
  let app := (← IO.appPath).toString
  let (pid, master) ← spawnPty 80 24 "/" "/bin/bash" #["-c", script, app]
  let deadline := (← monotonicMs) + hangMs
  let job ← readJob master
  let mut state := ""
  let mut children : List String := []
  if let some job := job then
    state ← psState job
    while state != "T" && (← monotonicMs) < deadline do
      IO.sleep 20
      state ← psState job
    children ← childrenOf job
  check "a background job that sets its terminal stops itself before it runs stty"
      (job.isSome && state == "T" && children.isEmpty)
  -- the shell's `read`, then its `fg`
  let _ ← write master "\n".toUTF8 0
  let ready ← drainUntil master "RAW-READY" deadline
  let _ ← write master (ByteArray.mk rawTyped.toArray) 0
  let out ← drain master deadline ready
  let text := (String.fromUTF8? out).getD ""
  let raw := lineAfter text "GOT:" == some (typedText rawTyped)
  check "a background job brought to the foreground sets its terminal raw, and back"
      (raw && lineAfter text "RESTORED:" == some "true")
  unless raw do
    endJob job "--term-raw"
  Os.Shell.close master
  discard <| Os.Shell.signalChild pid 9
  let _ ← reap pid

/-- The child of `testTermIgnored`: put the terminal in raw mode and back, and say whether `stty -g`
printed other settings between and what it printed before after. -/
def termSetProbe : IO UInt32 := do
  try
    let before ← sttySettings
    let state ← termRaw stdinFd
    let raw ← sttySettings
    termRestore stdinFd state
    let after ← sttySettings
    let said :=
      s!"SET:{!raw.isEmpty && raw != before}\nRESTORED:{!before.isEmpty && after == before}\n"
    writeAll stdoutFd (said ++ "PROBE-END\n").toUTF8
    return 0
  catch err =>
    writeAll stdoutFd s!"THREW:{err}\nPROBE-END\n".toUTF8
    return 1

/-- A job in its terminal's background that ignores SIGTTOU sets its terminal, unstopped, as
tcsetattr(3) lets it: the background job of a shell with job control that ignores the signal,
which the job and its `stty` inherit, on a pty. -/
def testTermIgnored : IO Unit := do
  let script := "set -m; trap '' TTOU; \"$0\" --term-set & echo \"job=$!\"; wait"
  let app := (← IO.appPath).toString
  let (pid, master) ← spawnPty 80 24 "/" "/bin/bash" #["-c", script, app]
  -- the job may print before `readJob` has read its number, so one read takes both
  let out ← drainUntil master "PROBE-END" ((← monotonicMs) + hangMs)
  let text := (String.fromUTF8? out).getD ""
  let job := ((lineAfter text "job=").bind (·.toNat?)).map (·.toUInt32)
  check "a background job that ignores SIGTTOU sets its terminal, and back, unstopped"
      (job.isSome && lineAfter text "SET:" == some "true" &&
        lineAfter text "RESTORED:" == some "true")
  unless text.contains "PROBE-END" do
    endJob job "--term-set"
  Os.Shell.close master
  discard <| Os.Shell.signalChild pid 9
  let _ ← reap pid

/-- The child of `testTermOrphaned`: once `trigger` is there, try to set the terminal raw, and say
whether that threw. -/
def termOrphanProbe (trigger : String) : IO UInt32 := do
  let deadline := (← monotonicMs) + hangMs
  while !(← System.FilePath.pathExists trigger) && (← monotonicMs) < deadline do
    IO.sleep 20
  try
    termRestore stdinFd (← termRaw stdinFd)
    writeAll stdoutFd "SET\nPROBE-END\n".toUTF8
  catch err =>
    writeAll stdoutFd s!"THREW:{err}\nPROBE-END\n".toUTF8
  return 0

/-- A job in its terminal's background whose group is orphaned, which no shell can continue, does
not stop itself, and setting its terminal fails as tcsetattr(3) fails there, with EIO: the child of
a subshell that has ended, on a pty whose shell has taken its terminal back, reading the terminal,
where an `&` job of a shell without job control would read `/dev/null`. -/
def testTermOrphaned : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let trigger := (dir / "go").toString
    let script :=
      "set -m; exec 3<&0; ( \"$0\" --term-orphan \"$1\" <&3 3<&- & echo \"job=$!\" ); read go"
    let app := (← IO.appPath).toString
    let (pid, master) ← spawnPty 80 24 "/" "/bin/bash" #["-c", script, app, trigger]
    let deadline := (← monotonicMs) + hangMs
    let job ← readJob master
    -- the subshell has ended once its shell has the terminal back
    let mut front ← foregroundGroup master
    while front != some pid && (← monotonicMs) < deadline do
      IO.sleep 20
      front ← foregroundGroup master
    IO.FS.writeFile trigger ""
    let out ← drainUntil master "PROBE-END" deadline
    let text := (String.fromUTF8? out).getD ""
    let failed := (lineAfter text "THREW:").any (·.contains "Input/output error")
    check "a background job of an orphaned group fails to set its terminal, with EIO, unstopped"
        (job.isSome && front == some pid && failed)
    unless text.contains "PROBE-END" do
      endJob job "--term-orphan"
    let _ ← write master "\n".toUTF8 0
    Os.Shell.close master
    let _ ← reap pid

/-- While the other end of a pty is open here (`ptyPeer`), a read of its master finds nothing once
its program closed it, and the end only once it is closed here too. -/
def testPtyPeer : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let shut := dir / "shut"
    let (pid, master) ←
      spawnPty 80 24 "/" "/bin/sh"
          #["-c", "exec < /dev/null > /dev/null 2>&1; : > \"$0\"; exec sleep 1000", shut.toString]
    let peer ← ptyPeer master
    setNonblock master
    let deadline := (← monotonicMs) + hangMs
    while !(← shut.pathExists) && (← monotonicMs) < deadline do
      IO.sleep 20
    let held ← read master 65536
    Os.Shell.close peer
    let ended ← read master 65536
    check "a pty whose other end is held here is open though its program closed it, and then closed"
        ((← shut.pathExists) && held.any (·.isEmpty) && ended.isNone)
    Os.Shell.close master
    discard <| signalChild pid 9
    let _ ← reap pid

/-- The flags `/proc` tells of this process's descriptor `fd`, its open file description's with its
own close-on-exec among them: the octal number of the `flags:` line, where there is a `/proc`. -/
def fdFlags (fd : UInt32) : IO (Option Nat) := do
  let told ← (IO.FS.readFile s!"/proc/self/fdinfo/{fd}").toBaseIO
  return (told.toOption.bind (lineAfter · "flags:")).map fun digits =>
      digits.trimAscii.toString.foldl (fun n c => n * 8 + (c.toNat - '0'.toNat)) 0

/-- The child of `testTtyOpenAgain`, on a pty that is its controlling terminal: open the terminal
again (`ttyOpenAgain`), say so through what was opened, and write to `out`, by a rename, what it
found: whether both descriptors tell one foreground group, whether a read through the new one, with
nothing typed, found nothing and returned, whether a read of standard input then waited for the
line typed, whether `/proc` tells the new description nonblocking and close-on-exec and the other
still not nonblocking, whether a program started here holds standard input and not the new
descriptor, and whether a write through it says the terminal is full, thrice running, while a
shell started here writes that terminal in a loop that nobody reads and that ends with the
terminal. -/
def ttyAgainProbe (out : String) : IO UInt32 := do
  let mut said := ""
  try
    let some own ← ttyOpenAgain stdinFd | throw (IO.userError "no terminal opened again")
    let front ← foregroundGroup own
    let same := front.isSome && front == (← foregroundGroup stdinFd)
    let atOnce := (← read own 64).any (·.isEmpty)
    discard <| write own "AGAIN-READY\n".toUTF8 0
    let waited := (← read stdinFd 64).any (·.data == "k\n".toUTF8.data)
    -- O_NONBLOCK and O_CLOEXEC as Linux numbers them, where alone there is a `/proc` to read
    let nonblock := 0o4000
    let flags :=
      (← fdFlags own).any (fun told => told &&& nonblock != 0 && told &&& 0o2000000 != 0) &&
        (← fdFlags stdinFd).any (· &&& nonblock == 0)
    let listed ←
      IO.Process.output
          { cmd := "/bin/sh",
            args :=
              #["-c", "for fd in 0 \"$0\"; do [ -e \"/dev/fd/$fd\" ]; echo $?; done",
                toString own] }
    let closed := listed.stdout == "0\n1\n"
    let started := out ++ ".started"
    let writer ←
      IO.Process.spawn
          { cmd := "/bin/sh",
            args := #["-c", ": > \"$0\"; while printf '%0512d\\n' 0; do :; done", started],
            stdin := .null, stderr := .null }
    let deadline := (← monotonicMs) + hangMs
    while !(← System.FilePath.pathExists started) && (← monotonicMs) < deadline do
      IO.sleep 20
    let chunk := ByteArray.mk (Array.replicate 4096 0x78)
    let mut full := 0
    while full < 3 && (← monotonicMs) < deadline do
      if (← write own chunk 0) matches .full then
        full := full + 1
        -- pacing only: the three answers are apart, so that the shell is at its write meanwhile
        IO.sleep 20
      else
        full := 0
    let writing := (← writer.tryWait).isNone
    said :=
      s!"SAME:{same}\nATONCE:{atOnce}\nWAITED:{waited}\nFLAGS:{flags}\nCLOSED:{closed}\n" ++
        s!"FULL:{full == 3 && writing}\n"
  catch err =>
    said := s!"THREW:{err}\n"
  IO.FS.writeFile (out ++ ".tmp") said
  IO.FS.rename (out ++ ".tmp") out
  return 0

/-- The child of `testTtyOpenAgain` that leads a session with no controlling terminal: open again
the other end of a pty whose program has ended, a terminal that is then no session's and that an
open which asked for one would take, and say whether this process still has none, as an open of
`/dev/tty` tells: 0 when so and 3 when it has one now, 1 where it had one to begin with, 2 where
nothing was opened. -/
def ttyNoCttyProbe : IO UInt32 := do
  let noTerminal : IO Bool := throws (IO.FS.Handle.mk "/dev/tty" .read)
  unless ← noTerminal do
    return 1
  let (pid, master) ← spawnPty 80 24 "/" "/bin/sh" #["-c", "exit 0"]
  let peer ← ptyPeer master
  let _ ← reap pid
  let again ← ttyOpenAgain peer
  let free ← noTerminal
  return if again.isNone then 2 else if free then 0 else 3

/-- A terminal opened again (`ttyOpenAgain`) is that terminal under an open file description of
this process's own: what is written through it arrives, a read through it returns where one of the
description it was opened from waits, a write through it says a full terminal is full while
another process is at a write there, no program started meanwhile holds it, it is no session's new
controlling terminal, and there is none to open of a socket or of a pty's master. -/
def testTtyOpenAgain : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let out := (dir / "again").toString
    let app := (← IO.appPath).toString
    let (pid, master) ← spawnPty 80 24 "/" app #["--tty-again", out]
    let deadline := (← monotonicMs) + hangMs
    let ready ← drainUntil master "AGAIN-READY" deadline
    -- pacing only: the probe is at its read of standard input by the time the line is typed, unless
    -- load holds it back, which could let a read that does not wait pass and fails none that does
    IO.sleep 100
    let _ ← write master "k\n".toUTF8 0
    -- nobody reads the terminal from here on, so that the probe and its shell fill it
    while !(← System.FilePath.pathExists out) && (← monotonicMs) < deadline do
      IO.sleep 20
    let text := (← (IO.FS.readFile out).toBaseIO).toOption.getD ""
    let told (key : String) : Bool := lineAfter text key == some "true"
    check "a terminal opened again is that terminal, read at once where a read of the other waits"
        ((String.fromUTF8? ready).any (·.contains "AGAIN-READY") && told "SAME:" &&
          told "ATONCE:" &&
          told "WAITED:")
    if ← procfs then
      check
          "a terminal opened again is nonblocking and close-on-exec, and the other keeps its flags"
          (told "FLAGS:")
    check "a program started while a terminal is open again does not hold it" (told "CLOSED:")
    check "a write to a full terminal opened again says it is full while another process writes it"
        (told "FULL:")
    let (socket, other) ← socketPair
    let opened ← #[socket, master].filterMapM ttyOpenAgain
    for fd in opened ++ #[socket, other, master] do
      Os.Shell.close fd
    check "no terminal is opened again of a socket, nor of a pty's master, whose name opens another"
        opened.isEmpty
    discard <| signalChild pid 9
    let _ ← reap pid
    let leader ← IO.Process.output { cmd := app, args := #["--tty-no-ctty"], setsid := true }
    check "a terminal opened again is not the controlling terminal of a session that had none"
        (leader.exitCode == 0)

/-- A zero-length read is not EOF: `read(fd, buf, 0)` returns 0 without testing
for end of file, and `none` publicly means EOF.

No socket is set up, and that is the honest shape: `read` throws on `max == 0` before
it looks at the fd, so the eight lines of `unixListen`/`accept`/`write "ping"` that
used to precede this proved nothing — `read 999999 0` satisfies it identically. What
is pinned is the Lean guard. The shim carries the same refusal, but `Boundary.read` is
`private opaque` with no caller but the guarded wrapper, so that branch is
defence-in-depth against a future caller and no test can reach it today. -/
def testZeroLengthRead : IO Unit := do
  check "read of 0 bytes is refused, not reported as EOF" (← throws (read stdinFd 0))

/-- Child-side spawn failures must reach the parent. A missing program and an environment larger
than an exec takes are both failures the caller has to see, the second as the operating system
reports it (`SpawnFailure.tooBig`): an entry of 2 MiB, more than Linux takes of one entry and macOS
of all of them. -/
def testSpawnFailures : IO Unit := do
  check "spawnPty reports a failed exec"
      (← throws (spawnPty 80 24 "" "linger-no-such-program-42" #[]))
  let big := "A=".toUTF8 ++ ⟨Array.replicate (2 * 1024 * 1024) 0x78⟩
  let tooBig ←
    match ← (trySpawnPty 80 24 "" "/bin/sh" #["-c", "exit 0"] {} (some #[big])).toBaseIO with
    | .ok (.error (.tooBig _)) =>
      pure true
    | .ok (.ok (pid, master)) =>
      Os.Shell.close master
      discard <| reap pid
      pure false
    | _ =>
      pure false
  check "spawnPty reports an environment larger than an exec takes as too big" tooBig
  IO.FS.withTempDir fun dir => do
      check "spawnDetached reports a failed exec"
          (← throws (spawnDetached 0o600 "linger-no-such-program-42" #[] s!"{dir}/log"))
      -- `execvp`'s ENOEXEC fallback: an executable file that is not an executable image
      -- (no shebang) is handed to the shell. The rewrite from `execvp` to `execve` dropped
      -- it, silently narrowing `linger attach <name> <cmd>` for exactly those files, and
      -- nothing caught the narrowing — this is the check that would have.
      --
      -- Wrapped so a missing fallback is a named FAIL and later checks still run.
      let script := s!"{dir}/noshebang"
      IO.FS.writeFile script "echo shebangless-ran\n"
      chmod script 0o755
      let ran ←
        try
          let (pid, master) ← spawnPty 80 24 "" script #[]
          let out ← drain master ((← monotonicMs) + hangMs) .empty
          Os.Shell.close master
          let _ ← reap pid
          pure ((String.fromUTF8! out).contains "shebangless-ran")
        catch _ =>
          pure false
      check "a shebang-less executable still runs (execvp's ENOEXEC fallback)" ran

/-- A talk with `prog` and `args` (`Command.talk`), in linger's group, or none when it cannot
start. -/
def talkWith (prog : String) (args : Array String) : IO (Option Command.Talk) := do
  match ← Command.talk prog args false with
  | .ok t =>
    return some t
  | .error _ =>
    return none

/-- What a talk's program writes until its output ends, as its reads give it, each once its output
has something to tell, so that no read waits past the hang guard, nor outlives the check: none when
its end does not come within the guard. -/
def talkOutput (t : Command.Talk) : IO (Option ByteArray) := do
  let deadline := (← monotonicMs) + hangMs
  let mut out := ByteArray.empty
  repeat
    let now ← monotonicMs
    let some fd := (← t.output.state.get).fd | return none
    if now ≥ deadline then
      return none
    let revs ← poll #[fd] #[POLLIN] (Int32.ofNat (min 200 (deadline - now)))
    if revs[0]! != 0 then
      let some bytes ← t.read | return some out
      out := out ++ bytes
  return none

/-- A transport's pipes, as linger talks to a host's `serve` (`Command.talk`): a read gives the
bytes its program wrote as they come, three before a pause, not once a buffer fills or the program
ends; its output ends once the program has; a program that does not exist is not found, in the
operating system's words; the program holds no descriptor but its standard three, its pipes; and a
talk finished, or stopped, leaves no zombie. -/
def testTalk : IO Unit := do
  let probe ←
    match ← talkWith "/bin/sh" #["-c", "printf abc; exec sleep 30"] with
    | none =>
      pure false
    | some t =>
      try
        let began ← monotonicMs
        let got ← t.read
        let took := (← monotonicMs) - began
        pure (got == some "abc".toUTF8 && took < 2000 && (← t.tryWait).isNone)
      finally
        t.stop
  check "a talk's read gives the three bytes its program wrote before it pauses, within 2 s" probe
  let ended ←
    match ← talkWith "/bin/sh" #["-c", "printf talk-out"] with
    | none =>
      pure false
    | some t =>
      try
        pure ((← talkOutput t) == some "talk-out".toUTF8 && (← t.finish) == 0)
      finally
        t.stop
  check "a talk's output ends once its program has" ended
  let missing ←
    match ← Command.talk "linger-no-such-program-42" #[] false with
    | .error (.notFound why) =>
      pure (why == "No such file or directory")
    | .error _ =>
      pure false
    | .ok t =>
      t.stop
      pure false
  check "a talk with a program that does not exist is not found, ENOENT's words" missing
  let fds ←
    match ← talkWith "ls" #["/dev/fd/"] with
    | none =>
      pure none
    | some t =>
      try
        let out ← talkOutput t
        discard <| t.finish
        pure out
      finally
        t.stop
  -- ls lists its own descriptors: its standard three, and the one it reads the list on
  let listed := (fds.bind String.fromUTF8?).map fun text => (text.splitOn "\n").filter (!·.isEmpty)
  check "a talk's program holds no descriptor but its standard three"
      (listed.any fun names => names.length == 4 && names.take 3 == ["0", "1", "2"])
  let finished ←
    match ← talkWith "/bin/sh" #["-c", "exit 4"] with
    | none =>
      pure false
    | some t =>
      let status ← t.finish
      pure (status == 4 && (← peekNohang t.pid) == .unreapable)
  let stopped ←
    match ← talkWith "/bin/sh" #["-c", "exec sleep 30"] with
    | none =>
      pure false
    | some t =>
      t.stop
      pure ((← peekNohang t.pid) == .unreapable && (← t.tryWait) == some (128 + 9))
  check "a talk finished, or stopped, leaves no zombie" (finished && stopped)
  -- a program that writes nothing and reads nothing, for as long as no check waits
  let silent := #["-c", "exec sleep 30"]
  let late ←
    match ← talkWith "/bin/sh" silent with
    | none =>
      pure false
    | some t =>
      try
        let began ← monotonicMs
        let got ← t.readBy (some (began + 300))
        let took := (← monotonicMs) - began
        pure (got matches .late && 300 ≤ took && took < 300 + hangMs / 6)
      finally
        t.stop
  check "a talk's read that waits until a deadline gives up at it, its program writing nothing" late
  let stalled ←
    match ← talkWith "/bin/sh" silent with
    | none =>
      pure false
    | some t =>
      try
        let bytes := ByteArray.mk (Array.replicate (1024 * 1024) 0x61)
        let began ← monotonicMs
        let wrote ← t.writeBy bytes (some (began + 300))
        let took := (← monotonicMs) - began
        pure
            (match wrote with
            | .late count =>
              0 < count && count < bytes.size && 300 ≤ took && took < 300 + hangMs / 6
            | _ => false)
      finally
        t.stop
  check "a talk's write that waits until a deadline gives up at it, with what its program took"
      stalled
  -- the program ends at once, and what it left running holds its standard error for five seconds
  let errorsBounded ←
    match ← talkWith "/bin/sh" #["-c", "echo said >&2; sleep 5 & exit 0"] with
    | none =>
      pure false
    | some t =>
      try
        let status ← t.finish
        let began ← monotonicMs
        let errors ← t.errorsBy (began + 300)
        let took := (← monotonicMs) - began
        pure (status == 0 && errors == "said\n" && 300 ≤ took && took < 3000)
      finally
        t.stop
  check
      "a talk's standard error read until a deadline gives what came by then, though a program it left holds it"
      errorsBounded

/-- Capture an exited child or its spawn error, cleaning up even when a check fails. -/
def ptyResult (cwd prog : String) (args : Array String := #[])
    (env : Option (Array ByteArray) := none) (cols : UInt32 := 80) (rows : UInt32 := 24) :
    IO (Except String (String × Int64)) := do
  try
    let (pid, master) ← spawnPty cols rows cwd prog args (env := env)
    try
      let out ← drain master ((← monotonicMs) + hangMs) .empty
      let status ← reap pid
      return .ok (String.fromUTF8! out, status)
    finally
      Os.Shell.close master
      if (← waitpidNohang pid) == -1 then
        discard <| Os.Shell.signalChild pid 9
        let _ ← reap pid
  catch e =>
    return .error e.toString

def resultIs (result : Except String (String × Int64)) (text : String) : Bool :=
  match result with
  | .ok (out, status) => out == text ++ "\r\n" && status == 0
  | .error _ => false

def resultFailed (result : Except String (String × Int64)) : Bool :=
  match result with
  | .error _ => true
  | .ok _ => false

/-- A direct failing path supplies the platform's error; no errno numbers in Lean. -/
def sameError (direct searched : Except String (String × Int64)) : Bool :=
  match direct, searched with
  | .error a, .error b => a == b
  | _, _ => false

def testPtyPath : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let first := dir / "first"
    let second := dir / "second"
    IO.FS.createDir first
    IO.FS.createDir second
    for (path, text) in
      #[(dir / "pick", "cwd"), (first / "pick", "first"), (second / "pick", "second"),
        (dir / "local-only", "local"), (first / "remote-only", "remote")] do
      IO.FS.writeFile path s!"#!/bin/sh\necho {text}\n"
      chmod path.toString 0o755
    let run := fun (prog path : String) => do
      ptyResult dir.toString prog #[] (some (← Os.Checks.envWith #[s!"PATH={path}"]))
    check "PATH order takes precedence over cwd"
        (resultIs (← run "pick" s!"{first}:{second}") "first")
    check "PATH excludes a command present only in cwd"
        (resultFailed (← run "local-only" first.toString))
    check "a trailing empty PATH component includes cwd"
        (resultIs (← run "local-only" s!"{first}:") "local")
    check "an empty PATH includes cwd" (resultIs (← run "local-only" "") "local")
    check "a slash-qualified command bypasses PATH" (resultIs (← run "./pick" first.toString) "cwd")
    IO.FS.writeFile (dir / "not-a-directory") ""
    check "PATH skips a nondirectory component"
        (resultIs (← run "remote-only" s!"{dir}/not-a-directory:{first}") "remote")
    let denied := first / "denied"
    IO.FS.writeFile denied "#!/bin/sh\nexit 0\n"
    chmod denied.toString 0o600
    check "PATH preserves permission denied ahead of a later miss"
        (sameError (← run denied.toString first.toString) (← run "denied" s!"{first}:{second}"))
    let _ ← IO.Process.run { cmd := "ln", args := #["-s", "loop", (dir / "loop").toString] }
    check "PATH stops at a fatal lookup error"
        (sameError (← run s!"{dir}/loop/remote-only" first.toString)
          (← run "remote-only" s!"{dir}/loop:{first}"))
    let tooLong := String.ofList (List.replicate 4096 'x')
    check "PATH skips a component exceeding its scratch buffer"
        (resultIs (← run "remote-only" s!"{tooLong}:{first}") "remote")
    check "an empty program is missing rather than a PATH directory"
        (sameError (← run s!"{dir}/missing" first.toString) (← run "" first.toString))
    let script := first / "plain"
    IO.FS.writeFile script "printf 'path:%s:%s\\n' \"$1\" \"$LINGERTEST\"\n"
    chmod script.toString 0o755
    check "PATH shell fallback preserves arguments and environment"
        (resultIs
          (←
            ptyResult dir.toString "plain" #["two words"]
                (some (← Os.Checks.envWith #[s!"PATH={first}", "LINGERTEST=child"])))
          "path:two words:child")
    let strict ←
      ptyResult s!"{dir}/gone" "/bin/sh" #["-c", "pwd"]
          (some (← Os.Checks.envWith #[s!"HOME={first}"]))
    check "a vanished cwd fails the start, whatever HOME is"
        (match strict with
        | .error why => why.startsWith "spawn_pty: chdir:"
        | .ok _ => false)

/-- Run in a disposable process: closing stdio must not clobber the spawn report. -/
def closedStdioProbe (kind logPath : String) : IO UInt32 := do
  for fd in #[0, 1, 2] do
    Os.Shell.close fd
  let passed : Bool ←
    if kind == "pty-error" then
      do
        pure (resultFailed (← ptyResult "" "/linger-test-no-such-program"))
    else if kind == "pty-ok" then
      do
        pure (resultIs (← ptyResult "" "/bin/sh" #["-c", "echo closed-pty"]) "closed-pty")
    else if kind == "detached-error" then
      throws (spawnDetached 0o600 "/linger-test-no-such-program" #[] "")
    else
      orFalse do
          discard
              (spawnDetached 0o600 "/bin/sh" #["-c", "echo closed-out; echo closed-err >&2"]
                logPath)
          return true
  let mut closed := true
  for fd in #[0, 1, 2] do
    closed := (← throws (setNonblock fd)) && closed
  return if passed && closed then 0 else 1

def testClosedStdio : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let app := (← IO.appPath).toString
    let logPath := (dir / "detached.log").toString
    for kind in #["pty-error", "pty-ok", "detached-error", "detached-ok"] do
      let child ←
        IO.Process.output { cmd := app, args := #["--closed-stdio", kind, logPath], setsid := true }
      let mut passed := child.exitCode == 0
      if kind == "detached-ok" then
        let deadline := (← monotonicMs) + hangMs
        let mut logged := false
        while !logged && (← monotonicMs) < deadline do
          logged ←
            orFalse do
                let text ← IO.FS.readFile logPath
                return text == "closed-out\nclosed-err\n"
          unless logged do
            IO.sleep 20
        passed := passed && logged
      check s!"spawn with closed stdio: {kind}" passed

/-- Preserve detached exec's PATH and text-script semantics when sharing the
preallocated exec machinery with PTY spawning. -/
def testDetachedPath : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let bin := dir / "bin"
    IO.FS.createDir bin
    let prog := bin / "detached-plain"
    IO.FS.writeFile prog "printf '<%s><%s><%s>\\n' \"$1\" \"$2\" \"$LINGERTEST\"\n"
    chmod prog.toString 0o755
    IO.FS.writeFile (dir / "detached-plain") "#!/bin/sh\necho wrong-cwd\n"
    chmod (dir / "detached-plain").toString 0o755
    let logPath := (dir / "detached.log").toString
    let child ←
      IO.Process.output
          { cmd := (← IO.appPath).toString, args := #["--detached-path-child", logPath],
            cwd := some dir, env := #[("PATH", some bin.toString), ("LINGERTEST", some "child")] }
    let deadline := (← monotonicMs) + hangMs
    let mut logged := false
    while !logged && (← monotonicMs) < deadline do
      logged ←
        orFalse do
            return (← IO.FS.readFile logPath) == "<two words><><child>\n"
      unless logged do
        IO.sleep 20
    check "detached PATH shell fallback preserves arguments, environment and output"
        (child.exitCode == 0 && logged)

/-- The probe of `testDetachedState`: start `/bin/sleep 30` detached, its output on `logPath`, and
print this process's pid and the program's. -/
def detachedStateProbe (logPath : String) : IO UInt32 := do
  let pid ← spawnDetached 0o600 "/bin/sleep" #["30"] logPath
  IO.println s!"{← getpid} {pid}"
  return 0

/-- The hexadecimal mask after `key:` on a line of a `/proc` status, `none` when no line has one. -/
def statusMask (status key : String) : Option Nat :=
  (status.splitOn "\n").findSome? fun line =>
    (line.dropPrefix? s!"{key}:").bind fun rest =>
      let digits := rest.toString.trimAscii.toString
      if digits.isEmpty then none
      else
        digits.foldl
          (fun acc c =>
            acc.bind fun n =>
              if '0' ≤ c && c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
              else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10)) else none)
          (some 0)

/-- What a detached start leaves its program, as Linux's `/proc` shows it once the program is
`/bin/sleep`: it is in the session and the group of the shell that started it, leading neither,
and that shell has ended, so the program is the child of none of its starter, its shell or this
process; it ignores SIGHUP, SIGINT and SIGQUIT and no other signal below 32, and above them none
but glibc's own two, 32 and 33, which every program Lean's runtime starts begins ignoring, and it
blocks none, whatever its starter, which ignores SIGPIPE as Lean's runtime does, ignores or blocks;
and it reads `/dev/null`,
where its starter reads `/dev/zero`, writes the log, has its starter's umask, `0027`, which no log's
mode leaves, and of what its starter held open across exec, descriptors 5 and 12 on `/dev/null`,
which bash opens, holds 12 alone, once its loader has closed what it reads. Each check reads the
program it reached, so none passes on a probe that started nothing. -/
def testDetachedState : IO Unit := do
  unless ← procfs do
    return
  IO.FS.withTempDir fun dir => do
      let logPath := (dir / "state.log").toString
      -- its input inherited: Lean's spawn leaves the probe the descriptor it opens `/dev/null` on
      -- for an input `.null`, open across exec
      let probe ←
        IO.Process.spawn
            { cmd := "/bin/bash",
              args :=
                #["-c",
                  "umask 0027; exec </dev/zero 5</dev/null 12</dev/null; " ++
                    "exec \"$0\" --detached-state \"$1\"",
                  (← IO.appPath).toString, logPath],
              env := #[("BASH_ENV", none)], stdout := .piped }
      let printed ← probe.stdout.readToEnd
      let probeRc ← probe.wait
      let (starter, pid) :=
        match (printed.trimAscii.toString.splitOn " ").map String.toNat? with
        | [some starter, some pid] => (starter, pid)
        | _ => (0, 0)
      let deadline := (← monotonicMs) + hangMs
      let mut slept := false
      while 0 < pid && !slept && (← monotonicMs) < deadline do
        slept := (← cmdlineOf pid.toUInt32).head? == some "/bin/sleep"
        unless slept do
          IO.sleep 20
      let read (path : String) : IO String := do
        if slept then
          try
            IO.FS.readFile path
          catch _ =>
            pure ""
        else
          pure ""
      -- the fields after the program's name, which ends at the last `)`: its state, parent, group
      -- and session
      let fields :=
        (((← read s!"/proc/{pid}/stat").splitOn ")").getLast!.splitOn " ").filter (!·.isEmpty)
      let field (i : Nat) := (fields[i]?.bind String.toNat?).getD 0
      let (parent, group, session) := (field 1, field 2, field 3)
      let shellGone := slept && 0 < group && !(← System.FilePath.pathExists s!"/proc/{group}")
      check
          "a detached program leads neither the session nor the group it is in, whose shell has \
        ended, and is no child of its starter, its shell or this process"
          (slept && probeRc == 0 && group == session && group != pid && shellGone &&
            ![starter, group, (← getpid).toNat].contains parent)
      let status ← read s!"/proc/{pid}/status"
      let own ← IO.FS.readFile "/proc/self/status"
      let blocked := statusMask status "SigBlk"
      let ignored := statusMask status "SigIgn"
      check
          "a detached program ignores SIGHUP, SIGINT and SIGQUIT and no other signal below 32, and \
        none above but glibc's own 32 and 33, and blocks no signal, whatever its starter ignores or \
        blocks"
          (slept && ignored.map (· &&& 0x7FFFFFFF) == some 0x7 && ignored.any (· >>> 33 == 0) &&
            blocked == some 0 &&
            (statusMask own "SigIgn").any (· != 0x7))
      let log := (← IO.FS.realPath logPath).toString
      -- a program just exec'd still holds what its loader reads, a library or a locale's file on
      -- descriptor 3, so its descriptors are read until they are those it keeps, the program has
      -- gone or the deadline has passed, and a failure tells the last ones read
      let mut fds := []
      let mut targets := []
      let mut held := false
      let mut gone := !slept
      while !gone && !held && (← monotonicMs) < deadline do
        let names ←
          try
            pure (some ((← System.FilePath.readDir s!"/proc/{pid}/fd").map (·.fileName)))
          catch _ =>
            pure none
        match names with
        | none =>
          gone := true
        | some names =>
          fds := ((names.filterMap String.toNat?).qsort (· < ·)).toList
          targets ←
            fds.mapM fun fd => do
                return (← readLink s!"/proc/{pid}/fd/{fd}").getD ""
          held := fds == [0, 1, 2, 12] && targets == ["/dev/null", log, log, "/dev/null"]
          unless held do
            IO.sleep 20
      let umask :=
        (status.splitOn "\n").findSome? fun line =>
          (line.dropPrefix? "Umask:").map (·.toString.trimAscii.toString)
      unless held && umask == some "0027" do
        IO.eprintln s!"detached program's descriptors: {fds} on {targets}, its log {log}; {umask}"
      check
          "a detached program reads /dev/null, writes its log, has its starter's umask, and of its \
        starter's descriptors holds none from 3 to 9 and each from 10 up"
          (held && umask == some "0027")
      -- no child of this process, so it takes its signal through a pin, once judged the program
      -- this check started: the sleep it runs, writing the log of this check's own directory
      if slept then
        let started : IO Bool := do
          return (← cmdlineOf pid.toUInt32).head? == some "/bin/sleep" &&
              (← readLink s!"/proc/{pid}/fd/1") == some log
        discard <| withPin pid.toUInt32 started (·.signal 9)

/-- The probe of `testDetachedOption`, run where `-x/y` is an executable file: `0` once
`spawnDetached` refused to start it. -/
def detachedOptionProbe (logPath : String) : IO UInt32 := do
  return if (← throws (spawnDetached 0o600 "-x/y" #[] logPath)) then 0 else 1

/-- A program whose name begins with `-` is refused, even one that is an executable file: the
shell that starts a program reads such a word as an option of its `exec`, and runs nothing. -/
def testDetachedOption : IO Unit :=
  IO.FS.withTempDir fun dir => do
    IO.FS.createDir (dir / "-x")
    IO.FS.writeFile (dir / "-x" / "y") "#!/bin/sh\nexit 0\n"
    chmod (dir / "-x" / "y").toString 0o755
    let probe ←
      IO.Process.output
          { cmd := (← IO.appPath).toString,
            args := #["--detached-option", (dir / "option.log").toString], cwd := some dir }
    check
        "spawnDetached refuses a program whose name begins with '-', which a shell reads as an \
        option"
        (probe.exitCode == 0)

/-- The probe of `testDetachedLocale`, run with a locale no host has: `0` once `spawnDetached`
returned the pid of `/bin/echo started`, its output on `logPath`. -/
def detachedLocaleProbe (logPath : String) : IO UInt32 := do
  return if (← throws (spawnDetached 0o600 "/bin/echo" #["started"] logPath)) then 1 else 0

/-- A start whose shell warns on its errors and writes a pid has started its program: bash warns
that it cannot change to a locale `LC_ALL` names that the host lacks, as one a remote login
carries over. -/
def testDetachedLocale : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let logPath := (dir / "locale.log").toString
    let probe ←
      IO.Process.output
          { cmd := (← IO.appPath).toString, args := #["--detached-locale", logPath],
            env := #[("LC_ALL", some "xx_YY.UTF-8")] }
    let deadline := (← monotonicMs) + hangMs
    let mut logged := false
    while probe.exitCode == 0 && !logged && (← monotonicMs) < deadline do
      logged ←
        orFalse do
            return (← IO.FS.readFile logPath) == "started\n"
      unless logged do
        IO.sleep 20
    check "a detached start whose shell warns of a locale it lacks starts its program"
        (probe.exitCode == 0 && logged)

/-- Whether descriptor 3 is open, as poll(2) tells, which reports one that is not as `POLLNVAL` and
opens nothing. -/
def thirdOpen : IO Bool := return ((← poll #[3] #[POLLIN] 0)[0]! &&& POLLNVAL) == 0

/-- The probe of `testDetachedHanded`, as the program `spawnDetached` starts, whose words say
whether it was handed anything: what `awaitHanded` gives of descriptor 3, wait by wait, each wait
at most `ms`, written to `out`. Handed something: `closed` or `open`, as descriptor 3 is once the
waits are done, then `some` and the bytes read up to the end, `none` and the bytes read before a
wait that passed with nothing read, or `threw`. Handed nothing, where Linux's `/proc` shows
descriptor 3 closed or on the runtime's epoll, which a read refuses at once: `kept` when a wait gave
no bytes and left descriptor 3 as it was, else `moved`, and `unsure` for anything else there. -/
def handedProbe (out : String) (ms : Nat) (handed : Bool) : IO UInt32 := do
  let result ←
    if handed then
      let taken ←
        try
          let mut held := ByteArray.empty
          let mut ended := false
          repeat
            match ← awaitHanded ms with
            | none =>
              break
            | some chunk =>
              if chunk.isEmpty then
                ended := true
                break
              held := held ++ chunk
          pure ((if ended then "some " else "none ").toUTF8 ++ held)
        catch _ =>
          pure "threw".toUTF8
      pure ((if ← thirdOpen then "open " else "closed ").toUTF8 ++ taken)
    else
      let before ← readLink "/proc/self/fd/3"
      if before.isNone || before == some "anon_inode:[eventpoll]" then
        let gave ← (awaitHanded ms).toBaseIO
        let kept := (← readLink "/proc/self/fd/3") == before
        let empty :=
          match gave with
          | .ok (some _) => false
          | _ => true
        pure (if empty && kept then "kept" else "moved").toUTF8
      else
        pure s!"unsure {before}".toUTF8
  IO.FS.writeBinFile s!"{out}.part" result
  IO.FS.rename s!"{out}.part" out
  return 0

/-- What a detached start hands its program on descriptor 3, as `awaitHanded` reads it there: of
200 KiB that hold every byte, NUL and those UTF-8 never uses among them, more than a pipe holds at
once, exactly those bytes, up to their end, with descriptor 3 then still open, for `awaitHanded`
closes nothing; of a writer that holds its end open once it has written, as a command stopped
mid-handoff leaves it, the bytes it wrote and then a wait that passes with nothing read; and, where
Linux's `/proc` shows it, of a start that hands nothing, no bytes, with descriptor 3 left as it
was. -/
def testDetachedHanded : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let payload := ByteArray.mk ((List.range (200 * 1024)).map (·.toUInt8)).toArray
    let runs : List (String × Option ByteArray × Nat) :=
      [("handed", some payload, hangMs)] ++ if ← procfs then [("nothing", none, 100)] else []
    for (name, handed, ms) in runs do
      discard <|
          spawnDetached 0o600 (← IO.appPath).toString
            #["--handed-probe", (dir / name).toString, toString ms, toString handed.isSome] ""
            handed
    -- a writer that holds its end open: the probe's descriptor 3 is this process's pipe, which it
    -- writes once and closes only once the probe has answered
    let child ←
      IO.Process.spawn
          { cmd := "/bin/sh",
            args :=
              #["-c", "exec 3<&0 </dev/null; exec \"$0\" --handed-probe \"$1\" 200 true",
                (← IO.appPath).toString, (dir / "held").toString],
            stdin := .piped, stdout := .null, stderr := .null }
    let (writer, child) ← child.takeStdin
    writer.write "part".toUTF8
    writer.flush
    let read (name : String) : IO ByteArray := do
      let path := dir / name
      let deadline := (← monotonicMs) + hangMs
      while !(← path.pathExists) && (← monotonicMs) < deadline do
        IO.sleep 20
      try
        IO.FS.readBinFile path
      catch _ =>
        pure ByteArray.empty
    check
        "spawnDetached hands its program exactly the bytes it is given on descriptor 3, which \
        awaitHanded reads to their end and leaves open"
        ((← read "handed").data == ("open some ".toUTF8 ++ payload).data)
    let held ← read "held"
    -- the writer's last use: its end closes once the probe has answered
    writer.flush
    discard <| child.wait
    check "awaitHanded gives what a writer that holds its end open wrote, then a wait that passes"
        (held.data == "open none part".toUTF8.data)
    if ← procfs then
      let nothing ← read "nothing"
      unless nothing.data == "kept".toUTF8.data do
        IO.eprintln s!"awaitHanded of nothing handed: {String.fromUTF8? nothing}"
      check "awaitHanded gives no bytes where nothing was handed, and leaves descriptor 3 as it was"
          (nothing.data == "kept".toUTF8.data)

/-- POSIX strings cannot contain NUL: truncating one can name a different
resource or execute different arguments. Each fixture has a valid prefix so a
missing guard succeeds instead of accidentally passing on an unrelated error. -/
def testCStringInputs : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let nul := String.singleton (Char.ofNat 0)
    let suffix := nul ++ "suffix"
    for (kind, cwd, prog, args, env) in
      #[("cwd", dir.toString ++ suffix, "/bin/sh", #["-c", "exit 0"], none),
        ("program", "", "/bin/sh" ++ suffix, #["-c", "exit 0"], none),
        ("argument", "", "/bin/sh", #["-c", "exit 0" ++ suffix], none),
        ("environment", "", "/bin/sh", #["-c", "exit 0"], some #[("A=ok" ++ suffix).toUTF8])] do
      check s!"spawnPty rejects NUL in {kind}" (resultFailed (← ptyResult cwd prog args env))
    check "an entry with nothing before its = and one with no = survive exec as they are"
        (resultIs (← ptyResult "" "/usr/bin/env" #[] (some #["=value".toUTF8, "BARE".toUTF8]))
          "=value\r\nBARE")
    check "empty arguments, empty env values and UTF-8 survive exec"
        (resultIs
          (←
            ptyResult "" "/bin/sh"
                #["-c", "printf '<%s><%s><%s>\\n' \"$1\" \"$2\" \"$EMPTY\"", "fixture", "", "héλ"]
                (some (← Os.Checks.envWith #["EMPTY="])))
          "<><héλ><>")
    let socket := (dir / "socket").toString
    check "unixListen rejects a NUL path"
        (←
          throws do
              let fd ← unixListen (socket ++ suffix)
              Os.Shell.close fd)
    -- The broken listen above creates its valid prefix; give the connect fixture
    -- its own live socket so it cannot pass merely because a socket is absent.
    let socket2 := (dir / "connect").toString
    let lfd ← unixListen socket2
    try
      check "unixConnect rejects a NUL path"
          (←
            throws do
                if let .ok fd← unixConnect (socket2 ++ suffix) then
                  Os.Shell.close fd)
    finally
      Os.Shell.close lfd
    check "flock rejects a NUL path"
        (←
          throws do
              let fd ← flock 0o600 ((dir / "lock").toString ++ suffix)
              if fd ≥ 0 then
                Os.Shell.close fd.toUInt64.toUInt32)
    let lockPath := (dir / "protocol.lock").toString
    let first ← flock 0o600 lockPath
    if first ≥ 0 then
      let held := first.toUInt64.toUInt32
      try
        check "namesHeld rejects a NUL path" (← throws (namesHeld held (lockPath ++ suffix)))
        let named ← namesHeld held lockPath
        unlinkHeld held lockPath
        let second ← flock 0o600 lockPath
        let fresh := second.toUInt64.toUInt32
        check
            "a lock file its holder deleted is locked afresh at its path, which names the new one alone"
            (named && second ≥ 0 && !(← namesHeld held lockPath) && (← namesHeld fresh lockPath) &&
              (← flock 0o600 lockPath) < 0)
        if second ≥ 0 then
          unlinkHeld fresh lockPath
          Os.Shell.close fresh
      finally
        Os.Shell.close held
    else
      check "a fresh lock file is granted" false
    let probed := (dir / "probed.lock").toString
    check "lockHeld rejects a NUL path" (← throws (lockHeld (probed ++ suffix)))
    check "lockHeld finds no lock at a path that names nothing, and creates nothing there"
        (!(← lockHeld probed) && !(← System.FilePath.pathExists probed))
    let taken ← flock 0o600 probed
    if taken ≥ 0 then
      let fd := taken.toUInt64.toUInt32
      let heldThen ← lockHeld probed
      Os.Shell.close fd
      let freed ← lockHeld probed
      let shared ← IO.FS.Handle.mk probed .read
      let sharedTaken ← shared.tryLock (exclusive := false)
      let beside ← lockHeld probed
      let excluded ← flock 0o600 probed
      if excluded ≥ 0 then
        Os.Shell.close excluded.toUInt64.toUInt32
      shared.unlock
      let again ← flock 0o600 probed
      check
          "lockHeld finds flock's lock held and a free one free, a shared one beside its own, and leaves flock to take the lock"
          (heldThen && !freed && sharedTaken && !beside && excluded < 0 && again ≥ 0)
      if again ≥ 0 then
        unlinkHeld again.toUInt64.toUInt32 probed
        Os.Shell.close again.toUInt64.toUInt32
    else
      check "a fresh lock file is granted" false
    let file := (dir / "mode").toString
    IO.FS.writeFile file ""
    check "linkNew and renameNew reject a NUL path"
        ((← throws (linkNew file ((dir / "linked").toString ++ suffix))) &&
          (← throws (renameNew (file ++ suffix) (dir / "renamed").toString)))
    check "chmod rejects a NUL path" (← throws (chmod (file ++ suffix) 0o600))
    check "writeFile, makeDir, makeDirs and openDir reject a NUL path"
        ((← throws (writeFile 0o600 (file ++ suffix) ByteArray.empty)) &&
          (← throws (makeDir 0o700 ((dir / "made").toString ++ suffix))) &&
          (← throws (makeDirs 0o700 ((dir / "made").toString ++ suffix))) &&
          (← throws (openDir ((dir / "made").toString ++ suffix) false)))
    check "fsyncPath rejects a NUL path" (← throws (fsyncPath (file ++ suffix)))
    check "setTimes rejects a NUL path" (← throws (setTimes (file ++ suffix) none))
    for (kind, prog, args, logPath) in
      #[("program", "/bin/sh" ++ suffix, #["-c", "exit 0"], ""),
        ("argument", "/bin/sh", #["-c", "exit 0" ++ suffix], ""),
        ("log path", "/bin/sh", #["-c", "exit 0"], (dir / "log").toString ++ suffix)] do
      check s!"spawnDetached rejects NUL in {kind}"
          (← throws (spawnDetached 0o600 prog args logPath))

/-- `fsyncPath` flushes a file and a directory, opens each as what it is asked to flush and
refuses a FIFO at once; and `replaceFile` leaves the new bytes at the path, whole, and no
temporary sibling. -/
def testDurable : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let file := (dir / "file").toString
    IO.FS.writeFile file "kept"
    check "fsyncPath flushes a file and a directory"
        ((← orFalse (fsyncPath file)) && (← orFalse (fsyncPath dir.toString (directory := true))))
    check "fsyncPath refuses a path that does not exist"
        (← throws (fsyncPath (dir / "missing").toString))
    check "fsyncPath refuses a file to flush as a directory"
        (← throws (fsyncPath file (directory := true)))
    let target := (dir / "target").toString
    let replaced ←
      orFalse do
          replaceFile 0o600 target "first".toUTF8
          replaceFile 0o600 target "second".toUTF8
          return (← IO.FS.readBinFile target).toList == "second".toUTF8.toList &&
              !(← System.FilePath.pathExists (target ++ ".tmp"))
    check "replaceFile leaves the new bytes whole and no temporary sibling" replaced
    -- a FIFO's open would wait for a writer: the flush must refuse it at once instead
    let fifo := (dir / "fifo").toString
    let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
    let flushing ← IO.asTask (fsyncPath fifo) Task.Priority.dedicated
    let deadline := (← monotonicMs) + hangMs
    while !(← IO.hasFinished flushing) && (← nap deadline 10) do
      pure ()
    let refused ←
      if ← IO.hasFinished flushing then
        pure ((← IO.wait flushing) matches .error _)
      else
        -- a writer releases the open that waits, so that the run ends either way
        IO.FS.withFile fifo .write fun _ => pure ()
        let _ ← IO.wait flushing
        pure false
    check "fsyncPath refuses a FIFO without waiting for a writer" (made.exitCode == 0 && refused)

/-- `linkNew` and `renameNew` place a name only where none is: onto a name that names a file both
answer `false` and leave both names as they were; onto a free one a link leaves both names naming
the file, and a rename only the new one. -/
def testPlace : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let at_ (name : String) := (dir / name).toString
    let read (name : String) : IO (Option String) := do
      if ← (dir / name).pathExists then
        return some (← IO.FS.readFile (dir / name))
      return none
    IO.FS.writeFile (dir / "a") "a"
    IO.FS.writeFile (dir / "b") "b"
    let linked ← linkNew (at_ "a") (at_ "b")
    let renamed ← renameNew (at_ "a") (at_ "b")
    check "linkNew and renameNew onto a name that names a file replace nothing"
        (!linked && !renamed && (← read "a") == some "a" && (← read "b") == some "b")
    check "linkNew onto a free name leaves both names naming the file"
        ((← linkNew (at_ "a") (at_ "c")) && (← read "a") == some "a" && (← read "c") == some "a")
    check "renameNew onto a free name moves the name"
        ((← renameNew (at_ "c") (at_ "d")) && (← read "c") == none && (← read "d") == some "a")

/-- `setTimes` sets an entry's access and modification times to a given second, or to now, and a
link's own times rather than those of what it names; on a name that names nothing it answers
`false` and throws nothing. -/
def testTimes : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let file := (dir / "file").toString
    let link := (dir / "link").toString
    let timesOf (path : String) : IO (Int × Int) := do
      let info ← System.FilePath.symlinkMetadata path
      return (info.accessed.sec, info.modified.sec)
    IO.FS.writeFile file ""
    let given : Int := 1000000000
    let set ← orFalse (setTimes file (some given.toNat))
    check "setTimes sets a file's times to a given second"
        (set && (← timesOf file) == (given, given))
    let before : Int := (← realtimeS).toNat
    let now ← orFalse (setTimes file none)
    let (accessed, modified) ← timesOf file
    check "setTimes with none sets a file's times to now"
        (now && accessed ≥ before - 1 && modified ≥ before - 1)
    let made ← IO.Process.output { cmd := "ln", args := #["-s", file, link] }
    let linked ← orFalse (setTimes link (some given.toNat))
    check "setTimes sets a link's own times and not those of what it names"
        (made.exitCode == 0 && linked && (← timesOf link) == (given, given) &&
          (← timesOf file) == (accessed, modified))
    check "setTimes on a name that names nothing answers false"
        ((← (setTimes (dir / "missing").toString none).toBaseIO) matches .ok false)

/-- `openDir` says what is at a path and holds a directory it opens: a directory's owner and mode
come from the descriptor, this user's and the mode it was given; a link at the path's last name is
found as a link, and opened through only when asked, to what it leads to; nothing, a link to
nothing and a file are told apart, none opened; and `fchmod` through a directory's descriptor
gives the mode to the directory it holds, though its path names another by then. -/
def testOpenDir : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let at_ (name : String) := (dir / name).toString
    let link (target name : String) : IO Unit := do
      let made ← IO.Process.output { cmd := "ln", args := #["-s", at_ target, at_ name] }
      unless made.exitCode == 0 do
        throw (IO.userError s!"ln -s {target} {name}: {made.stderr}")
    let uid ← getuid
    let shown (seen : DirFound) : IO String := do
      match seen with
      | .directory fd owner mode =>
        close fd
        return s!"directory {owner == uid} {mode}"
      | _ =>
        return reprStr seen
    IO.FS.createDir (dir / "held")
    chmod (at_ "held") 0o751
    check "openDir gives a directory's owner and mode from the descriptor that holds it"
        ((← shown (← openDir (at_ "held") false)) == s!"directory true {0o751}")
    link "held" "link"
    check "openDir finds a link as a link, and opens through it only when asked"
        ((← shown (← openDir (at_ "link") false)) == "Os.Shell.DirFound.link" &&
          (← shown (← openDir (at_ "link") true)) == s!"directory true {0o751}")
    IO.FS.writeFile (dir / "file") "file"
    link "nothing" "dangling"
    link "file" "to file"
    let found ←
      [("nothing", false), ("dangling", false), ("dangling", true), ("file", false), ("file", true),
              ("to file", false), ("to file", true)].mapM
          fun (name, follow) => do
          shown (← openDir (at_ name) follow)
    check "openDir tells nothing, a link to nothing and a file apart, and opens none"
        (found ==
          ["missing", "link", "missing", "other", "other", "link", "other"].map
            ("Os.Shell.DirFound." ++ ·))
    IO.FS.createDir (dir / "moved")
    chmod (at_ "moved") 0o700
    let moved ← openDir (at_ "moved") false
    IO.FS.rename (dir / "moved") (dir / "renamed")
    IO.FS.createDir (dir / "moved")
    chmod (at_ "moved") 0o700
    if let .directory fd _ _ := moved then
      try
        fchmod fd 0o705
      finally
        close fd
    check "fchmod through a directory's descriptor gives the mode to the directory it holds"
        ((← shown (← openDir (at_ "renamed") false)) == s!"directory true {0o705}" &&
          (← shown (← openDir (at_ "moved") false)) == s!"directory true {0o700}")

/-- The probe of `testModes`, run under a umask that takes every permission away: make in `dir`,
with each of the writers, a file or a directory with a mode no default gives, and write over the
file and give the directory its parent left there. `0` once each did, and a fresh file was
refused where one is. -/
def modesProbe (dir : String) : IO UInt32 := do
  try
    makeDirs 0o750 s!"{dir}/made/deep"
    makeDirs 0o750 s!"{dir}/kept"
    writeFile 0o640 s!"{dir}/kept.file" "written over".toUTF8
    writeFile 0o640 s!"{dir}/made/written" "written".toUTF8
    writeFile 0o640 s!"{dir}/made/fresh" "fresh".toUTF8 (fresh := true)
    replaceFile 0o640 s!"{dir}/made/replaced" "replaced".toUTF8
    let created ← createFile 0o640 s!"{dir}/made/created" "created".toUTF8
    let fd ← flock 0o640 s!"{dir}/made/locked"
    if fd ≥ 0 then
      Os.Shell.close fd.toUInt64.toUInt32
    discard <| spawnDetached 0o640 "/bin/sh" #["-c", "exit 0"] s!"{dir}/made/logged"
    let refused ← throws (writeFile 0o600 s!"{dir}/made/fresh" "again".toUTF8 (fresh := true))
    return if created && fd ≥ 0 && refused then 0 else 1
  catch err =>
    IO.eprintln s!"modes probe: {err}"
    return 1

/-- Each writer gives what it makes exactly the mode it is passed, whatever the umask takes away,
a file it writes over and a directory already at its path included, so no umask narrows a mode
linger sets, as the api suite shows none widens one (`user_alone`): the probe runs with the umask
0777, under which a file or a directory made with no mode set after it would have none. -/
def testModes : IO Unit :=
  IO.FS.withTempDir fun dir => do
    IO.FS.createDir (dir / "kept")
    chmod (dir / "kept").toString 0o755
    IO.FS.writeFile (dir / "kept.file") "kept"
    chmod (dir / "kept.file").toString 0o604
    let probe ←
      IO.Process.output
          { cmd := "/bin/sh",
            args :=
              #["-c", "umask 777; exec \"$0\" --modes \"$1\"", (← IO.appPath).toString,
                dir.toString] }
    let made := ["made", "kept", "kept.file"].map fun (name : String) => (dir / name).toString
    let find (test : Array String) :=
      IO.Process.output { cmd := "find", args := made.toArray ++ test ++ #["-print"] }
    let all ← find #[]
    let other ←
      find
          #["(", "(", "-type", "d", "!", "-perm", "750", ")", "-o", "(", "-type", "f", "!", "-perm",
            "640", ")", ")"]
    let names :=
      ["made", "made/deep", "made/written", "made/fresh", "made/replaced", "made/created",
        "made/locked", "made/logged", "kept", "kept.file"]
    let listed := ((all.stdout.splitOn "\n").filter (!·.isEmpty)).toArray.qsort (· < ·)
    unless other.stdout.isEmpty do
      IO.eprint s!"other modes:\n{other.stdout}"
    check "each writer gives what it makes exactly the mode it is passed, whatever the umask"
        (probe.exitCode == 0 && all.exitCode == 0 && other.exitCode == 0 &&
          listed ==
            (names.map fun (name : String) => (dir / name).toString).toArray.qsort (· < ·) &&
          other.stdout.isEmpty)

/-- `writeFile` writes through the one descriptor it opens: a FIFO's reader, which reads until
the writer closes, gets every byte, and the write returns once it has them, as a checkpoint's
save that a disk held up finishes once the disk takes it. A write that opened the path again
after it closed would leave the reader nothing and wait for another. -/
def testWriteOnce : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let fifo := (dir / "fifo").toString
    let out := (dir / "out").toString
    let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo] }
    let reader ←
      IO.Process.spawn
          { cmd := "/bin/sh", args := #["-c", "exec cat \"$1\" > \"$2\"", "sh", fifo, out],
            stdin := .null, stdout := .null, stderr := .null }
    let write ← IO.asTask (writeFile 0o600 fifo "whole".toUTF8) Task.Priority.dedicated
    let deadline := (← monotonicMs) + hangMs
    while !(← IO.hasFinished write) && (← monotonicMs) < deadline do
      IO.sleep 20
    let finished ← IO.hasFinished write
    unless finished do
      -- a second reader lets a write that waits on its path again go
      let late ←
        IO.Process.spawn
            { cmd := "/bin/sh", args := #["-c", "exec cat \"$1\" > /dev/null", "sh", fifo],
              stdin := .null, stdout := .null, stderr := .null }
      discard <| late.wait
    let wrote := (← IO.wait write) matches .ok ()
    discard <| reader.wait
    let got ← IO.FS.readFile out
    check "writeFile gives a FIFO's one reader every byte, through the descriptor it opens"
        (made.exitCode == 0 && finished && wrote && got == "whole")

/-- What Lean's runtime answers where a binding did, and what a binding answers: `getuid` is the
real user id, as `id -ru` prints it, and, where `/proc` holds a process's environment, `environ`
is each entry of this process's environment, byte for byte, in its order, as a program it starts
with no environment of its own reads its own there: this process's own record is the environment
its exec gave it, which `Verify.Harness.onAllowlist` then changed. -/
def testRuntimeAnswers : IO Unit := do
  let printed ← IO.Process.output { cmd := "id", args := #["-ru"] }
  check "getuid is the real user id, as id -ru prints it"
      (printed.exitCode == 0 && printed.stdout.trimAscii.toString.toNat? == some (← getuid).toNat)
  let listing : System.FilePath := "/proc/self/environ"
  if ← listing.pathExists then
    let ours := (← environ).toList.map (·.data.toList)
    let child ← IO.Process.spawn { cmd := "cat", args := #[listing.toString], stdout := .piped }
    let given ← child.stdout.readBinToEnd
    let code ← child.wait
    let parts := given.data.toList.splitOn 0
    let entries := if parts.getLast? == some [] then parts.dropLast else parts
    check "environ is each entry of the environment, byte for byte, in its order"
        (code == 0 && entries == ours)

/-- The public UInt32 dimensions must fit the kernel's unsigned-short fields
without wrapping. Zero retains POSIX's unspecified-size meaning. -/
def testWinsizeBounds : IO Unit := do
  for (label, cols, rows) in #[("columns", 65536, 24), ("rows", 80, 65536)] do
    check s!"spawnPty rejects overflowing {label}"
        (resultFailed (← ptyResult "" "/bin/sh" #["-c", "exit 0"] none cols rows))
  let (pid, master) ← spawnPty 80 24 "" "/bin/cat" #[]
  try
    for (label, cols, rows) in #[("columns", 65536, 24), ("rows", 80, 65536)] do
      winsizeSet master 80 24
      let refused ← throws (winsizeSet master cols rows)
      check s!"winsizeSet rejects overflowing {label} without changing the tty"
          (refused && (← winsizeGet master) == (80, 24))
    let preserved ←
      orFalse do
          winsizeSet master 0 0
          let zero ← winsizeGet master
          winsizeSet master 65535 65535
          let largest ← winsizeGet master
          return zero == (0, 0) && largest == (65535, 65535)
    check "winsizeSet preserves zero and the largest representable size" preserved
  finally
    discard <| Os.Shell.signalChild pid 9
    Os.Shell.close master
    let _ ← reap pid

/-- `getcwdOf` feeds an export's directory, and where there is `/proc` it is `dirOf`, which feeds
the checkpoint's `cwd`, which a resume hands to `chdir`, so a path it cannot report in full has to
come back empty rather than cut: a truncated path names a different directory, or none. The child
walks past `PATH_MAX` relatively with physical `cd`: a shell's logical `cd` may rebuild an absolute
path and reject it before the child reaches the length under test. -/
def testDeepCwd : IO Unit := do
  let seg := String.ofList (List.replicate 49 'd')
  let dir ← IO.FS.createTempDir
  let (walked, usable) ←
    try
      let deep :=
        s!"for i in $(seq 90); do mkdir -p {seg} && cd -P {seg} || exit 1; done; echo deep; cat"
      let (pid, master) ← spawnPty 80 24 dir.toString "sh" #["-c", deep]
      -- the walk's end is its word: the `cat` after it never ends, so no end of file comes
      let out ← drainUntil master "deep" ((← monotonicMs) + hangMs)
      let walked := (String.fromUTF8! out).contains "deep"
      let cwd ← getcwdOf pid
      -- Judged BEFORE the tree is removed. Evaluated after, `isDir` fails for *any*
      -- non-empty answer — a correctly reported full path included — so the check
      -- silently degraded to "the answer was empty" and could not distinguish a good
      -- non-empty path from a truncated one. That matters on macOS, where lsof reads a path
      -- that libproc cuts at 1023 bytes, which `getcwdOf` refuses by its length.
      let usable ← orFalse (if cwd == "" then pure true else System.FilePath.isDir cwd)
      discard <| Os.Shell.signalChild pid 9
      Os.Shell.close master
      let _ ← reap pid
      pure (walked, usable)
    finally
      -- `removeDirAll` builds full paths, which this tree is too deep for; `rm -r`
      -- walks it with directory-relative openat.
      discard <| IO.Process.output { cmd := "rm", args := #["-r", dir.toString] }
  check "child walked past PATH_MAX" walked
  check "getcwdOf reports a usable directory or nothing" usable

/-- Run `act` on the id of `prog`, started with `args` on pipes this process keeps, in its group
(`trySpawnPiped`), its input ended at once and its output and errors closed once `act` has returned:
a program this process reaps itself (`reap`), which one Lean's runtime starts is not, since the
runtime reaps it in the background and, on Linux, takes SIGCHLD from a signal pipe's handler while
it runs. Throws when the program cannot start. -/
def withPiped {α : Type} (prog : String) (args : Array String) (act : UInt32 → IO α) : IO α := do
  match ← trySpawnPiped prog args false with
  | .error failure =>
    throw (IO.userError s!"could not start {prog}: {failure.why}")
  | .ok child =>
    close child.input
    try
      act child.pid
    finally
      close child.output
      close child.errors

/-- The signal pipe carries each signal it catches as one byte: 0 for a child's end, and a stop
signal's own number, which then ends nothing: 1 for SIGHUP, 2 for SIGINT, 3 for SIGQUIT and 15 for
SIGTERM. It installs this process's handlers for good, so it runs last. -/
def testSignalPipe : IO Unit := do
  let (fd, _) ← signalPipe
  discard <| (withPiped "true" #[] reap).toBaseIO
  for sig in [1, 2, 3, 15] do
    kill (← getpid) sig
  let carried : List UInt8 := [0, 1, 2, 3, 15]
  let deadline := (← monotonicMs) + hangMs
  let mut heard : List UInt8 := []
  while !(carried.all heard.contains) && (← monotonicMs) < deadline do
    let revs ← poll #[fd] #[POLLIN] 200
    if revs[0]! &&& POLLIN != 0 then
      if let some bytes← read fd 65536 then
        heard := heard ++ bytes.toList
  check "the signal pipe carries a child's end as 0 and SIGTERM as 15, which ends nothing"
      (heard.contains 0 && heard.count 15 == 1 && heard.all carried.contains)
  check "the signal pipe carries SIGHUP as 1, which ends nothing" (heard.count 1 == 1)
  check "the signal pipe carries SIGINT as 2, which ends nothing" (heard.count 2 == 1)
  check "the signal pipe carries SIGQUIT as 3, which ends nothing" (heard.count 3 == 1)

/-- The first image of a probe of the signal pipe's failures: this program again, run with `args`,
as an upgrade's image is, by `execImage`, which blocks the stop signals for the exec. -/
def execProbe (args : List String) : IO UInt32 := do
  execImage (← IO.appPath).toString args.toArray #[]
  return 1

/-- What a probe wrote to `out`, once it wrote anything, or nothing at the hang bound. -/
def probeSaid (out : String) : IO String := do
  let deadline := (← monotonicMs) + hangMs
  let mut said := ""
  while said.isEmpty && (← monotonicMs) < deadline do
    said := (← (IO.FS.readFile out).toBaseIO).toOption.getD ""
    if said.isEmpty then
      IO.sleep 20
  return said

/-- The image `execProbe` became for `testAdoptHolds`: take over a signal pipe whose ends are not
open, as an image whose handed pipe was closed does, write to `out` whether that failed, and, once
`sent` names the file the check writes after its SIGTERM, make a pipe of its own, as such an image
does next, and write to `out` the bytes that pipe carries within the hang bound. -/
def adoptFailedProbe (out sent : String) : IO UInt32 := do
  let failed ← throws (adoptSignalPipe 1000 1001)
  IO.FS.writeFile out (if failed then "failed" else "adopted")
  let deadline := (← monotonicMs) + hangMs
  while !(← System.FilePath.pathExists sent) do
    unless ← nap deadline 20 do
      break
  let (fd, _) ← signalPipe
  let mut heard : List UInt8 := []
  while heard.isEmpty && (← monotonicMs) < deadline do
    let revs ← poll #[fd] #[POLLIN] 200
    if revs[0]! &&& POLLIN != 0 then
      if let some bytes← read fd 65536 then
        heard := heard ++ bytes.toList
  IO.FS.writeFile out s!"heard {heard}"
  return 0

/-- A failed adoption of a signal pipe leaves the stop signals the exec before it blocked as they
were, so a SIGTERM that comes before the image makes a pipe of its own waits for that pipe's
handlers, which carry it as 15, and the image, which then ends as it chooses, exits 0. -/
def testAdoptHolds : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let out := (dir / "adopted").toString
    let sent := (dir / "sent").toString
    let args := #["--exec-probe", "--adopt-failed", out, sent]
    withPiped (← IO.appPath).toString args fun probe => do
        let said ← probeSaid out
        discard <| Os.Shell.signalChild probe 15
        IO.FS.writeFile sent ""
        let status ← reap probe
        if status == -1 then
          discard <| Os.Shell.signalChild probe 9
          discard <| reap probe
        let heard := (← (IO.FS.readFile out).toBaseIO).toOption.getD ""
        check "a failed adoption of a signal pipe holds a SIGTERM for the image's own pipe to carry"
            (said == "failed" && status == 0 && heard == "heard [15]")

/-- Whether making a signal pipe fails once this process has opened every descriptor its limit
lets it, up to 4096: each one it opened closes as it returns. -/
def pipeFailsFull : IO Bool := do
  let mut held : Array IO.FS.Handle := #[]
  let mut full := false
  while !full && held.size < 4096 do
    try
      held := held.push (← IO.FS.Handle.mk "/dev/null" .read)
    catch _ =>
      full := true
  let failed ← throws signalPipe
  return full && failed && !held.isEmpty

/-- The image `execProbe` became for `testPipeFails`, under the limit of descriptors its shell
set: write to `out` whether making a signal pipe failed with every descriptor open, and wait out
the hang bound, which a stop signal the failure left blocked does not cut short. -/
def pipeFailedProbe (out : String) : IO UInt32 := do
  let failed ← pipeFailsFull
  IO.FS.writeFile out (if failed then "failed" else "made")
  let deadline := (← monotonicMs) + hangMs
  while ← nap deadline 100 do
    pure ()
  return 0

/-- A signal pipe that cannot be made, here because every descriptor the process may open is open,
unblocks the stop signals the exec before it blocked, so a SIGTERM then ends the image at once, as
it ends any process that installed no handler for it: 128 + 15. -/
def testPipeFails : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let out := (dir / "made").toString
    let script := "ulimit -n 64 && exec \"$0\" --exec-probe --pipe-failed \"$1\""
    withPiped "/bin/sh" #["-c", script, (← IO.appPath).toString, out] fun probe => do
        let said ← probeSaid out
        discard <| Os.Shell.signalChild probe 15
        let status ← reap probe
        if status == -1 then
          discard <| Os.Shell.signalChild probe 9
          discard <| reap probe
        check
            "a signal pipe that cannot be made unblocks the stop signals, so a SIGTERM ends the image"
            (said == "failed" && status == 143)

/-- The signals this process ignores, as Linux's `/proc` shows them, or nothing without it. -/
def ignoredNow : IO (Option Nat) := do
  if ← procfs then
    return statusMask (← IO.FS.readFile "/proc/self/status") "SigIgn"
  return none

/-- What a reap of a child gave, as one word. -/
def reapedWord : Reaped → String
  | .running => "running"
  | .unreapable => "unreapable"
  | .exited code => s!"exited:{code}"
  | .signaled signal => s!"signaled:{signal}"

/-- The image `execProbe` became for `testPipeFailsIgnored`, from a shell that ignored SIGHUP,
SIGINT, SIGQUIT and SIGCHLD and set a limit of descriptors: write to `out` whether making a signal
pipe failed with every descriptor open, the signals this process ignored before and after, as
`/proc` shows them, `-` where it does not, and what a reap of a program it then starts, which exits
7, gives, and wait out the hang bound. -/
def pipeFailedIgnoredProbe (out : String) : IO UInt32 := do
  let before ← ignoredNow
  let failed ← pipeFailsFull
  let after ← ignoredNow
  let reaped ← reapEnding "exit 7"
  let shown (mask : Option Nat) := (mask.map toString).getD "-"
  IO.FS.writeFile out
      s!"{if failed then "failed" else "made"} {shown before} {shown after} {reapedWord reaped}"
  let deadline := (← monotonicMs) + hangMs
  while ← nap deadline 100 do
    pure ()
  return 0

/-- A signal pipe that cannot be made gives the five signals it carries their default actions,
which a process may have set aside, as a job a shell starts with `&` ignores SIGINT and SIGQUIT,
`ignoreSighup` ignores SIGHUP and a process may inherit SIGCHLD ignored: here the shell that starts
the probe ignores those four, as its image then does, so a program the image starts leaves its exit
status, 7, for a reap to read, which an ignored SIGCHLD reaps unread, a SIGHUP ends the image at
once, 128 + 1, and, where `/proc` shows it, the image ignored the four before the failure and none
of the five after. -/
def testPipeFailsIgnored : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let out := (dir / "made").toString
    let script :=
      "trap '' HUP INT QUIT CHLD && ulimit -n 64 && " ++
        "exec \"$0\" --exec-probe --pipe-failed-ignored \"$1\""
    let (said, status) ←
      withPiped "/bin/sh" #["-c", script, (← IO.appPath).toString, out] fun probe => do
          let said ← probeSaid out
          discard <| Os.Shell.signalChild probe 1
          let status ← reap probe
          if status == -1 then
            discard <| Os.Shell.signalChild probe 9
            discard <| reap probe
          return (said, status)
    let words := said.splitOn " "
    check "a signal pipe that cannot be made leaves a program's status to reap, and SIGHUP ends it"
        (words.head? == some "failed" && words[3]? == some "exited:7" && status == 129)
    if ← procfs then
      let ignored := ((words.drop 1).take 2).map String.toNat?
      check "a signal pipe that cannot be made leaves none of its signals ignored, of four ignored"
          (match ignored with
          | [some before, some after] => before &&& 0x10007 == 0x10007 && after &&& 0x14007 == 0
          | _ => false)

/-- An exec that fails returns: the process carries on as it was, and a descriptor it was asked to
keep, which it unmarked for the exec, closes on exec again, so a program the process starts next
does not inherit it. -/
def testExecFails : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let held ← flock 0o600 (dir / "kept.lock").toString
      let fd := held.toUInt64.toUInt32
      try
        let failed ← throws (execImage (dir / "missing").toString #["probe"] #[fd])
        check "an exec that fails throws, and the process carries on" (failed && held ≥ 0)
        let probe ←
          IO.Process.output
              { cmd := "/bin/sh",
                args := #["-c", s!"if [ -e /dev/fd/{fd} ]; then echo open; else echo closed; fi"] }
        check "an exec that fails marks the descriptors it kept close-on-exec again"
            (probe.stdout.trimAscii.toString == "closed")
      finally
        close fd

/-- The descriptors from 3 to 64 that a program started with `keep` kept (`spawnKeeping`) holds, as
it finds them in `/dev/fd` and writes them to `out`, once it ended with status 0. -/
def heldBy (out : String) (keep : Array UInt32) : IO (List String) := do
  let script :=
    "held=; n=3; while [ \"$n\" -le 64 ]; do if [ -e \"/dev/fd/$n\" ]; then held=\"$held $n\"; fi; \
    n=$((n + 1)); done; printf '%s' \"$held\" > \"$1\""
  let (pid, report) ← spawnKeeping "/bin/sh" #["-c", script, "sh", out] keep
  close report
  unless (← reap pid) == 0 do
    return ["failed"]
  return ((← IO.FS.readFile out).splitOn " ").filter (!·.isEmpty)

/-- A program started with descriptors kept, as a session's holder starts its worker, holds each at
its number, and nothing else this process opened: each closes on exec again once it started, so that
no program started later holds it, and so does each kept for a program that cannot start, which the
start does not wait to hear: that child ends with 127, and its pipe then says why. -/
def testSpawnKeeping : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let out := (dir / "held").toString
      let (kept, peer) ← Os.Shell.socketPair
      try
        let before ← heldBy out #[]
        let held ← heldBy out #[kept]
        check "a program started with a descriptor kept holds it at its number, and no other"
            (held.filter (!before.contains ·) == [toString kept] && before.all held.contains)
        check "a descriptor kept for a program closes on exec again once it started"
            ((← heldBy out #[]) == before)
        let (pid, report) ← spawnKeeping (dir / "gone").toString #[] #[kept]
        let (ended, why) ←
          try
            let ended ← reap pid
            pure (ended, ← spawnReport report)
          finally
            close report
        check "a start waits for no exec: a program that is gone is a child that ends and says why"
            (ended == 127 && why.any (·.startsWith "execve: "))
        check "what was kept for a program that is gone closes on exec again"
            ((← heldBy out #[]) == before)
      finally
        close kept
        close peer

/-- A sleep lasts at least as long as asked (`Os.Wait.Lasts`), and a wait naps only until
its deadline and then gives up: with the deadline ahead each nap sleeps and none goes past it,
and a nap asked for once the deadline has passed reports so without sleeping. Each result goes
to `check`. -/
def testWaits : IO Unit := do
  let mut lasted := true
  for ms in [1, 7, 20] do
    let before ← monotonicMs
    IO.sleep ms.toUInt32
    lasted := lasted && before + ms ≤ (← monotonicMs)
  check "a sleep lasts at least as long as asked" lasted
  let start ← monotonicMs
  let deadline := start + 50
  let mut naps := 0
  repeat
    unless ← nap deadline 7 do
      break
    naps := naps + 1
  let ended ← monotonicMs
  -- a nap with its deadline ahead sleeps, which the loop above, whose deadline load can bring
  -- before its first nap, need not show
  let ahead ← monotonicMs
  let napped ← nap (ahead + hangMs) 7
  let slept := ahead + 7 ≤ (← monotonicMs)
  check "a wait naps until its deadline, at most once a millisecond, and then gives up"
      (napped && slept && deadline ≤ ended && naps ≤ 50)
  -- a nap that slept its step here would last `hangMs`, and a call that does not sleep lasts far
  -- less than half of it under any load
  let before ← monotonicMs
  let gaveUp := !(← nap start hangMs)
  check "a wait whose deadline has passed gives up without sleeping"
      (gaveUp && (← monotonicMs) < before + hangMs / 2)

/-- Every check, on the environment the shim's smoke tests run on, the allowlist and scratch
settings of `Verify.Harness.onAllowlist`; the exit code counts the failures. -/
def allChecks : IO UInt32 := do
  testTool
  testPtyEcho
  testPtyEnvAndInput
  testUnixSocket
  testShutWrite
  testListenThen
  testBusyListener
  testFullWrite
  testFullWriteAll
  testWinsize
  testTermRaw
  testTermBackground
  testTermIgnored
  testTermOrphaned
  testPtyPeer
  testTtyOpenAgain
  testForeground
  testWords
  testUnreadableDir
  testProcessSelectors
  testReapEnding
  testPeekKeepsChild
  testSignalChild
  testPin
  testZeroLengthRead
  testSpawnFailures
  testTalk
  testPtyPath
  testClosedStdio
  testDetachedPath
  testDetachedState
  testDetachedOption
  testDetachedLocale
  testDetachedHanded
  testCStringInputs
  testWinsizeBounds
  testDeepCwd
  testDurable
  testPlace
  testTimes
  testOpenDir
  testModes
  testWriteOnce
  testRuntimeAnswers
  testWaits
  testExecFails
  testSpawnKeeping
  testAdoptHolds
  testPipeFails
  testPipeFailsIgnored
  testSignalPipe
  let n ← failed.get
  IO.println (if n == 0 then "ALL PASS" else s!"{n} FAILURES")
  return n.toUInt32

/-- Run the probe the arguments name, as a check starts this executable again, on the environment
that check gives it, else every check (`allChecks`). -/
public def main (args : List String) : IO UInt32 := do
  if let ["--closed-stdio", kind, logPath] := args then
    return ← closedStdioProbe kind logPath
  if let ["--modes", dir] := args then
    return ← modesProbe dir
  if let ["--detached-state", logPath] := args then
    return ← detachedStateProbe logPath
  if let ["--detached-option", logPath] := args then
    return ← detachedOptionProbe logPath
  if let ["--detached-locale", logPath] := args then
    return ← detachedLocaleProbe logPath
  if let ["--term-raw"] := args then
    return ← termRawProbe
  if let ["--term-set"] := args then
    return ← termSetProbe
  if let ["--term-orphan", trigger] := args then
    return ← termOrphanProbe trigger
  if let ["--tty-again", out] := args then
    return ← ttyAgainProbe out
  if let ["--tty-no-ctty"] := args then
    return ← ttyNoCttyProbe
  if let ["--handed-probe", out, ms, handed] := args then
    return ← handedProbe out (ms.toNat?.getD 0) (handed == "true")
  if let "--exec-probe" :: rest := args then
    return ← execProbe rest
  if let ["--adopt-failed", out, sent] := args then
    return ← adoptFailedProbe out sent
  if let ["--pipe-failed", out] := args then
    return ← pipeFailedProbe out
  if let ["--pipe-failed-ignored", out] := args then
    return ← pipeFailedIgnoredProbe out
  if let ["--detached-path-child", logPath] := args then
    return if (← throws (spawnDetached 0o600 "detached-plain" #["two words", ""] logPath)) then 1
      else 0
  Verify.Harness.onAllowlist allChecks
