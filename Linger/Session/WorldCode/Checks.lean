module

public import Linger.Session.WorldSpec
import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode
import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Machine -- shake: keep
import Linger.Session.WorldCode.Daemon.Loop
import Os.WorldCode
import Os.WorldCode.Checks.Guard
import Os.WorldCode.Command
import Os.WorldSpec
import Terminal.CoreCode.Replay
meta import SoftwareChallenge.Attributes -- shake: keep

namespace Linger.Session.Checks

open Os.Shell
open Os.Checks (await awaitSome settle)

def within (deadline : Nat) (done : IO Bool) : IO Bool := do
  repeat
    if ← done then
      return true
    unless ← nap deadline 10 do
      return ← done
  return false

def occurs (needle hay : List UInt8) : Bool :=
  (List.range (hay.length + 1)).any fun i => (hay.drop i).take needle.length == needle

def shows (fd : UInt32) (text : String) (what : String) : IO Bool := do
  let wanted := text.toUTF8.toList
  let deadline := (← monotonicMs) + Os.Checks.hangMs
  let mut seen : List UInt8 := []
  repeat
    if occurs wanted seen then
      return true
    let late := (← monotonicMs) ≥ deadline
    let revs ← poll #[fd] #[POLLIN] (if late then 0 else 50)
    if revs.getD 0 0 &&& (POLLIN ||| POLLHUP) != 0 then
      match ← read fd 4096 with
      | some bytes =>
        seen := seen ++ bytes.toList
      | none =>
        return occurs wanted seen
    if late && !occurs wanted seen then
      throw (Os.Checks.hung what)
  return false

def stop (pid master : UInt32) (reaped : Bool := false) : IO Unit := do
  try
    unless reaped do
      discard <| Os.Shell.signalChild pid 9
      discard <|
          settle s!"the program {pid}, killed, to be reaped" do
            return (← reapNohang pid) != .running
  finally
    close master

def refute {α : Type} (why : String) : IO α := throw (IO.userError why)

@[tests Record.Kept]
public def checkRecordKept : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let path := (dir / "name.record").toString
      for size in [0, 1, 4095, 4096, 65537, 1048576] do
        let bytes := (List.range size).map fun i => (i * 7 + size).toUInt8
        replaceFile Linger.Os.Env.fileMode path (ByteArray.mk bytes.toArray)
        let read := (← IO.FS.readBinFile path).toList
        unless read == bytes do
          refute s!"a record of {size} bytes read back as {read.length} bytes"
      let version (v : Nat) := ByteArray.mk (List.replicate (4096 + 97 * v) v.toUInt8).toArray
      replaceFile Linger.Os.Env.fileMode path (version 0)
      let saved ← IO.mkRef false
      let reader ←
        IO.asTask do
            let mut torn : Option Nat := none
            repeat
              let read := (← IO.FS.readBinFile path).toList
              let whole :=
                match read.head? with
                | some v => read.length == 4096 + 97 * v.toNat && read.all (· == v)
                | none => false
              if !whole then
                torn := some read.length
              if (← saved.get) || torn.isSome || (← IO.checkCanceled) then
                break
            return torn
      for v in List.range 64 do
        replaceFile Linger.Os.Env.fileMode path (version (v + 1))
      saved.set true
      let stopped ←
        (await "the reader of a record being saved to stop once the saves had ended"
              (IO.hasFinished reader)).toBaseIO
      if let .error note := stopped then
        IO.cancel reader
        throw note
      match ← IO.wait reader with
      | .ok none =>
        pure ()
      | .ok (some length) =>
        refute
            s!"a reader read {length} bytes of a record being saved: part of one, or a mix of two"
      | .error err =>
        refute s!"a reader could not read a record being saved: {err}"

@[tests Disk.Durable]
public def checkDiskDurable : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let path := (dir / "name.ckpt").toString
      for (old, new) in [(none, 0), (some 1, 70000), (some 70000, 3)] do
        if let some size := old then
          replaceFile Linger.Os.Env.fileMode path (ByteArray.mk (List.replicate size 1).toArray)
        let bytes := (List.range new).map fun i => (i * 13 + 5).toUInt8
        replaceFile Linger.Os.Env.fileMode path (ByteArray.mk bytes.toArray)
        let read := (← IO.FS.readBinFile path).toList
        unless read == bytes do
          refute s!"a replaced file of {new} bytes read back as {read.length} bytes"
        if ← System.FilePath.pathExists (path ++ ".tmp") then
          refute "a replaced file left its temporary sibling behind"
        unless ← fsyncPath path do
          refute "a replaced file did not flush"

def cleanAge : Nat := 10

def absolute (path : System.FilePath) : IO System.FilePath := do
  if path.isAbsolute then
    return path
  return (← IO.currentDir) / path

def lineSafe (path : System.FilePath) : Option String :=
  let safe (c : Char) := c.isAlphanum || c == '/' || c == '.' || c == '_' || c == '-'
  if path.toString.all safe then some path.toString else none

def cleanOnce (cleaner : String) : IO (Except String (Option Nat)) :=
  IO.FS.withTempDir fun dir =>
    IO.FS.withTempDir fun confDir => do
      let dir ← absolute dir
      let some named := lineSafe dir
        | return .error s!"the check's directory {dir} has a byte a tmpfiles.d line reads otherwise"
      let conf := ((← absolute confDir) / "clean.conf").toString
      let aged := (dir / "aged").toString
      let kept := (dir / "kept").toString
      let dayAgo := (← realtimeS).toNat - 86400
      let ago : Int := dayAgo
      for path in [aged, kept] do
        IO.FS.writeFile path ""
        unless ← setTimes path (some dayAgo.toInt64) do
          refute s!"{path} was gone before its times were set a day back"
        let info ← System.FilePath.metadata path
        unless info.accessed.sec == ago && info.modified.sec == ago do
          refute
              s!"{path}'s times, set to {dayAgo} s, read back as {info.accessed.sec} and \
              {info.modified.sec} s"
      let seeded := ((← dir.readDir).map (·.fileName)).qsort (· < ·)
      unless seeded == #["aged", "kept"] do
        refute s!"the check's directory holds {seeded}, not the two files it seeded"
      let agedAt := (← monotonicMs) + (cleanAge + 1) * 1000
      repeat
        unless ← nap agedAt 1000 do
          break
      unless ← setTimes kept none do
        refute s!"{kept} was gone before its times were refreshed"
      let fresh ← monotonicMs
      IO.FS.writeFile conf s!"d {named} - - - {cleanAge}s\n"
      let ran ←
        Os.Checks.run "systemd-tmpfiles to clean the check's directory"
            { cmd := cleaner, args := #["--clean", conf] }
      let gap := (← monotonicMs) - fresh
      let said := (String.fromUTF8? ran.stderr).getD ""
      let agedLeft ← System.FilePath.pathExists aged
      if ran.exitCode != 0 then
        if agedLeft then
          return .error s!"systemd-tmpfiles exited with {ran.exitCode} and removed nothing: {said}"
        refute
            s!"systemd-tmpfiles removed {aged} but exited with {ran.exitCode}, {gap} ms after \
            the refresh: {said}"
      if agedLeft then
        refute
            s!"systemd-tmpfiles kept {aged}, whose times were a day old, {gap} ms after the \
            refresh: the run never reached its removal"
      if ← System.FilePath.pathExists kept then
        return .ok none
      if gap + 1000 < cleanAge * 1000 then
        refute
            s!"systemd-tmpfiles removed {kept} {gap} ms after its times were refreshed, before \
            the age of {cleanAge} s"
      return .ok (some gap)

@[tests Cleaner.Ages]
public def checkCleanerAges : IO Unit := do
  let found ←
    ["/usr/bin/systemd-tmpfiles", "/bin/systemd-tmpfiles"].findM? fun (path : String) =>
        System.FilePath.pathExists path
  let some cleaner := found
    | IO.println "SKIP Cleaner.Ages: no systemd-tmpfiles on this host"
  let mut gaps : Array Nat := #[]
  for _ in List.range 3 do
    match ← cleanOnce cleaner with
    | .error why =>
      IO.println s!"SKIP Cleaner.Ages: {why}"
      return
    | .ok none =>
      return
    | .ok (some gap) =>
      IO.eprintln
          s!"systemd-tmpfiles ended {gap} ms after the refresh, once the refreshed file \
          had aged too; running it again"
      gaps := gaps.push gap
  refute s!"systemd-tmpfiles ended too late after the refresh in each of three runs ({gaps} ms)"

@[tests Pty.Delivers]
public def checkPtyDelivers : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let file := (dir / "raw.input").toString
      let (pid, master) ←
        spawnPty 80 24 "" "/bin/sh"
            #["-c", "stty raw -echo; printf ready; exec cat > \"$1\"", "sh", file]
      try
        unless ← shows master "ready" "the program to say it set raw mode" do
          refute "the program's terminal ended before it set raw mode"
        let every := (List.range 256).map UInt8.ofNat
        let payload := every ++ every.reverse
        writeAll master (ByteArray.mk payload.toArray)
        let readBack : IO (List UInt8) := do
          return (((← (IO.FS.readBinFile file).toBaseIO).toOption).map (·.toList)).getD []
        let got ←
          awaitSome
              (fun (got : List UInt8) =>
                s!"the {payload.length} bytes written to a program in raw mode to reach its \
                file, of which {got.length} did")
              readBack fun got => if got.length ≥ payload.length then some got else none
        unless got == payload do
          let differs :=
            ((got.zip payload).findIdx? fun (a, b) => a != b).getD (min got.length payload.length)
          refute
              s!"a program in raw mode read {got.length} of {payload.length} bytes, the same up \
          to byte {differs}"
      finally
        stop pid master

def startedSees (dir out script : String) (words : Array String) (env : Array ByteArray)
    (reset : SpawnReset := {}) : IO (List String) := do
  let (pid, master) ← spawnPty 80 24 dir "/bin/sh" (#["-c", script] ++ words) reset (some env)
  try
    await "the started program to say what it sees" (System.FilePath.pathExists out)
    return (← IO.FS.readFile out).splitOn "\x00"
  finally
    stop pid master

@[tests Spawn.Runs]
public def checkSpawnRuns : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let out := (dir / "started").toString
      let words := #["w0", "two words", "$HOME `id` * ;", "ü ✓", ""]
      let script :=
        "printf '%s\\000' \"$(pwd -P)\" \"$0\" \"$@\" \"$LINGER_CHECK\" \"${HOME-unset}\" \"$PATH\" > \
        \"$LINGER_CHECK_OUT.part\" && mv \"$LINGER_CHECK_OUT.part\" \"$LINGER_CHECK_OUT\""
      let path := (← IO.getEnv "PATH").getD ""
      let env := #["LINGER_CHECK=last", s!"LINGER_CHECK_OUT={out}", s!"PATH={path}"]
      let seen ← startedSees dir.toString out script words (env.map String.toUTF8)
      let wanted := [(← IO.FS.realPath dir).toString] ++ words.toList ++ ["last", "unset", path, ""]
      unless seen == wanted do
        refute s!"a started program saw {seen}, not {wanted}"

def textOf (path : String) : IO String := do
  return ((← (IO.FS.readFile path).toBaseIO).toOption).getD ""

def reports (master : UInt32) (words : List String) (whose : String) :
    IO (UInt32 × List String × String) :=
  awaitSome
    (fun last =>
      s!"{whose} terminal to report a foreground running {words} (the last report: \
      {reprStr last})")
    (foreground master) fun report => report.filter (·.2.1 == words)

@[tests Pty.Foreground]
public def checkPtyForeground : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let out := (dir / "seen").toString
      IO.FS.createDir (dir / "moved")
      IO.FS.createDir (dir / "job")
      let script := "cd moved && pwd -P > \"$1.part\" && mv \"$1.part\" \"$1\" && exec sleep 60"
      let words := #["-c", script, "two words", out, "ü ✓"]
      let (pid, master) ← spawnPty 80 24 dir.toString "/bin/sh" words
      try
        await "the started shell to say where it is" (System.FilePath.pathExists out)
        let seen := ((← IO.FS.readFile out).splitOn "\n").headD ""
        unless ← procfs do
          if let some report← foreground master then
            refute
                s!"a host without /proc reported a started program's foreground: {reprStr report}"
          return
        let (group, argv, cwd) ← reports master ["sleep", "60"] "a started program's"
        unless group == pid && argv == ["sleep", "60"] && cwd == seen do
          refute
              s!"the foreground of a started program, {pid} running sleep 60 in {seen}, was \
          reported as {group} running {argv} in {cwd}"
      finally
        stop pid master
      let (shell, master) ← spawnPty 80 24 dir.toString "/bin/sh" #["-i"]
      try
        writeAll master ("cd job && sleep 61\n".toUTF8)
        let job := (← IO.FS.realPath (dir / "job")).toString
        let (group, argv, cwd) ← reports master ["sleep", "61"] "an interactive shell's"
        unless group != shell && argv == ["sleep", "61"] && cwd == job do
          refute
              s!"the foreground job sleep 61 in {job} of an interactive shell {shell} was \
          reported as {group} running {argv} in {cwd}"
      finally
        stop shell master

def echoes (master : UInt32) (wanted : Bool) : IO Unit :=
  awaitSome
    (fun last =>
      s!"a terminal whose program set its echo {wanted} to report it (the last \
      report: {last})")
    (echoOf master) fun report => if report == some wanted then some () else none

@[tests Pty.Echo]
public def checkPtyEcho : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let off := (dir / "off").toString
      let on := (dir / "on").toString
      let script :=
        "stty -echo && : > \"$1\" && read -r line && stty echo && : > \"$2\" && exec sleep 60"
      let (pid, master) ← spawnPty 80 24 dir.toString "/bin/sh" #["-c", script, "sh", off, on]
      try
        await "the started shell to turn echo off" (System.FilePath.pathExists off)
        echoes master false
        writeAll master ("go\n".toUTF8)
        await "the started shell to turn echo on" (System.FilePath.pathExists on)
        echoes master true
      finally
        stop pid master

def readsEnd (master : UInt32) (deadline : Nat) : IO Bool := do
  repeat
    let late := (← monotonicMs) ≥ deadline
    let revs ← poll #[master] #[POLLIN] (if late then 0 else 50)
    if revs.getD 0 0 &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
      if (← read master 4096).isNone then
        return true
    if late then
      return false
  return false

def awaitEnd (master : UInt32) (what : String) : IO Unit := do
  unless ← readsEnd master ((← monotonicMs) + Os.Checks.hangMs) do
    throw (Os.Checks.hung what)

@[tests Pty.Hangs]
public def checkPtyHangs : IO Unit := do
  let (pid, master) ← spawnPty 80 24 "" "/bin/sh" #["-c", "exit 0"]
  try
    awaitEnd master "the master of a terminal whose program, its one holder, ended to read its end"
  finally
    stop pid master
  let (pid, master) ← spawnPty 80 24 "" "/bin/sh" #["-c", "printf ready; exec sleep 60"]
  let reaped ← IO.mkRef false
  try
    unless ← shows master "ready" "the program that holds its terminal to say it runs" do
      refute "the terminal of the program that holds it ended before the program said it runs"
    if ← readsEnd master ((← monotonicMs) + 300) then
      refute "the master of a terminal its program still holds read its end"
    unless ← signalChild pid 9 do
      refute "the program that held its terminal was reaped before SIGKILL reached it"
    awaitEnd master "the master of a terminal whose program SIGKILL ended to read its end"
    let status ←
      awaitSome (fun _ => "the program that held its terminal, killed, to be reaped")
          (reapNohang pid) fun r => if r != .running then some r else none
    reaped.set true
    unless status == .signaled 9 do
      refute "the program that held its terminal ended other than by the SIGKILL the check sent"
  finally
    stop pid master (← reaped.get)

@[tests Spawn.Clean]
public def checkSpawnClean : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let out := (dir / "clean").toString
      ignoreSighup
      disableThp
      let probe :=
        "if [ -t 0 ] && [ -t 1 ] && [ -t 2 ]; then tty=yes; else tty=no; fi; open=; n=3; \
        while [ \"$n\" -le 64 ]; do if [ -e \"/dev/fd/$n\" ]; then open=\"$open $n\"; fi; \
        n=$((n + 1)); done; /bin/sh -c 'trap \"exit 9\" HUP; kill -s HUP $$; exit 7'; hup=$?; \
        /bin/sh -c 'trap \"exit 9\" INT; kill -s INT $$; exit 7'; int=$?; \
        printf '%s\\000' \"$tty\" \"$open\" \"$hup\" \"$int\" > \"$1.part\" && mv \"$1.part\" \"$1\"; \
        exec sleep 60"
      let (pid, master) ← spawnPty 80 24 dir.toString "/bin/sh" #["-c", probe, "sh", out]
      try
        await "the started program to say what it holds" (System.FilePath.pathExists out)
        match (← IO.FS.readFile out).splitOn "\x00" with
        | [tty, opened, hup, int, ""] =>
          unless tty == "yes" do
            refute "a started program does not have its terminal on descriptors 0, 1 and 2"
          unless opened.isEmpty do
            refute s!"a started program holds descriptors{opened} open"
          unless hup == "9" && int == "9" do
            refute s!"SIGHUP or SIGINT cannot reach a started program ({hup}, {int})"
        | seen =>
          refute s!"a started program said {seen}"
        if ← System.FilePath.pathExists "/proc/self/status" then
          let entry := s!"/proc/{pid}"
          await "the started program to become sleep" do
              return (← textOf s!"{entry}/cmdline").startsWith "sleep"
          let masks :=
            ((← textOf s!"{entry}/status").splitOn "\n").filter fun line =>
              line.startsWith "SigIgn:" || line.startsWith "SigBlk:"
          unless
            masks.length == 2 &&
              masks.all fun line =>
                ((line.splitOn ":").getD 1 "").trimAscii.toString.all (· == '0') do
            refute s!"a started program finds signals ignored or blocked: {masks}"
          if ← System.FilePath.isDir "/sys/kernel/mm/transparent_hugepage" then
            let opted :=
              ((← textOf s!"{entry}/status").splitOn "\n").filter (·.startsWith "THP_enabled:")
            unless opted == ["THP_enabled:\t1"] do
              refute s!"a started program finds its opt-out of transparent huge pages set: {opted}"
          let held : IO (Array String × Array String) := do
            let fds := ((← System.FilePath.readDir s!"{entry}/fd").map (·.fileName)).qsort (· < ·)
            let targets ←
              fds.mapM fun fd => do
                  return ((← (IO.FS.realPath s!"{entry}/fd/{fd}").toBaseIO).toOption.map
                          (·.toString)).getD
                      ""
            return (fds, targets)
          awaitSome
              (fun (fds, targets) =>
                s!"the started program to hold only its terminal on descriptors 0, 1 and 2 (it \
                holds {fds} on {targets})")
              held fun (fds, targets) =>
              if fds.toList == ["0", "1", "2"] && targets.all (some · == targets[0]?) then some ()
              else none
      finally
        stop pid master

@[tests Signal.Ends]
public def checkSignalEnds : IO Unit := do
  let (pid, master) ←
    spawnPty 80 24 "" "/bin/sh" #["-c", "trap '' TERM INT HUP; printf ready; exec sleep 60"]
  let reaped ← IO.mkRef false
  try
    unless ← shows master "ready" "the program to say it started" do
      refute "the program's terminal ended before it started"
    unless ← signalChild pid 9 do
      refute "the program was reaped before SIGKILL reached it"
    let sent ← monotonicMs
    let gone ←
      within (sent + Os.hangMs) do
          match ← reapNohang pid with
          | .running =>
            return false
          | _ =>
            reaped.set true
            return true
    unless gone do
      refute "a process SIGKILL reached still ran the hang bound later"
  finally
    stop pid master (← reaped.get)

@[tests Poll.Sleeps]
public def checkPollSleeps : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let path := (dir / "p.sock").toString
      let listen ← unixListen path
      try
        for timeout in [0, 1, 5, 20, 50] do
          let before ← monotonicMs
          let revs ← poll #[listen] #[POLLIN] (Int32.ofNat timeout)
          let after ← monotonicMs
          unless revs.all (· == 0) do
            refute s!"a socket nobody connects to was ready ({revs})"
          unless before + timeout ≤ after do
            refute s!"a poll of {timeout} ms returned after {after - before} ms with nothing ready"
        let before ← monotonicMs
        let connector ←
          IO.asTask do
              IO.sleep 100
              unixConnect path
        let (woken, waker) ← socketPair
        try
          let revs ←
            Os.Checks.watched "a poll with no timeout to return once a connection came"
                (writeAll waker (ByteArray.mk #[1])) (poll #[listen, woken] #[POLLIN, POLLIN] (-1))
          let after ← monotonicMs
          if let .ok (.ok fd) := ← IO.wait connector then
            close fd
          unless revs.getD 0 0 &&& POLLIN != 0 && before + 100 ≤ after do
            refute s!"a poll with no timeout returned after {after - before} ms ({revs})"
        finally
          close woken
          close waker
      finally
        close listen

public def clockProbe : IO Unit := do
  IO.println (← monotonicMs)

@[tests Clock.Shared]
public def checkClockShared : IO Unit := do
  let self := (← IO.appPath).toString
  let mut last := 0
  for _ in List.range 5 do
    let before ← monotonicMs
    let ran ←
      Os.Checks.run "a process that reads the clock to end"
          { cmd := self, args := #["--clock-probe"] }
    let after ← monotonicMs
    let printed := (String.fromUTF8? ran.stdout).getD ""
    match ((printed.splitOn "\n").head?).bind String.toNat? with
    | none =>
      refute s!"a process that reads the clock printed no reading ({ran.exitCode}): {printed}"
    | some reading =>
      unless before ≤ reading && reading ≤ after && last ≤ reading do
        refute
            s!"a process read {reading} ms of the clock, the check {before} ms before it \
          started and {after} ms once it ended, and the process before it {last} ms"
      last := reading

def hungUp (listen : UInt32) (path : String) : IO Shell.Daemon.Conn := do
  let client ←
    match ← unixConnect path with
    | .ok fd =>
      pure fd
    | .error why =>
      refute s!"could not connect to the check's socket ({reprStr why})"
  let served ← accept listen
  unless served ≥ 0 do
    refute s!"could not accept the check's connection ({served})"
  close client
  return { fd := served.toUInt64.toUInt32 }

@[tests Driver.Responds]
public def checkDriverResponds : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let path := (dir / "d.sock").toString
      let listen ← unixListen path
      let gone : UInt32 := 0xFFFFFF
      try
        let sent ← hungUp listen path
        let replayed ← hungUp listen path
        let closed ← hungUp listen path
        let st : State := Session.impl.boot (Terminal.Vt.Vt.init 80 24) [] []
        let rt : Shell.Daemon.Rt Session.impl :=
          { st, listenFd := listen, ptyFd := gone, chan := gone,
            world :=
              { listenFd := listen.toNat, ptyFd := gone.toNat, childPid := 1, signals := (0, 0),
                locks := [], conns := [], ptyIn := [], login := false, asker := 0 },
            conns := [sent, replayed, closed],
            owned := ← IO.mkRef [sent.fd, replayed.fd, closed.fd],
            saveCkpt := fun _ _ => refute "the check's checkpoint fails",
            dropCkpt := refute "the check's delete fails" }
        let expect (eff : Effect Terminal.Replay.Plan) (rt : Shell.Daemon.Rt Session.impl)
          (fed : List Event → Bool) : IO (Shell.Daemon.Rt Session.impl) := do
          let (rt, events) ← Shell.Daemon.runEffect rt eff
          unless fed events do
            refute s!"an effect was answered with the events {repr events}"
          return rt
        let rt ← expect (.send sent.fd.toNat (.output [65])) rt (·.isEmpty)
        let rt ←
          expect (.replay replayed.fd.toNat (Terminal.Replay.start (Session.impl.screen st))) rt
              (·.isEmpty)
        let rt ←
          expect (.close closed.fd.toNat) rt fun
              | [.closed id] => id == closed.fd.toNat
              | _ => false
        let rt ← expect (.send gone.toNat (.output [66])) rt (·.isEmpty)
        let rt ← expect (.writePty [1, 2, 3]) rt (·.isEmpty)
        let rt ← expect (.writePty [4, 5, 6]) rt (·.isEmpty)
        unless rt.round.input == ⟨#[1, 2, 3, 4, 5, 6]⟩ do
          refute "the round does not hold what the program is given, in order"
        let run := List.replicate Wire.maxPayload (0 : UInt8)
        let mut kept := rt
        for _ in List.range ((Shell.Daemon.ptyInCap - 6) / Wire.maxPayload) do
          kept ← expect (.writePty run) kept (·.isEmpty)
        let rt ← expect (.writePty run) kept (·.isEmpty)
        unless rt.round.input.size == kept.round.input.size do
          refute "the round holds what the program had no room for"
        let rt ← expect (.resizePty 100 30) rt (·.isEmpty)
        let rt ← expect .checkpoint rt (·.isEmpty)
        let rt ← expect .dropCheckpoint rt (·.isEmpty)
        let rt ← expect (.record (.running none)) rt (·.isEmpty)
        let rt ← expect .stopProgram rt (·.isEmpty)
        let rt ← expect .hangUp rt (·.isEmpty)
        let rt ← expect .stopProgram rt (·.isEmpty)
        unless rt.round.asks == [.stop, .hangUp, .stop] do
          refute "the round does not hold what the program is asked, in order"
        let rt ← expect .exit rt (·.isEmpty)
        unless rt.exiting do
          refute "the executor did not keep that an effect asked the daemon to exit"
      finally
        close listen

@[tests Claim.Exclusive]
public def checkClaimExclusive : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let path := (dir / "name.lock").toString
      let first ← flock Linger.Os.Env.fileMode path
      unless first ≥ 0 do
        refute s!"a free lock file's lock was refused ({first})"
      let second ← flock Linger.Os.Env.fileMode path
      if second ≥ 0 then
        close second.toUInt64.toUInt32
        close first.toUInt64.toUInt32
        refute "two opens of one lock file held its lock at once"
      close first.toUInt64.toUInt32
      let third ← flock Linger.Os.Env.fileMode path
      unless third ≥ 0 do
        refute s!"a lock file's lock was refused once its holder let it go ({third})"
      close third.toUInt64.toUInt32

@[tests Os.Place.NoReplace]
public def checkPlaceNoReplace : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let sources := (List.range 8).map fun i => (decide (i < 4), s!"src{i}")
      for (_, source) in sources do
        IO.FS.writeFile (dir / source) source
      let target := (dir / "name").toString
      let tasks ←
        sources.mapM fun (links, source) =>
            IO.asTask
              (if links then Os.Shell.linkNew (dir / source).toString target
              else Os.Shell.renameNew (dir / source).toString target)
              Task.Priority.dedicated
      let mut winners := []
      for ((_, source), task) in sources.zip tasks do
        if ← IO.ofExcept (← IO.wait task) then
          winners := winners ++ [source]
      let [winner] := winners
        | throw (IO.userError s!"of four links and four renames onto one name, {winners} succeeded")
      unless (← IO.FS.readFile target) == winner do
        throw (IO.userError s!"the name holds {← IO.FS.readFile target}, not {winner}'s ID")
      for (links, source) in sources do
        let kept ← (dir / source).pathExists
        unless kept == (links || source != winner) do
          throw (IO.userError s!"placing a name moved or kept {source} wrongly")

@[tests Os.Exec.Keeps]
public def checkExecKeeps : IO Unit := do
  let script :=
    "sleep 30 >/dev/null 2>&1 & child=$!\n" ++ "exec 3>&1 1>/dev/null\n" ++
      "echo \"before $$ $child\" >&3\n" ++
      "exec /bin/sh -c 'echo \"after $$ $(ps -o ppid= -p \"$1\" | tr -d \" \")\" >&3; " ++
      "kill \"$1\"' sh \"$child\"\n"
  let ran ←
    Os.Checks.run "the shell that execs another to end"
        { cmd := "/bin/sh", args := #["-c", script] }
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

@[tests Os.Dgram.Whole]
public def checkDgramWhole : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let path := (dir / "s.notify").toString
      let fd ← dgramBind path
      try
        let sent : List (List UInt8) :=
          ["READY=1".toUTF8.toList, "READY=1\nSTATUS=hi".toUTF8.toList,
            List.replicate Linger.Session.Notify.cap 0x41, "STATUS=done".toUTF8.toList]
        for d in sent do
          unless ← dgramSend path (ByteArray.mk d.toArray) do
            refute s!"a notification of {d.length} bytes was not sent whole"
        let mut read : List (List UInt8) := []
        for _ in sent do
          match ← Os.Shell.read fd (USize.ofNat Linger.Session.Notify.cap) with
          | some bytes =>
            read := read ++ [bytes.toList]
          | none =>
            read := read ++ [[]]
        unless read == sent do
          refute s!"notifications of {sent.map (·.length)} bytes read back as {read.map (·.length)}"
      finally
        close fd

@[tests Os.Signal.Group]
public def checkSignalGroup : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let first := (Linger.Session.process.stop false).signal
      let note (who : String) := s!"trap ': > {dir}/{who}' HUP"
      let member (who : String) :=
        s!"({note who}; : > {dir}/{who}.ready; while :; do sleep 0.05; done) &"
      let script :=
        s!"{member "first"} {member "second"} {note "program"}; " ++
          s!"while [ ! -e {dir}/first.ready ] || [ ! -e {dir}/second.ready ]; do sleep 0.05; done; " ++
          s!"ps -o pgid= -p $! > {dir}/group.part && mv {dir}/group.part {dir}/group; " ++
          "while :; do sleep 0.05; done"
      let (pid, master) ← spawnPty 80 24 "" "/bin/sh" #["-c", script]
      try
        await "the program to start its jobs" (System.FilePath.pathExists (dir / "group"))
        let pgid := (← IO.FS.readFile (dir / "group")).trimAscii.toString
        unless pgid == toString pid do
          refute s!"a job of the program {pid} is in the process group {pgid}"
        unless ← signalGroup pid first do
          refute s!"the program's process group {pid} had no process to signal"
        await "each process of the program's group to note the signal sent to the group" do
            return (← (dir / "program").pathExists) && (← (dir / "first").pathExists) &&
                (← (dir / "second").pathExists)
      finally
        discard <| (signalGroup pid 9).toBaseIO
        stop pid master

def startPiped (prog : String) (args : Array String) (isolated : Bool) : IO Piped := do
  match ← trySpawnPiped prog args isolated with
  | .ok child =>
    close child.input
    return child
  | .error failure =>
    refute s!"could not start {prog}: {failure.why}"

def retirePiped (child : Piped) (what : String) : IO Unit := do
  try
    if (← peekNohang child.pid) == .running then
      discard <| Os.Shell.signalChild child.pid 9
    discard <|
        settle s!"{what} {child.pid}, killed, to be reaped" do
          return (← reapNohang child.pid) != .running
  finally
    close child.output
    close child.errors

def endsAtOnce : Array String := #["-c", "exit 0"]

def heardEnd (r : UInt32) : IO (List UInt8) := do
  let deadline := (← monotonicMs) + Os.Checks.hangMs
  let mut heard : List UInt8 := []
  while !heard.contains 0 && (← monotonicMs) < deadline do
    discard <| poll #[r] #[POLLIN] 100
    heard := heard ++ (← signalRead r).toList
  return heard

public def childrenPiped (dir : System.FilePath) : IO Unit := do
  let (r, _) ← signalPipe
  let ways : List (String × IO (IO Unit)) :=
    [("spawn", do
        let child ← startPiped "/bin/sh" endsAtOnce true
        return retirePiped child "the program started on pipes"),
      ("pty", do
        let (pid, master) ← spawnPty 80 24 "" "/bin/sh" endsAtOnce
        return stop pid master),
      ("talk", do
        match ← Command.talk "/bin/sh" endsAtOnce true with
        | .ok talk =>
          return do
            talk.stop
            discard talk.errors
        | .error failure =>
          refute s!"a talk of /bin/sh did not start: {failure.why}"),
      ("job", do
        let pending ← IO.mkRef (some (← Command.start "/bin/sh" endsAtOnce (Command.text none)))
        return discard (Command.finish pending))]
  let mut said := ""
  for (way, start) in ways do
    let reap ← start
    let heard ← heardEnd r
    reap
    said := said ++ s!"{way} {" ".intercalate (heard.map toString)}\n"
  replaceFile Linger.Os.Env.fileMode (dir / "heard").toString said.toUTF8

@[tests Os.Signal.Piped]
public def checkChildEndsPiped : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let (pid, master) ←
        spawnPty 80 24 "" (← IO.appPath).toString #["--children-piped", dir.toString]
      try
        await "the probe to hear each program it started end" (dir / "heard").pathExists
        let lines := ((← IO.FS.readFile (dir / "heard")).splitOn "\n").filter (· != "")
        for way in ["spawn", "pty", "talk", "job"] do
          match (lines.find? (·.startsWith s!"{way} ")).map (·.splitOn " ") with
          | some [_, "0"] =>
            pure ()
          | heard =>
            refute
                s!"the signal pipe of a process whose program, started as a {way}, ended holds \
                {(heard.map (·.drop 1)).getD []}, not that program's end alone"
      finally
        stop pid master

end Linger.Session.Checks
