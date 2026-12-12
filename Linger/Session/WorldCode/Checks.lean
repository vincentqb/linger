module

public import Linger.Session.WorldSpec
import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode
import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Machine -- shake: keep (the compiler unfolds `impl.State` publicly)
import Linger.Session.WorldCode.Daemon
import Os.WorldCode
import Os.WorldCode.Checks.Guard
import Os.WorldSpec
import Terminal.CoreCode.Replay
meta import SoftwareChallenge.Attributes -- shake: keep

/-! # The checks of the session's world claims

Each world claim the session headlines rest on has a check here, a test marked `@[tests claim]`,
which tests the foreign behaviour the claim constrains on the host it runs on, with its own
programs, terminals, files and sockets. A claim takes that behaviour as a parameter, which no Lean
term computes, so each check observes it by running the real thing. Each says what it covers; the
claims are of every input. A check waits for what it observes under the hang guard alone
(`Os.Checks.hangMs`), which only a hang outlasts. No program module imports this one;
`Verify.Checks` runs its tests. -/

namespace Linger.Session.Checks

open Os.Shell
open Os.Checks (await awaitSome settle)

/-- Whether `done` holds by the time the monotonic clock reaches `deadline`, asked every 10 ms and
once after it: the measure of a bound a claim states, not a wait for an event, which waits under
the hang guard (`Os.Checks.await`). A look the host delays past the deadline that sees `done`
counts, so load on the check can only make it miss what the bound rules out. -/
def within (deadline : Nat) (done : IO Bool) : IO Bool := do
  repeat
    if ← done then
      return true
    unless ← nap deadline 10 do
      return ← done
  return false

/-- Whether `needle` occurs in `hay`. -/
def occurs (needle hay : List UInt8) : Bool :=
  (List.range (hay.length + 1)).any fun i => (hay.drop i).take needle.length == needle

/-- Whether what the terminal `fd` shows comes to hold `text`, read under the hang guard alone
until it does, or until the terminal ends without it, `false`; a read after the guard's deadline
still counts, and once the guard has expired, the check fails with its note for the wait for
`what` (`Os.Checks.hung`). -/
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

/-- Stop the program `pid` that `spawnPty` started, unless it was reaped: kill it, wait under the
hang guard for it to end, reap it, and close its terminal; a guard that expires says so on standard
error rather than hide the check's own verdict (`Os.Checks.settle`). -/
def stop (pid master : UInt32) (reaped : Bool := false) : IO Unit := do
  try
    unless reaped do
      kill pid 9
      discard <|
          settle s!"the program {pid}, killed, to be reaped" do
            return (← reapNohang pid) != .running
  finally
    close master

/-- Fail the check, saying why. -/
def refute {α : Type} (why : String) : IO α := throw (IO.userError why)

/-- A record saved as linger saves one, through `Os.Shell.replaceFile`, reads back whole at every
size, from none to a mebibyte; and a reader that reads while it is saved over and over reads one
saved record whole each time, never part of one or a mix of two. The check waits for the reader to
stop under the hang guard alone. -/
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
      -- version `v` is `4096 + 97 * v` bytes, each `v`: a reader can tell any part or mix from it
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
      -- a reader the hang guard outlasts is told to stop, which it heeds between two reads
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

/-- No check cuts the power. This one checks what a reader finds once both of `replaceFile`'s
flushes have returned and no crash came: over an old file and over none, a fresh descriptor reads
the new file whole, the temporary sibling is gone, and the file flushes again. -/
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

/-- A program whose terminal is in raw mode reads every byte written to its pty, one for one and in
order: the program sets raw mode with `stty raw -echo`, says so, and copies what it reads to a file,
and the check writes every byte value, the control bytes, DEL and bytes that are no UTF-8 among
them, then the same in reverse order. -/
@[tests Pty.Delivers]
public def checkPtyDelivers : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let file := (dir / "raw.input").toString
      let (pid, master) ←
        spawnPty 80 24 "" "/bin/sh"
            #["-c", "stty raw -echo; printf ready; exec cat > \"$1\"", "sh", file] #[]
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

/-- Start `/bin/sh` in a new terminal, in `dir`, running `script` with `words` and the extra
environment `extra`, as a session's program starts, and give the lines it leaves in `out` once
it writes them there, waiting under the hang guard alone. -/
def startedSees (dir out script : String) (words extra : Array String) (reset : SpawnReset := {}) :
    IO (List String) := do
  let (pid, master) ← spawnPty 80 24 dir "/bin/sh" (#["-c", script] ++ words) extra reset
  try
    await "the started program to say what it sees" (System.FilePath.pathExists out)
    return (← IO.FS.readFile out).splitOn "\x00"
  finally
    stop pid master

/-- A started program sees the words, the directory and the environment its start asked for: a shell
started in a new terminal, in a directory of its own, with words a shell would expand, split or
quote, with variables that override what it inherits, the last setting of one winning, and one it
inherits unset, writes what it sees to a file: its directory, its words and each variable. -/
@[tests Spawn.Runs]
public def checkSpawnRuns : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let out := (dir / "started").toString
      let words := #["w0", "two words", "$HOME `id` * ;", "ü ✓", ""]
      let script :=
        "printf '%s\\000' \"$(pwd -P)\" \"$0\" \"$@\" \"$LINGER_CHECK\" \"${HOME-unset}\" \"$PATH\" > \
        \"$LINGER_CHECK_OUT.part\" && mv \"$LINGER_CHECK_OUT.part\" \"$LINGER_CHECK_OUT\""
      let extra :=
        #["LINGER_CHECK=first", s!"LINGER_CHECK_OUT={out}", "LINGER_CHECK=last", s!"HOME={dir}",
          "HOME"]
      let seen ← startedSees dir.toString out script words extra
      let wanted :=
        [(← IO.FS.realPath dir).toString] ++ words.toList ++
          ["last", "unset", (← IO.getEnv "PATH").getD "", ""]
      unless seen == wanted do
        refute s!"a started program saw {seen}, not {wanted}"

/-- The text of the file at `path`, or nothing if it cannot be read. -/
def textOf (path : String) : IO String := do
  return ((← (IO.FS.readFile path).toBaseIO).toOption).getD ""

/-- What `Os.Shell.foreground` reports of the terminal `master` once it reports `words`, the
foreground of `whose` terminal, waiting under the hang guard alone. -/
def reports (master : UInt32) (words : List String) (whose : String) :
    IO (UInt32 × List String × String) :=
  awaitSome
    (fun last =>
      s!"{whose} terminal to report a foreground running {words} (the last report: \
      {reprStr last})")
    (foreground master) fun report => report.filter (·.2.1 == words)

/-- The operating system reports a pty's foreground as its leader sees itself: a shell started in a
new terminal, with words a shell would split or quote, moves to a directory of its own and writes
the directory it sees there, while it is its terminal's foreground, and is reported with its pid,
its words and that directory; then an interactive shell in a new terminal runs a `sleep`, a job of
its own, in another directory it moves to, and the foreground reported is that `sleep`, with its
words and that directory. On a host without `/proc`, as macOS, every report is `none`, which
nothing falsifies the claim with: there the check finds the started program's report `none`, which
no macOS host has run yet. -/
@[tests Pty.Foreground]
public def checkPtyForeground : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let out := (dir / "seen").toString
      IO.FS.createDir (dir / "moved")
      IO.FS.createDir (dir / "job")
      let script := "cd moved && pwd -P > \"$1.part\" && mv \"$1.part\" \"$1\" && exec sleep 60"
      let words := #["-c", script, "two words", out, "ü ✓"]
      let (pid, master) ← spawnPty 80 24 dir.toString "/bin/sh" words #[]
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
      let (shell, master) ← spawnPty 80 24 dir.toString "/bin/sh" #["-i"] #[]
      try
        writeAll master ("cd job && sleep 61\n".toUTF8)
        let job := (← IO.FS.realPath (dir / "job")).toString
        let (group, argv, cwd) ← reports master ["sleep", "61"] "an interactive shell's"
        try
          unless group != shell && argv == ["sleep", "61"] && cwd == job do
            refute
                s!"the foreground job sleep 61 in {job} of an interactive shell {shell} was \
            reported as {group} running {argv} in {cwd}"
        finally
          kill group 9
      finally
        stop shell master

/-- Wait under the hang guard alone until `Os.Shell.echoOf` reports of the terminal `master` the
echo `wanted` its program set. -/
def echoes (master : UInt32) (wanted : Bool) : IO Unit :=
  awaitSome
    (fun last =>
      s!"a terminal whose program set its echo {wanted} to report it (the last \
      report: {last})")
    (echoOf master) fun report => if report == some wanted then some () else none

/-- A pty reports its echo as its program last set it: a shell in a new terminal turns echo off on
its own end, says so in a file, and waits for a line, then turns echo on again and says so; after
each, linger reads the flag through the master, and it is what the shell set. The shell reads its
line with echo off, and the master reads no echo of it. -/
@[tests Pty.Echo]
public def checkPtyEcho : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let off := (dir / "off").toString
      let on := (dir / "on").toString
      let script :=
        "stty -echo && : > \"$1\" && read -r line && stty echo && : > \"$2\" && exec sleep 60"
      let (pid, master) ← spawnPty 80 24 dir.toString "/bin/sh" #["-c", script, "sh", off, on] #[]
      try
        await "the started shell to turn echo off" (System.FilePath.pathExists off)
        echoes master false
        writeAll master ("go\n".toUTF8)
        await "the started shell to turn echo on" (System.FilePath.pathExists on)
        echoes master true
      finally
        stop pid master

/-- A started program holds no more than its start asks for, whatever the process that starts it
holds: that process ignores SIGHUP, as a daemon does, and the program, a shell, finds its terminal
on descriptors 0, 1 and 2, no other descriptor from 3 to 64 open, and SIGHUP and SIGINT able to
reach it; on Linux, once it is `sleep`, which changes none of it, its `/proc` entry shows no signal
ignored or blocked and, once `sleep` has closed what it opens as it starts, only descriptors 0, 1
and 2, all its terminal. The runner holds no descriptor a start could pass on, so the descriptors'
reset goes untested. -/
@[tests Spawn.Clean]
public def checkSpawnClean : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let out := (dir / "clean").toString
      ignoreSighup
      let probe :=
        "if [ -t 0 ] && [ -t 1 ] && [ -t 2 ]; then tty=yes; else tty=no; fi; open=; n=3; \
        while [ \"$n\" -le 64 ]; do if [ -e \"/dev/fd/$n\" ]; then open=\"$open $n\"; fi; \
        n=$((n + 1)); done; /bin/sh -c 'trap \"exit 9\" HUP; kill -s HUP $$; exit 7'; hup=$?; \
        /bin/sh -c 'trap \"exit 9\" INT; kill -s INT $$; exit 7'; int=$?; \
        printf '%s\\000' \"$tty\" \"$open\" \"$hup\" \"$int\" > \"$1.part\" && mv \"$1.part\" \"$1\"; \
        exec sleep 60"
      let (pid, master) ← spawnPty 80 24 dir.toString "/bin/sh" #["-c", probe, "sh", out] #[]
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
          -- What `sleep` opens itself while it starts, its libraries and the locale archive,
          -- closes before it sleeps, and what it inherited stays open: so the check waits for
          -- the descriptors to be its terminal's alone, and a start that passed one on fails.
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

/-- SIGKILL ends a process within the hang bound: a program in a terminal session of its own,
which ignores SIGTERM, SIGINT and SIGHUP and sleeps, has ended the hang bound, `Os.hangMs`, after
SIGKILL reached it. -/
@[tests Signal.Ends]
public def checkSignalEnds : IO Unit := do
  let (pid, master) ←
    spawnPty 80 24 "" "/bin/sh" #["-c", "trap '' TERM INT HUP; printf ready; exec sleep 60"] #[]
  let reaped ← IO.mkRef false
  try
    unless ← shows master "ready" "the program to say it started" do
      refute "the program's terminal ended before it started"
    kill pid 9
    let sent ← monotonicMs
    -- The claim's own bound, not a wait's window: the check fails only when a look the hang
    -- bound or more after SIGKILL finds the process running, and a look the host delays past the
    -- bound that finds it ended counts, so load on the check can only make it miss such a process.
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

/-- poll(2) waits out its timeout: a poll of a listening socket nobody connects to, with timeouts
from 0 to 50 ms, returns with nothing ready no sooner than its timeout; and one with a negative
timeout waits for its event, returning only once a connection arrives 100 ms later, a watchdog
waking it once the hang guard has expired (`Os.Checks.watched`). -/
@[tests Poll.Sleeps]
public def checkPollSleeps : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let path := (dir / "p.sock").toString
      let listen ← unixListen path
      try
        -- The claim's own timeouts, not a wait's windows: a poll fails the check only by returning
        -- before its timeout, or, with none, before the connection the task below makes 100 ms or
        -- more after `before`, and load, which only delays a return, can only make it miss one.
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
        -- The poll with no timeout is the claim's own wait, which a watchdog bounds from outside:
        -- once the hang guard has expired, it wakes the poll through a socket of the check's own.
        let (woken, waker) ← socketPair
        try
          let revs ←
            Os.Checks.watched "a poll with no timeout to return once a connection came"
                (writeAll waker (ByteArray.mk #[1])) (poll #[listen, woken] #[POLLIN, POLLIN] (-1))
          let after ← monotonicMs
          if let .ok fd := ← IO.wait connector then
            if fd ≥ 0 then
              close fd.toUInt64.toUInt32
          unless revs.getD 0 0 &&& POLLIN != 0 && before + 100 ≤ after do
            refute s!"a poll with no timeout returned after {after - before} ms ({revs})"
        finally
          close woken
          close waker
      finally
        close listen

/-- What this process reads of the host's monotonic clock (`Os.Shell.monotonicMs`), in
milliseconds, printed on a line of its own: what the checks' executable does as
`checks --clock-probe` (`Verify.Checks`), a process of its own that the check of `Clock.Shared`
starts. -/
public def clockProbe : IO Unit := do
  IO.println (← monotonicMs)

/-- Every process on the host reads one monotonic clock: the check starts five processes of the
checks' own executable, one after another, each of which reads the clock once, prints what it read
and ends (`clockProbe`), and it reads the clock itself just before it starts each and once each has
ended. Each process's read is no lower than the check's before the process started, no higher than
the check's once it ended, and no lower than the read of the process before it: of two reads, by
the check and a process it started or by two of those, one made after the other is never below
it. It covers Lean programs that read the clock as linger's client and daemon do, each a process
of its own; the claim is of every process on the host. -/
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

/-- A daemon's transport to a client that connected to `listen` at `path` and hung up. -/
def hungUp (listen : UInt32) (path : String) : IO Shell.Daemon.Conn := do
  let client ← unixConnect path
  unless client ≥ 0 do
    refute s!"could not connect to the check's socket ({client})"
  let served ← accept listen
  unless served ≥ 0 do
    refute s!"could not accept the check's connection ({served})"
  close client.toUInt64.toUInt32
  return { fd := served.toUInt64.toUInt32 }

/-- The daemon's effect executor answers every effect, the world it acts on failing: each kind of
effect, run through `Daemon.runEffect` against clients that hung up, a terminal descriptor that is
no terminal, checkpoint hooks that raise and a program in a terminal session of its own, returns its
reply and the events the driver feeds back for it: a client gone, nothing, the drop of a frame of
input the program left no room for, or how the stopped program ended. It covers each kind of effect
once, in one failing world, and a connection's input both with room for it in the queue of the
program's input and with none; the claim is of every state, world and effect. -/
@[tests Driver.Responds]
public def checkDriverResponds : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let path := (dir / "d.sock").toString
      let listen ← unixListen path
      let (pid, master) ← spawnPty 80 24 "" "/bin/sh" #["-c", "exec sleep 60"] #[]
      let reaped ← IO.mkRef false
      try
        let sent ← hungUp listen path
        let replayed ← hungUp listen path
        let closed ← hungUp listen path
        let st : State := Session.impl.boot (Terminal.Vt.Vt.init 80 24) [] []
        let rt : Shell.Daemon.Rt Session.impl :=
          { st, listenFd := listen, ptyFd := 0xFFFFFF, childPid := pid,
            conns := [sent, replayed, closed],
            owned := ← IO.mkRef [sent.fd, replayed.fd, closed.fd],
            saveCkpt := fun _ => refute "the check's checkpoint fails",
            dropCkpt := refute "the check's delete fails" }
        let expect (eff : Effect Terminal.Replay.Plan) (rt : Shell.Daemon.Rt Session.impl)
          (fed : List Event → Bool) : IO (Shell.Daemon.Rt Session.impl) := do
          let (rt, events) ← Shell.Daemon.runEffect rt eff
          unless fed events do
            refute s!"an effect was answered with the events {repr events}"
          return rt
        let gone (c : Shell.Daemon.Conn) (events : List Event) : Bool :=
          match events with
          | [.closed id] => id == c.fd.toNat
          | _ => false
        let rt ← expect (.send sent.fd.toNat (.output [65])) rt (gone sent)
        let rt ←
          expect (.replay replayed.fd.toNat (Terminal.Replay.start (Session.impl.screen st))) rt
              (gone replayed)
        let rt ← expect (.close closed.fd.toNat) rt (gone closed)
        let rt ← expect (.send 0xFFFFFF (.output [66])) rt (·.isEmpty)
        let rt ← expect (.writePty [1, 2, 3]) rt (·.isEmpty)
        let rt ← expect (.typePty 7 [1, 2, 3]) rt (·.isEmpty)
        -- the queue of the program's input holds the six bytes above, which nothing here writes
        -- out: it keeps as many frames of the largest size as fit beside them, as of a paste, and
        -- drops the next whole, which is fed back as the drop of its bytes
        let frame := List.replicate Wire.maxPayload (0 : UInt8)
        let mut kept := rt
        for _ in List.range ((Shell.Daemon.ptyInCap - 6) / Wire.maxPayload) do
          kept ← expect (.typePty 7 frame) kept (·.isEmpty)
        let rt ←
          expect (.typePty 7 frame) kept fun
              | [.dropped 7 bytes] => bytes == Wire.maxPayload
              | _ => false
        let rt ← expect (.resizePty 100 30) rt (·.isEmpty)
        let rt ← expect .checkpoint rt (·.isEmpty)
        let rt ← expect .dropCheckpoint rt (·.isEmpty)
        let rt ← expect (.record (.running none)) rt (·.isEmpty)
        let rt ←
          expect .stopProgram rt fun
              | [.stopped _] => true
              | _ => false
        let rt ← expect .exit rt (·.isEmpty)
        unless rt.exiting do
          refute "the executor did not keep that an effect asked the daemon to exit"
        reaped.set
            (←
              settle "the program the executor stopped to be reaped" do
                  return (← reapNohang pid) != .running)
      finally
        stop pid master (← reaped.get)
        close listen

/-- The operating system grants a lock only when no one holds it: while one open of a lock file
holds its `flock`, as a daemon's does, another open of it does not get it, and once the holder lets
it go, the next does. -/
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

/-- A start and a rename onto one name leave it naming one entry: in a directory of its own, four
links and four renames that may not replace, at once, from eight files that each hold their own ID,
onto one free name; exactly one succeeds, the name holds that one's ID, every linked source stays
and every renamed source that lost stays too. -/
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

/-- An exec keeps the process, its child and a kept descriptor: a shell that started a child and
holds the check's pipe at descriptor 3 alone execs a second shell, which reads the same process id,
finds the child's parent is still that process, and writes through descriptor 3 to the pipe the
check reads. The upgrade suite upgrades live sessions the same way. The check runs the shell to its
end under the hang guard alone (`Os.Checks.run`). -/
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

/-- A session's notifications arrive whole and in order: at a socket bound as a daemon binds its own
(`Os.Shell.dgramBind`), the notifications a program sends, `READY=1` and its status, a status
`systemd-notify` would join to it, one of exactly `Notify.cap` bytes and a last one, read as the
daemon reads them, one read of at most `Notify.cap` bytes each, are those, in order. -/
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

/-- A session's ending reaches every process of its program's group: a program in a terminal session
and a process group of its own starts two jobs in its group, each of which, like the program, notes
the SIGHUP an ending sends first in a file of its own and keeps running; one signal to the group,
and each of the three notes it. -/
@[tests Os.Signal.Group]
public def checkSignalGroup : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let first := Linger.Session.process.ending.head?.map (·.signal) |>.getD 1
      let note (who : String) := s!"trap ': > {dir}/{who}' HUP"
      let member (who : String) :=
        s!"({note who}; : > {dir}/{who}.ready; while :; do sleep 0.05; done) &"
      -- the group is announced once each job has set its trap, so the signal finds them set
      let script :=
        s!"{member "first"} {member "second"} {note "program"}; " ++
          s!"while [ ! -e {dir}/first.ready ] || [ ! -e {dir}/second.ready ]; do sleep 0.05; done; " ++
          s!"ps -o pgid= -p $! > {dir}/group.part && mv {dir}/group.part {dir}/group; " ++
          "while :; do sleep 0.05; done"
      let (pid, master) ← spawnPty 80 24 "" "/bin/sh" #["-c", script] #[]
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

end Linger.Session.Checks
