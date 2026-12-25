module

public import Linger.Session.WorldSpec
import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode
import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Machine -- shake: keep (the compiler unfolds `impl.State` publicly)
import Linger.Session.WorldCode.Daemon.Loop
import Os.WorldCode
import Os.WorldCode.Checks.Guard
import Os.WorldCode.Command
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

/-- Stop the program `pid` that `spawnPty` started, unless it was reaped: SIGKILL it, as a child
not yet reaped (`Os.Shell.signalChild`), wait under the hang guard for it to end, reap it, and
close its terminal; a guard that expires says so on standard error rather than hide the check's
own verdict (`Os.Checks.settle`). -/
def stop (pid master : UInt32) (reaped : Bool := false) : IO Unit := do
  try
    unless reaped do
      discard <| Os.Shell.signalChild pid 9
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

/-- The age, in seconds, of the line the check of `Cleaner.Ages` gives systemd-tmpfiles. -/
def cleanAge : Nat := 10

/-- `path`, made absolute against the working directory. -/
def absolute (path : System.FilePath) : IO System.FilePath := do
  if path.isAbsolute then
    return path
  return (← IO.currentDir) / path

/-- `path` as a `tmpfiles.d` line names it, unless it holds a byte other than an ASCII letter,
digit, `/`, `.`, `_` or `-`, which a line could read as a separator, a quote or a specifier. -/
def lineSafe (path : System.FilePath) : Option String :=
  let safe (c : Char) := c.isAlphanum || c == '/' || c == '.' || c == '_' || c == '-'
  if path.toString.all safe then some path.toString else none

/-- One run of systemd-tmpfiles at `cleaner` with `--clean` alone and a configuration file of the
check's own, by its absolute path, which holds one `d` line naming a directory the check just
created, with the age `cleanAge`: the configuration files a run is given by path are all it reads.
The directory holds two files whose times the check set a day back, and only those, `aged` and
`kept`; the check lets the age pass, so that the status change times setting them gave the files
age too, refreshes `kept`'s times and runs the cleaner. `.ok none` once the run removed `aged` and
kept `kept`; `.ok (some gap)` once it removed both, `gap` ms after the refresh and no sooner than
the age less a second: a late end, under load, by which `kept` had aged as well; and `.error why`
once it did not run as this user, or the directory's path is no path a line names as it is. It
fails, with the gap, on anything else: a run that kept `aged`, which never reached its removal,
or one that removed `kept` before it aged. -/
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
        unless ← setTimes path (some dayAgo) do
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

/-- systemd-tmpfiles, which cleans `/tmp` and XDG_RUNTIME_DIR on Linux, removes an entry only by
the newest of its times: run over a directory of the check's own, which holds only what the check
seeded, with an age of `cleanAge` seconds (`cleanOnce`), it removes the file whose times are a day
old and whose status change is older than the age, and keeps the one whose times were just
refreshed. A run that ends late enough for the refreshed file to age as well runs again, at most
three times, and the check says each such run's gap between the refresh and its end. It covers
systemd-tmpfiles as this host keeps it, at `/usr/bin` or `/bin`, run by this user, with its
`--clean` alone and a configuration of the check's own, and reads nothing of the ages this host
configures; the claim is of every cleaner of a shared directory. Where there is no
systemd-tmpfiles, as on macOS, or it does not run as this user, the check says SKIP and why; the
verifier takes the first as a host's one skip of it, and fails on the second. -/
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

/-- Start `/bin/sh` in a new terminal, in `dir`, running `script` with `words` and exactly the
environment `env`, as a session's program starts, and give the lines it leaves in `out` once it
writes them there, waiting under the hang guard alone. -/
def startedSees (dir out script : String) (words : Array String) (env : Array ByteArray)
    (reset : SpawnReset := {}) : IO (List String) := do
  let (pid, master) ← spawnPty 80 24 dir "/bin/sh" (#["-c", script] ++ words) reset (some env)
  try
    await "the started program to say what it sees" (System.FilePath.pathExists out)
    return (← IO.FS.readFile out).splitOn "\x00"
  finally
    stop pid master

/-- A started program sees the words, the directory and the environment its start asked for: a shell
started in a new terminal, in a directory of its own, with words a shell would expand, split or
quote, and with exactly the environment its start gives and nothing of the check's own, where
`HOME`, which it leaves out, is unset, writes what it sees to a file: its directory, its words and
each variable. -/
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
        -- the job ends with its shell, whose end hangs its terminal's foreground up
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
      let (pid, master) ← spawnPty 80 24 dir.toString "/bin/sh" #["-c", script, "sh", off, on]
      try
        await "the started shell to turn echo off" (System.FilePath.pathExists off)
        echoes master false
        writeAll master ("go\n".toUTF8)
        await "the started shell to turn echo on" (System.FilePath.pathExists on)
        echoes master true
      finally
        stop pid master

/-- Whether the master `master` reads its terminal's end, a read that gives none once it polls
readable, any bytes its program left read first, by the time the monotonic clock reaches
`deadline`, with one look after it. -/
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

/-- Wait under the hang guard alone for the master `master` to read its terminal's end; once the
guard has expired, the check fails with its note for the wait for `what` (`Os.Checks.hung`). -/
def awaitEnd (master : UInt32) (what : String) : IO Unit := do
  unless ← readsEnd master ((← monotonicMs) + Os.Checks.hangMs) do
    throw (Os.Checks.hung what)

/-- A terminal's master reads its end once no process holds the terminal: a shell that alone holds
a terminal of its own exits, and the master then polls readable and reads none, under the hang
guard. The same look at a terminal its program still holds, a shell that became `sleep`, sees no
end over 300 ms, and once SIGKILL has ended the program, as the status it is reaped with says, the
look sees the end: what it observes is the terminal's holder, not a wait that ran out. Of a
terminal another process still holds, which the claim says nothing of, it tests nothing. -/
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

/-- A started program holds no more than its start asks for, whatever the process that starts it
holds: that process ignores SIGHUP, as a daemon does, and opts out of transparent huge pages, as
linger does, and the program, a shell, finds its terminal on descriptors 0, 1 and 2, no other
descriptor from 3 to 64 open, and SIGHUP and SIGINT able to reach it; on Linux, once it is `sleep`,
which changes none of it, its `/proc` entry shows no signal ignored or blocked, on a kernel with
transparent huge pages its opt-out of them clear, and, once `sleep` has closed what it opens as it
starts, only descriptors 0, 1 and 2, all its terminal. The runner holds no descriptor a start could
pass on, so the descriptors' reset goes untested. -/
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
    spawnPty 80 24 "" "/bin/sh" #["-c", "trap '' TERM INT HUP; printf ready; exec sleep 60"]
  let reaped ← IO.mkRef false
  try
    unless ← shows master "ready" "the program to say it started" do
      refute "the program's terminal ended before it started"
    unless ← signalChild pid 9 do
      refute "the program was reaped before SIGKILL reached it"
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
          if let .ok (.ok fd) := ← IO.wait connector then
            close fd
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

/-- The daemon's effect executor answers every effect, the world it acts on failing: each kind of
effect, run through `Daemon.runEffect` against clients that hung up, a terminal descriptor that is
no terminal, checkpoint hooks that raise and a program in a terminal session of its own, returns its
reply and the events the driver feeds back for it: a client gone, nothing, or the drop of a frame
of input the program left no room for. It covers each kind of effect in one failing world, and a
connection's input both with room for it in the queue of the program's input and with none; the
claim is of every state, world and effect. A program that ignores the hang-up both a kill's first
stop and a signal's effect send it is ended by a kill's second stop, whose answer, as the first's,
waits for no end of the program. -/
@[tests Driver.Responds]
public def checkDriverResponds : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let path := (dir / "d.sock").toString
      let listen ← unixListen path
      let set := (dir / "trapped").toString
      let (pid, master) ←
        spawnPty 80 24 "" "/bin/sh" #["-c", s!"trap '' HUP; : > {set}; exec sleep 60"]
      let reaped ← IO.mkRef false
      try
        await "the program to ignore a hang-up" (System.FilePath.pathExists set)
        let sent ← hungUp listen path
        let replayed ← hungUp listen path
        let closed ← hungUp listen path
        let st : State := Session.impl.boot (Terminal.Vt.Vt.init 80 24) [] []
        let rt : Shell.Daemon.Rt Session.impl :=
          { st, listenFd := listen, ptyFd := 0xFFFFFF, childPid := pid,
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
        let rt ← expect .stopProgram rt (·.isEmpty)
        let rt ← expect .hangUp rt (·.isEmpty)
        unless (← peekNohang pid) == .running do
          refute "a program that ignores a hang-up ended at the stop that asks it to end"
        let rt ← expect .stopProgram rt (·.isEmpty)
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

/-- What a kill asks of a program reaches every process of the program's group: a program in a
terminal session and a process group of its own starts two jobs in its group, each of which, like
the program, notes the SIGHUP a kill sends first in a file of its own and keeps running; one signal
to the group, and each of the three notes it. -/
@[tests Os.Signal.Group]
public def checkSignalGroup : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let first := (Linger.Session.process.stop false).signal
      let note (who : String) := s!"trap ': > {dir}/{who}' HUP"
      let member (who : String) :=
        s!"({note who}; : > {dir}/{who}.ready; while :; do sleep 0.05; done) &"
      -- the group is announced once each job has set its trap, so the signal finds them set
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

/-- Start `prog` with `args` on pipes this process keeps (`trySpawnPiped`), as the leader of a
session of its own when `isolated`, its input ended at once: a child the check reaps itself, whose
id its zombie keeps until then, where Lean's runtime reaps a program it starts in the background.
`retirePiped` ends it. -/
def startPiped (prog : String) (args : Array String) (isolated : Bool) : IO Piped := do
  match ← trySpawnPiped prog args isolated with
  | .ok child =>
    close child.input
    return child
  | .error failure =>
    refute s!"could not start {prog}: {failure.why}"

/-- End `child`, a program `startPiped` started, with SIGKILL while it runs, wait under the hang
guard to reap it, and close its output and errors, which it writes nothing to. -/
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

/-- The words that start `/bin/sh` as a program that ends at once (`childrenPiped`). -/
def endsAtOnce : Array String := #["-c", "exit 0"]

/-- What the signal pipe whose read end is `r` holds, read as it comes (`signalRead`), until it holds
a child's end, 0, or the hang guard expires: each byte read, in order. -/
def heardEnd (r : UInt32) : IO (List UInt8) := do
  let deadline := (← monotonicMs) + Os.Checks.hangMs
  let mut heard : List UInt8 := []
  while !heard.contains 0 && (← monotonicMs) < deadline do
    discard <| poll #[r] #[POLLIN] 100
    heard := heard ++ (← signalRead r).toList
  return heard

/-- The probe of `checkChildEndsPiped`, in a process of its own, since a process makes its signal
pipe once (`signalPipe`): it makes its pipe, as a daemon does, and starts a program that ends at
once each way linger starts one, one after another: on pipes it keeps (`trySpawnPiped`), as an
upgrade's probe and `getuid`'s `id` run; on a terminal (`spawnPty`), as a session's program runs;
as a transport (`Command.talk`); and as a command (`Command.start`). For each it reads its pipe
until it holds a child's end (`heardEnd`) and then reaps the program, and it writes to `heard` in
`dir`, a line for each way, the way and what its pipe held. -/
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
        let pending ← IO.mkRef (some (← Command.start "/bin/sh" endsAtOnce))
        return discard (Command.finish pending))]
  let mut said := ""
  for (way, start) in ways do
    let reap ← start
    let heard ← heardEnd r
    reap
    said := said ++ s!"{way} {" ".intercalate (heard.map toString)}\n"
  replaceFile Linger.Os.Env.fileMode (dir / "heard").toString said.toUTF8

/-- The signal pipe tells a child's end, as it tells each kind of signal that came, however linger
started the child: the probe (`childrenPiped`), in a terminal of its own, makes its pipe, as a daemon
does, and starts a program that ends at once on pipes it keeps, on a terminal, as a transport and as
a command, each the way linger starts one, and for each its pipe holds a child's end, 0, and
nothing else. None of them starts through Lean's runtime, which reaps a program it starts in the
background and, on Linux, takes SIGCHLD from the pipe's handler while one runs. -/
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

/-- The ids a holder wrote to its `ready` file (`holder`): its own and its program's. -/
def holderIds (text : String) : Option (UInt32 × UInt32) :=
  match text.trimAscii.toString.splitOn " " with
  | [own, program] => do
    return ((← own.toNat?).toUInt32, (← program.toNat?).toUInt32)
  | _ => none

/-- A process of the checks' own executable that holds what a session's daemon holds, as
`checks --holder DIR` runs it (`Verify.Checks`), for the checks of what a takeover rests on: it
listens at `DIR/h.sock` and sends each connection back what it sends, holds the lock of
`DIR/h.lock`, and runs a program on a terminal of its own, which echoes nothing and writes back
each line it reads, and reads what the program writes. Once the program has started it writes its
own id and the program's to `DIR/ready`; it ends once the hang guard has passed, if nothing ended
it before. -/
public def holder (dir : String) : IO Unit := do
  let listen ← unixListen s!"{dir}/h.sock"
  unless (← flock Linger.Os.Env.fileMode s!"{dir}/h.lock") ≥ 0 do
    refute s!"the holder could not take the lock of {dir}/h.lock"
  let (program, master) ← spawnPty 80 24 "" "/bin/sh" #["-c", "stty -echo; printf held; exec cat"]
  unless ← shows master "held" "the holder's program to start" do
    refute "the holder's program ended before it started"
  replaceFile Linger.Os.Env.fileMode s!"{dir}/ready" s!"{← getpid} {program}\n".toUTF8
  let deadline := (← monotonicMs) + Os.Checks.hangMs
  let mut conns : Array UInt32 := #[]
  let mut terminal := true
  while (← monotonicMs) < deadline do
    let fds := #[listen] ++ (if terminal then #[master] else #[]) ++ conns
    let revs ← poll fds (Array.replicate fds.size POLLIN) 100
    if revs.getD 0 0 &&& POLLIN != 0 then
      let conn ← accept listen
      if conn ≥ 0 then
        conns := conns.push conn.toUInt64.toUInt32
    if terminal && revs.getD 1 0 &&& (POLLIN ||| POLLHUP) != 0 then
      if (← read master 4096).isNone then
        terminal := false
    let first := if terminal then 2 else 1
    let mut kept := #[]
    for i in [0:conns.size] do
      let conn := conns[i]!
      if revs.getD (first + i) 0 &&& (POLLIN ||| POLLHUP) == 0 then
        kept := kept.push conn
        continue
      let answered ←
        (do
              match ← read conn 4096 with
              | some bytes =>
                writeAll conn bytes
                return true
              | none =>
                return false).toBaseIO
      if answered.toOption == some true then
        kept := kept.push conn
      else
        close conn
    conns := kept
    discard <| reapNohang program

/-- Run `act` with a holder (`holder`) started for it in a directory of its own, given the
directory, the holder's id and its program's, once the holder has said it holds all it holds; then
end the holder with SIGKILL, unless it has ended, and wait under the hang guard to reap it. -/
def withHolder {α : Type} (act : String → UInt32 → UInt32 → IO α) : IO α :=
  IO.FS.withTempDir fun dir => do
    let child ← startPiped (← IO.appPath).toString #["--holder", dir.toString] true
    let pid := child.pid
    try
      let found ←
        awaitSome (fun _ => "the holder to hold its socket, its lock and its program")
            (do
              if (← peekNohang pid) != .running then
                return some none
              let ready ← (IO.FS.readFile (dir / "ready")).toBaseIO
              return (ready.toOption.bind holderIds).map some)
            id
      let some (holderPid, program) := found
        | refute "the holder ended before it held its socket, its lock and its program"
      unless holderPid == pid do
        refute s!"the holder {pid} says it is process {holderPid}"
      act dir.toString holderPid program
    finally
      retirePiped child "the holder"

/-- On a host without pidfds, as macOS, where linger takes over no daemon: whether a pidfd of this
process is refused there as unsupported, which is all a check of what a takeover rests on checks on
such a host. -/
def takesNoDaemon : IO Bool := do
  unless System.Platform.isOSX do
    return false
  match ← pidfdOpen (← getpid) with
  | .error .unsupported =>
    return true
  | _ =>
    refute "macOS gave a pidfd, or failed to for another reason than that it has none"

/-- A pidfd of the process `pid`, which the check started, or the check's failure. -/
def pidfdOf (pid : UInt32) : IO Pidfd := do
  match ← pidfdOpen pid with
  | .ok p =>
    return p
  | .error why =>
    refute s!"no pidfd of the check's process {pid}: {repr why}"

/-- Stop the process the pidfd `p` refers to with SIGSTOP through it, and wait under the hang guard
for every thread of it to be stopped, in state `T`. -/
def stopAll (p : Pidfd) : IO Unit := do
  unless ← p.signal sigstop do
    refute s!"SIGSTOP through a pidfd missed its process {p.pid}"
  await s!"every thread of the process {p.pid}, sent SIGSTOP, to stop" do
      return (← threadStates p.pid).any (·.all (· == "T"))

/-- The descriptor `fd` of the process the pidfd `p` refers to, its `what`, taken into this process
(`Pidfd.takeFd`), or the check's failure. -/
def takeFrom (p : Pidfd) (what : String) (fd : Nat) : IO UInt32 := do
  match ← p.takeFd fd.toUInt32 with
  | .ok taken =>
    return taken
  | .error why =>
    refute s!"no descriptor taken of the {what}, descriptor {fd} of process {p.pid}: {repr why}"

/-- A connection names the process that listens and its user: a connection to the socket that a
holder (`holder`), a process of the checks' own executable started for the check, listens on names
the holder and this process's user. -/
@[tests Peer.Names]
public def checkPeerNames : IO Unit :=
  withHolder fun dir holderPid _ => do
    let fd ←
      match ← unixConnect s!"{dir}/h.sock" with
      | .ok fd =>
        pure fd
      | .error why =>
        refute s!"could not connect to the holder's socket ({reprStr why})"
    try
      let uid ← getuid
      match ← peerCred fd with
      | some (pid, user) =>
        unless pid == holderPid && user == uid do
          refute
              s!"a connection to the socket process {holderPid} of user {uid} listens on \
              names process {pid} of user {user}"
      | none =>
        refute "a connection to the holder's socket names no process"
    finally
      close fd

/-- A pidfd refers to its process alone, which keeps its id until it is reaped: through a pidfd of
a child of the check's, a signal 0 reaches the child while it runs, SIGKILL reaches it, and once it
has ended, every thread of it, a signal 0 still reaches it, a zombie of state `Z`, until the check
reaps it, and after that neither reaches anything. On macOS a pidfd is refused as unsupported. -/
@[tests Pidfd.Pins]
public def checkPidfdPins : IO Unit := do
  if ← takesNoDaemon then
    return
  let child ← startPiped "/bin/sleep" #["60"] false
  let pid := child.pid
  try
    let p ← pidfdOf pid
    try
      unless ← p.alive do
        refute "a signal 0 through a pidfd missed its running process"
      unless ← p.signal 9 do
        refute "SIGKILL through a pidfd missed its running process"
      await "the process SIGKILL reached through its pidfd to end" p.ended
      unless ← p.alive do
        refute "a signal 0 through a pidfd missed its process, ended and not yet reaped"
      match ← procStat pid with
      | some stat =>
        unless stat.state == "Z" do
          refute s!"the process {pid}, ended and not yet reaped, is in state {stat.state}"
      | none =>
        refute s!"/proc tells nothing of the process {pid}, ended and not yet reaped"
      unless (← reapNohang pid) matches .signaled 9 do
        refute
            s!"the process {pid}, ended and not yet reaped, reaps as other than killed by SIGKILL"
      if ← p.alive then
        refute "a signal 0 through a pidfd reached its process once it was reaped"
      if ← p.signal 9 then
        refute "SIGKILL through a pidfd reached its process once it was reaped"
    finally
      p.close
  finally
    retirePiped child "the process"

/-- A process that SIGSTOP stopped answers nothing until SIGCONT: a holder (`holder`), a Lean
program of several threads as a daemon is, sends back what a connection sends it; once SIGSTOP
through its pidfd has stopped every thread of it, what the connection sends goes unanswered for
200 ms, every thread still stopped, and once SIGCONT reaches it, it answers. -/
@[tests Stop.Holds]
public def checkStopHolds : IO Unit := do
  if ← takesNoDaemon then
    return
  withHolder fun dir holderPid _ => do
      let p ← pidfdOf holderPid
      let fd ←
        match ← unixConnect s!"{dir}/h.sock" with
        | .ok fd =>
          pure fd
        | .error why =>
          refute s!"could not connect to the holder's socket ({reprStr why})"
      try
        writeAll fd "first".toUTF8
        unless ← shows fd "first" "the holder to send back what it was sent" do
          refute "the holder hung up before it answered"
        stopAll p
        writeAll fd "second".toUTF8
        -- A window in which nothing may come, not a wait: load can only make it miss an answer.
        let revs ← poll #[fd] #[POLLIN] 200
        if revs.getD 0 0 &&& POLLIN != 0 then
          refute "a process every thread of which SIGSTOP stopped answered"
        unless (← threadStates holderPid).any (·.all (· == "T")) do
          refute "a thread of a process SIGSTOP stopped ran on before SIGCONT"
        unless ← p.signal sigcont do
          refute "SIGCONT through a pidfd missed its stopped process"
        unless ← shows fd "second" "the holder, continued, to send back what it was sent" do
          refute "the holder, continued, hung up before it answered"
      finally
        close fd
        p.close

/-- A descriptor taken from another process holds its open file: of a holder (`holder`) stopped
with SIGSTOP, as a takeover stops a daemon, the check takes the master of its program's terminal,
its listening socket and the descriptor of its lock, and finds the master's terminal of the same
index and the socket of the same inode; once SIGKILL has ended the holder, the lock is still held
and the socket still listens, a connection to its path accepted by the descriptor taken, and once
the taken descriptor of the lock closes, nothing holds it. On macOS a pidfd is refused as
unsupported. -/
@[tests Getfd.Shares]
public def checkGetfdShares : IO Unit := do
  if ← takesNoDaemon then
    return
  withHolder fun dir holderPid _ => do
      let p ← pidfdOf holderPid
      let taken ← IO.mkRef (#[] : Array UInt32)
      let lockPath := s!"{dir}/h.lock"
      try
        stopAll p
        let some [(masterFd, index)] ←
          masters holderPid | refute "the holder holds no master of a terminal, or more than one"
        let sockPath := s!"{dir}/h.sock"
        let unheld := "the holder holds no socket listening at its path, or more than one"
        let some [(listenFd, inode)] ← listenersAt holderPid sockPath | refute unheld
        let some held ← descriptors holderPid | refute "the holder's descriptors cannot be read"
        let real := (← IO.FS.realPath lockPath).toString
        let some (lockFd, _) := held.find? (·.2 == real)
          | refute s!"the holder holds no descriptor of {real}"
        let master ← takeFrom p "master" masterFd
        taken.modify (·.push master)
        let listen ← takeFrom p "listening socket" listenFd
        taken.modify (·.push listen)
        let lock ← takeFrom p "lock" lockFd
        taken.modify (·.push lock)
        let me ← getpid
        unless (← masterIndex me master.toNat) == some index do
          refute s!"a master taken of the terminal {index} reads {← masterIndex me master.toNat}"
        unless (← socketOf me listen.toNat) == some inode do
          refute s!"a socket taken of the inode {inode} reads {← socketOf me listen.toNat}"
        unless ← p.signal 9 do
          refute "SIGKILL through a pidfd missed its stopped process"
        await "the holder, stopped and sent SIGKILL, to end" p.ended
        unless ← lockHeld lockPath do
          refute
              "the lock the holder held ended with it, though a descriptor taken from it holds it"
        match ← unixConnect s!"{dir}/h.sock" with
        | .ok fd =>
          close fd
        | .error why =>
          refute
              s!"the holder's socket, taken, refused a connection once the holder ended \
                ({reprStr why})"
        let served ← accept listen
        unless served ≥ 0 do
          refute s!"the socket taken of the holder accepted no connection ({served})"
        close served.toUInt64.toUInt32
        taken.modify (·.erase lock)
        close lock
        if ← lockHeld lockPath then
          refute "the lock stayed held once its last descriptor, the one taken, closed"
      finally
        for fd in ← taken.get do
          close fd
        p.close

/-- A terminal's master and its program name one index: of a program `spawnPty` started on a
terminal of its own, the `tty-index:` of the master's `fdinfo` and the device number of the
program's controlling terminal name one `/dev/pts/N`, the file its standard input's link names. -/
@[tests Pty.Index]
public def checkPtyIndex : IO Unit := do
  if ← takesNoDaemon then
    return
  let (pid, master) ← spawnPty 80 24 "" "/bin/sh" #["-c", "printf ready; exec sleep 60"]
  try
    unless ← shows master "ready" "the program to say it started" do
      refute "the program's terminal ended before it started"
    let some index ←
      masterIndex (← getpid) master.toNat | refute "a terminal's master reads no index"
    let some stat ← procStat pid | refute s!"/proc tells nothing of the program {pid}"
    unless stat.pts == some index do
      refute s!"the program on the terminal {index} has the controlling terminal {stat.pts}"
    let named ← readLink s!"/proc/{pid}/fd/0"
    unless named == some s!"/dev/pts/{index}" do
      refute s!"the program on the terminal {index} reads its input from {named}"
  finally
    stop pid master

/-- A program outlives its parent's SIGKILL while its terminal's master stays open: a holder
(`holder`), stopped with SIGSTOP, has its program's master taken into the check and is ended with
SIGKILL; its program, a child no more, runs on and writes back what the check writes to the
master, and once the check closes the master, the last descriptor of it, the program ends, as the
claim leaves to a terminal no one holds. On macOS a pidfd is refused as unsupported. -/
@[tests Kill.Spares]
public def checkKillSpares : IO Unit := do
  if ← takesNoDaemon then
    return
  withHolder fun _ holderPid program => do
      let p ← pidfdOf holderPid
      let q ← pidfdOf program
      let taken ← IO.mkRef (none : Option UInt32)
      try
        let some stat ←
          procStat program | refute s!"/proc tells nothing of the holder's program {program}"
        unless stat.parent == holderPid.toNat do
          refute s!"the holder's program {program} has the parent {stat.parent}"
        stopAll p
        let some [(masterFd, _)] ←
          masters holderPid | refute "the holder holds no master of a terminal, or more than one"
        let master ← takeFrom p "master" masterFd
        taken.set (some master)
        unless ← p.signal 9 do
          refute "SIGKILL through a pidfd missed its stopped process"
        await "the holder, stopped and sent SIGKILL, to end" p.ended
        if ← q.ended then
          refute "the program ended with its parent, though its terminal's master stayed open"
        writeAll master "again\n".toUTF8
        unless ← shows master "again" "the program, its parent gone, to write back a line" do
          refute "the program's terminal hung up with its parent, though its master stayed open"
        if ← q.ended then
          refute "the program ended with its parent, though its terminal's master stayed open"
        taken.set none
        close master
        await "the program to end once the last descriptor of its terminal's master closed" q.ended
      finally
        if let some master← taken.get then
          close master
        if !(← q.ended) then
          discard <| q.signal 9
        p.close
        q.close

/-- A process's image opens by its `/proc` entry: a copy of `/bin/sleep`, linked at a second name,
runs from the first, which then names another file; the image opened by `/proc/<pid>/exe` is the
file the second name names, not the one the first names now. On macOS an image is refused as
unsupported. -/
@[tests Exe.Opens]
public def checkExeOpens : IO Unit := do
  if System.Platform.isOSX then
    match ← openImage (← getpid) with
    | .error .unsupported =>
      return
    | _ =>
      refute "macOS opened a process's image, or failed to for another reason than that it has none"
  IO.FS.withTempDir fun dir => do
      let first := (dir / "image").toString
      let second := (dir / "image.link").toString
      IO.FS.writeBinFile first (← IO.FS.readBinFile "/bin/sleep")
      chmod first 0o700
      unless ← linkNew first second do
        refute s!"could not link {first} at {second}"
      let child ← startPiped first #["60"] false
      let pid := child.pid
      try
        await "the copy of /bin/sleep to run" do
            return (← (readLink s!"/proc/{pid}/exe").toBaseIO).toOption.join == some first
        IO.FS.removeFile first
        IO.FS.writeFile first "another file\n"
        match ← openImage pid with
        | .ok fd =>
          try
            unless ← namesHeld fd second do
              refute "the image opened by /proc is not the file the process runs"
            if ← namesHeld fd first then
              refute "the image opened by /proc is the file that took its path"
          finally
            close fd
        | .error why =>
          refute s!"no image of the running process {pid}: {repr why}"
      finally
        retirePiped child "the copy of /bin/sleep"

end Linger.Session.Checks
