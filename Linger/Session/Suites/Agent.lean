module

public import Verify.Harness
import Linger.Session.WorldCode.Inventory
import Linger.Session.WorldCode.Client
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Record
import Terminal.CoreCode.Mediation
import Linger.Session.CoreCode.Process
import Linger.Os.CoreCode.Answer
import Linger.Os.CoreCode.Env
public import Linger.Session.CoreSpec

public section

/-! # Linger.Session.Suites.Agent — the agent verbs: see and drive a session one-shot

`linger info <name>` and the observability fields — geometry + cursor (what `capture`
needs), `alt`, and `outseq` (the change cursor: "look again only when it moved");
`linger capture <name>` — the screen as plain text, one line per row, and capturing marks
the session seen; `linger send <name> -` — stdin to the pty byte-exact; `linger resize` —
applies detached (down to the child's own winsize, via `stty size`), refused while an
attached client sizes the session. All pinned against the rendered porcelain/bytes, end to
end.

`alt` and `unseen` compare to `toString false` / `toString true`, because that is
literally what `Session.infoFields` emits (`toString` of a `Bool`), and the default size
compares to `Session.bootVt none`, the screen a daemon boots with when no checkpoint
loads. One fact could NOT be tied to the implementation — read before adding a check:
"capture is exactly one line per row" cannot be tied to `Render.screenText`, because the
row count is a property of a `Vt` this process does not hold. `rows` comes from the
session's own `info`, which is as close as the porcelain gets. -/

namespace Linger.Session.Suites.Agent

open Verify.Harness

/-- A field as a natural number: `none` when it is absent, empty or not all digits. -/
def num (o : Option String) : Option Nat :=
  o.bind fun s => if s.all Char.isDigit then s.toNat? else none

/-- `text` has `line` as a whole line followed by a nonempty one: a command's output
and then the shell's next prompt. -/
def outputThenPrompt (text line : String) : Bool :=
  let rows := lines text
  (rows.zip rows.tail).any fun (row, next) => row == line && !next.isEmpty

/-- `linger send <name> -` with `payload` on its stdin, byte-exact.

`IO.Process.output`'s `input?` argument *is* the mechanism, so no new harness
primitive is needed: core spawns with `stdin := .piped`, `takeStdin`s the handle
away from the `Child`, writes, flushes, and then drops it — and dropping the last
reference is what closes the pipe. That close is load-bearing, not hygiene:
a send reads its standard input with **no timeout on purpose**
(`Linger.Session.Shell.Client.typeOn`), since a slow producer feeding a pipe is
legitimate, so a sender that kept the handle open would hang here instead of
failing.

`putStr` writes the payload's UTF-8, and every payload below is ASCII or a single
C0 byte, so the pipe carries exactly those bytes. A payload that is not valid
UTF-8 would need `spawn` + `takeStdin` + `Handle.write` on a `ByteArray`; nothing
here does. -/
def sendStdin (e : Env) (name payload : String) : IO UInt32 := do
  let out ←
    outputGuarded { cmd := e.bin, args := #["send", name, "-"], env := e.procEnv } (some payload)
  return out.exitCode

/-- `linger send <name> -` with any bytes on its stdin, as `sendStdin` with a string: its exit
status, `none` if it outlived `hangMs`. The pipe's handle goes out of scope once written and
flushed, which closes it, so the sender reads its input's end. -/
def sendBytes (e : Env) (name : String) (payload : ByteArray) : IO (Option UInt32) := do
  let sender0 ←
    spawnGuarded
        { cmd := e.bin, args := #["send", name, "-"], env := e.procEnv, stdin := .piped,
          stdout := .null, stderr := .null }
  let sender ←
    do
      let (input, child) ← sender0.takeStdin
      input.write payload
      input.flush
      pure child
  waitOrKill sender hangMs

/-- The program of `startChecks`' checks of a program that is no shell: the environment it started
with, each entry followed by NUL, to `path`, Linux's `/proc/self/environ` as it is, and elsewhere
each entry as its exec gave it (`Os.Shell.environ`). -/
def envProbe (path : String) : IO UInt32 := do
  let bytes ←
    if ← System.FilePath.pathExists "/proc/self/environ" then
      IO.FS.readBinFile "/proc/self/environ"
    else
      pure <| (← Os.Shell.environ).foldl (fun acc entry => (acc ++ entry).push 0) ByteArray.empty
  IO.FS.writeBinFile path bytes
  return 0

/-- One fake daemon: accept a connection, send an over-cap frame header, close.
The CLI must report protocol loss rather than a successful request. -/
def malformedServer (socketPath readyPath : String) : IO UInt32 := do
  let lfd ← Os.Shell.unixListen socketPath
  Os.Shell.setNonblock lfd
  IO.FS.writeFile readyPath "ready"
  let rc ←
    match ← acceptWithin lfd hangMs with
    | none =>
      pure 1
    | some fd =>
      let tooLarge := UInt32.ofNat (Linger.Session.Wire.maxPayload + 1)
      Os.Shell.writeAll fd
          (ByteArray.mk ((0 : UInt8) :: Linger.Session.Wire.writeU32 tooLarge).toArray)
      Os.Shell.close fd
      pure 0
  Os.Shell.close lfd
  try
    IO.FS.removeFile socketPath
  catch _ =>
    pure ()
  return rc

/-- One info conversation of `infoServer`'s on `fd`, as its `mode` says: whether it was asked, in a
mode it knows. Failure modes first send plausible fields: neither a partial label nor a
healthy-looking prefix may be mistaken for a completed answer. -/
private def infoConversation (fd : UInt32) (mode : String) : IO Bool := do
  let ready ← Os.Shell.poll #[fd] #[Os.Shell.POLLIN] (Int32.ofNat hangMs)
  if ready[0]! == 0 then
    return false
  let _ ← Os.Shell.read fd 65536
  try
    if mode != "empty" then
      Linger.Session.Shell.Client.sendMsg fd
          (.infoReply "pid\t1\ncmd\tfixture\nlabel.partial\tvalue\n".toUTF8.toList)
    match mode with
    | "eof" =>
      pure ()
    | "timeout" =>
      -- silent until the client gives up and closes, as a hung daemon is: one that waited on would
      -- outlast the hang guard of the listing that asked it
      let _ ← Os.Shell.poll #[fd] #[Os.Shell.POLLIN] (Int32.ofNat outlastMs)
    | "refused" =>
      Linger.Session.Shell.Client.sendMsg fd (.err "info refused\x1b[31m".toUTF8.toList)
    | "malformed" =>
      Os.Shell.writeAll fd
          (ByteArray.mk
            ((0 : UInt8) ::
                Linger.Session.Wire.writeU32
                  (UInt32.ofNat (Linger.Session.Wire.maxPayload + 1))).toArray)
    | "exited" =>
      Linger.Session.Shell.Client.sendMsg fd (.exited 17)
    | "utf8" =>
      Linger.Session.Shell.Client.sendMsg fd (.infoReply [0xFF])
      Linger.Session.Shell.Client.sendMsg fd .done
    | "record" =>
      Linger.Session.Shell.Client.sendMsg fd (.infoReply "broken record\n".toUTF8.toList)
      Linger.Session.Shell.Client.sendMsg fd .done
    | "cap" =>
      let fieldStart := "padding\t".toUTF8.toList
      let payload :=
        fieldStart ++
          List.replicate (Linger.Session.Wire.maxPayload - fieldStart.length - 1)
            (UInt8.ofNat 120) ++
          [10]
      for _ in
        [:Linger.Session.Shell.Inventory.infoReplyCap / Linger.Session.Wire.maxPayload + 1] do
        Linger.Session.Shell.Client.sendMsg fd (.infoReply payload)
      Linger.Session.Shell.Client.sendMsg fd .done
    | "complete" =>
      Linger.Session.Shell.Client.sendMsg fd (.infoReply "label.second\tanother\n".toUTF8.toList)
      Linger.Session.Shell.Client.sendMsg fd .done
    | "failed-info" =>
      Linger.Session.Shell.Client.sendMsg fd (.infoReply "exit\t7\n".toUTF8.toList)
      Linger.Session.Shell.Client.sendMsg fd .done
    | "unread-info" =>
      Linger.Session.Shell.Client.sendMsg fd
          (.infoReply "exit\t7\nrunning\tfalse\nunseen\ttrue\n".toUTF8.toList)
      Linger.Session.Shell.Client.sendMsg fd .done
    | "empty" =>
      Linger.Session.Shell.Client.sendMsg fd .done
    | _ =>
      return false
  catch _ =>
    -- A client may reject the frame and close before the last write.
    pure ()
  return true

/-- Two info conversations, one for the named listing and one for the whole one
(`infoConversation`); and in the mode `eof`, each of which a listing asks for again, its connection
lost, as many as come until the file at `readyPath`, which says that the peer listens, is gone. The
socket path stays for the caller to check that listing did not unlink a connected peer. -/
def infoServer (socketPath readyPath mode : String) : IO UInt32 := do
  let lfd ← Os.Shell.unixListen socketPath
  Os.Shell.setNonblock lfd
  let converse (fd : UInt32) : IO Bool := do
    try
      infoConversation fd mode
    finally
      Os.Shell.close fd
  try
    IO.FS.writeFile readyPath "ready"
    if mode == "eof" then
      while ← System.FilePath.pathExists readyPath do
        if let some fd← acceptWithin lfd 50 then
          unless ← converse fd do
            return 1
      return 0
    for _ in [:2] do
      let some fd ← acceptWithin lfd hangMs | return 1
      unless ← converse fd do
        return 1
    return 0
  finally
    Os.Shell.close lfd

private def checkInfo (e : Env) (mode : String) (failed : Bool) : IO Unit := do
  let name := s!"info-{mode}"
  let socketPath := s!"{e.dir}/{name}.sock"
  let readyPath := s!"{e.dir}/{name}.ready"
  let self ← IO.appPath
  let server ←
    IO.Process.spawn
        { cmd := self.toString, args := #["--info-server", socketPath, readyPath, mode],
          stdout := .null, stderr := .piped }
  try
    unless (← await s!"{readyPath} to exist" (System.FilePath.pathExists readyPath)) do
      throw (IO.userError s!"{mode} info server did not become ready")
    let (rc, out, err) := (← e.cliTimeout #["ls", "--porcelain", name]).getD (1, "", "hung")
    let (lrc, listing, _) := (← e.cliTimeout #["ls", "--porcelain"]).getD (1, "", "hung")
    IO.FS.removeFile readyPath
    let serverRc ← awaitProcess server s!"the {mode} info server to end"
    let recs := records listing
    let named := records out
    let pathKept ← System.FilePath.pathExists socketPath
    if failed then
      expect
          (rc == 0 && err.isEmpty &&
            named ==
              Linger.Display.Listing.Record.fields
                (Linger.Display.Listing.Record.ofRow
                  ([("name", name), ("state", "live")] ++
                    Linger.Display.Listing.statusFields default)))
          s!"ls {name} lists a {mode} info peer as live/unknown without partial fields"
      expect
          (serverRc == some 0 && lrc == 0 && pathKept && recs.contains ("name", name) &&
            recs.contains ("state", "live") &&
            recs.contains ("status", Linger.Display.Status.name .unknown) &&
            !recs.any (fun kv => kv.1 == "cmd" || kv.1.startsWith "label."))
          s!"listing retains {mode} info peer as live/unknown without partial fields"
    else
      let fields := named.filter (·.1.startsWith "label.")
      let expected :=
        if mode == "empty" then [] else [("label.partial", "value"), ("label.second", "another")]
      expect (serverRc == some 0 && rc == 0 && fields == expected && err.isEmpty)
          s!"ls {name} reports {mode} info terminated by done"
  finally
    reapOrKill server 0
    IO.FS.removeFile socketPath

/-- `start` from `cwd`, with `extra` on top of the suite's environment: exit status and stderr. -/
private def startIn (e : Env) (cwd : String) (extra : Array (String × Option String))
    (args : Array String) : IO (UInt32 × String) := do
  let out ←
    outputGuarded
        { cmd := e.bin, args := #["start"] ++ args, env := e.procEnv ++ extra, cwd := some cwd }
  return (out.exitCode, out.stderr)

/-- The names `ls --porcelain` lists. -/
private def listed (e : Env) : IO (List String) := do
  return (listingRecords (← e.out #["ls", "--porcelain"])).filterMap (·.lookup "name")

/-- The files the session with ID `id` has: in the suite's directory and among its persistent locks,
each `<id>.<suffix>`, its socket, notify socket, locks, checkpoint, record and final screen, and in
its logs the files of the request of a command that began its daemon, each `<id>.start-<nonce>` or
one of its siblings, its ticket, its wait lock and the report's temporary file, but not its log. -/
private def filesOf (e : Env) (id : String) : IO (List String) := do
  let mut found := []
  for (dir, pre) in
    [(e.dir, s!"{id}."), (s!"{e.dir}/.locks", s!"{id}."), (s!"{e.dir}/logs", s!"{id}.start-")] do
    if ← System.FilePath.isDir dir then
      for entry in ← System.FilePath.readDir dir do
        if entry.fileName.startsWith pre then
          found := found ++ [s!"{dir}/{entry.fileName}"]
  return found

/-- Every file of the suite's directory, of its names, of its persistent locks and of its logs,
each by its path within the directory, in order, but the directories among them: what a request
that left nothing leaves as it was. -/
private def stateFiles (e : Env) : IO (List String) := do
  let mut found := []
  for sub in ["", "names", ".locks", "logs"] do
    let dir := if sub.isEmpty then e.dir else s!"{e.dir}/{sub}"
    if ← System.FilePath.isDir dir then
      for entry in ← System.FilePath.readDir dir do
        unless ← entry.path.isDir do
          found := (if sub.isEmpty then entry.fileName else s!"{sub}/{entry.fileName}") :: found
  return found.mergeSort (· ≤ ·)

/-- What a daemon begun as `__handed` and `words` did, handed `entries` on its descriptor 3 as a
command hands its environment (`Start.handEnvironment`), its request's report at `report`, whose
command this stands for (`standFor`), since a daemon starts nothing for a command that went and
removes a report no command waits for: the report, once the daemon wrote one within the hang bound,
whether the daemon had ended, and what it said on standard error, at `said`. It waits until the
daemon has reported, has ended or listens at `socket`, and leaves a daemon that started its session
running. After a report that it started nothing it does as a command does, since that daemon waits
for the command to take its report or end its wait (`reportTaken`): it takes the report, reads what
the daemon said, ends its wait, deleting the lock's file as it holds it and letting the lock go, and
then waits until the daemon has ended. Otherwise it reads what the daemon said once it is done, and
its wait ends so. -/
private def handed (e : Env) (report said socket : String) (entries : List (List UInt8))
    (words : Array String) : IO (Option (Option Linger.Session.Start.Report) × Bool × String) := do
  let wait ← standFor report
  -- the wait ends once, as a command's does (`endWait`)
  let waiting ← IO.mkRef true
  let endWait : IO Unit := do
    if ← waiting.get then
      waiting.set false
      try
        Os.Shell.unlinkHeld wait s!"{report}.wait"
      catch _ =>
        pure ()
      Os.Shell.close wait
  try
    let child ←
      launch <|
          spawnGuarded
            { cmd := "/bin/sh",
              args :=
                #["-c", "exec 3<&0 </dev/null 2>\"$1\"; shift; exec \"$0\" __handed \"$@\"", e.bin,
                    said] ++
                  words,
              env := e.procEnv, stdin := .piped, stdout := .null, stderr := .null }
    -- the daemon reads the environment to its end, so the writer's end goes with its last use here
    let child ←
      do
        let (input, child) ← child.takeStdin
        input.write (Linger.Session.process.handEnvironment entries)
        input.flush
        pure child
    -- a report that the program runs is written at once, and any other as the daemon ends; an
    -- attach's daemon writes none of a session it started, which listens once it runs
    let ended ← IO.mkRef false
    let told ←
      await s!"the daemon of {words} to report, listen or end" do
          if (← child.tryWait).isSome then
            ended.set true
          return (← ended.get) || (← System.FilePath.pathExists report) ||
              (← System.FilePath.pathExists socket)
    let found ←
      if told && (← System.FilePath.pathExists report) then
        pure (some (Linger.Session.Start.Report.decode (← IO.FS.readBinFile report).toList))
      else
        pure none
    -- a daemon writes a report that it started nothing once it has let go of the name, and ends
    -- once its command took the report or ended its wait, dropping its ID's files if it was told
    if found.any (!· matches some .started) && !(← ended.get) then
      IO.FS.removeFile report
      let saidThen ← IO.FS.readFile said
      endWait
      let _ ←
        await s!"the daemon of {words} to end after its report" do
            if (← child.tryWait).isSome then
              ended.set true
            return ← ended.get
      return (found, ← ended.get, saidThen)
    return (found, ← ended.get, ← IO.FS.readFile said)
  finally
    endWait

/-- A daemon reads SHELL and HOME of the entries its command handed it as linger reads a variable
that names a path (`Start.varOf`): one whose bytes are not UTF-8 starts nothing, and the daemon
tells the command that began it why, on the line that names it, answering 1, where reading it as
unset would run `sh`, or resume nowhere. A resume reads SHELL, and HOME only when its saved
directory is gone, and an attach's daemon reads SHELL to start a new session without a command,
and says in its log that the session did not start, and why. An attach that would start one
refuses such a SHELL before it begins a daemon. -/
private def handedPathChecks (e : Env) : IO Unit := do
  let work := s!"{e.dir}/handed work"
  IO.FS.createDirAll work
  IO.FS.createDirAll s!"{e.dir}/logs"
  let unreadable (name : String) : List UInt8 := (rawEntry name [0x2F, 0xFF]).toList
  let path := "PATH=/usr/bin:/bin".toUTF8.data.toList
  let shell := "SHELL=/bin/sh".toUTF8.data.toList
  let refusal (name : String) : Linger.Session.Start.Report :=
    .failed Linger.Os.Answer.notDone.code.toUInt8 (Linger.Os.Env.unreadableWhy name).toUTF8.toList
  let save (name dir : String) : IO ByteArray := do
    let bytes := Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 20 2, dir, [], none⟩
    IO.FS.writeBinFile s!"{e.dir}/{name}.ckpt" bytes
    return bytes
  let kept (name : String) (bytes : ByteArray) : IO Bool := do
    return (← e.info name "pid").isNone &&
        (← IO.FS.readBinFile s!"{e.dir}/{name}.ckpt").toList == bytes.toList
  try
    let shellSaved ← save "hsh" work
    let (shellTold, _, _) ←
      handed e s!"{e.dir}/logs/hsh.start-check" s!"{e.dir}/hsh.err" s!"{e.dir}/hsh.sock"
          [path, unreadable "SHELL"]
          #["__resume", s!"{e.dir}/logs/hsh.start-check", "hsh", "hsh", work, "cli"]
    expect (shellTold == some (some (refusal "SHELL")) && (← kept "hsh" shellSaved))
        s!"a resume whose handed SHELL is not UTF-8 starts nothing and answers why, 1 \
          ({repr shellTold})"
    let homeSaved ← save "hhm" s!"{e.dir}/handed gone"
    let (homeTold, _, _) ←
      handed e s!"{e.dir}/logs/hhm.start-check" s!"{e.dir}/hhm.err" s!"{e.dir}/hhm.sock"
          [path, shell, unreadable "HOME"]
          #["__resume", s!"{e.dir}/logs/hhm.start-check", "hhm", "hhm", work, "cli"]
    expect (homeTold == some (some (refusal "HOME")) && (← kept "hhm" homeSaved))
        s!"a resume whose directory is gone and whose handed HOME is not UTF-8 starts nothing \
          and answers why, 1 ({repr homeTold})"
    let (attachTold, attachEnded, attachSaid) ←
      handed e s!"{e.dir}/logs/hat.start-check" s!"{e.dir}/hat.err" s!"{e.dir}/hat.sock"
          [path, unreadable "SHELL"]
          #["__daemon", s!"{e.dir}/logs/hat.start-check", "hat", "hat", work, "cli"]
    expect
        (attachTold == some (some (refusal "SHELL")) && attachEnded &&
          !(← System.FilePath.pathExists s!"{e.dir}/hat.sock") &&
          attachSaid ==
            s!"linger: session 'hat' did not start: {Linger.Os.Env.unreadableWhy "SHELL"}\n")
        s!"an attach's daemon whose handed SHELL is not UTF-8 starts nothing, tells the attach \
          why, 1, and says why in its log ({repr attachTold}, {attachSaid.quote})"
    let entries := (← e.ptyEnvWith #["SHELL"]).push (rawEntry "SHELL" [0x2F, 0xFF])
    let (pid, fd) ←
      launch (spawnPtyGuarded 80 24 work e.bin #["attach", "hnew"] (env := some entries))
    let client : Client := { pid, fd }
    let output ← IO.mkRef ByteArray.empty
    let line := s!"linger: {Linger.Os.Env.unreadableWhy "SHELL"}"
    -- an attach that started a session draws a frame of it, which ends the wait too
    let _ ←
      client.awaitText output
          (fun seen => hasText seen line || hasBytes seen Terminal.Render.syncEnd) (what :=
          "the attach to refuse its SHELL")
    let shown := hasText (← output.get) line
    let rc ←
      if shown then
        client.reap
      else
        pure (-1)
    client.bye (sendDetach := !shown)
    expect (shown && rc == 1 && (← filesOf e "hnew").isEmpty)
        s!"an attach that would start a session refuses a SHELL that is not UTF-8 before it \
          begins a daemon (rc={rc})"
  finally
    e.killAll #["hsh", "hhm", "hat", "hnew"]
    -- what the checks left of their sessions, so that no later listing holds them
    for name in ["hsh", "hhm", "hat"] do
      for leftover in
        [s!"{e.dir}/{name}.ckpt", s!"{e.dir}/{name}.err", s!"{e.dir}/logs/{name}.start-check",
          s!"{e.dir}/logs/{name}.start-check.ticket"] do
        try
          IO.FS.removeFile leftover
        catch _ =>
          pure ()

/-- `start` runs an exact argv in a new session, in the caller's directory and environment,
each entry byte for byte, refuses a name a live or saved session holds, and leaves nothing behind
when the program cannot start: VERA's request N1. A daemon whose command stopped mid-handoff gives
up after one wait for more. -/
private def startChecks (e : Env) : IO Unit := do
  let work := s!"{e.dir}/start work"
  IO.FS.createDirAll work
  let (rc, err) ←
    startIn e work #[("CANARY", none), ("MARK", some "m1")]
        #["st1", "/bin/sh", "-c", "pwd; env; printf '%s\\n' \"$1\"; exec cat", "sh", "$(touch t)"]
  let shown ← e.awaitCapture "st1" "$(touch t)"
  let history ← e.out #["capture", "--history", "st1"]
  expect
      (rc == 0 && err.isEmpty && shown && has history work && has history "MARK=m1" &&
        has history "LINGER_SESSION=st1" &&
        !(← System.FilePath.pathExists s!"{work}/t"))
      s!"start runs its argv exactly, in the caller's directory and environment (rc={rc})"
  let pid ← e.info "st1" "pid"
  -- the program's environment is exactly the caller's, without linger's own variables and with
  -- the terminal's and the session's, its own NOTIFY_SOCKET in place of the caller's; the shell
  -- that writes it out may add its own few
  let envFile := s!"{work}/env.out"
  let callers := ["PATH=/usr/bin:/bin", "SHELL=/bin/sh", "CANARY=c2"]
  let caller :=
    callers ++
      [s!"LINGER_DIR={e.dir}", s!"LINGER_TMUX_CALLS={work}/calls", "NOTIFY_SOCKET=/run/caller.sock"]
  guardEntries "linger start st0" work (caller.map (·.toUTF8.data.toList))
  let exact ←
    IO.Process.output
        { cmd := "/usr/bin/env",
          args :=
            #["-i"] ++ caller.toArray ++
              #[e.bin, "start", "st0", "/bin/sh", "-c", "exec env > \"$1\"", "sh", envFile],
          cwd := some work }
  let (envRc, _, _) ← e.cli #["wait", "st0"]
  let seen :=
    ((← IO.FS.readFile envFile).splitOn "\n").filter fun line =>
      !line.isEmpty && !["PWD=", "OLDPWD=", "SHLVL=", "_="].any (line.startsWith ·)
  let expected :=
    callers ++
      ["LINGER_SESSION=st0", "TERM=xterm-256color", "COLORTERM=truecolor", "TERM_PROGRAM=linger",
        s!"TERM_PROGRAM_VERSION={Terminal.Mediation.versionNumber}",
        s!"NOTIFY_SOCKET={e.dir}/st0.notify"]
  expect
      (exact.exitCode == 0 && envRc == 0 && seen.length == expected.length &&
        expected.all seen.contains)
      s!"start passes the caller's environment exactly, without linger's own variables and \
        with TERM*, COLORTERM, LINGER_SESSION and the session's own NOTIFY_SOCKET ({seen})"
  -- a program that is no shell sees the caller's environment and nothing a shell between the
  -- caller and the daemon changed: of a caller with OLDPWD and IFS and without SHLVL, PWD or `_`,
  -- which bash, for one, adds, sets, drops or resets
  let probeFile := s!"{work}/probe.env"
  let probeCallers := callers ++ [s!"OLDPWD={e.dir}", "IFS=:"]
  let probeEntries :=
    probeCallers ++
      [s!"LINGER_DIR={e.dir}", s!"LINGER_TMUX_CALLS={work}/calls", "NOTIFY_SOCKET=/run/caller.sock"]
  guardEntries "linger start st2" work (probeEntries.map (·.toUTF8.data.toList))
  let probed ←
    IO.Process.output
        { cmd := "/usr/bin/env",
          args :=
            #["-i"] ++ probeEntries.toArray ++
              #[e.bin, "start", "st2", (← IO.appPath).toString, "--env-probe", probeFile],
          cwd := some work }
  let (probeRc, _, _) ← e.cli #["wait", "st2"]
  let probeSeen ←
    try
      pure (((← IO.FS.readFile probeFile).splitOn "\x00").filter (!·.isEmpty))
    catch _ =>
      pure []
  let probeExpected :=
    probeCallers ++
      ["LINGER_SESSION=st2", "TERM=xterm-256color", "COLORTERM=truecolor", "TERM_PROGRAM=linger",
        s!"TERM_PROGRAM_VERSION={Terminal.Mediation.versionNumber}",
        s!"NOTIFY_SOCKET={e.dir}/st2.notify"]
  expect
      (probed.exitCode == 0 && probeRc == 0 && probeSeen.length == probeExpected.length &&
        probeExpected.all probeSeen.contains)
      s!"a program that is no shell sees exactly the caller's environment, without linger's own \
        variables and with the session's, whatever the shell that started its daemon passed on \
        ({probeSeen})"
  -- each entry of the command's environment reaches the program byte for byte, one with no `=`,
  -- one with nothing before its `=` and one that is not UTF-8 among them, which no Lean string
  -- holds; a command started with exactly these, as a terminal starts a program
  let oddFile := s!"{work}/odd.env"
  let odd : List (List UInt8) :=
    ["BARE".toUTF8.data.toList, "=value".toUTF8.data.toList, [0x4C, 0x3D, 0xFF, 0xFE]]
  let oddEnv :=
    (← e.ptyEnvWith #[s!"LINGER_TMUX_CALLS={work}/calls"]) ++ (odd.map List.toByteArray).toArray
  let (oddPid, oddFd) ←
    launch
        (spawnPtyGuarded 80 24 work e.bin
          #["start", "st3", (← IO.appPath).toString, "--env-probe", oddFile] (env := some oddEnv))
  let oddStart : Client := { pid := oddPid, fd := oddFd }
  let oddRc ← oddStart.awaitExit "the start of a command whose environment holds odd entries"
  oddStart.bye (sendDetach := false)
  let (oddWaitRc, _, _) ← e.cli #["wait", "st3"]
  let oddSeen ←
    try
      pure (((← IO.FS.readBinFile oddFile).data.toList.splitOn 0).filter (!·.isEmpty))
    catch _ =>
      pure []
  expect (oddRc == 0 && oddWaitRc == 0 && odd.all oddSeen.contains)
      s!"a program sees each entry of its command's environment byte for byte, one with no =, \
        one with nothing before it and one that is not UTF-8 among them ({oddSeen.length} \
        entries, rc={oddRc})"
  -- a command stopped mid-handoff, as SIGSTOP leaves one, holds its end of the daemon's descriptor
  -- 3 open and writes no more: the daemon gives up after one wait for more, `handedWaitMs`, says
  -- why and ends, and never waits on it for good
  let stalledErr := s!"{work}/stalled.err"
  let stalled ←
    spawnGuarded
        { cmd := "/bin/sh",
          args :=
            #["-c",
              "exec 3<&0 </dev/null 2>\"$1\"; exec \"$0\" __handed __daemon \"$2\" stalled \
                stalled / x",
              e.bin, stalledErr, s!"{work}/stalled.report"],
          env := e.procEnv, stdin := .piped, stdout := .null, stderr := .null }
  let (stalledIn, stalled) ← stalled.takeStdin
  let began ← IO.monoMsNow
  stalledIn.write ((Linger.Session.Start.handedHeader 1).toUTF8.push 0)
  stalledIn.flush
  let stalledRc ← awaitProcess stalled "a daemon whose command stopped mid-handoff to end"
  let waited := (← IO.monoMsNow) - began
  -- the writer's last use: its end stays open until the daemon has ended
  stalledIn.flush
  let said ← IO.FS.readFile stalledErr
  expect
      (stalledRc.isSome && stalledRc != some 0 && Linger.Session.process.handedWaitMs ≤ waited &&
        has said "descriptor 3 holds no environment a command handed this daemon")
      s!"a daemon whose command stopped mid-handoff gives up after its wait for more, says why \
        and ends ({stalledRc}, {waited} ms: {said.trimAscii})"
  let (liveRc, liveErr) ← startIn e work #[] #["st1", "true"]
  expect (liveRc == 1 && has liveErr "is running" && (← e.info "st1" "pid") == pid)
      "start refuses a name a live session holds, and says so"
  let savedPath := s!"{e.dir}/stsv.ckpt"
  let saved := Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 20 2, work, [], none⟩
  IO.FS.writeBinFile savedPath saved
  let (savedRc, savedErr) ← startIn e work #[] #["stsv", "true"]
  expect
      (savedRc == 1 && has savedErr "is saved" && (← e.info "stsv" "pid").isNone &&
        (← IO.FS.readBinFile savedPath).toList == saved.toList)
      "start refuses a name a saved session holds, without resuming it"
  IO.FS.removeFile savedPath
  -- `wait` answers as a program ends, before its daemon has saved the session and gone, and the
  -- listing shows an ended session as saved only then: the listing the failed starts must leave
  -- as it is, is the one those daemons leave
  let settled ←
    await "st0, st2 and st3 to list as saved, their daemons gone" do
        let records := listingRecords (← e.out #["ls", "--porcelain"])
        return ["st0", "st2", "st3"].all fun name =>
            records.any fun r =>
              r.lookup "name" == some name && r.lookup "state" == some "resumable"
  let before ← listed e
  -- each start answers once nothing of its session is left, so the files are looked at at once
  let (missingRc, missingErr) ← startIn e work #[] #["stm", "linger-no-such-program-42"]
  let missingLeft ← filesOf e "stm"
  let (deniedRc, deniedErr) ← startIn e work #[] #["stn", "/etc/passwd"]
  let deniedLeft ← filesOf e "stn"
  let after ← listed e
  expect
      (missingRc == 127 && has missingErr "not found" && deniedRc == 126 &&
        has deniedErr "cannot be run" &&
        settled &&
        before == after &&
        missingLeft.isEmpty &&
        deniedLeft.isEmpty)
      s!"a program that cannot start returns 127 or 126 and leaves nothing behind once it \
        answers ({missingRc}, {deniedRc}, {before}, {after}, {missingLeft}, {deniedLeft})"
  -- a session whose first save fails, as one on a full disk does: its checkpoint's temporary file
  -- is a directory, which no save replaces. A start waits for no save (`one_owner`), so its
  -- program runs, leaving its mark, and its session tells that its save failed (`saves_told`)
  let unsavedTmp := s!"{e.dir}/stu.ckpt.tmp"
  IO.FS.createDirAll unsavedTmp
  let unsavedMark := s!"{work}/stu ran"
  let (unsavedRc, unsavedErr) ←
    startIn e work #[] #["stu", "/bin/sh", "-c", "touch \"$0\"; exec cat", unsavedMark]
  let unsavedRan ← awaitPath unsavedMark
  let unsavedTold ←
    await "the daemon of stu to say that a save failed"
        (return (← e.info "stu" "savefailed") == some "true")
  let unsavedLogged := has (← e.log "stu") "checkpoint save failed"
  let unsavedKept ← System.FilePath.pathExists s!"{e.dir}/stu.ckpt"
  e.killAll #["stu"]
  IO.FS.removeDirAll unsavedTmp
  expect
      (unsavedRc == 0 && unsavedErr.isEmpty && unsavedRan && unsavedTold && unsavedLogged &&
        !unsavedKept)
      s!"a start whose first save fails starts all the same: it returns 0, its program runs, and \
        its session tells that a save failed, as its log does, and keeps no checkpoint \
        ({unsavedRc}, ran={unsavedRan}, told={unsavedTold}, logged={unsavedLogged}, \
        kept={unsavedKept}: {unsavedErr.trimAscii})"
  -- …and an attach that creates such a session attaches to it, as start starts one, and its
  -- session tells that its save failed
  let attachTmp := s!"{e.dir}/atu.ckpt.tmp"
  IO.FS.createDirAll attachTmp
  let client ← e.spawn #["attach", "atu"]
  let (attachShown, attachTold) ←
    try
      let shown ← client.awaitFrame "the attach that creates atu to draw its first frame"
      let told ←
        await "the daemon of atu to say that a save failed"
            (return (← e.info "atu" "savefailed") == some "true")
      pure (shown, told)
    finally
      client.bye
  let attachLogged := has (← e.log "atu") "checkpoint save failed"
  let attachKept ← System.FilePath.pathExists s!"{e.dir}/atu.ckpt"
  e.killAll #["atu"]
  IO.FS.removeDirAll attachTmp
  expect (attachShown && attachTold && attachLogged && !attachKept)
      s!"an attach that creates a session whose first save fails attaches to it, as start starts \
        one, and its session tells that a save failed, as its log does, and keeps no checkpoint \
        (shown={attachShown}, told={attachTold}, logged={attachLogged}, kept={attachKept})"
  -- …and one that would create a session whose program cannot start, its shell a file that does
  -- not exist: the attach says its daemon's line, returning 127 as `env` does, and that daemon,
  -- having told it, leaves nothing of the session, its log included, by the time the attach
  -- answers; its socket listens before the program starts, so the attach may reach it first and
  -- be hung up on, and then looks at the name again, which begins no other daemon
  -- (`starts_once`), and reads its daemon's report
  let missingShell := s!"{e.dir}/no-such-shell-42"
  let shellLine := s!"linger: session 'atx' did not start: {missingShell}: not found"
  let shellClient ← e.spawnEnv #[s!"SHELL={missingShell}"] #["attach", "atx"]
  let (shellTold, shellEnded) ←
    try
      let told ← shellClient.awaitNeedle shellLine
      if told then
        pure (told, ← shellClient.awaitEnding "the attach that would create atx to end")
      else
        pure (told, none)
    finally
      shellClient.bye (sendDetach := false)
  let shellLogged ← System.FilePath.pathExists s!"{e.dir}/logs/atx.log"
  let shellLeft ← filesOf e "atx"
  if shellEnded.isNone then
    e.killAll #["atx"]
  expect (shellTold && shellEnded == some (.exited 127) && shellLeft.isEmpty && !shellLogged)
      s!"an attach that would create a session whose program cannot start says why on its \
        daemon's line, returns 127 and leaves nothing behind, its log included ({shellTold}, \
        {repr shellEnded}, {shellLeft}, logged={shellLogged})"
  -- a start of a name that is no key, whose session a fresh ID then holds (`Names.claim`), and
  -- whose program cannot start: it says why, returning 127 as `env` does, and once it answers
  -- nothing of the session is left, the name's entry, the ID's log and its locks included
  let freshName := "fresh id"
  -- st1 runs on, and saves as it likes, so its files are left out
  let unshared := fun (files : List String) =>
    files.filter fun file => !((System.FilePath.mk file).fileName.getD "").startsWith "st1."
  let freshBefore := unshared (← stateFiles e)
  let (freshRc, _, freshErr) ← e.cli #["start", freshName, s!"{e.dir}/no-such-program-42"]
  let freshAfter := unshared (← stateFiles e)
  expect
      (freshRc == 127 && has freshErr s!"linger: session '{freshName}' did not start: " &&
        freshAfter == freshBefore)
      s!"a start of a name that is no key whose program cannot start returns 127, says why and \
        leaves nothing behind once it answers, its name's entry and its fresh ID's files \
        included ({freshRc}, left {freshAfter.filter (!freshBefore.contains ·)}, gone \
        {freshBefore.filter (!freshAfter.contains ·)}: {freshErr.trimAscii})"
  -- a directory the daemon cannot enter: the command runs in it, and takes its search
  -- permission away first
  let locked := s!"{e.dir}/start locked"
  IO.FS.createDirAll locked
  let root := (← Os.Shell.getuid) == 0
  let lockedRun ←
    outputGuarded
        { cmd := "/bin/sh", args := #["-c", "chmod 000 . && exec \"$0\" start stc true", e.bin],
          env := e.procEnv, cwd := some locked }
  let lockedLeft ← filesOf e "stc"
  discard <| IO.Process.output { cmd := "chmod", args := #["755", locked] }
  expect
      (root ||
        lockedRun.exitCode == 125 && has lockedRun.stderr "cannot enter" && lockedLeft.isEmpty)
      s!"start in a directory it cannot enter returns 125 and leaves nothing behind once it \
        answers ({lockedRun.exitCode}, {lockedLeft})"
  e.killAll #["st1"]
  let (runRc, _, runErr) ← e.cli #["run", "st-run", "true"]
  let (shortRc, _, shortErr) ← e.cli #["r", "st-run"]
  let (_, _, unknown) ← e.cli #["no-such-word"]
  let (infoRc, _, _) ← e.cli #["ls", "--porcelain", "st-run"]
  expect
      (runRc == 2 && shortRc == 2 && runErr == unknown && shortErr == unknown &&
        !has runErr "removed" &&
        infoRc == 127)
      s!"run is no command: the usage error any unknown word gets, and it starts nothing \
        ({runRc}, {shortRc}, {infoRc})"

/-- A shell probe of the state its process would pass on, which opens no descriptor: `open` lists
the descriptors from 3 to 64 open in it, each found by the `test -e /dev/fd/<n>` builtin, which
stats the descriptor itself (through `/proc/self/fd` on Linux, `fdesc` on macOS), and `int` is
`scripts/verify.sh`'s SIGINT probe, 9 when SIGINT reaches a fresh shell and 7 when it is ignored or
blocked. -/
private def stateProbe : String :=
  "n=3; open=; while [ \"$n\" -le 64 ]; do if [ -e \"/dev/fd/$n\" ]; then open=\"$open $n\"; fi; " ++
    "n=$((n + 1)); done; /bin/sh -c 'trap \"exit 9\" INT; kill -s INT $$; exit 7'; int=$?; " ++
    "printf 'open:%s\\nint:%s\\n' \"$open\" \"$int\""

/-- The value after `key:` on the first line of `text` that starts with it. -/
private def reported (text key : String) : Option String :=
  (lines text).findSome? fun line => (line.dropPrefix? s!"{key}:").map (·.toString)

/-- `text`'s lines on one line, for a check's name. -/
private def oneLine (text : String) : String :=
  String.intercalate "; " (lines text.trimAscii.toString)

/-- A session's program starts from its start request alone, not from how `start` itself was
started. The command here ignores SIGINT and SIGQUIT, as a shell's `&` job without job control does,
and holds descriptor 3 on its output pipe and 12 on its errors pipe, as bash's `exec 3>&1 12>&2`
leaves them; its own probe shows both. Its daemon must hold neither pipe, so a reader of the
command's output sees the end once `start` returns, and a reader of its errors too where the daemon
closes what it was left from 10 up, which it reads in Linux's `/proc` (without it that check says
SKIP), and the session's program must find no descriptor from 3 to 64 open and SIGINT able to reach
it. On Linux the program's `/proc` entry shows it, after it `exec`s `sleep`, with no signal ignored
or blocked, only descriptors 0, 1 and 2, all its terminal, and the opt-out of transparent huge pages
its daemon holds cleared; without `/proc` those three checks say SKIP once the probe's part of each
holds, and the last also on a kernel without transparent huge pages. -/
private def cleanChecks (e : Env) : IO Unit := do
  let out := s!"{e.dir}/fresh.out"
  let parent :=
    "trap '' INT QUIT; exec 3>&1 12>&2; " ++ stateProbe ++
      " > \"$2.parent\"; exec \"$0\" start fresh /bin/sh -c \"$1\" sh \"$2\""
  let program := stateProbe ++ " > \"$1.part\" && mv \"$1.part\" \"$1\"; exec sleep 600"
  let child ←
    spawnGuarded
        { cmd := "/bin/bash", args := #["-c", parent, e.bin, program, out],
          env := e.procEnv.push ("BASH_ENV", none), stdin := .null, stdout := .piped,
          stderr := .piped }
  let output ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let errors ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  let rc ← waitOrKill child hangMs
  let released ← await "the parent's output to end" (IO.hasFinished output)
  let measuredFds ← System.FilePath.pathExists "/proc/self/fdinfo"
  let releasedHigh ←
    if measuredFds then
      await "the parent's errors to end" (IO.hasFinished errors)
    else
      pure false
  let fixture ← readText s!"{out}.parent"
  let mut why := ""
  if ← IO.hasFinished errors then
    why := (← IO.wait errors).toOption.getD ""
  let held := ((reported fixture "open").getD "").splitOn " "
  expect
      (rc == some 0 && held.contains "3" && held.contains "12" &&
        reported fixture "int" == some "7")
      s!"a start from a command that ignores SIGINT and holds descriptors 3 and 12 starts its \
        session ({rc}; {oneLine fixture}; {oneLine why})"
  expect released
      "the daemon holds no descriptor of the command that started it: that command's output ends \
        once start returns"
  expectMeasured measuredFds (!measuredFds || releasedHigh)
      "the daemon closes each descriptor from 10 up the command that started it left it: that \
        command's errors end once start returns"
  let shown ← await s!"{out} to exist" (System.FilePath.pathExists out)
  let saw ← readText out
  let probeClear := shown && reported saw "open" == some ""
  let interrupts := shown && reported saw "int" == some "9"
  let measured ← System.FilePath.pathExists "/proc/self/status"
  let entry := s!"/proc/{((← e.info "fresh" "pid").getD "").trimAscii}"
  -- the program's state once it is `sleep`, which changes none of it
  let slept ←
    if measured then
      await "the session's program to be `sleep`"
          (return (← readText s!"{entry}/cmdline").startsWith "sleep")
    else
      pure false
  let status ←
    if slept then
      readText s!"{entry}/status"
    else
      pure ""
  let masks :=
    ["SigIgn", "SigBlk"].map fun key => ((reported status key).getD "").trimAscii.toString
  let signalsClear := slept && masks.all fun mask => !mask.isEmpty && mask.all (· == '0')
  let fds ←
    if slept then
      do
        let names := (← System.FilePath.readDir s!"{entry}/fd").map (·.fileName)
        pure (names.qsort (· < ·)).toList
    else
      pure []
  let targets ←
    fds.mapM fun fd => do
        try
          pure (← IO.FS.realPath s!"{entry}/fd/{fd}").toString
        catch _ =>
          pure ""
  let terminal := targets.head?.filter (·.startsWith "/dev/pts/")
  let onTerminal := terminal.isSome && targets.all (some · == terminal)
  expectMeasured measured (probeClear && (!measured || fds == ["0", "1", "2"] && onTerminal))
      s!"the session's program starts with descriptors 0, 1 and 2 alone, on its terminal \
        ({oneLine saw}; {fds}; {targets})"
  expectMeasured measured (interrupts && (!measured || signalsClear))
      s!"the session's program starts with no signal ignored or blocked: SIGINT reaches it \
        ({oneLine saw}; {masks})"
  let unshown ← hugePagesUnshown
  let huge := if slept then procField status "THP_enabled" else none
  expectMeasured unshown.isNone (shown && (unshown.isSome || huge == some "1"))
      s!"the session's program starts with the opt-out of transparent huge pages its daemon holds \
        cleared: THP_enabled 1 ({hugePagesSaid unshown s!"{huge}"})"
  e.killAll #["fresh"]
  discard <| await "the parent's output to end" (IO.hasFinished output)

/-- An ended session is a result: it stays listed with how its program ended and what it left on
the screen, `start` refuses its name, and `kill` discards it, after which `wait` still answers
from the name's end record. A session whose program a signal from outside linger ended is no
result but a session to resume (`Event.ends`): it stays listed, resumable, with the signal and
nothing new to see, `start` refuses its name and runs nothing, and `kill` discards it, keeping its
end record, so that `wait` answers 128 plus the signal. -/
private def endedChecks (e : Env) : IO Unit := do
  let work := s!"{e.dir}/ended work"
  IO.FS.createDirAll work
  -- the marker is an expansion, so only the program's output, not an echo, can show it
  let (okRc, _) ← startIn e work #[] #["end-ok", "/bin/sh", "-c", "echo DONE-$((6*7))"]
  let (badRc, _) ← startIn e work #[] #["end-bad", "/bin/sh", "-c", "echo FAILED-$((6*7)); exit 3"]
  let (sigRc, _) ← startIn e work #[] #["end-sig", "/bin/sh", "-c", "kill -TERM $$"]
  let ended ←
    await "end-ok and end-bad to be listed as ended, and end-sig as resumable" do
        return (← e.state "end-ok") == .exitedOk && (← e.state "end-bad") == .exitedBad &&
            (← e.state "end-sig") == .resumable
  expect
      (okRc == 0 && badRc == 0 && ended && (← e.field "end-ok" "exit") == some "0" &&
        (← e.field "end-bad" "exit") == some "3" &&
        (← e.field "end-ok" "state") == some "resumable")
      "an ended session stays listed, saved, with how its program ended"
  expect
      (sigRc == 0 && ended && (← e.field "end-sig" "signal") == some "15" &&
        (← e.field "end-sig" "state") == some "resumable" &&
        (← e.attention "end-sig") == .none)
      "a session whose program a signal from outside linger ended stays listed, resumable, with \
        the signal and nothing new to see"
  -- a reader of each name's end record reads the last record its daemon saved, whole
  let recordOf (name : String) : IO (Option (List UInt8)) := do
    return ((← (IO.FS.readBinFile s!"{e.dir}/{name}.end").toBaseIO).toOption.map (·.toList))
  let records ← ["end-ok", "end-bad", "end-sig"].mapM recordOf
  let saved :=
    [Linger.Session.Outcome.exited 0, .exited 3, .signaled 15].map fun o =>
      some (Linger.Session.Record.encode (.ended o))
  expect (ended && records == saved)
      s!"each ended session's end record holds exactly the record of its ending, byte for byte \
        ({records})"
  let human := lines (← e.out #["ls"])
  let says := fun (name detail : String) =>
    human.any fun row => has row s!" {name} " && has row detail
  expect
      (says "end-ok" "ended (status 0)" && says "end-bad" "ended (status 3)" &&
        says "end-sig" "(resumable, killed by signal 15)")
      s!"the listing says how each ended session's program ended, and that one a signal ended \
        is resumable ({human})"
  -- every ending nobody saw is news, and the endings share one place, in name order
  let order := human.filterMap fun row => ["end-bad", "end-ok"].find? (has row s!" {·} ")
  expect
      (order == ["end-bad", "end-ok"] &&
        (human.filter fun row => ["end-bad", "end-ok"].any (has row s!" {·} ")).all fun row =>
          row.startsWith (String.singleton (Linger.Display.Status.mark .unread)))
      s!"the listing shows each ending nobody saw as news, the endings in name order ({order})"
  let (sumRc, summary, _) ← e.cli #["ls", "--summary"]
  let attentions :=
    (Verify.Harness.records (← e.out #["ls", "--porcelain"])).filterMap fun kv =>
      if kv.1 == "attention" then some (Linger.Display.Status.ofAttentionName kv.2) else none
  expect
      (sumRc == 0 && attentions.count .unread ≥ 2 &&
        summary == Linger.Display.Status.summary attentions ++ "\n")
      s!"the attention summary counts every ending nobody saw ({summary})"
  let (capRc, capOut, _) ← e.cli #["capture", "end-bad"]
  expect (capRc == 0 && has capOut "FAILED-42") "capture shows what an ended program left"
  let savedPath := s!"{e.dir}/end-bad.ckpt"
  -- read as a value, so a missing checkpoint is a failed check rather than an exception
  let saved ← (IO.FS.readBinFile savedPath).toBaseIO
  let (startRc, startErr) ← startIn e work #[] #["end-bad", "true"]
  expect
      (startRc == 1 && has startErr "ended (status 3)" && has startErr "kill it to discard it" &&
        saved.isOk &&
        (← (IO.FS.readBinFile savedPath).toBaseIO).toOption.map (·.toList) ==
          saved.toOption.map (·.toList) &&
        (← e.state "end-bad") == .exitedBad)
      s!"start refuses an ended session's name, saying how it ended ({startErr})"
  let (killRc, _, _) ← e.cli #["kill", "end-bad"]
  let (goneRc, _, _) ← e.cli #["capture", "end-bad"]
  let (waitRc, _, _) ← e.cli #["wait", "end-bad"]
  expect
      (killRc == 0 && !(← listed e).contains "end-bad" && goneRc == 127 && waitRc == 3 &&
        (← e.state "end-ok") == .exitedOk)
      s!"kill discards an ended session, and wait still answers from its record \
        ({killRc}, {goneRc}, {waitRc})"
  -- a session to resume runs its program again only at a writable attach or a resume: `start`
  -- refuses its name, runs nothing and leaves its checkpoint as it was
  let sigPath := s!"{e.dir}/end-sig.ckpt"
  let sigSaved ← (IO.FS.readBinFile sigPath).toBaseIO
  let marker := s!"{e.dir}/end-sig.started"
  let (sigStartRc, sigStartErr) ←
    startIn e work #[] #["end-sig", "/bin/sh", "-c", ": > \"$1\"", "sh", marker]
  expect
      (sigStartRc == 1 && has sigStartErr "session 'end-sig' is saved (killed by signal 15)" &&
        has sigStartErr "attach to resume it" &&
        !(← System.FilePath.pathExists marker) &&
        sigSaved.isOk &&
        (← (IO.FS.readBinFile sigPath).toBaseIO).toOption.map (·.toList) ==
          sigSaved.toOption.map (·.toList) &&
        (← e.state "end-sig") == .resumable)
      s!"start refuses the name of a session to resume, saying how its program ended, and runs \
        nothing ({sigStartErr})"
  -- `kill` discards it and keeps its end record, from which `wait` answers 128 + 15
  let (sigKillRc, _, _) ← e.cli #["kill", "end-sig"]
  let (sigWaitRc, _, sigWaitErr) ← e.cli #["wait", "end-sig"]
  expect
      (sigKillRc == 0 && !(← System.FilePath.pathExists sigPath) &&
        (← System.FilePath.pathExists s!"{e.dir}/end-sig.end") &&
        !(← listed e).contains "end-sig" &&
        sigWaitRc == 128 + 15 &&
        has sigWaitErr "killed by signal 15")
      s!"kill discards a session to resume, and wait answers 128 + 15 from its record \
        ({sigKillRc}, {sigWaitRc}: {sigWaitErr.trimAscii})"
  e.killAll #["end-ok"]
  expect ((← listed e).all fun name => !name.startsWith "end-")
      "kill discards every ended session it names"

/-- A session whose program a signal from outside linger ended is saved to resume though a client
saw it end (`Event.ends`). SIGKILL to the program of a session a client is attached to ends the
client with 128 + 9, saying how the program ended, and the session's daemon, which waits out no
drain (`Process.drainTimeoutMs`), is gone, and the session reads resumable, its program run once, as
an ending its daemon saves with no more writes than one nobody saw; it lists the signal, with
nothing new to see; a read-only attach shows it and tells how its program ended, keeping it saved;
and a writable attach resumes it. -/
private def interruptedChecks (e : Env) : IO Unit := do
  let name := "int-kill"
  let runs := s!"{e.dir}/{name}.runs"
  let ckpt := s!"{e.dir}/{name}.ckpt"
  -- each run of the program adds a line to `runs`
  let runCount : IO Nat := do
    let text := ((← (IO.FS.readFile runs).toBaseIO).toOption.getD "")
    return ((text.splitOn "\n").filter (!·.isEmpty)).length
  let (startRc, _, _) ←
    e.cli
        #["start", name, "/bin/sh", "-c", "echo run >> \"$1\"; echo INT-$((6*7)); exec sleep 600",
          "sh", runs]
  let ran ←
    await s!"{name} to run once" do
        return (← runCount) == 1 && (← e.info name "pid").isSome
  let client ← e.spawn #["attach", name] 80 24
  try
    let shown ← client.awaitNeedle "INT-42"
    let attached ← e.awaitClients name 1
    let some daemon ← e.daemon name | throw (IO.userError s!"no daemon of {name} to pin")
    let some program ← e.program name | throw (IO.userError s!"no program of {name} to pin")
    let (killed, gone, took) ←
      try
        let t0 ← IO.monoMsNow
        let killed ← program.signal Os.Shell.sigkill
        let gone ←
          await s!"the daemon of {name} to end" do
              return !(← daemon.alive) || (← hasEnded daemon.pid)
        pure (killed, gone, (← IO.monoMsNow) - t0)
      finally
        program.close
        daemon.close
    let told ← drainStr client.fd hangMs
    let code ← client.awaitExit
    expect
        (startRc == 0 && ran && shown && attached && killed && has told "killed by signal 9" &&
          code == 128 + 9)
        s!"a client attached to a session whose program SIGKILL ended says how it ended and \
          exits 128 + 9 ({code}: {told.trimAscii})"
    expect
        (gone && (← e.state name) == .resumable && (← runCount) == 1 &&
          (← System.FilePath.pathExists ckpt))
        s!"SIGKILL to its program ends the daemon of a session a client saw end, and the session \
          reads resumable, its program run once ({took} ms)"
  finally
    client.bye (sendDetach := false)
  let row := (lines (← e.out #["ls"])).find? (has · s!" {name} ")
  expect
      ((← e.field name "signal") == some "9" && (← e.field name "state") == some "resumable" &&
        (← e.attention name) == .none &&
        row.any (has · "(resumable, killed by signal 9)"))
      s!"a session a client saw a signal end lists the signal, resumable, with nothing new to see \
        ({row})"
  let viewer ← e.spawn #["attach", "--read-only", name] 80 24
  try
    let viewed ← viewer.awaitNeedle "INT-42"
    viewer.detach
    let told ← drainStr viewer.fd hangMs
    let code ← viewer.awaitExit
    expect
        (viewed && has told "killed by signal 9" && code == 128 + 9 &&
          (← System.FilePath.pathExists ckpt) &&
          (← e.state name) == .resumable &&
          (← runCount) == 1)
        s!"a read-only attach shows a session to resume, says how its program ended and keeps it \
          saved, running nothing ({code}: {told.trimAscii})"
  finally
    viewer.bye (sendDetach := false)
  let typist ← e.spawn #["attach", name] 80 24
  try
    let resumedShown ← typist.awaitNeedle "INT-42"
    let resumed ← await s!"{name} to run again" (return (← e.info name "pid").isSome)
    expect (resumedShown && resumed)
        "a writable attach resumes a session a signal from outside linger ended"
    typist.detach
    discard <| typist.awaitExit
  finally
    typist.bye (sendDetach := false)
    e.killAll #[name]

/-- A program whose terminal is in raw mode reads every byte linger writes to it, one for one and
in order (`Pty.Delivers`): the program sets raw mode, says so, and copies each byte it reads to a
file, and `send -` sends it every byte value, the control bytes, DEL and bytes that are no UTF-8
among them, then the same in reverse order. -/
private def rawChecks (e : Env) : IO Unit := do
  let file := s!"{e.dir}/raw.input"
  let (rc, _, _) ←
    e.cli
        #["start", "raw", "/bin/sh", "-c", "stty raw -echo; printf ready; exec cat > \"$1\"", "sh",
          file]
  let ready ←
    await "capture of raw to show ready" (return has (← e.out #["capture", "raw"]) "ready")
  let every := (List.range 256).map UInt8.ofNat
  let payload := ByteArray.mk (every ++ every.reverse).toArray
  let sent ← sendBytes e "raw" payload
  let readBack : IO ByteArray := do
    return ((← (IO.FS.readBinFile file).toBaseIO).toOption).getD ByteArray.empty
  let arrived ←
    await s!"the raw program to read {payload.size} bytes" (return (← readBack).size ≥ payload.size)
  let got := (← readBack).toList
  let differs :=
    ((got.zip payload.toList).findIdx? fun (a, b) => a != b).getD (min got.length payload.size)
  expect (rc == 0 && ready && sent == some 0 && arrived && got == payload.toList)
      s!"a program in raw mode reads every byte send - sends it, one for one ({got.length} of \
        {payload.size} bytes, the same up to byte {differs})"
  e.killAll #["raw"]

/-- Send `last`, which ends its program, a shell, to the session `name` as standard input, and once
the session's daemon is gone go on with `more` and end the input: whether the daemon went while the
input was open, and how the send ended, its exit status and what it said. -/
private def sentAcrossEnd (e : Env) (name last more : String) :
    IO (Bool × Option UInt32 × String) := do
  e.typeIn name #["true"]
  let some daemon ← e.daemonPid name | throw (IO.userError s!"no daemon answered for '{name}'")
  let (gone, send) ←
    do
      let (input, send) ← e.sending name
      input.putStr last
      input.flush
      let gone ←
        await s!"the daemon of '{name}', its shell exited, to be gone"
            (return !(← Os.Shell.alive daemon))
      -- the handle's last use: the send's input ends once it goes out of scope, after this, and one
      -- that ended before takes no more
      try
        input.putStr more
        input.flush
      catch _ =>
        pure ()
      pure (gone, send)
  return (gone, ← send.finish s!"the send of {last.quote} to {name} to end")

/-- In the cooked mode a terminal starts in, the line discipline turns ^C into SIGINT for the
foreground job, which never reads it: what an interactive shell relies on, and which the claim
the raw check exercises, `Pty.Delivers`, says nothing of. `send -` of ^C to the session `name`
interrupts its shell's foreground child, after which the line queued next is read and runs: the
typed line says `INTER""RUPTED-OK`, and only the executed output says `INTERRUPTED-OK`.

The child ANNOUNCES itself and the check waits for that rather than sleeping a fixed second, so a
slow host cannot make this look like a broken ^C. The extra check is a discriminator: "the child
never started" and "^C did not reach it" are different bugs, and separating them is what
identified the one environment that broke this assertion: a `&`-launched `./scripts/verify.sh`,
whose disabled SIGINT the session's program inherited until linger reset it (`cleanChecks` starts
a session from such a command). `scripts/verify.sh` still refuses that environment for the
processes the suites start themselves: see its "SIGINT must be deliverable" check, which holds
the probe, the measurement and the reasoning. -/
private def cookedChecks (e : Env) (name : String) : IO Unit := do
  e.typeIn name #["sh -c 'echo RUN\"\"NING-NOW $$; exec sleep 100'"]
  -- the child announces its pid, a whole line, which the typed line, `$$` unexpanded, never shows
  let announced : IO (Option UInt32) := do
    match (← e.out #["capture", name]).splitOn "RUNNING-NOW " with
    | _ :: rest :: _ =>
      let digits := rest.toList.takeWhile Char.isDigit
      if (rest.toList.drop digits.length).head? == some '\n' then
        return (String.ofList digits).toNat?.map UInt32.ofNat
      return none
    | _ =>
      return none
  let up ←
    await s!"a capture of {name} to show RUNNING-NOW and its pid" (return (← announced).isSome)
  expect up "send - the foreground child is up (the ^C below has something to interrupt)"
  let _ ← sendStdin e name "\x03"
  -- the line typed next waits for the shell, which reads it once the child it waits for ended
  let interrupted ←
    match ← announced with
    | some pid =>
      await s!"the foreground child {pid} of {name} to end on ^C" (hasEnded pid)
    | none =>
      pure false
  e.typeIn name #["echo", "INTER\"\"RUPTED-OK"]
  expect
      (interrupted &&
        (←
          await s!"a capture of {name} to show INTERRUPTED-OK"
              (return has (← e.out #["capture", name]) "INTERRUPTED-OK")))
      "send - carries ^C to a cooked terminal, whose line discipline interrupts the foreground \
        child, and the shell comes back"

/-- The agent suite: the one-shot verbs that see and drive a session. A program in raw mode reads
every byte `send -` sends it, one for one, `start` runs its program with its words, in the
caller's directory and with the caller's environment, and with none of the caller's ignored
signals or open descriptors, and an ended session's end record holds how its program ended. -/
def run : IO UInt32 :=
  Env.suite "agent" fun e => do
    startChecks e
    handedPathChecks e
    cleanChecks e
    endedChecks e
    interruptedChecks e
    for mode in ["eof", "timeout", "refused", "malformed", "exited", "utf8", "record", "cap"] do
      checkInfo e mode true
    checkInfo e "complete" false
    checkInfo e "empty" false
    -- ── info ──────────────────────────────────────────────────────────────────
    e.typeIn "ag" #["true"] -- upsert a headless session (default shell)
    let fresh := Linger.Session.bootVt none
    expect
        ((← e.info "ag" "cols") == some (toString fresh.colCount) &&
          (← e.info "ag" "rows") == some (toString fresh.rowCount))
        s!"headless session reports the {fresh.colCount}x{fresh.rowCount} default size"
    expect ((← e.info "ag" "alt") == some (toString false)) "alt is false outside a full-screen app"
    expect ((num (← e.info "ag" "cursorx")).isSome && (num (← e.info "ag" "cursory")).isSome)
        "cursor position is reported as numbers"
    expect ((num (← e.info "ag" "outseq")).isSome) "outseq is reported as a number"
    -- outseq moves when output happens — the change cursor
    let before := (num (← e.info "ag" "outseq")).getD 0
    e.typeIn "ag" #["echo", "MOVED"]
    expect
        (← await "the outseq of ag to grow" (return (num (← e.info "ag" "outseq")).getD 0 > before))
        "outseq increases after output"
    -- geometry follows an attached terminal. `Env.spawn` sets the winsize before
    -- exec, so the client's own startup `winsizeGet` already reads the size this
    -- check asks for.
    let attCols : UInt32 := 100
    let attRows : UInt32 := 30
    let cl ← e.spawn #["attach", "ag"] attCols attRows
    expect
        (←
          await s!"ag to take {attCols}x{attRows}" do
              return (← e.info "ag" "cols") == some (toString attCols) &&
                  (← e.info "ag" "rows") == some (toString attRows))
        "info reflects the attached terminal size"
    cl.bye -- detach, close, reap
    -- info against a missing session fails cleanly, quoting the name it looked for.
    let (irc, _, ierr) ← e.cli #["ls", "--porcelain", "nosuch"]
    expect (irc == 127 && has ierr "no session 'nosuch'")
        "ls on a missing session exits 127 with a message"
    -- A malformed daemon response must also fail. The fake server is this suite
    -- binary in a child mode, so the wire bytes and `maxPayload` come from
    -- `Linger.Session.Wire`.
    let badPath := s!"{e.dir}/malformed.sock"
    let badReady := s!"{e.dir}/malformed.ready"
    let self ← IO.appPath
    let badServer ←
      IO.Process.spawn
          { cmd := self.toString, args := #["--malformed-server", badPath, badReady],
            stdout := .null, stderr := .piped }
    unless (← awaitPath badReady) do
      throw (IO.userError "malformed-frame server did not become ready")
    let (mrc, _, merr) ← e.cli #["detach", "malformed"]
    let serverRc ← awaitProcess badServer "the malformed-frame server to end"
    expect (serverRc == some 0 && mrc == 1 && has merr "invalid response")
        "a malformed daemon response exits 1"
    -- So must a kill, whose first request, the daemon's `info`, the daemon answers malformed:
    -- only a daemon that does not answer it is asked again, on a connection of its own.
    let killReady := s!"{e.dir}/malformed-kill.ready"
    let killServer ←
      IO.Process.spawn
          { cmd := self.toString, args := #["--malformed-server", badPath, killReady],
            stdout := .null, stderr := .piped }
    unless (← awaitPath killReady) do
      throw (IO.userError "malformed-frame server did not become ready")
    let (krc, _, kerr) ← e.cli #["kill", "malformed"]
    let killRc ← awaitProcess killServer "the malformed-frame server to end"
    expect (killRc == some 0 && krc == 1 && has kerr "invalid response")
        s!"a malformed daemon response to a kill exits 1 (kill {krc} {kerr.quote})"
    -- ── capture ───────────────────────────────────────────────────────────────
    e.typeIn "ag" #["echo", "CAPTURED-MARKER"]
    -- the command's own output line, then the prompt after it: the shell is idle
    -- again, so the capture below sees everything it printed. `--history` leaves
    -- attention alone for the seen check.
    let _ ←
      await "a capture of ag to show CAPTURED-MARKER and then a prompt"
          (return outputThenPrompt (← e.out #["capture", "--history", "ag"]) "CAPTURED-MARKER")
    let (capRc, capOut, _) ← e.cli #["capture", "ag"]
    let lines := capOut.splitOn "\n"
    let rows := (num (← e.info "ag" "rows")).getD 0
    expect (capRc == 0 && lines.contains "CAPTURED-MARKER") "capture shows what the session printed"
    -- screenText is LF-terminated per row: split yields rows + one trailing ''
    expect (lines.length == rows + 1 && lines.getLast? == some "")
        "capture is exactly one line per row"
    -- capture marks the session seen (the porcelain unseen flag flips)
    expect
        ((← e.info "ag" "unseen") == some (toString false) &&
          num (← e.info "ag" "behind") == some 0)
        "capture marks the session seen"
    e.typeIn "ag" #["seq", "100"]
    expect (← await "ag to read unseen" (return (← e.info "ag" "unseen") == some (toString true)))
        "output after a capture reads unseen again"
    -- capture is the screen, not the transcript: flood past one screen and the
    -- capture stays `rows` lines while history grows beyond it
    e.typeIn "ag" #["seq", "1", "60"]
    let _ ←
      await s!"the history of ag to outgrow {rows} rows" do
          return ((← e.out #["capture", "--history", "ag"]).splitOn "\n").length > rows + 1
    let cap2 := (← e.out #["capture", "ag"]).splitOn "\n"
    let hist := (← e.out #["capture", "--history", "ag"]).splitOn "\n"
    expect (cap2.length == rows + 1 && hist.length > cap2.length)
        "capture stays screen-sized while history grows"
    expect ((← e.cli #["capture", "nosuch"]).1 == 127) "capture on a missing session exits 127"
    -- ── send - (raw stdin) ────────────────────────────────────────────────────
    -- a full command line with its newline arrives verbatim and executes. The
    -- marker is asserted on the *expansion* (GOT-42), which the typed line does
    -- not contain — the tty echoes typed input onto the screen, so asserting on
    -- the typed text would pass even if the newline was lost and nothing ran.
    let src ← sendStdin e "ag" "echo \"GOT-$((40+2))\"\n"
    expect
        (src == 0 &&
          (←
            await "a capture of ag to show GOT-42"
                (return has (← e.out #["capture", "ag"]) "GOT-42")))
        "send - delivers bytes verbatim (newline included: it ran)"
    cookedChecks e "ag"
    expect ((← sendStdin e "ag" "") == 0) "send - with empty stdin exits 0"
    expect ((← sendStdin e "nosuch" "x") == 127) "send - on a missing session exits 127"
    -- A send whose session's processes are killed under it, once the terminal showed what it typed,
    -- hears no count of that, and ends saying so, though its input is still open.
    -- It types once the program runs, which the typed line says first, `""` keeping its echo apart:
    -- until the line runs, the shell's line editor may hold the terminal, which then echoes only
    -- what the editor reads, and the editor reads no further than the line.
    e.typeIn "send-lost" #["echo", "SLEEP\"\"ING-NOW;", "sleep", "600"]
    let running ←
      await "a capture of send-lost to show SLEEPING-NOW"
          (return has (← e.out #["capture", "send-lost"]) "SLEEPING-NOW")
    let (input, lost) ← e.sending "send-lost"
    input.putStr "send-lost-mark"
    input.flush
    let typed ←
      await "a capture of send-lost to show send-lost-mark"
          (return has (← e.out #["capture", "send-lost"]) "send-lost-mark")
    unless (← e.crashDaemon "send-lost") do
      throw (IO.userError "send-lost daemon did not crash")
    let (lostCode, lostErr) ← lost.finish "the send to send-lost to end"
    -- the handle's last use: the send's input was open until here
    try
      input.flush
    catch _ =>
      pure ()
    let (cut, why) := sendAnswer "send-lost" 0 .cut
    expect (running && typed && lostCode == some cut && lostErr == why)
        s!"a send whose session's processes are killed under it says that what it sent may not \
          have reached it ({lostCode}: {lostErr.trimAscii})"
    -- A program that ends of what a send typed, as a shell does of `exit`, was given all of it: the
    -- send is done once its input ends, though the session ended first, while the input was open.
    -- What the input carries after that is given to no program, and the send says so.
    let last := "exit\n"
    for (name, more, what) in
      [("send-exit", "", "done once its input ends, though the session ended first"),
        ("send-late", "late\n", "not done when its input goes on, saying how much was given")] do
      let (gone, code, err) ← sentAcrossEnd e name last more
      let answer := sendAnswer name (last ++ more).utf8ByteSize (.typed last.utf8ByteSize)
      expect (gone && (code, err) == (some answer.1, answer.2))
          s!"send - of what ends the session's program is {what} ({code}: {err.trimAscii})"
    e.killAll #["ag"]
    -- A long text, three runs of 40000 bytes between spaces, within an argument's 128 KiB limit, to
    -- a program that copies its raw input to a file.
    let bulkFile := s!"{e.dir}/bulk.input"
    let _ ←
      e.cli
          #["start", "bulk", "/bin/sh", "-c", "stty raw -echo; printf ready; exec cat > \"$1\"",
            "sh", bulkFile]
    let bulkReady ←
      await "a capture of bulk to show ready" (return has (← e.out #["capture", "bulk"]) "ready")
    let bulkText :=
      String.intercalate " " (['a', 'b', 'c'].map fun c => String.ofList (List.replicate 40000 c))
    let bulk := bulkText.toUTF8
    let (bulkRc, _, bulkErr) ← e.cli #["send", "bulk", bulkText]
    let readBulk : IO ByteArray := do
      return ((← (IO.FS.readBinFile bulkFile).toBaseIO).toOption).getD ByteArray.empty
    let arrived ←
      await s!"the program of bulk to read {bulk.size} bytes" (return (← readBulk).size ≥ bulk.size)
    let bulkWhy := if bulkErr.isEmpty then "" else s!", {bulkErr.trimAscii}"
    expect (bulkReady && bulkRc == 0 && arrived && (← readBulk) == bulk)
        s!"send of {bulk.size} bytes reaches the program whole and in order ({bulkRc}, \
          {(← readBulk).size} bytes{bulkWhy})"
    e.killAll #["bulk"]
    rawChecks e
    -- ── resize ────────────────────────────────────────────────────────────────
    e.typeIn "rz" #["true"]
    let rzCols : UInt32 := 120
    let rzRows : UInt32 := 40
    let (rrc, _, _) ← e.cli #["resize", "rz", toString rzCols, toString rzRows]
    expect
        (rrc == 0 &&
          (←
            await s!"rz to take {rzCols}x{rzRows}" do
                return (← e.info "rz" "cols") == some (toString rzCols) &&
                    (← e.info "rz" "rows") == some (toString rzRows)))
        "control resize applies to a detached session"
    -- the pty winsize followed too: the child's own stty sees it (SIGWINCH path).
    -- `stty size` prints rows then cols, so the expected string is built from the
    -- two numbers above rather than being a third copy of them.
    e.typeIn "rz" #["stty", "size"]
    expect
        (←
          await s!"a capture of rz to show {rzRows} {rzCols}"
              (return has (← e.out #["capture", "rz"]) s!"{rzRows} {rzCols}"))
        "the child observes the new winsize (stty size: 40 120)"
    -- an attached client owns the size: refused, loudly, and nothing moves
    let ownCols : UInt32 := 80
    let ownRows : UInt32 := 24
    let owner ← e.spawn #["attach", "rz"] ownCols ownRows
    let _ ←
      await s!"rz to count 1 client and take {ownCols} columns" do
          return (← e.info "rz" "clients") == some "1" &&
              (← e.info "rz" "cols") == some (toString ownCols)
    let newCols : UInt32 := 90
    let newRows : UInt32 := 25
    let (frc, _, ferr) ← e.cli #["resize", "rz", toString newCols, toString newRows]
    expect (frc == 1 && has ferr "owns the size") "resize is refused while a client is attached"
    expect ((← e.info "rz" "cols") == some (toString ownCols)) "a refused resize moved nothing"
    owner.bye
    let (arc, _, _) ← e.cli #["resize", "rz", toString newCols, toString newRows]
    expect
        (arc == 0 &&
          (←
            await s!"rz to take {newCols} columns"
                (return (← e.info "rz" "cols") == some (toString newCols))))
        "resize applies again once the client detached"
    -- client-side validation accepts exactly `clampDim`'s range. Both probes are
    -- the boundary itself: 0 is the largest rejected value below the range, and
    -- `clampDim` saturating means `clampDim 5000 + 1` is the smallest rejected
    -- value above it.
    let tooBig := Terminal.Vt.clampDim 5000 + 1
    let (zrc, _, _) ← e.cli #["resize", "rz", "0", "10"]
    let (brc, _, _) ← e.cli #["resize", "rz", toString tooBig, "10"]
    expect (zrc == 2 && brc == 2) "zero and oversize are rejected client-side"
    expect ((← e.cli #["resize", "nosuch", "80", "24"]).1 == 127)
        "resize on a missing session exits 127"
    e.killAll #["rz"]
    -- An empty or unset SHELL names no program: a resume falls back to the default shell
    -- (`shellOf_absent`). The harness sets SHELL for every other session.
    for (kind, shell) in [("empty", some ""), ("unset", none)] do
      let name := s!"shell-{kind}"
      let (startRc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", "exit 0"]
      let ended ← await s!"{name} to be listed as ended" (return (← e.state name) == .exitedOk)
      let resumed ←
        outputGuarded
            { cmd := e.bin, args := #["resume", name], env := e.procEnv.push ("SHELL", shell),
              cwd := some e.home }
      let (sendRc, _, _) ← e.cli #["send", name, s!"echo {kind}-shell-$((40+2))\n"]
      expect
          (startRc == 0 && ended && resumed.exitCode == 0 && sendRc == 0 &&
            (←
              await s!"a capture of {name} to show {kind}-shell-42"
                  (return has (← e.out #["capture", name]) s!"{kind}-shell-42")))
          s!"an {kind} SHELL still resumes a session running the default shell \
            ({startRc}, {resumed.exitCode}, {sendRc})"
      e.killAll #[name]

end Linger.Session.Suites.Agent
