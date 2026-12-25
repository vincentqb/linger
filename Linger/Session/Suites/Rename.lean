module

public import Verify.Harness
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Names
import Linger.Session.CoreCode.Wire
import Linger.Display.CoreCode.Status
import Linger.Target.CoreSpec

public section

/-! # Rename: a session keeps its ID and changes its name

A rename of a live, an attached, a saved and an ended session reaches each by its new name alone,
with its program, terminal, clients and status as they were and every file where it was; the
refusals change nothing; a rename and a start of one name at once leave one session with it; a
session the old layout keyed by its name lists, is captured, attaches and is killed as before,
and one whose daemon an older linger started is not renamed; `LINGER_SESSION` holds the ID,
which the rename keeps, and a `wait` begun before a rename answers; an entry a person wrote
with a newline after its ID leads to its session; a rename that waits on a stopped daemon holds
up no rename of another session; and an entry an older linger left under a name
with a bidirectional control moves on the next command to the name with `_` for it, or to the
first of `-2`, `-3`, … after that which no session has, live or saved. -/

namespace Linger.Session.Suites.Rename

open Verify.Harness
open Os.Shell
open Linger.Display.Status (Status)

/-- The names the local listing shows, each once per row. -/
private def listed (e : Env) : IO (List String) := do
  return (records (← e.out #["ls", "--porcelain"])).filterMap fun (k, v) =>
      if k == "name" then some v else none

/-- What the file at `path` holds, or `none` when there is none. -/
private def contents (path : String) : IO (Option String) := do
  if ← System.FilePath.pathExists path then
    return some (← IO.FS.readFile path)
  return none

/-- A daemon an older linger started, at `socket`: it answers each `info` with the fields of a
level-4 daemon, which name no `renames`, until `stop` is set. -/
private def olderDaemon (socket : String) (stop : IO.Ref Bool) : IO Unit := do
  let lfd ← unixListen socket
  try
    setNonblock lfd
    while !(← stop.get) do
      let some fd ← acceptWithin lfd 100 | continue
      try
        discard <| poll #[fd] #[POLLIN] hangMs.toInt32
        if let some request← read fd 65536 then
          if !request.isEmpty then
            let reply := "pid\t1\ncmd\tolder\nprotocol\t4\nversion\t0.1.0\nhandoff\t1\n"
            writeAll fd
                (ByteArray.mk (Linger.Session.Wire.encode (.infoReply reply.toUTF8.toList)).toArray)
            writeAll fd (ByteArray.mk (Linger.Session.Wire.encode .done).toArray)
      catch _ =>
        pure ()
      finally
        close fd
  finally
    close lfd
    try
      IO.FS.removeFile socket
    catch _ =>
      pure ()

/-- Stop the daemon of `name` with SIGTERM, which saves it, through its pin (`Env.withDaemon`), and
wait until it is gone. -/
private def save (e : Env) (name : String) : IO Bool := do
  return (← e.withDaemon name (signalEnds · 15 s!"the daemon of {name} to end")).getD false

/-- A live, an attached, a saved and an ended session, each renamed. -/
private def renameChecks (e : Env) : IO Unit := do
  let (aRc, _, _) ← e.cli #["start", "a", "/bin/cat"]
  let pid ← e.info "a" "pid"
  let (rc, _, err) ← e.cli #["rename", "a", "b"]
  let (oldRc, _, _) ← e.cli #["ls", "--porcelain", "--", "a"]
  let names ← listed e
  expect
      (aRc == 0 && rc == 0 && pid.isSome && (← e.info "b" "pid") == pid && oldRc == 127 &&
        names.contains "b" &&
        !names.contains "a" &&
        (← e.info "b" "name") == some "b" &&
        (← e.info "b" "renames") == some "true")
      s!"a live session renamed is reached and listed by its new name alone, its program as it \
        was, and its listing says its daemon renames ({rc} {err.trimAscii} {names})"
  expect
      ((← System.FilePath.pathExists s!"{e.dir}/a.sock") &&
        !(← System.FilePath.pathExists s!"{e.dir}/b.sock") &&
        (← contents s!"{e.dir}/names/b") == some "a")
      "a rename moves no file: the session keeps its ID, which the new name's entry holds"
  -- an attached client stays attached, and what it types still reaches the program
  let _ ← e.cli #["start", "c", "/bin/cat"]
  let client ← e.spawn #["attach", "c"]
  let attached ← await "c to count 1 client" (return (← e.info "c" "clients") == some "1")
  let (cRc, _, _) ← e.cli #["rename", "c", "d"]
  client.type "after-rename\r"
  let typed ←
    await "capture of d to show after-rename"
        (return has (← e.out #["capture", "d"]) "after-rename")
  expect (attached && cRc == 0 && typed && (← e.info "d" "clients") == some "1")
      "an attached client stays attached through a rename, and its input reaches the program"
  client.bye
  -- a saved session keeps its screen under its new name
  let _ ← e.cli #["start", "s", "/bin/sh", "-c", "echo saved-$((40+2)); exec sleep 1000"]
  let shown ←
    await "capture of s to show saved-42" (return has (← e.out #["capture", "s"]) "saved-42")
  let saved ← save e "s"
  let (sRc, _, _) ← e.cli #["rename", "s", "t"]
  let (oldCapture, _, _) ← e.cli #["capture", "s"]
  expect
      (shown && saved && sRc == 0 && (← e.state "t") == .resumable &&
        has (← e.out #["capture", "t"]) "saved-42" &&
        oldCapture == 127)
      "a saved session renamed keeps its screen and lists as resumable under its new name alone"
  -- an ended session still listed keeps how it ended
  let _ ← e.cli #["start", "x", "/bin/sh", "-c", "exit 3"]
  let ended ← await "x to end with a failure" (return (← e.state "x") == .exitedBad)
  let (xRc, _, _) ← e.cli #["rename", "x", "y"]
  let (waitRc, _, _) ← e.cli #["wait", "y"]
  let (oldWait, _, _) ← e.cli #["wait", "x"]
  expect (ended && xRc == 0 && (← e.state "y") == .exitedBad && waitRc == 3 && oldWait == 127)
      s!"an ended session renamed keeps how it ended under its new name alone ({waitRc})"

/-- Each refusal changes nothing, and nothing is ever replaced. -/
private def refusalChecks (e : Env) : IO Unit := do
  let pid ← e.info "b" "pid"
  let (invalidRc, _, _) ← e.cli #["rename", "b", "   "]
  expect (invalidRc == 2 && (← e.info "b" "pid") == pid)
      "rename refuses an invalid new name as a usage error"
  let (missingRc, _, _) ← e.cli #["rename", "nosuch", "z"]
  let (renamedRc, _, _) ← e.cli #["rename", "a", "z"]
  expect
      (missingRc == 127 && renamedRc == 127 && !(← System.FilePath.pathExists s!"{e.dir}/names/z"))
      "rename refuses an old name no session has, a renamed session's old name among them"
  let dPid ← e.info "d" "pid"
  let mut refused := true
  for taken in ["d", "t", "y", "b"] do
    let (rc, _, err) ← e.cli #["rename", "b", taken]
    refused := refused && rc == 1 && has err "replaces no session"
  expect
      (refused && (← e.info "b" "pid") == pid && (← e.info "d" "pid") == dPid &&
        (← e.state "t") == .resumable &&
        (← e.state "y") == .exitedBad &&
        (← contents s!"{e.dir}/names/d") == some "c")
      "rename refuses a new name a live, saved or ended session has, itself included, and \
        replaces nothing"
  -- a daemon an older linger started keeps no name but its ID: asked to hand its session over to
  -- this linger, it still speaks its older wire level
  let stop ← IO.mkRef false
  let older ← IO.asTask (olderDaemon s!"{e.dir}/old.sock" stop) Task.Priority.dedicated
  let up ← await s!"{e.dir}/old.sock to exist" (System.FilePath.pathExists s!"{e.dir}/old.sock")
  let (olderRc, _, olderErr) ← e.cli #["rename", "old", "new"]
  let names ← listed e
  stop.set true
  discard <| IO.wait older
  let refusal := Linger.App.cli.render { text := Linger.App.client.refusal "old" [("wire", "4")] }
  expect
      (up && olderRc == 1 && (olderErr.splitOn refusal).length == 2 && names.contains "old" &&
        !(← System.FilePath.pathExists s!"{e.dir}/names/new"))
      s!"rename refuses a session whose daemon an older linger started and does not speak this \
        linger's wire level, saying so on one line, and changes nothing ({olderErr.trimAscii})"

/-- A rename and a start of one name at once leave exactly one session with it. -/
private def raceChecks (e : Env) : IO Unit := do
  let mut one := true
  let mut seen := #[]
  for round in [0:6] do
    let old := s!"p{round}"
    let new := s!"q{round}"
    let _ ← e.cli #["start", old, "/bin/cat"]
    let oldPid ← e.info old "pid"
    -- in odd rounds the rename sets out once the start has begun its daemon, whose log it makes
    -- first, so that the start comes first and its daemon may still hold the name's ID
    let starter ← IO.asTask (e.cli #["start", new, "/bin/cat"]) Task.Priority.dedicated
    if round % 2 == 1 then
      discard <|
          await s!"{e.dir}/logs/{new}.log to exist"
            (System.FilePath.pathExists s!"{e.dir}/logs/{new}.log")
    let renamer ← IO.asTask (e.cli #["rename", old, new]) Task.Priority.dedicated
    let (renameRc, _, _) ← IO.ofExcept (← IO.wait renamer)
    let (startRc, _, _) ← IO.ofExcept (← IO.wait starter)
    let names ← listed e
    let newPid ← e.info new "pid"
    let count := (names.filter (· == new)).length
    let winner := if renameRc == 0 then "rename" else "start"
    seen := seen.push (winner, renameRc, startRc)
    one :=
      one && count == 1 && (renameRc == 0) != (startRc == 0) &&
        (if renameRc == 0 then newPid == oldPid && !names.contains old
        else newPid != oldPid && names.contains old)
  expect one
      s!"a rename onto a name and a start of it at once leave exactly one session with it ({seen})"

/-- The old layout keeps its meaning, and `LINGER_SESSION` and `wait` follow the ID. -/
private def layoutChecks (e : Env) : IO Unit := do
  -- a checkpoint keyed by its name, as every linger before names could change saved one
  let vt := (Terminal.Vt.Vt.init 30 3).feedBytes "old-layout screen".toUTF8
  IO.FS.writeBinFile s!"{e.dir}/legacy.ckpt"
      (Linger.Session.Checkpoint.saveBytes ⟨vt, e.dir, [], none⟩)
  IO.FS.writeBinFile s!"{e.dir}/kept.ckpt"
      (Linger.Session.Checkpoint.saveBytes ⟨vt, e.dir, [], none⟩)
  let names ← listed e
  let status ← e.state "legacy"
  let capture ← e.out #["capture", "legacy"]
  let (killRc, _, _) ← e.cli #["kill", "legacy"]
  expect
      (names.contains "legacy" && status == .resumable && has capture "old-layout screen" &&
        killRc == 0 &&
        !(← System.FilePath.pathExists s!"{e.dir}/legacy.ckpt"))
      s!"a saved session in the old layout lists, is captured and is killed as before ({names} \
        {Linger.Display.Status.name status} {capture.trimAscii} {killRc})"
  let client ← e.spawn #["attach", "kept"]
  let resumed ← await "kept to count 1 client" (return (← e.info "kept" "clients") == some "1")
  client.bye
  expect
      (resumed && (← System.FilePath.pathExists s!"{e.dir}/kept.sock") &&
        !(← System.FilePath.pathExists s!"{e.dir}/names/kept"))
      "a saved session in the old layout attaches and resumes under its name for its ID, \
        writing no entry"
  -- LINGER_SESSION holds the ID, which a rename keeps; a name whose ID a renamed session holds
  -- gets a fresh one. Each program publishes its file by rename, so a file that exists is complete.
  let script := fun file =>
    s!"printf %s \"$LINGER_SESSION\" > {e.dir}/{file}.part && mv {e.dir}/{file}.part \
      {e.dir}/{file}; exec cat"
  let _ ← e.cli #["start", "g", "/bin/sh", "-c", script "g.id"]
  let first ←
    await "g's program to write its LINGER_SESSION to g.id"
        (return (← contents s!"{e.dir}/g.id").isSome)
  let (gRc, _, _) ← e.cli #["rename", "g", "h"]
  let _ ← e.cli #["start", "g", "/bin/sh", "-c", script "g2.id"]
  let second ←
    await "the new g's program to write its LINGER_SESSION to g2.id"
        (return (← contents s!"{e.dir}/g2.id").isSome)
  let freshId := (← contents s!"{e.dir}/g2.id").getD ""
  let porcelain ← e.out #["ls", "--porcelain"]
  expect
      (first && second && gRc == 0 && (← contents s!"{e.dir}/g.id") == some "g" &&
        freshId.startsWith "." &&
        freshId.length == 17 &&
        (← e.info "g" "pid") != (← e.info "h" "pid") &&
        (← e.info "g" "name") == some "g" &&
        !has porcelain s!"\"{freshId}\"" &&
        (← contents s!"{e.dir}/names/g") == some freshId)
      s!"LINGER_SESSION holds the session's ID, which a rename keeps; a name a renamed session's \
        ID holds gets a fresh one, which no listing shows ({freshId})"
  -- a wait begun before a rename answers with the program's status, once `start` has said that
  -- the session started; a start that answers otherwise gave the wait no session it knew of, and
  -- the check says what it answered and, when its time limit passed, that it ran out of time
  let began ← IO.monoMsNow
  let (startRc, _, startErr) ← e.cli #["start", "w", "/bin/sh", "-c", "read line; exit 7"]
  let startMs := (← IO.monoMsNow) - began
  let waiter ←
    spawnGuarded
        { cmd := e.bin, args := #["wait", "w"], env := e.procEnv, stdin := .null, stdout := .null,
          stderr := .piped }
  -- nothing the session reports says a wait is under way, but the waiter connects to the daemon
  -- only once it has looked the name up, and then waits for that session whatever renames follow
  let lookBegan ← IO.monoMsNow
  let looked ←
    await "the wait of w to connect to its daemon" do
        return (← socketsHeld waiter.pid).any (· > 0)
  let lookMs := (← IO.monoMsNow) - lookBegan
  let (wRc, _, wErr) ← e.cli #["rename", "w", "v"]
  let (sendRc, _, _) ← e.cli #["send", "v", "go\n"]
  let waitBegan ← IO.monoMsNow
  let waited ← waitProcess waiter hangMs
  let waitMs := (← IO.monoMsNow) - waitBegan
  -- the waiter has ended, so what it said is all it says
  let waitSaid ←
    if waited.isSome then
      waiter.stderr.readToEnd
    else
      pure ""
  -- what a command answers when its time limit passed, as `start`'s does when its daemon did not
  -- answer in time or did not say whether the program started
  let late := Linger.App.cli.code (Linger.App.cli.answer .late)
  expect (startRc == 0 && looked && wRc == 0 && waited == some 7)
      (if startRc == late then
        s!"the start of w ran out of time: it answered {startRc} after {startMs} ms, so the wait \
          had no session it knew of to follow ({startErr.trimAscii})"
      else
        if startRc != 0 then
          s!"the start of w answered {startRc} after {startMs} ms, so it began no session for a \
            wait to follow ({startErr.trimAscii})"
        else
          s!"a wait begun before a rename answers with the program's status ({waited} after \
            {waitMs} ms, saying {waitSaid.quote}; it connected: {looked}, after {lookMs} ms; \
            start took {startMs} ms; rename {wRc} ({wErr.trimAscii}), send {sendRc})")

/-- An entry a person wrote, a session's ID and the newline `echo` ends it with, leads to the
session, which lists under the entry's name and no longer under its ID (`Names.idOf`). The check
runs after the others, which made the names directory. -/
private def handChecks (e : Env) : IO Unit := do
  try
    let (startRc, _, _) ← e.cli #["start", "hand-id", "/bin/cat"]
    let pid ← e.info "hand-id" "pid"
    IO.FS.writeFile s!"{e.dir}/names/hand" "hand-id\n"
    let names ← listed e
    let reached ← e.info "hand" "pid"
    expect
        (startRc == 0 && pid.isSome && reached == pid && names.contains "hand" &&
          !names.contains "hand-id")
        s!"an entry a person wrote with a newline after its ID leads to its session, which lists \
          under the entry's name ({names} {reached} {pid})"
  finally
    e.killAll #["hand", "hand-id"]

/-- A name is clean text, spaces and Unicode included: a session renamed to one is listed under
it and reached by it, as one argument, by every command, here an attach and a kill; and a session
started under one is too, its files keyed by a fresh ID. -/
private def textNameChecks (e : Env) : IO Unit := do
  let name := "my build · ✓ 世界"
  e.typeIn "plain" #["true"]
  let (rc, _, _) ← e.cli #["rename", "plain", name]
  let shown := (← listed e).contains name
  let c ← e.spawn #["attach", name]
  let attached ← await s!"{name} to count 1 client" (return (← e.info name "clients") == some "1")
  c.type "echo text-$((40+2))\r"
  let typed ← c.awaitNeedle "text-42"
  c.detach
  let _ ← await s!"{name} to count 0 clients" (return (← e.info name "clients") == some "0")
  c.bye (sendDetach := false)
  let (killRc, _, _) ← e.cli #["kill", name]
  let gone ← await s!"{name} to leave the listing" (return !(← listed e).contains name)
  expect (rc == 0 && shown && attached && typed && killRc == 0 && gone)
      "a session renamed to a name with spaces and Unicode is listed, attached and killed by it"
  let started := "two words ✓"
  let (startRc, _, _) ← e.cli #["start", started, "/bin/cat"]
  let live := (← e.info started "state") == some "live"
  let sockets ← e.dirNames ".sock"
  let keyed := sockets.all fun file => !has file " " && !has file "✓"
  let (endRc, _, _) ← e.cli #["kill", started]
  expect (startRc == 0 && live && keyed && endRc == 0)
      s!"a session started under a name with spaces is reached by it, its files keyed by an ID: \
        {sockets}"

/-- A rename waits for what it reads up to the hang bound (`patient`): one of a session whose
daemon is stopped for a while, which it asks whether an older linger started it, renames it once
the daemon answers again, and one while another holds the names lock for a while renames once
the lock is let go, which its holder deletes as it lets it go, as a rename does
(`Names.withLock`), and one onto a name whose locks another process holds for a while, as an
offline reader holds them, renames once they are let go. The checks run after the others, which
made the names directory. -/
private def stoppedChecks (e : Env) : IO Unit := do
  try
    let (startRc, _, _) ← e.cli #["start", "slow-a", "/bin/cat"]
    let pid ← e.info "slow-a" "pid"
    let some held ←
      e.whileDaemonStopped "slow-a" stopMs
          (e.cli #["rename", "slow-a", "slow-b"]) | expect false "no daemon answered for slow-a"
    let (rc, _, err) := held.result
    expect
        (startRc == 0 && held.taken && held.released && held.outlasted && rc == 0 && pid.isSome &&
          (← e.info "slow-b" "pid") == pid)
        s!"a rename waits for a session's daemon stopped for a while, and renames it once the \
          daemon answers ({held.taken} {held.released} {held.outlasted} {rc}: {err.trimAscii})"
    let (lockRc, _, _) ← e.cli #["start", "lock-a", "/bin/cat"]
    let lockPid ← e.info "lock-a" "pid"
    let path := s!"{e.dir}/names/.lock"
    let fd ← IO.mkRef (-1 : Int64)
    let locked ←
      whileHeld
          (do
            fd.set (← Os.Shell.flock 0o600 path)
            return (← fd.get) ≥ 0)
          (do
            let taken ← fd.get
            if taken ≥ 0 then
              try
                Os.Shell.unlinkHeld taken.toUInt64.toUInt32 path
              finally
                Os.Shell.close taken.toUInt64.toUInt32
            return taken ≥ 0)
          stopMs (e.cli #["rename", "lock-a", "lock-b"])
    let (lockedRc, _, lockedErr) := locked.result
    expect
        (lockRc == 0 && locked.taken && locked.released && locked.outlasted && lockedRc == 0 &&
          lockPid.isSome &&
          (← e.info "lock-b" "pid") == lockPid)
        s!"a rename waits for the names lock another holds for a while, and renames once it is \
          let go ({locked.taken} {locked.released} {locked.outlasted} {lockedRc}: \
          {lockedErr.trimAscii})"
    let (heldRc, _, _) ← e.cli #["start", "held-a", "/bin/cat"]
    let heldPid ← e.info "held-a" "pid"
    let (hold, release) ← nameHold e.dir "held-b"
    let onto ← whileHeld hold release stopMs (e.cli #["rename", "held-a", "held-b"])
    let (ontoRc, _, ontoErr) := onto.result
    expect
        (heldRc == 0 && onto.taken && onto.released && onto.outlasted && ontoRc == 0 &&
          heldPid.isSome &&
          (← e.info "held-b" "pid") == heldPid)
        s!"a rename onto a name whose locks another process holds for a while renames once they \
          are let go ({onto.taken} {onto.released} {onto.outlasted} {ontoRc}: \
          {ontoErr.trimAscii})"
  finally
    e.killAll #["slow-a", "slow-b", "lock-a", "lock-b", "held-a", "held-b"]

/-- A rename asks a session's daemon before it takes the names lock, so that one that waits on a
daemon holds up no other: while a rename of a session whose daemon is stopped waits, connected to
the daemon, a rename of another session is done, and the first renames its session once the daemon
runs again. -/
private def apartChecks (e : Env) : IO Unit := do
  try
    let (stuckRc, _, _) ← e.cli #["start", "stuck-a", "/bin/cat"]
    let (freeRc, _, _) ← e.cli #["start", "free-a", "/bin/cat"]
    let pid ← e.info "stuck-a" "pid"
    let seen ←
      e.withDaemon "stuck-a" fun daemon => do
          let signalled ← daemon.signal sigstop
          let halted ← await "the daemon of stuck-a to stop" (stopped daemon.pid)
          let renamer ←
            spawnGuarded
                { cmd := e.bin, args := #["rename", "stuck-a", "stuck-b"], env := e.procEnv,
                  stdin := .null, stdout := .null, stderr := .piped }
          try
            -- the rename has looked the name up and asks the stopped daemon
            let asking ←
              await "the rename of stuck-a to connect to its daemon" do
                  return (← socketsHeld renamer.pid).any (· > 0)
            let (freeRenamed, _, freeErr) ← e.cli #["rename", "free-a", "free-b"]
            let waiting := (← renamer.tryWait).isNone
            discard <| daemon.signal sigcont
            let running ←
              await "the daemon of stuck-a to run again" (return !(← stopped daemon.pid))
            let rc ← waitOrKill renamer hangMs
            let said ← renamer.stderr.readToEnd
            return (signalled && halted && asking && running, freeRenamed, freeErr, waiting, rc,
                said)
          finally
            discard <| daemon.signal sigcont
            reapOrKill renamer 1000
    match seen with
    | none =>
      expect false "no daemon answered for stuck-a"
    | some (held, freeRenamed, freeErr, waiting, rc, said) =>
      expect
          (stuckRc == 0 && freeRc == 0 && held && freeRenamed == 0 && waiting && rc == some 0 &&
            pid.isSome &&
            (← e.info "stuck-b" "pid") == pid &&
            (← e.info "free-b" "pid").isSome)
          s!"a rename that waits on a stopped daemon holds up no rename of another session, and \
            renames its own once the daemon runs again ({held}, {freeRenamed}: \
            {freeErr.trimAscii}, waiting {waiting}, {rc}: {said.trimAscii})"
  finally
    e.killAll #["stuck-a", "stuck-b", "free-a", "free-b"]

/-- An entry an older linger left under a name with a bidirectional control, which no linger
since gives a session, moves on the next command to the name `Names.migrate` gives it, with `_`
for the control, as a rename moves one: an entry moved by hand to `a`, U+202E and `b`, the
session it leads to then listing as `"a_b"`, its program as it was; one onto a name another
session has, which moves to `"a_b-2"`, the other keeping its name; and a saved session's, in a
directory of its own, which lists as `"a_b"`, resumable, and resumes under it. -/
private def migrationChecks (e : Env) : IO Unit := do
  let older := "a\u202Eb"
  let entry (e : Env) (name : String) := s!"{e.dir}/names/{Linger.Session.Names.entryFile name}"
  let apart ← e.apart "migrated"
  try
    -- a session an older linger named so: one started under a name with an entry, which is then
    -- moved by hand to the older name's
    let (oneRc, _, _) ← e.cli #["start", "bidi one", "/bin/cat"]
    let onePid ← e.info "bidi one" "pid"
    let oneId ← contents (entry e "bidi one")
    IO.FS.rename (entry e "bidi one") (entry e older)
    let names ← listed e
    expect
        (oneRc == 0 && onePid.isSome && oneId.isSome && names.contains "a_b" &&
          !names.any (·.any Linger.Target.Name.bidiControl) &&
          (← contents (entry e "a_b")) == oneId &&
          !(← System.FilePath.pathExists (entry e older)) &&
          (← e.info "a_b" "pid") == onePid)
        s!"a session an older linger named with U+202E is renamed to a_b on the next command, \
          its entry moved and its program as it was ({names.map escapedText})"
    -- onto a name another session has
    let (twoRc, _, _) ← e.cli #["start", "bidi two", "/bin/cat"]
    let twoPid ← e.info "bidi two" "pid"
    let twoId ← contents (entry e "bidi two")
    IO.FS.rename (entry e "bidi two") (entry e older)
    let after ← listed e
    expect
        (twoRc == 0 && twoPid.isSome && twoId.isSome && after.contains "a_b-2" &&
          (← contents (entry e "a_b-2")) == twoId &&
          (← contents (entry e "a_b")) == oneId &&
          !(← System.FilePath.pathExists (entry e older)) &&
          (← e.info "a_b-2" "pid") == twoPid &&
          (← e.info "a_b" "pid") == onePid)
        s!"a session an older linger named with U+202E onto a name another session has is \
          renamed to a_b-2, and the other keeps its name ({after.map escapedText})"
    -- a saved session's entry
    let (savedRc, _, _) ←
      apart.cli #["start", "bidi saved", "/bin/sh", "-c", "echo saved-$((40+2)); exec sleep 1000"]
    let shown ←
      await "capture of bidi saved to show saved-42"
          (return has (← apart.out #["capture", "bidi saved"]) "saved-42")
    let saved ← save apart "bidi saved"
    let savedId ← contents (entry apart "bidi saved")
    IO.FS.rename (entry apart "bidi saved") (entry apart older)
    let kept ← listed apart
    let resumable := (← apart.state "a_b") == .resumable
    let moved :=
      (← contents (entry apart "a_b")) == savedId &&
        !(← System.FilePath.pathExists (entry apart older))
    let (resumeRc, _, resumeErr) ← apart.cli #["resume", "a_b"]
    let live ← await "a_b to run again" (return (← apart.info "a_b" "state") == some "live")
    expect
        (savedRc == 0 && shown && saved && savedId.isSome && kept.contains "a_b" && resumable &&
          moved &&
          resumeRc == 0 &&
          live &&
          has (← apart.out #["capture", "a_b"]) "saved-42")
        s!"a saved session an older linger named with U+202E lists as a_b, resumable, its entry \
          moved, and resumes under it ({kept.map escapedText}, {resumeRc}: \
          {escapedText resumeErr.trimAscii.toString})"
  finally
    e.killAll #["a_b", "a_b-2", "bidi one", "bidi two"]
    apart.killAll #["a_b", "bidi saved"]

/-- The rename suite. -/
def run : IO UInt32 :=
  Env.suite "rename" fun e => do
    try
      renameChecks e
      refusalChecks e
      raceChecks e
      layoutChecks e
      handChecks e
      textNameChecks e
      stoppedChecks e
      apartChecks e
      migrationChecks e
    finally
      e.endSessions

end Linger.Session.Suites.Rename
