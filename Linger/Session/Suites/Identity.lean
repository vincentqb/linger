module

public import Verify.Harness
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Names
import Linger.Session.CoreCode.Wire
import Linger.Session.WorldCode.Client
import Linger.Session.WorldCode.Daemon
import Linger.Target.CoreCode.Name
import Linger.Os.CoreCode.Answer
import Linger.App.CoreCode.Client
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Recovery
import Linger.Import.CoreCode.Resurrect
import Linger.Session.CoreCode.Process
import Linger.Session.WorldCode.Inventory
import Linger.App.WorldCode.Api

public section

/-! Exact command targets and exclusive ownership of sockets and saved state, a names entry a read
could not read refused by every command that names it (`unreadChecks`), what a listing of every
session tells of its sweep (`toldChecks`), and the name records a command reads a key against and
a listing gives a session's name back from (`relinkChecks`). -/

namespace Linger.Session.Suites.Identity

open Verify.Harness
open Os.Shell

private def splitEnv (e : Env) (runtime : Nat) : Array (String × Option String) :=
  #[("LINGER_DIR", none), ("XDG_RUNTIME_DIR", some s!"{e.dir}/r{runtime}"),
    ("XDG_STATE_HOME", some s!"{e.dir}/state")]

/-- The record of `work` that `ls work --porcelain` lists under the environment `extra`, from a
listing in which its daemon answered (`Env.reading`), or no fields when it lists none. -/
private def workRecord (e : Env) (extra : Array (String × Option String)) :
    IO (List (String × String)) := do
  return (← e.reading "work" #["ls", "--porcelain", "work"] extra).record.getD []

/-- A third runtime directory with its own state directory. -/
def isolatedEnv (e : Env) : Array (String × Option String) :=
  (splitEnv e 3).push ("XDG_STATE_HOME", some s!"{e.dir}/state-other")

/-- Whether the name's lock files, in the runtime directory and in the state directory's
`.locks`, its daemon lock's among them, are absent from the suite's directory, which is both. -/
private def locksGone (e : Env) (name : String) : IO Bool := do
  return !(← System.FilePath.pathExists s!"{e.dir}/{name}.lock") &&
      !(← System.FilePath.pathExists s!"{e.dir}/.locks/{name}.lock") &&
      !(← System.FilePath.pathExists s!"{e.dir}/.locks/{name}.daemon")

/-- A hold, for `whileHeld`, of the lock files at `paths`, in order, as an offline reader holds a
name's two locks while it reads (`nameHold`, whose two are in one directory): the first action
takes them and says whether it took all, and the second lets go of what it took, in reverse, and
says whether it held all. -/
private def pathsHold (paths : List String) : IO (IO Bool × IO Bool) := do
  let held ← IO.mkRef ([] : List Int64)
  let hold : IO Bool := do
    for path in paths do
      if let some dir := (System.FilePath.mk path).parent then
        IO.FS.createDirAll dir
    let fds ← paths.mapM (holdLock 0o600)
    held.set fds
    return fds.all (· ≥ 0)
  let release : IO Bool := do
    let fds ← held.get
    held.set []
    for fd in fds.reverse do
      if fd ≥ 0 then
        closeEverywhere fd.toUInt64.toUInt32
    return !fds.isEmpty && fds.all (· ≥ 0)
  return (hold, release)

/-- Run `args` under the environment `extra` until a run takes less than `boundMs`, at most three
times: the last run's exit code and outputs, and whether one took less. A command that waits for a
lock until a deadline `boundMs` after it starts takes at least that long on every run, which load
only lengthens, so one run under the bound shows that it did not wait. -/
private def quickly (e : Env) (extra : Array (String × Option String)) (args : Array String)
    (boundMs : Nat) : IO ((UInt32 × String × String) × Bool) := do
  let mut last := (0, "", "")
  for _ in [0:3] do
    let start ← monotonicMs
    last ← e.cliEnv extra args
    if (← monotonicMs) < start + boundMs then
      return (last, true)
  return (last, false)

/-- Take the name's two locks, the socket's and then the checkpoint's, as every owner takes them,
and give back how to let them go: in reverse, deleting their files as a holder that no record
names does, and only once, however often it runs. Throws, holding nothing, when either is held. -/
private def holdLocks (e : Env) (name : String) : IO (IO Unit) := do
  IO.FS.createDirAll s!"{e.dir}/.locks"
  let paths := [s!"{e.dir}/{name}.lock", s!"{e.dir}/.locks/{name}.lock"]
  let held ← paths.mapM (holdLock 0o600)
  let released ← IO.mkRef false
  let release : IO Unit := do
    unless ← released.get do
      released.set true
      for (fd, path) in (held.zip paths).reverse do
        if fd ≥ 0 then
          try
            unlinkHeld fd.toUInt64.toUInt32 path
          finally
            closeEverywhere fd.toUInt64.toUInt32
  unless held.all (· ≥ 0) do
    release
    throw (IO.userError s!"fixture locks unavailable: {name}")
  return release

/-- One round of the start race on `name`, which no record names: this check holds the name's two
locks, as an offline reader does, while four `start`s of it race reads and listings, which try its
locks, and then deletes the lock files holding them, as a holder that no record names does, and
lets them go while more reads race the starts' daemons. It gives how many starts took the name
while it held the locks, how many daemons logged that they found the locks held, how many of the
racing starts took the name in all, and whether one more start, once they ended, took it: a
racing start waits for the locks only until its deadline, which load can bring before they go,
and then the name is still to be had. -/
private def startRace (e : Env) (name : String) : IO (Nat × Nat × Nat × Bool) := do
  let spawn := fun (args : Array String) =>
    spawnGuarded
      { cmd := e.bin, args, cwd := some e.home, env := e.procEnv, stdin := .null, stdout := .null,
        stderr := .null }
  -- each starting daemon logs once that it found the name's locks held
  let logged := Linger.Session.Shell.Daemon.claimWaitLine name
  let before := ((← e.log name).splitOn logged).length - 1
  let waiting : IO Nat := do
    return ((← e.log name).splitOn logged).length - 1 - before
  let release ← holdLocks e name
  try
    let starters ← (List.range 4).mapM fun _ => spawn #["start", name, "/bin/sh"]
    let exits ← starters.mapM fun _ => IO.mkRef (none : Option UInt32)
    let taken : IO Nat := do
      let mut n := 0
      for (k, exit) in starters.zip exits do
        if (← exit.get).isNone then
          exit.set (← k.tryWait)
        if (← exit.get) == some 0 then
          n := n + 1
      return n
    let early ← (List.range 6).mapM fun _ => spawn #["capture", name]
    let listers ← (List.range 4).mapM fun _ => spawn #["ls", "--porcelain"]
    -- let go once every daemon waits, or 400 ms after the first did, well within the hang bound
    -- a starting daemon waits for the locks (`claimWaitMs`), so that one still waits when they go
    let first ← IO.mkRef (none : Option Nat)
    let _ ←
      await "the starts to find the name's locks held" do
          let now ← monotonicMs
          let count ← waiting
          if count > 0 && (← first.get).isNone then
            first.set (some now)
          let since := ((← first.get).map (now - ·)).getD 0
          return count ≥ starters.length || since ≥ 400 || (← taken) > 0
    let takenHeld ← taken
    let waited ← waiting
    release
    let late ← (List.range 6).mapM fun _ => spawn #["capture", name]
    for k in early ++ listers ++ late do
      let _ ← k.wait
    let mut started := 0
    for (k, exit) in starters.zip exits do
      let code ←
        match ← exit.get with
        | some code =>
          pure code
        | none =>
          k.wait
      if code == 0 then
        started := started + 1
    let (afterRc, _, _) ← e.cli #["start", name, "/bin/sh"]
    return (takenHeld, waited, started, afterRc == 0)
  finally
    release

/-- A saved terminal, as a session's checkpoint holds it, under the name `name`, which no record
names but its checkpoint: its emulator and the checkpoint's bytes. -/
private def saveTerminal (e : Env) (name : String) : IO (Terminal.Vt.Vt × ByteArray) := do
  let vt := (Terminal.Vt.Vt.init 20 2).feedBytes "old\r\nmiddle\r\nscreen".toUTF8
  let bytes := Linger.Session.Checkpoint.saveBytes ⟨vt, e.dir, [(name, "yes")], none⟩
  IO.FS.writeBinFile s!"{e.dir}/{name}.ckpt" bytes
  return (vt, bytes)

/-- One round of `freedChecks` on the saved session `name`, whose ending daemon this check plays: it
holds the name's locks and its daemon lock, listens on its socket and tells each look of `starts`
starts of the name that the session ended. Once the daemon each start began says that it waits for
the name's locks (`claimWaitLine`) and has a look waiting for its answer, the check answers those
looks at once, so that they look again together, and lets the name go as the first of them does,
as a daemon lets it go: its daemon lock, then its socket, then the name's locks. Whether the round
went so, whether it let the name go before any start could have waited for its locks as long as one
does (`Process.claimWaitMs`), and what each start answered. -/
private def freedRound (e : Env) (name : String) (starts : Nat) :
    IO (Bool × Bool × List (Option UInt32 × String)) := do
  let socket := s!"{e.dir}/{name}.sock"
  let (hold, release) ← pathsHold [s!"{e.dir}/{name}.lock", s!"{e.dir}/.locks/{name}.lock"]
  let (holdDaemon, releaseDaemon) ← pathsHold [s!"{e.dir}/.locks/{name}.daemon"]
  let logged : IO Nat :=
    return ((← e.log name).splitOn (Linger.Session.Shell.Daemon.claimWaitLine name)).length
  let before ← logged
  let listening ← IO.mkRef (none : Option UInt32)
  let pending ← IO.mkRef #[]
  let begun ← IO.mkRef []
  let letGo : IO Bool := do
    let freed ← releaseDaemon
    -- a program another check starts holds a copy of the lock until its exec, as none a daemon
    -- starts does once the daemon lets its lock go
    if freed then
      discard <|
          await s!"the daemon lock of {name} to be free"
            (return !(← lockHeld s!"{e.dir}/.locks/{name}.daemon"))
    if let some listener← listening.modifyGet (·, none) then
      close listener
      IO.FS.removeFile socket
    return (← release) && freed
  try
    let held := (← hold) && (← holdDaemon)
    let listener ← unixListen socket
    listening.set (some listener)
    setNonblock listener
    let began ← monotonicMs
    begun.set (← (List.replicate starts #["start", name, "/bin/sh"]).mapM (e.beside ·))
    let answer (fd : UInt32) : IO Unit := do
      Linger.Session.Shell.Client.sendMsg fd (.infoReply "saved\t15\n".toUTF8.toList)
      Linger.Session.Shell.Client.sendMsg fd .done
    let together ←
      await s!"the {starts} starts of {name} to look at once" do
          if (← poll #[listener] #[POLLIN] 100)[0]! != 0 then
            let taken ← accept listener
            if taken ≥ 0 then
              let fd := taken.toUInt64.toUInt32
              pending.modify (·.push fd)
              -- the look sent its request, or its command has gone
              discard <| poll #[fd] #[POLLIN] hangMs.toInt32
              discard <| (read fd 65536).toBaseIO
              if (← logged) < before + starts then
                for asked in ← pending.modifyGet (·, #[]) do
                  discard <| (answer asked).toBaseIO
                  close asked
          return (← pending.get).size == starts
    for asked in ← pending.get do
      discard <| (answer asked).toBaseIO
    let again := (← poll #[listener] #[POLLIN] hangMs.toInt32)[0]! != 0
    let freed ← letGo
    let soon := (← monotonicMs) < began + Linger.Session.process.claimWaitMs
    let answers ← (← begun.get).mapM (·.finish s!"a start of {name} to end")
    return (held && together && again && freed, soon, answers)
  finally
    for asked in ← pending.get do
      close asked
    for start in ← begun.get do
      reapOrKill start.child 0
    discard <| letGo

/-- A start that waits for a name as its ended daemon lets it go is told what is saved under the
name (`Daemon.savedLine`), at whatever moment of that it looks (`claimRetry`): a daemon lets its
daemon lock go and then stops listening, so a start may find the lock held and then nobody
answering, and takes that for a daemon of another directory, which owns the session, only while the
lock is held still. A start's look is at that moment for a tenth of a millisecond, so `freedRound`
lets the name go while a dozen starts look at once. A round that a slow host drew out past a start's
own wait says nothing of that moment, and is played again. -/
private def freedChecks (e : Env) : IO Unit := do
  let name := "freed"
  let starts := 12
  let _ ← saveTerminal e name
  let rounds ← IO.mkRef ([] : List (Bool × List (Option UInt32 × String)))
  for _ in List.range 6 do
    inTime fun _ tell => do
        let (meant, soon, answers) ← freedRound e name starts
        tell soon meant fun ok => rounds.modify (· ++ [(ok, answers)])
  let rounds ← rounds.get
  let amiss :=
    rounds.map fun (_, answers) =>
      answers.filter fun (code, said) =>
        code != some (Linger.Os.Answer.code .notDone) ||
          !has said (Linger.Session.Shell.Daemon.savedLine name none)
  expect
      (rounds.all (fun (meant, answers) => meant && answers.length == starts) &&
        amiss.all (·.isEmpty))
      s!"a start that waits for a name as its ended daemon lets it go is told what is saved under \
        it ({rounds.countP (·.1)} of {rounds.length} rounds as meant, starts amiss in each \
        {amiss.map (·.length)} of {starts}: \
        {amiss.flatten.head?.map fun (code, said) => s!"{code} {said.trimAscii}"})"

/-- What a session this check plays tells `info`: a start no real session has, a program whose
pid is 1 that started at time 0. -/
private def playedFields : String := "pid\t1\ncreated\t0\ncmd\tplayed\n"

/-- Play, on the connection `fd`, the daemon of the session that holds a name, as `kill` meets
it: answer each `info` with `playedFields`, and a `wait`, once `over` holds, with an ending, until
the request to end the session arrives, the connection closes or the hang guard expires, which it
reports (`hung`); whether the request arrived. -/
private def playDaemon (fd : UInt32) (over : IO Bool := pure false) : IO Bool := do
  let send (m : Linger.Session.Wire.Msg) : IO Unit := do
    -- a peer that has its answer may close before the last write
    try
      Linger.Session.Shell.Client.sendMsg fd m
    catch _ =>
      pure ()
  let deadline := (← monotonicMs) + hangMs
  let mut dec : Linger.Session.Wire.Decoder := {}
  let mut waits := false
  while (← monotonicMs) < deadline do
    if waits && (← over) then
      send (.ended (.exited 3))
      send (.exited 3)
      return false
    let revs ← poll #[fd] #[POLLIN] 100
    if revs[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) == 0 then
      continue
    let received ←
      try
        read fd 65536
      catch _ =>
        pure none
    let some bytes := received | return false
    let (next, msgs) := dec.feed bytes.toList
    dec := next
    for m in msgs do
      match m with
      | .info =>
        send (.infoReply playedFields.toUTF8.toList)
        send .done
      | .kill =>
        return true
      | .wait =>
        waits := true
      | _ =>
        pure ()
  hung "the request to end the played session"
  return false

/-- A session this check plays: it holds the name's locks (`holdLocks`) and listens on its
socket, as the daemon of a session that holds the name does, and `kill` of the name runs beside the
check (`Env.beside`). The played session ends as a daemon ends: it stops listening and removes its
socket (`stopListening`), then lets the locks go (`release`), each at most once, however often it
runs. -/
private structure Played where
  listener : UInt32
  kill : Beside
  socket : String
  stopListening : IO Unit
  release : IO Unit

/-- Begin playing the session `name` and start `kill name` against it. -/
private def play (e : Env) (name : String) : IO Played := do
  let release ← holdLocks e name
  let socket := s!"{e.dir}/{name}.sock"
  try
    let listener ← unixListen socket
    setNonblock listener
    let listening ← IO.mkRef true
    let stopListening : IO Unit := do
      if ← listening.get then
        listening.set false
        close listener
        try
          IO.FS.removeFile socket
        catch _ =>
          pure ()
    let kill ← e.beside #["kill", name]
    return { listener, kill, socket, stopListening, release }
  catch err =>
    release
    throw err

/-- Accept `kill`'s connection to the played session and play its daemon until the request to end
the session arrives, then run `taken`, and close the connection as a daemon that takes the request
does: whether the request arrived. -/
private def Played.serveKill (p : Played) (taken : IO Unit) : IO Bool := do
  let some fd ← acceptWithin p.listener hangMs |
    hung "kill to reach the played daemon"
    return false
  try
    let asked ← playDaemon fd
    if asked then
      taken
    return asked
  finally
    close fd

/-- Retire a played session: reap `kill`, which SIGKILL ends even while it is stopped, and end
the session. -/
private def Played.retire (p : Played) : IO Unit := do
  reapOrKill p.kill.child 0
  p.stopListening
  p.release

/-- `kill` answers what happened to the session it asked to end, whoever holds the name after it,
and waits for that as long as it takes (`kill_waits_for_program`). Each session here is one this
check plays (`play`), so that the order is the check's to hold:

* `kill-newer` ends once its daemon has the request to end it, and a real session then takes the
  name while `kill`, stopped, cannot look: `kill` answers that it ended the session, saying that
  the name now belongs to a newer session, and leaves that one running;
* `kill-asked`'s daemon goes on answering as itself after it has the request, so `kill` says that
  it waits for the session to end, and answers once that daemon tells it how it ended;
* `kill-held` stops listening once it has the request and keeps holding the name's locks, a
  process no daemon answers for, so `kill` says that nothing answers for the session yet, and
  answers once the locks are let go;
* `kill-lost` closes `kill`'s first connection having answered nothing, so `kill`, which has asked
  nothing of the session then, asks again on another, and answers once the session it asked ends. -/
private def killChecks (e : Env) : IO Unit := do
  let newer ← play e "kill-newer"
  try
    let paused ← IO.mkRef false
    let killer := newer.kill.child.pid
    let asked ←
      newer.serveKill do
          -- the kill is this process's child, signalled only while it is not reaped
          if ← signalChild killer sigstop then
            paused.set (← await "the kill, sent SIGSTOP, to stop" (stopped killer))
    newer.stopListening
    newer.release
    let (startRc, _, _) ← e.cli #["start", "kill-newer", "/bin/sh"]
    let owner ← e.info "kill-newer" "pid"
    discard <| signalChild killer sigcont
    let (code, said) ← newer.kill.finish "the kill of kill-newer to end"
    let kept ← e.info "kill-newer" "pid"
    expect
        (asked && (← paused.get) && startRc == 0 && owner.isSome && kept == owner &&
          code == some (Linger.Os.Answer.code .done) &&
          has said "the name now belongs to a newer session")
        s!"kill answers that it ended a session whose name a newer session took before it looked, \
          and leaves that one running (exit {code}, said {repr said.trimAscii.toString})"
  finally
    newer.retire
    let _ ← e.cli #["kill", "kill-newer"]
  let asked ← play e "kill-asked"
  try
    let taken ← asked.serveKill (pure ())
    -- the daemon goes on answering each look as itself, and tells how the session ended only once
    -- `kill` has said that it waits
    let says : IO Bool := return has (← asked.kill.said.get) (killWaits "kill-asked")
    let answered ← IO.mkRef 0
    let ended ← IO.mkRef false
    discard <|
        await "the kill of kill-asked to say that it waits and then to hear the ending" do
          if ← asked.kill.ended then
            return true
          if let some fd← acceptWithin asked.listener 100 then
            try
              discard <|
                  playDaemon fd
                    (do
                      let told ← says
                      if told then
                        ended.set true
                      return told)
              answered.modify (· + 1)
            finally
              close fd
          return ← ended.get
    let waited ← says
    let (code, said) ← asked.kill.finish "the kill of kill-asked to end"
    expect
        (taken && (← answered.get) > 1 && waited && (← ended.get) &&
          code == some (Linger.Os.Answer.code .done))
        s!"kill says that it waits while the session's daemon goes on answering as itself, and \
          answers once that daemon tells it how the session ended (exit {code}, looks answered \
          {← answered.get}, said {repr said.trimAscii.toString})"
  finally
    asked.retire
  let held ← play e "kill-held"
  try
    let taken ← held.serveKill held.stopListening
    let waited ← held.kill.says ((Linger.App.client.killSays "kill-held" .held).getD "")
    let waiting := !(← held.kill.ended)
    held.release
    let (code, said) ← held.kill.finish "the kill of kill-held to end"
    expect
        (taken && !(← System.FilePath.pathExists held.socket) && waited && waiting &&
          code == some (Linger.Os.Answer.code .done))
        s!"kill says that nothing answers for the session yet while a process no daemon answers \
          for holds the name, and answers once that process lets it go (exit {code}, said \
          {repr said.trimAscii.toString})"
  finally
    held.retire
  let lost ← play e "kill-lost"
  try
    let dropped ←
      match ← acceptWithin lost.listener hangMs with
      | some fd =>
        close fd
        pure true
      | none =>
        hung "kill to reach the played daemon"
        pure false
    let taken ← lost.serveKill lost.stopListening
    lost.release
    let (code, said) ← lost.kill.finish "the kill of kill-lost to end"
    expect (dropped && taken && code == some (Linger.Os.Answer.code .done))
        s!"kill asks again when its connection is lost before an answer, and ends the session \
          (dropped {dropped}, asked again {taken}, exit {code}, said \
          {repr said.trimAscii.toString})"
  finally
    lost.retire

/-- How many connections `losing` loses: more than one, since a command that asks for more than one
thing connects more than once. -/
private def losses : Nat := 3

/-- Run `ask`, a command at the live session with ID `id`, while the first `losses` connections to
the session's socket are lost before any answer, as a daemon that ends leaves the connections it has
not answered: this check listens at the session's path in its daemon's place, takes each connection
and closes it, the last once it put the daemon's socket back, so that the next ask reaches the
daemon, until `ask` is over. How many connections came, and what `ask` gave. -/
private def losing {α : Type} (e : Env) (id : String) (ask : IO α) : IO (Nat × α) := do
  let socket := s!"{e.dir}/{id}.sock"
  let aside := s!"{e.dir}/{id}.aside"
  IO.FS.rename socket aside
  let restore : IO Unit := do
    if ← System.FilePath.pathExists aside then
      IO.FS.rename aside socket
  try
    let listener ← unixListen socket
    try
      setNonblock listener
      let over ← IO.mkRef false
      let lost ←
        IO.asTask (prio := .dedicated) do
            let mut came := 0
            while came < losses && !(← over.get) do
              if let some fd← acceptWithin listener 100 then
                came := came + 1
                if came == losses then
                  restore
                close fd
            restore
            return came
      let gave ← ask.toBaseIO
      over.set true
      let came ← IO.ofExcept (← IO.wait lost)
      return (came, ← IO.ofExcept gave)
    finally
      close listener
  finally
    restore

/-- A connection lost before its daemon answered tells a command nothing (`Start.heardOf`): each
command whose first ones are lost so (`losing`) asks again, and answers as if it had lost none. A
send makes none to lose, typing on the session's keyboard. The session is the only one of a state
directory of its own, since a listing asks every daemon of its directory. -/
private def lostChecks (e : Env) : IO Unit := do
  let own ← e.apart "lost"
  let name := "lost"
  let mark := "kept-here"
  let (startRc, _, _) ← own.cli #["start", name, "/bin/sh", "-c", s!"echo {mark}; exec cat"]
  let shown ← own.awaitCapture name mark
  expect (startRc == 0 && shown)
      s!"a session whose commands lose a connection runs (exit {startRc})"
  let (asked, (sentRc, _, sentErr)) ← losing own name (own.cli #["send", name, "x"])
  expect (asked == 0 && sentRc == Linger.Os.Answer.code .done && sentErr.isEmpty)
      s!"a send asks its session's daemon nothing (asked {asked}, exit {sentRc}, {sentErr.quote})"
  let answers (_ said : String) : Bool := said.isEmpty
  for (args, fits) in
    [(#["ls", "--porcelain"], fun out _ => (records out).any (·.1 == "pid")),
      (#["ls", "--porcelain", name], fun out _ => (records out).any (·.1 == "pid")),
      (#["capture", name], fun out _ => has out mark), (#["resize", name, "90", "30"], answers),
      (#["detach", name], answers), (#["rename", name, "lost-b"], answers)] do
    let (came, (code, out, said)) ← losing own name (own.cli args)
    expect (came == losses && code == Linger.Os.Answer.code .done && fits out said)
        s!"{" ".intercalate args.toList} asks again as often as its connection is lost before an answer \
          (lost {came}, exit {code}, {out.trimAscii.toString.quote}, {said.trimAscii.toString.quote})"
  for options in [#[], #["--read-only"]] do
    let (came, seen, code) ←
      losing own name do
          let client ← own.spawn (#["attach"] ++ options ++ #["lost-b"])
          try
            let seen ← client.awaitNeedle mark
            client.detach
            return (seen, ← client.awaitExit "an attach that lost a connection to exit")
          finally
            client.bye (sendDetach := false)
    expect (came == losses && seen && code == 0)
        s!"attach {" ".intercalate (options.toList ++ ["lost-b"])} asks again as often as its \
          connection is lost before an answer (lost {came}, shown {seen}, exit {code})"
  own.killAll #["lost-b", name]

/-- State is bounded by what it means: after any command, every lock file names a session or
an ending. A command on a name no record names leaves no lock file of it, a name with an ending
keeps them, as one does once a kill discarded its saved session, which leaves an end record that
says so, and a listing deletes the lock files of names nothing names, but not one another process
holds. -/
private def lockChecks (e : Env) : IO Unit := do
  let mut left : List String := []
  for args in
    [#["ls", "--porcelain", "ghost"], #["kill", "ghost"], #["resume", "ghost"],
      #["capture", "ghost"], #["capture", "--history", "ghost"], #["send", "ghost", "x"],
      #["detach", "ghost"], #["resize", "ghost", "80", "24"], #["wait", "ghost"],
      #["attach", "--read-only", "ghost"]] do
    let _ ← e.cli args
    unless ← locksGone e "ghost" do
      left := left ++ [String.intercalate " " args.toList]
  expect left.isEmpty s!"a command on a name no record names leaves no lock file of it: {left}"
  let ck : Linger.Session.Checkpoint.Ckpt Terminal.Vt.Vt :=
    { vt := Terminal.Vt.Vt.init 20 5, cwd := e.dir, fields := [] }
  IO.FS.writeBinFile s!"{e.dir}/orphan.ckpt" (Linger.Session.Checkpoint.saveBytes ck)
  let (_, listed, _) ← e.cli #["ls", "--porcelain", "orphan"]
  let kept := !(← locksGone e "orphan")
  let (killRc, _, _) ← e.cli #["kill", "orphan"]
  let record := (← (IO.FS.readBinFile s!"{e.dir}/orphan.end").toBaseIO).toOption.map (·.toList)
  expect
      (has listed "\"name\":\"orphan\"" && kept && killRc == 0 &&
        !(← System.FilePath.pathExists s!"{e.dir}/orphan.ckpt") &&
        record == some (Linger.Session.Record.encode .dismissed) &&
        !(← locksGone e "orphan"))
      "a saved session's lock files stay while its checkpoint does, and then with the end record the kill that discards it leaves"
  e.typeIn "ended" #["true"]
  let (endRc, _, _) ← e.cli #["kill", "ended"]
  let ended ←
    await "ended's socket to go" do
        return !(← System.FilePath.pathExists s!"{e.dir}/ended.sock")
  let _ ← e.cli #["ls", "--porcelain"]
  expect
      (endRc == 0 && ended && (← System.FilePath.pathExists s!"{e.dir}/ended.end") &&
        (← System.FilePath.pathExists s!"{e.dir}/ended.lock") &&
        (← System.FilePath.pathExists s!"{e.dir}/.locks/ended.lock") &&
        (← System.FilePath.pathExists s!"{e.dir}/.locks/ended.daemon"))
      "a name whose session ended keeps its lock files, its daemon lock's among them, which name its ending"
  IO.FS.createDirAll s!"{e.dir}/.locks"
  for name in ["stale", "held"] do
    IO.FS.writeFile s!"{e.dir}/{name}.lock" ""
    IO.FS.writeFile s!"{e.dir}/.locks/{name}.lock" ""
  let fd ← holdLock 0o600 s!"{e.dir}/held.lock"
  unless fd ≥ 0 do
    throw (IO.userError "fixture lock unavailable: held")
  try
    let (lsRc, _, _) ← e.cli #["ls", "--porcelain"]
    expect
        (lsRc == 0 && (← locksGone e "stale") &&
          (← System.FilePath.pathExists s!"{e.dir}/held.lock"))
        "a listing deletes the lock files of names nothing names, but not one another process holds"
  finally
    closeEverywhere fd.toUInt64.toUInt32
  let _ ← e.cli #["ls", "--porcelain"]
  expect (← locksGone e "held") "a lock file nothing names goes once no process holds it"
  e.typeIn "renamed" #["true"]
  let (renameRc, _, _) ← e.cli #["rename", "renamed", "renamed2"]
  let _ ← e.cli #["ls", "--porcelain"]
  expect
      (renameRc == 0 && (← System.FilePath.pathExists s!"{e.dir}/renamed.lock") &&
        !(← System.FilePath.pathExists s!"{e.dir}/names/.lock"))
      "a renamed session keeps its ID's lock files, which its entry names, and the names lock goes once let go"
  -- A check that starts a daemon ends it: the renamed session ends by its new name, and its daemon
  -- with it, so no run leaves one behind.
  let renamedDaemon ← e.daemonPid "renamed2"
  let (renamedRc, _, _) ← e.cli #["kill", "renamed2"]
  let renamedEnded ←
    match renamedDaemon with
    | some pid =>
      await s!"the daemon {pid} of renamed2 to end" (hasEnded pid)
    | none =>
      pure false
  -- its holder removes its socket last, after its worker ended
  expect (renamedRc == 0 && renamedEnded && (← e.letGo "renamed"))
      "a renamed session ends by its new name, and its daemon ends with it"
  -- A name has one owner at a time, whatever deletes its lock files (`startRace`): no start
  -- takes the name while another process holds its locks, and once their holder deletes their
  -- files and lets them go, exactly one start does: a racing one, or, when load brought every
  -- racer's deadline before the locks went, the next. No racer ends a session, so a start that
  -- took the name while the locks were held, or a second one, would be a second owner at once. A
  -- `kill` among the racers could end the first owner within the round, and a later start would
  -- then take the name after it: two starts that took it, one owner after another, which
  -- counting them cannot tell from two at once.
  IO.FS.createDirAll s!"{e.dir}/.locks"
  let mut rounds : List (Nat × Nat × Nat × Bool) := []
  for round in [0:4] do
    rounds := rounds ++ [← startRace e s!"race{round}"]
    let _ ← e.cli #["kill", s!"race{round}"]
  expect
      (rounds.all fun (takenHeld, waited, started, after) =>
        takenHeld == 0 && waited > 0 && started + (if after then 1 else 0) == 1)
      s!"no start takes a name while another process holds its locks, and once their holder \
        deletes their files and lets them go exactly one does, a racing one or the next, whatever \
        reads race (taken while held, daemons that waited, taken by the race, taken after it): \
        {rounds}"

/-- An offline read refuses a saved session, `name`, whose name another process holds a lock of,
`lock`, its socket's or its checkpoint's, as an owner does: it waits for the name as for a reader's
until its patience for a held name has passed, and then reads nothing. -/
private def ownedChecks (e : Env) (name lock : String) : IO Unit := do
  IO.FS.createDirAll s!"{e.dir}/.locks"
  let fd ← holdLock 0o600 lock
  unless fd ≥ 0 do
    throw (IO.userError s!"fixture lock unavailable: {lock}")
  try
    let (rc, out, _) ← e.cli #["capture", "--history", name]
    expect (rc != 0 && out.isEmpty) s!"offline reads refuse an owned resource: {lock}"
  finally
    closeEverywhere fd.toUInt64.toUInt32

/-- Exact command targets: a command names a session only by its exact name, never by a prefix, a
similar name or another case, and an offline read of a saved session reads its terminal exactly,
starting nothing, unless another process holds its name's socket lock (`ownedChecks`). -/
private def targetChecks (e : Env) : IO Unit := do
  e.typeIn "a_b" #["true"]
  let pid ← e.info "a_b" "pid"
  for name in ["", "   ", "a\tb", "a\u009bb", String.ofList (List.replicate 121 'a')] do
    let (rc, _, _) ← e.cli #["ls", "--porcelain", name]
    expect (rc == 2) s!"invalid target {repr name} is a usage error"
  let (prefixRc, _, _) ← e.cli #["ls", "--porcelain", "a"]
  expect (prefixRc != 0) "command lookup never selects a name by prefix"
  let (killRc, _, _) ← e.cli #["kill", "a b"]
  expect (killRc == Linger.Os.Answer.code .notFound && (← e.info "a_b" "pid") == pid && pid.isSome)
      "a kill of a name no session has is never rewritten into a similar one's"
  -- what linger says of a typed name it draws as it is written, U+FFFD for a bidirectional
  -- control, which would reorder the text after it
  let (bidiRc, bidiOut, bidiErr) ← e.cli #["kill", "a\u202Eb"]
  expect
      (bidiRc == Linger.Os.Answer.code .notFound && bidiOut.isEmpty &&
        bidiErr == "linger: no session 'a\uFFFDb'\n")
      s!"the line that says no session has a typed name holding U+202E shows U+FFFD for it \
        ({escapedText bidiErr})"
  let (waitRc, _, _) ← e.cli #["wait", "missing name"]
  expect (waitRc == Linger.Os.Answer.code .notFound)
      "wait of a clean name no session has answers that none has it"
  let (describeRc, _, _) ← e.cli #["describe", "a_b", "text"]
  expect (describeRc == 2 && (← e.info "a_b" "description").isNone)
      "describe is no command: a usage error that changes no session"
  let (vt, bytes) ← saveTerminal e "saved"
  let path := s!"{e.dir}/saved.ckpt"
  for (args, expected) in
    [(#["capture", "--history", "saved"], Terminal.Render.history vt),
      (#["capture", "saved"], Terminal.Render.screenText vt)] do
    let (rc, out, _) ← e.cli args
    expect (rc == 0 && out.toUTF8.toList == expected)
        s!"offline {repr args} reads the saved terminal exactly"
  expect
      ((← IO.FS.readBinFile path).toList == bytes.toList &&
        !(← System.FilePath.pathExists s!"{e.dir}/saved.sock"))
      "offline reads preserve the checkpoint and do not start a daemon"
  let (caseLiveRc, _, _) ← e.cli #["ls", "--porcelain", "A_B"]
  let (caseSavedRc, caseSavedOut, _) ← e.cli #["capture", "--history", "SAVED"]
  expect (caseLiveRc != 0 && caseSavedRc != 0 && caseSavedOut.isEmpty)
      "case variants never resolve to an existing live or saved session"
  IO.FS.writeBinFile s!"{e.dir}/bad.ckpt" ⟨#[1, 2, 3]⟩
  let (badRc, badOut, _) ← e.cli #["capture", "bad"]
  expect (badRc != 0 && badOut.isEmpty) "corrupt offline data fails without output"
  ownedChecks e "saved" s!"{e.dir}/saved.lock"

/-- Exclusive ownership across runtime directories that share a state directory: a daemon of one
holds its name, and its checkpoint, against every command of the other, which tells so at once,
and an offline reader of one holds a name only while it reads; independent runtime and state
directories each have a session of the name, and ownership moves once its owner has ended. -/
private def runtimeChecks (e : Env) : IO Unit := do
  let host := Linger.Target.Name.sanitize (← gethostname)
  let stateDir := s!"{e.dir}/state/linger/{host}"
  let checkpoint := s!"{stateDir}/work.ckpt"
  let daemonLock := s!"{stateDir}/.locks/work.daemon"
  let (firstRc, _, _) ← e.typeInStatus (splitEnv e 1) "work" #["true"]
  let saved ← awaitPath checkpoint
  let first ← workRecord e (splitEnv e 1)
  let firstPid := first.find? (·.1 == "pid")
  expect (firstRc == 0 && saved && firstPid.isSome)
      "first runtime owns a live session and its checkpoint"
  expect (← lockHeld daemonLock)
      "a daemon that answers holds its daemon lock, in the state directory runtime directories share"
  -- a daemon holds its name for its life, in whichever runtime directory, so a command of the
  -- other one that finds the name's locks held tells at once that a daemon holds it: one that
  -- waited for the locks would take its whole bound on every try, which load only lengthens
  let other := splitEnv e 2
  let ((secondRc, _, _), claimedAtOnce) ←
    quickly e other #["resume", "work"] Linger.Session.process.claimWaitMs
  expect (secondRc != 0 && claimedAtOnce)
      "another runtime directory cannot claim the same saved session, as its daemon finds at once"
  let ((offlineRc, offlineOut, _), capturedAtOnce) ←
    quickly e other #["capture", "--history", "work"] Linger.App.client.heldNameMs
  expect (offlineRc != 0 && offlineOut.isEmpty && capturedAtOnce)
      "a session live in another runtime directory cannot masquerade as offline, as a capture finds at once"
  let ((_, otherListing, _), listedAtOnce) ←
    quickly e other #["ls", "--porcelain"] Linger.Session.Shell.Inventory.listingMs
  expect
      ((records otherListing).contains ("state", "live") &&
        (records otherListing).contains ("status", Linger.Display.Status.name .unknown) &&
        listedAtOnce)
      "listing does not offer another runtime's owned checkpoint as resumable, and lists it live at once"
  let ((summaryRc, summary, _), summedAtOnce) ←
    quickly e other #["ls", "--summary"] Linger.App.client.summaryMs
  expect (summaryRc == 0 && summary.trimAscii.isEmpty && summedAtOnce)
      "a summary in another runtime directory counts its live session at once, with no attention to show"
  let ((exportRc, _, exportErr), exportedAtOnce) ←
    quickly e other #["ls", "--resurrect"] Linger.Import.impl.exportMs
  expect (exportRc != 0 && has exportErr "could not read live session: work" && exportedAtOnce)
      s!"an export in another runtime directory refuses its live session at once: {exportErr.trimAscii}"
  -- an offline reader of the first runtime directory holds a name only while it reads, so a
  -- command of the other one waits for it, as for a reader of its own, and then reads the
  -- name: past the hang bound, as long as a session's ending may hold its name
  let readName := "held-other"
  let readVt := (Terminal.Vt.Vt.init 20 2).feedBytes "other\r\nreader".toUTF8
  IO.FS.writeBinFile s!"{stateDir}/{readName}.ckpt"
      (Linger.Session.Checkpoint.saveBytes ⟨readVt, e.dir, [], none⟩)
  let (hold, release) ←
    pathsHold [s!"{e.dir}/r1/linger/{readName}.lock", s!"{stateDir}/.locks/{readName}.lock"]
  let read ←
    whileHeld hold release (Os.hangMs + stopMs) (e.cliEnv other #["capture", "--history", readName])
  let (readRc, readOut, readErr) := read.result
  expect
      (read.taken && read.released && read.outlasted && readRc == 0 &&
        readOut.toUTF8.toList == Terminal.Render.history readVt)
      s!"a command of another runtime directory waits for an offline reader of the first, which \
        holds the name only while it reads, past the hang bound, and then reads it \
        ({read.taken} {read.released} {read.outlasted} {readRc}: {readErr.trimAscii})"
  let (otherKillRc, _, _) ← e.cliEnv (splitEnv e 2) #["kill", "work"]
  -- the refused kill reaches no daemon of the first runtime directory, whose sockets it does not
  -- see, and starts none, so what it deletes it deletes before it ends, which it has
  let firstAfter ← workRecord e (splitEnv e 1)
  expect
      (otherKillRc != 0 && firstAfter.find? (·.1 == "pid") == firstPid &&
        (← System.FilePath.pathExists checkpoint))
      "commands in the other runtime cannot delete the live owner's saved state"
  let isolated := isolatedEnv e
  let (isolatedRc, _, _) ← e.typeInStatus isolated "work" #["true"]
  let separate ← workRecord e isolated
  let separatePid := separate.find? (·.1 == "pid")
  expect (isolatedRc == 0 && separatePid.isSome && separatePid != firstPid)
      "independent runtime and state directories allow the same session name"
  let _ ← e.cliEnv isolated #["kill", "work"]
  let original ← workRecord e (splitEnv e 1)
  expect (original.find? (·.1 == "pid") == firstPid)
      "ending an independent namesake leaves the original session intact"
  let _ ← e.cliEnv (splitEnv e 1) #["kill", "work"]
  let released ←
    await "the first runtime's work socket to go" do
        return !(← System.FilePath.pathExists s!"{e.dir}/r1/linger/work.sock")
  expect (released && !(← lockHeld daemonLock))
      "a daemon lets its daemon lock go before it stops listening"
  let (handoffRc, _, _) ← e.typeInStatus (splitEnv e 2) "work" #["true"]
  let successor ← workRecord e (splitEnv e 2)
  expect
      (released && handoffRc == 0 && (successor.find? (·.1 == "pid")).isSome &&
        successor.find? (·.1 == "pid") != firstPid &&
        (← lockHeld daemonLock))
      "ownership can transfer after cleanup, the lock files kept while a record names the name"

/-- The wait of a Lean caller in another runtime directory, for `elsewhereChecks`: the API's `wait`
of `name` in the namespace of the socket directory `sockets` and the state directory `state`,
with a deadline `ms` after it is called, and what it found, which it writes to `report`. -/
def waitProbe (args : List String) : IO UInt32 := do
  let [sockets, state, bin, name, ms, report] := args | return 98
  let some ms := ms.toNat? | return 98
  let env : Linger.App.Api.Env :=
    { dirs := { sockets, state }, client := "identity-probe", exe := bin, say := fun _ => pure () }
  let due := (← monotonicMs) + ms
  IO.FS.writeFile report (reprStr (← Linger.App.Api.wait env [name] (some due)))
  return 0

/-- A wait in one runtime directory on a session a daemon of another runs, in the state directory
they share, waits for as long as that daemon holds the name, past the patience for a name held
with no daemon answering (`Linger.App.Wait.heldNameMs`), and then tells how the session ended: a
Lean caller's wait whose deadline comes a second after that patience finds it late, and a
command's wait, begun before it, tells the ending of the kill that ends the session. Its runtime
and state directories are its own (`Env.apart`), so that it runs beside the rest. -/
private def elsewhereChecks (e : Env) : IO Unit := do
  let d ← e.apart "elsewhere"
  let host := Linger.Target.Name.sanitize (← gethostname)
  let (startRc, _, _) ← d.typeInStatus (splitEnv d 1) "far" #["true"]
  let waiter ←
    launch <|
        spawnGuarded
          { cmd := d.bin, args := #["wait", "far"], env := d.procEnv ++ splitEnv d 2,
            stdin := .null, stdout := .null, stderr := .piped }
  try
    let report := s!"{d.dir}/far.report"
    let ms := Linger.App.client.heldNameMs + 1000
    let probe ←
      launch <|
          spawnGuarded
            { cmd := (← IO.appPath).toString,
              args :=
                #["--wait-probe", s!"{d.dir}/r2/linger", s!"{d.dir}/state/linger/{host}", d.bin,
                  "far", toString ms, report],
              stdin := .null, stdout := .null, stderr := .null }
    let probed ← awaitProcess probe "the Lean caller's wait to reach its deadline" (ms + hangMs)
    let found := (← (IO.FS.readFile report).toBaseIO).toOption
    -- kept, a claim about time: the command's wait waits past its patience for a held name,
    -- which only a span longer than that patience shows, the probe's, which began after the
    -- command's wait and lasted a second past it: one that gave up has ended by now, and is
    -- reaped here
    let early ← waitProcess waiter 0
    let (killRc, _, _) ← d.cliEnv (splitEnv d 1) #["kill", "far"]
    let code ←
      match early with
      | some code =>
        pure (some code)
      | none =>
        awaitProcess waiter "the command's wait in the other runtime directory to end"
    let said := (← waiter.stderr.readToEnd).trimAscii
    expect
        (startRc == 0 && probed == some 0 && found == some (reprStr Linger.App.Api.Found.late) &&
          early.isNone &&
          killRc == 0 &&
          code == some 129)
        s!"a wait in another runtime directory waits past its patience while a daemon there holds \
          the name, and then tells how its session ended ({found}, ended early {early}, \
          rc={code}: {said})"
  finally
    reapOrKill waiter 0
    let _ ← d.cliEnv (splitEnv d 1) #["kill", "far"]

/-- A namespace of its own below the suite's, at `dir`: it, its names directory and its logs made,
each `0o700`, as linger keeps them; the names directory's path. -/
private def namespaceAt (dir : String) : IO String := do
  let names := s!"{dir}/names"
  for d in [dir, names, s!"{dir}/logs"] do
    IO.FS.createDirAll d
    chmod d 0o700
  return names

/-- Plant in the names directory `names` the two entries a crash or a failing disk may leave that
a read cannot read: `blank`'s empty, which holds no session ID, and `loop`'s a link to itself,
which no read can follow (`ELOOP`). -/
private def plantUnread (names : String) : IO Unit := do
  IO.FS.writeFile s!"{names}/blank" ""
  let made ← IO.Process.output { cmd := "ln", args := #["-s", "loop", s!"{names}/loop"] }
  unless made.exitCode == 0 do
    throw (IO.userError s!"ln -s loop {names}/loop: {made.stderr}")

/-- Every file of the namespace `dir`, by its path, type and size, as `find` lists them without
following a link: what a command that changes nothing leaves as it was. -/
private def filesOf (dir : String) : IO (List String) := do
  let out ← IO.Process.output { cmd := "find", args := #[dir, "-printf", "%p %y %s\n"] }
  return ((out.stdout.splitOn "\n").filter (!·.isEmpty)).mergeSort (· ≤ ·)

/-- What linger answers of the names entry of `name` in the names directory of the state directory
`state` that a read could not read, as `why` says, and the line it says of it on standard error,
as the command line renders it (`Client.Policy.unresolved`, `Cli.render`), split where the
system's words go, which a check cannot know beforehand, given as `@why@`: the answer's code, and
the line before and after them, all of it before them where it has none. -/
private def unresolvedSaid (state name : String) (why : Linger.Session.Names.Unread) :
    UInt32 × String × String :=
  let (answer, text) := Linger.App.client.unresolved name state why
  let line := Linger.App.cli.render { text }
  match line.splitOn "@why@" with
  | [before, after] => (Linger.Os.Answer.code answer, before, after)
  | _ => (Linger.Os.Answer.code answer, line, "")

/-- Whether `err` is the one line `said` gives: the line itself, where it holds no words of the
system's, and otherwise with some in their place. -/
private def saysOne (said : UInt32 × String × String) (err : String) : Bool :=
  let (_, before, after) := said
  if after.isEmpty then err == before
  else
    err.startsWith before && err.endsWith after && err.length > before.length + after.length &&
      (err.splitOn "\n").length == 2

/-- A line `said` gives, as `serve` says it: without the command line's `linger: ` and the line's
end. -/
private def plainSaid (line : String) : String :=
  ((line.dropPrefix "linger: ").copy.dropSuffix "\n").copy

/-- `linger serve` in the namespace `extra` names, given `lines` on its standard input, which then
ends: its exit status and what it wrote, once it ended within a command's guard (`commandMs`), and
137 and nothing once that guard killed it (`hung`). -/
private def served (e : Env) (extra : Array (String × Option String)) (lines : List String) :
    IO (UInt32 × String) := do
  let child0 ←
    launch
        (spawnGuarded
          { cmd := e.bin, args := #["serve"], cwd := some e.home, env := e.procEnv ++ extra,
            stdin := .piped, stdout := .piped, stderr := .null })
  let (input, child) ← child0.takeStdin
  let held ← IO.mkRef (some input)
  let out ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  if let some handle← held.get then
    handle.putStr (String.join (lines.map (· ++ "\n")))
    handle.flush
  -- its input ends as the handle goes
  held.set none
  match ← waitOrKill child commandMs with
  | some code =>
    return (code, ← IO.ofExcept (← IO.wait out))
  | none =>
    hung "linger serve to end" commandMs
    recordFailure
    return (137, "")

/-- Every command that names a session refuses a name whose names entry a read of the names
directory could not read, as `unread_refused` states of `Names.lookup`, in a namespace of its own:
of an entry that holds no session ID it says so and answers `notDone`, and of one whose read failed
it says that it could not be read, in the system's words, and answers `failed`, on one line, in the
words of `Client.Policy.unresolved`, each starting nothing and leaving every file as it was, the
entry among them. Each path a command takes to the name is checked: `withSession`'s (resume, send,
detach, kill, capture, resize and a read-only attach), `withNew`'s (start and an attach), `wait`'s,
`rename`'s of its old name and of its new one, `ls NAME`'s and a watch's, `serve`'s
`session/screen`. -/
private def unreadChecks (e : Env) : IO Unit := do
  let ns := s!"{e.dir}/unread"
  let names ← namespaceAt ns
  plantUnread names
  let extra := #[("LINGER_DIR", some ns)]
  let blank := unresolvedSaid ns "blank" (.empty "blank")
  let loop := unresolvedSaid ns "loop" (.failed "loop" "@why@")
  let before ← filesOf ns
  let unchanged : IO Bool := do
    return (← filesOf ns) == before
  for (what, args) in
    [("start", fun n => #["start", n, "/bin/sh"]), ("resume", fun n => #["resume", n]),
      ("send", fun n => #["send", n, "x"]), ("detach", fun n => #["detach", n]),
      ("kill", fun n => #["kill", n]), ("capture", fun n => #["capture", n]),
      ("resize", fun n => #["resize", n, "80", "24"]), ("wait", fun n => #["wait", n]),
      ("rename of its name", fun n => #["rename", n, "renamed"]),
      ("rename to its name", fun n => #["rename", "nobody", n]),
      ("ls of its name", fun n => #["ls", "--porcelain", n])] do
    let (blankRc, blankOut, blankErr) ← e.cliEnv extra (args "blank")
    let (loopRc, loopOut, loopErr) ← e.cliEnv extra (args "loop")
    expect
        (blankRc == blank.1 && blankOut.isEmpty && saysOne blank blankErr && loopRc == loop.1 &&
          loopOut.isEmpty &&
          saysOne loop loopErr &&
          (← unchanged))
        s!"{what} refuses a name whose names entry holds no session ID, answering {blank.1}, and \
          one whose entry could not be read, answering {loop.1}, saying why on one line and \
          changing nothing (rc {blankRc} and {loopRc}: {escapedText (blankErr ++ loopErr)})"
  for (what, args) in
    [("an attach", fun n => #["attach", n]),
      ("a read-only attach", fun n => #["attach", "--read-only", n])] do
    let mut found := #[]
    for (n, said) in [("blank", blank), ("loop", loop)] do
      let client ← e.spawnEnv #[s!"LINGER_DIR={ns}"] (args n)
      let shown ← IO.mkRef ByteArray.empty
      let told ← client.awaitText shown (hasText · (plainSaid said.2.1))
      let rc ← client.awaitExit
      client.bye (sendDetach := false)
      found := found.push (told, rc == Int64.ofNat said.1.toNat)
    expect (found.all (· == (true, true)) && (← unchanged))
        s!"{what} on a terminal refuses a name whose names entry holds no session ID and one \
          whose entry could not be read, saying why and answering as every command does, and \
          changes nothing ({found})"
  let rpc (id : Nat) (method params : String) : String :=
    s!"\{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"{method}\",\"params\":{params}}"
  let (rc, out) ←
    served e extra
        [rpc 1 "initialize"
            ("{\"protocolVersion\":\"1\",\"clientInfo\":{\"name\":\"identity\"}," ++
              "\"capabilities\":{}}"),
          "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}",
          rpc 2 "session/screen" "{\"name\":\"blank\"}",
          rpc 3 "session/screen" "{\"name\":\"loop\"}"]
  let answered (id : Nat) (answer : String) (said : UInt32 × String × String) : Bool :=
    let opening :=
      s!"\{\"id\":{id},\"jsonrpc\":\"2.0\",\"result\":\{\"answer\":\"{answer}\"," ++
        s!"\"code\":{said.1},\"said\":[\"{plainSaid said.2.1}"
    let closing := s!"{plainSaid said.2.2}\"],\"saidDropped\":0}}"
    (lines out).any fun line =>
      if said.2.2.isEmpty then line == opening ++ closing
      else
        line.startsWith opening && line.endsWith closing &&
          line.length > opening.length + closing.length &&
          !line.contains '\uFFFD'
  expect (rc == 0 && answered 2 "notDone" blank && answered 3 "failed" loop && (← unchanged))
      s!"a watch, serve's session/screen, refuses a name whose names entry holds no session ID and \
        one whose entry could not be read, saying why, as every command does, and changes \
        nothing (rc {rc}: {escapedText out})"

/-- What a listing of every session tells on standard error of the sweep it makes (`Names.Told`),
in a namespace of its own, each listing exiting 0 and listing the saved session there: nothing,
where its read of the names directory is whole and finds no session no name leads to, as it writes
the name record of the session whose entry an older linger wrote, carrying the entry's name; a line
for each session whose entry went and that it gives a name back, the digits of its fresh ID where
its records carry none (`Recovery.relinked`), whose entry and name record it writes, and a line for
each session whose records it keeps though no name leads to them and that it cannot re-link, as one
whose name record a newer linger wrote, which stay as they are, its log too (`Recovery.orphaned`),
as it prunes an entry no session holds and sweeps a log no name leads to; and, where an entry
could not be read, a line for each such entry in the words a command that names it says
(`Client.Policy.unresolved`) and no row for it, while the sweep and the prune write nothing and
tell no orphan, as `names_one_to_one` states of a read that is not whole. -/
private def toldChecks (e : Env) : IO Unit := do
  let ns := s!"{e.dir}/told"
  let names ← namespaceAt ns
  let extra := #[("LINGER_DIR", some ns)]
  let kept := ".00000000000000a7"
  let orphan := ".00000000000000c3"
  let stale := ".00000000000000d4"
  let swept := ".00000000000000e5"
  let newer := ".00000000000000f6"
  let bytes :=
    Linger.Session.Checkpoint.saveBytes
      ⟨(Terminal.Vt.Vt.init 20 2).feedBytes "kept".toUTF8, ns, [], none⟩
  let bytesAt (path : String) : IO (Option (List UInt8)) := do
    try
      return some (← IO.FS.readBinFile path).data.toList
    catch _ =>
      return none
  IO.FS.writeBinFile s!"{ns}/{kept}.ckpt" bytes
  IO.FS.writeFile s!"{names}/kept" kept
  let listed (out : String) : List String := (listingRecords out).filterMap (·.lookup "name")
  let (wholeRc, wholeOut, wholeErr) ← e.cliEnv extra #["ls", "--porcelain"]
  expect (wholeRc == 0 && wholeErr.isEmpty && listed wholeOut == ["kept"])
      s!"a listing whose read of the names directory is whole, of no session no name leads to, \
        says nothing on standard error (rc {wholeRc}, listed {listed wholeOut}: \
        {escapedText wholeErr})"
  let keptRecord ← bytesAt s!"{ns}/{kept}.name"
  expect (keptRecord == some (Linger.Session.names.recordBytes "kept"))
      s!"a listing writes the name record of a session whose entry an older linger wrote, \
        carrying the entry's name ({keptRecord})"
  let leftovers := [s!"{ns}/{orphan}.ckpt", s!"{names}/stale", s!"{ns}/logs/{swept}.log"]
  let plantLeftovers : IO Unit := do
    IO.FS.writeBinFile s!"{ns}/{orphan}.ckpt" bytes
    IO.FS.writeFile s!"{names}/stale" stale
    IO.FS.writeFile s!"{ns}/logs/{swept}.log" ""
  plantLeftovers
  -- a session whose name record a newer linger wrote, in format 2, which this one does not read,
  -- and its log, with neither a checkpoint nor an end record
  let newerRecord := Linger.Session.Names.NameRecord.header 2 ++ [0x6e]
  IO.FS.writeBinFile s!"{ns}/{newer}.name" (ByteArray.mk newerRecord.toArray)
  IO.FS.writeFile s!"{ns}/logs/{newer}.log" "newer\n"
  let (orphanRc, orphanOut, orphanErr) ← e.cliEnv extra #["ls", "--porcelain"]
  let there ← leftovers.mapM fun path => (System.FilePath.mk path).pathExists
  let relinkedName := "00000000000000c3"
  let entry ← bytesAt s!"{names}/{relinkedName}"
  let record ← bytesAt s!"{ns}/{orphan}.name"
  let newerKept := [← bytesAt s!"{ns}/{newer}.name", ← bytesAt s!"{ns}/logs/{newer}.log"]
  expect
      (orphanRc == 0 &&
        orphanErr ==
          Linger.App.cli.render { text := Linger.App.Recovery.relinked relinkedName orphan ns } ++
            Linger.App.cli.render { text := Linger.App.Recovery.orphaned newer ns } &&
        listed orphanOut == ["kept"] &&
        there == [true, false, false] &&
        entry == some (Linger.Session.names.entryBytes orphan) &&
        record == some (Linger.Session.names.recordBytes relinkedName) &&
        newerKept == [some newerRecord, some "newer\n".toUTF8.data.toList])
      s!"a listing whose sweep finds a session whose entry went gives it the digits of its fresh \
        ID as its name, writing its entry and its name record, and says so, a line, and keeps the \
        records of a session whose name record a newer linger wrote, saying so, a line, as it \
        prunes an entry no session holds and sweeps a log no name leads to (rc {orphanRc}, listed \
        {listed orphanOut}, left {there}, entry {entry}, record {record}, newer {newerKept}: \
        {escapedText orphanErr})"
  plantLeftovers
  plantUnread names
  let (unreadRc, unreadOut, unreadErr) ← e.cliEnv extra #["ls", "--porcelain"]
  let saidLines := ((unreadErr.splitOn "\n").filter (!·.isEmpty)).map (· ++ "\n")
  let blank := unresolvedSaid ns "blank" (.empty "blank")
  let loop := unresolvedSaid ns "loop" (.failed "loop" "@why@")
  let there ← leftovers.mapM fun path => (System.FilePath.mk path).pathExists
  expect
      (unreadRc == 0 && saidLines.length == 2 && saidLines.any (saysOne blank) &&
        saidLines.any (saysOne loop) &&
        listed unreadOut == [relinkedName, "kept"] &&
        there == [true, true, true])
      s!"a listing whose read of the names directory finds entries it could not read says so of \
        each, a line each in the words a command that names it says, lists no row for them, \
        tells no orphan and removes nothing (rc {unreadRc}, listed {listed unreadOut}, left \
        {there}: {escapedText unreadErr})"

/-- **A command reads a key against its session's name record, and a listing of every session
gives each session whose entry went its name back** (`unread_refused`, `records_named`), in a
namespace of its own: a rename onto the key of a session that a rename named otherwise, whose
entry went, replaces nothing and leaves that session's files as they were, and writes the renamed
session's name record, carrying its new name; the listing that follows gives the session whose
entry went the name its record carries, writing its entry and saying so, a line, writes the name
record of a session whose entry an older linger wrote, removes every file of a session that holds
only a dismissed end record, keeps the records of a session whose name record a newer linger
wrote, saying so, a line, and lists a session whose end record could not be read as one whose
state it cannot tell; a capture by the name given back shows that session's screen; one of the key
whose record a newer linger wrote refuses it, saying why, in the words of
`Client.Policy.unresolved`; a rename to `r ✓` writes the name record as the first build that wrote
one wrote it (`Frozen.nameRecord1`); and a start under a key whose record carries another name
gives its session a fresh ID, whose name record carries the key, leaving the session the key was
as it was. -/
private def relinkChecks (e : Env) : IO Unit := do
  let ns := s!"{e.dir}/relink"
  let names ← namespaceAt ns
  let extra := #[("LINGER_DIR", some ns)]
  let screen (text : String) : ByteArray :=
    Linger.Session.Checkpoint.saveBytes
      ⟨(Terminal.Vt.Vt.init 20 2).feedBytes text.toUTF8, ns, [], none⟩
  let bytesAt (path : String) : IO (Option (List UInt8)) := do
    try
      return some (← IO.FS.readBinFile path).data.toList
    catch _ =>
      return none
  let recordOf (name : String) : ByteArray :=
    ByteArray.mk (Linger.Session.names.recordBytes name).toArray
  let listed (out : String) : List String := (listingRecords out).filterMap (·.lookup "name")
  -- the session `k`, which a rename named `m` and whose entry went, and the session `old`
  IO.FS.writeBinFile s!"{ns}/k.ckpt" (screen "k-screen")
  IO.FS.writeBinFile s!"{ns}/k.name" (recordOf "m")
  IO.FS.writeBinFile s!"{ns}/old.ckpt" (screen "old-screen")
  let (renameRc, _, renameErr) ← e.cliEnv extra #["rename", "old", "k"]
  let kept ← bytesAt s!"{ns}/k.ckpt"
  let entry ← bytesAt s!"{names}/k"
  let record ← bytesAt s!"{ns}/old.name"
  expect
      (renameRc == 0 && kept == some (screen "k-screen").data.toList &&
        entry == some (Linger.Session.names.entryBytes "old") &&
        record == some (Linger.Session.names.recordBytes "k"))
      s!"a rename onto the key of a session a rename named otherwise, whose entry went, replaces \
        nothing, and writes the renamed session's name record (rc {renameRc}, kept {kept.isSome}, \
        entry {entry}, record {record}: {escapedText renameErr})"
  -- an entry an older linger wrote, a session that holds only a dismissed end record, a session
  -- whose name record a newer linger wrote, and one whose end record no read can read
  IO.FS.writeFile s!"{names}/p" ".00000000000000f1"
  IO.FS.writeBinFile s!"{ns}/.00000000000000f1.ckpt" (screen "p")
  IO.FS.writeBinFile s!"{ns}/.00000000000000b8.end"
      (ByteArray.mk (Linger.Session.Record.encode .dismissed).toArray)
  let newerRecord := Linger.Session.Names.NameRecord.header 2 ++ [0x75]
  IO.FS.writeBinFile s!"{ns}/u.ckpt" (screen "u")
  IO.FS.writeBinFile s!"{ns}/u.name" (ByteArray.mk newerRecord.toArray)
  IO.FS.writeBinFile s!"{ns}/b.ckpt" (screen "b")
  let made ← IO.Process.output { cmd := "ln", args := #["-s", "b.end", s!"{ns}/b.end"] }
  let (lsRc, lsOut, lsErr) ← e.cliEnv extra #["ls", "--porcelain"]
  let given ← bytesAt s!"{names}/m"
  let pRecord ← bytesAt s!"{ns}/.00000000000000f1.name"
  let dismissed ← System.FilePath.pathExists s!"{ns}/.00000000000000b8.end"
  let dismissedNamed ← System.FilePath.pathExists s!"{names}/00000000000000b8"
  let newerKept := [← bytesAt s!"{ns}/u.ckpt", ← bytesAt s!"{ns}/u.name"]
  let broken := (listingRecords lsOut).find? (·.lookup "name" == some "b")
  expect
      (lsRc == 0 &&
        lsErr ==
          Linger.App.cli.render { text := Linger.App.Recovery.relinked "m" "k" ns } ++
            Linger.App.cli.render { text := Linger.App.Recovery.orphaned "u" ns } &&
        listed lsOut == ["b", "k", "p"] &&
        given == some (Linger.Session.names.entryBytes "k"))
      s!"a listing gives a session whose entry went the name its record carries and says so, a \
        line, and says, a line, that it keeps the records of a session whose name record a newer \
        linger wrote (rc {lsRc}, listed {listed lsOut}, entry {given}: {escapedText lsErr})"
  expect (pRecord == some (Linger.Session.names.recordBytes "p"))
      s!"a listing writes the name record of a session whose entry an older linger wrote \
        ({pRecord})"
  expect (!dismissed && !dismissedNamed)
      s!"a listing removes every file of a session that holds only a dismissed end record, and \
        gives it no name (end record left {dismissed}, named {dismissedNamed})"
  expect (newerKept == [some (screen "u").data.toList, some newerRecord])
      s!"a listing keeps every file of a session whose name record a newer linger wrote \
        ({newerKept})"
  expect
      (made.exitCode == 0 && (broken.bind (·.lookup "state")) == some "resumable" &&
        (broken.bind (·.lookup "status")) == some (Linger.Display.Status.name .unknown))
      s!"a listing lists a saved session whose end record could not be read as one whose state it \
        cannot tell ({broken})"
  let (mRc, mOut, mErr) ← e.cliEnv extra #["capture", "m"]
  expect (mRc == 0 && mOut.contains "k-screen")
      s!"a capture by the name a listing gave back shows that session's screen (rc {mRc}: \
        {escapedText (mOut ++ mErr)})"
  let refused := unresolvedSaid ns "u" (.recordNewer "u" 2)
  let (uRc, uOut, uErr) ← e.cliEnv extra #["capture", "u"]
  let uKept := [← bytesAt s!"{ns}/u.ckpt", ← bytesAt s!"{ns}/u.name"]
  expect
      (uRc == refused.1 && uOut.isEmpty && saysOne refused uErr &&
        uKept == [some (screen "u").data.toList, some newerRecord])
      s!"a capture of a key whose name record a newer linger wrote refuses it, saying why, and \
        changes nothing (rc {uRc}: {escapedText uErr})"
  let (markRc, _, markErr) ← e.cliEnv extra #["rename", "k", "r ✓"]
  let marked ← bytesAt s!"{ns}/old.name"
  expect (markRc == 0 && marked == some Linger.Session.Frozen.nameRecord1)
      s!"a rename to 'r ✓' writes the name record as the first build that wrote one wrote it \
        (rc {markRc}, record {marked}: {escapedText markErr})"
  -- the session `j`, which a rename named `i`
  IO.FS.writeBinFile s!"{ns}/j.ckpt" (screen "j")
  IO.FS.writeBinFile s!"{ns}/j.name" (recordOf "i")
  IO.FS.writeFile s!"{names}/i" "j"
  let (startRc, _, startErr) ← e.cliEnv extra #["start", "j", "/bin/sh", "-c", "exit 0"]
  let fresh := (← bytesAt s!"{names}/j").bind fun b => String.fromUTF8? (ByteArray.mk b.toArray)
  let freshRecord ←
    match fresh with
    | some id =>
      bytesAt s!"{ns}/{id}.name"
    | none =>
      pure none
  let jKept := [← bytesAt s!"{ns}/j.ckpt", ← bytesAt s!"{ns}/j.name", ← bytesAt s!"{names}/i"]
  let (waitRc, _, _) ← e.cliEnv extra #["wait", "j"]
  expect
      (startRc == 0 && (fresh.any (·.startsWith ".")) &&
        freshRecord == some (Linger.Session.names.recordBytes "j") &&
        jKept ==
          [some (screen "j").data.toList, some (Linger.Session.names.recordBytes "i"),
            some (Linger.Session.names.entryBytes "j")] &&
        waitRc == 0)
      s!"a start under a key whose name record carries another name gives its session a fresh ID, \
        whose name record carries the key, and leaves the session the key was as it was (rc \
        {startRc} and {waitRc}, ID {fresh}, record {freshRecord}: {escapedText startErr})"

/-- The identity suite: exact command targets and exclusive ownership of sockets and saved
state. The checks that wait out a patience for an ending or for a held name run beside the rest,
each on names of its own (`together`), once the lock checks, which listings of every name bear
on, have been checked. -/
def run : IO UInt32 :=
  Env.suite "identity" fun e => do
    try
      lockChecks e
      let _ ← saveTerminal e "owned"
      together
          [killChecks e, targetChecks e, ownedChecks e "owned" s!"{e.dir}/.locks/owned.lock",
            runtimeChecks e, elsewhereChecks e, unreadChecks e, toldChecks e, relinkChecks e,
            freedChecks e, lostChecks e]
    finally
      e.killAll #["a_b", "saved", "owned", "ended", "race0", "race1", "race2", "race3"]
      let _ ← e.cliEnv (splitEnv e 2) #["kill", "held-other"]
      for runtime in [1, 2] do
        let _ ← e.cliEnv (splitEnv e runtime) #["kill", "work"]
        pure ()
      let _ ← e.cliEnv (isolatedEnv e) #["kill", "work"]
      let _ ← e.cliEnv #[("LINGER_DIR", some s!"{e.dir}/relink")] #["kill", "j"]
      let _ ←
        await "the identity suite's sockets to go" do
            return !(← System.FilePath.pathExists s!"{e.dir}/a_b.sock") &&
                !(← System.FilePath.pathExists s!"{e.dir}/r1/linger/work.sock") &&
                !(← System.FilePath.pathExists s!"{e.dir}/r2/linger/work.sock") &&
                !(← System.FilePath.pathExists s!"{e.dir}/r3/linger/work.sock")

end Linger.Session.Suites.Identity
