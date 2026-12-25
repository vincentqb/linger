module

public import Os.WorldCode
public import Linger.Session.CoreCode.Start
public import Terminal.CoreCode.Replay
public import Linger.Session.CoreCode.Process -- shake: keep (the compiler unfolds `process.Gate` publicly)
import Linger.Os.CoreCode.Env
import Linger.Os.CoreCode.Answer
import Linger.Session.WorldCode.Paths
import Linger.Session.WorldCode.Names
import Linger.Session.WorldCode.Inventory
import Linger.Session.WorldCode.Client
import Linger.Session.CoreCode.Names
import Linger.Session.WorldCode.Daemon.Loop
import Linger.Session.WorldCode.Daemon.Writers

public section

/-! # Linger.Session.Shell.Daemon — a session's daemon

A daemon serves one session: it claims the name's locks, then starts the session or resumes it,
its first writes at the begin fence, and runs its program (`serve`); an upgraded image takes over
the session the image it replaced handed over (`adopt`), and a takeover's daemon one that a daemon
which hands nothing over held (`serveTaken`). Each then serves the session in the poll loop
(`run`, `Daemon/Loop.lean`), whose calls that can wait on a disk or on another process the
writers its image starts make (`Daemon/Writers.lean`), and first logs what the host keeps from it
(`Os.Shell.lacks`), once an image (`serveLoop`).
-/

namespace Linger.Session.Shell.Daemon

open Os.Shell
open Linger.Session (Event Effect Outcome maxClients)
open Terminal
open Terminal.Replay (Plan)

/-- The line a starting daemon logs the first time it finds a lock held: it waits for its locks
up to the process's `claimWaitMs`, the hang bound (`patient`), since an offline reader holds both
only while it loads and prints a checkpoint, which a loaded host slows. `connectUpsert` waits for
this daemon's socket or report at most `socketWaitCapMs` before it takes the request's ticket,
which this daemon takes at its commit point, once it holds its locks and has read its checkpoint,
or as it first reports. -/
def claimWaitLine (name : String) : String :=
  s!"linger: session '{name}' is busy; waiting up to {Linger.Session.process.claimWaitMs} ms for \
    its locks"

/-- The line a daemon logs when it could not take its daemon lock (`Paths.takeDaemonLock`): it
serves without it, and a process of another runtime directory that shares the state directory
then waits for the name's locks as for a reader's, up to its deadline, before it tells that the
session is live. -/
def daemonLockLine (name : String) : String :=
  s!"linger: session '{name}' could not take its daemon lock; another runtime directory's \
    commands wait for its locks before they tell it is live"

/-- The line a command says of the session `name` when the daemon that answers for it says that
its session ended: that daemon holds the name only until its last writes are over
(`Session.Disk.Next.hold`), so nothing starts under it meanwhile. -/
def endingLine (name : String) : String :=
  s!"session '{name}' has ended; its daemon holds the name until its last writes are over"

/-- The line `start` says of the saved session `name` that holds the name, from the bytes of its
end record, `record`, which the daemon reads holding the name's locks: when the record says that
the program exited, that it ended, and how, which an attach at a terminal shows and then discards;
when it says that a signal from outside linger ended the program, or that linger could not see how
it ended (`Outcome.interrupts`), that it is saved, and how the program ended, and when it says no
end, that it is saved, either of which an attach resumes; each time, that `kill` discards it. -/
def savedLine (name : String) (record : Option (List UInt8)) : String :=
  match record.bind Linger.Session.Record.decode with
  | some (.ended outcome) =>
    let how := (Linger.Session.Shell.Client.Ending.outcome outcome).describe
    if outcome.interrupts then
      s!"session '{name}' is saved ({how}); attach to resume it, or kill it to discard it"
    else
      s!"session '{name}' ended ({how}); attach to see it, which discards it, or kill it to \
        discard it"
  | _ => s!"session '{name}' is saved; attach to resume it, or kill it to discard it"

/-- Retry a held startup claim while the daemon waits for its holder (`Paths.holderAt`), the
session with ID `id`: never while a daemon that answers on the session's socket at `sockPath` says
what it is, live or ended, which `heard` hears, since such a daemon owns the name for its lifetime,
nor while one holds its daemon lock at `daemonPath` in another runtime directory, which no socket
here answers for; and for any other holder until `deadline`, a daemon that tells nothing among
them, its connection lost or silent, as a hung one does, each ask of a daemon's `info` waiting no
longer than the deadline (`Inventory.lookFor`), and read as the process reads a look
(`Process.heard`). Report the first wait. -/
private def claimRetry (id name sockPath daemonPath : String) (deadline : Nat)
    (reported : IO.Ref Bool) (heard : Start.Heard → IO Unit) : IO Bool := do
  let holder : Linger.Session.Claim.Holder ←
    match ← Paths.holderAt sockPath daemonPath with
    | .daemon =>
      match Linger.Session.process.heard (← Inventory.lookFor id deadline) with
      | none =>
        pure .transient
      | some .nobody =>
        pure .daemon
      | some told =>
        heard told
        pure .daemon
    | .transient =>
      pure .transient
  match Linger.Session.names.onLock (some holder) ((← monotonicMs) ≥ deadline) with
  | .wait =>
    unless ← reported.get do
      reported.set true
      report (claimWaitLine name)
    nap deadline 10
  | _ =>
    return false

/-- How a daemon keeps its name's end record: `Linger.Session.Shell.Record`, or nothing in a suite
that serves without one. -/
structure RecordFile (M : Session.Machine Terminal.Vt.Vt Plan) where
  /-- The record's bytes, or `none` when there is no record. -/
  load : IO (Option (List UInt8))
  /-- Replace the record. -/
  save : Linger.Session.Record → IO Unit
  /-- Replace the record, durably when the flag it is given first says to flush it and flushing
  nothing otherwise, unless the check it is given says no right before the replacement's commit,
  which then throws and leaves the record as it was. -/
  writeIf : Bool → IO Bool → Linger.Session.Record → IO Unit
  /-- Put back the bytes `load` gave, or remove the record when it gave none. -/
  restore : Option (List UInt8) → IO Unit
  /-- The bytes of the name's final screen, or `none` when there is none. -/
  loadFinal : IO (Option ByteArray)
  /-- Leave the session's terminal as the name's final screen, durably when the flag it is given
  says to flush it and flushing nothing otherwise. -/
  saveFinal : Bool → M.State → IO Unit
  /-- Put back what `loadFinal` gave, or remove the final screen when it gave none. -/
  restoreFinal : Option ByteArray → IO Unit
  /-- Remove the final screen unless the check it is given says no right before the removal, which
  then throws and leaves it as it was. -/
  dropFinalIf : IO Bool → IO Unit

/-- Serve the session from `latest` in the poll loop until it ends (`run`), first saying in the
daemon's log what the host keeps from it (`Os.Shell.lacks`), once an image. -/
private def serveLoop {M : Session.Machine Terminal.Vt.Vt Plan} (id : String) (login : Bool)
    (latest : IO.Ref (Rt M)) : IO Unit := do
  for lack in ← Os.Shell.lacks do
    report s!"linger: {lack.line}"
  run id login latest

/-- The request of the command that began this daemon, as `start`, `resume` and an attach do: the
command waits a bounded time for the answer, and when that wait runs out it races this daemon for
the request's ticket; when this daemon took it first, the command waits on while it lives, a
bounded time more, after which it says that it cannot tell whether the program started, and an
answer this daemon tells then is one nothing reads. -/
structure Request where
  /-- Take the ticket, once: `true` when this daemon holds it, `false` when the command took it
  first and so answered that nothing starts. -/
  take : IO Bool
  /-- Tell the command what this daemon did, holding the ticket: it takes the ticket first if
  nobody has, and tells nothing when the command took it. -/
  tell : Start.Report → IO Unit
  /-- `tell` at once, though this daemon holds the name on, as one whose start's first writes did
  not reach the disk in time holds it until they are over: a command whose daemon `tell` waits
  for, until it lets the name go, hears it then. -/
  tellNow : Start.Report → IO Unit := tell
  /-- Hear what this daemon's claim of the name's locks heard of the daemon that holds them as it
  gave the claim up, a live or an ended one (`claimRetry`). -/
  heard : Start.Heard → IO Unit := fun _ => pure ()

/-- What a daemon may start from, as its command decided from the name's checkpoint
(`Linger.App.Recovery.decide`): the saved terminal, directory and record fields to resume, `none` for a
new session, or, when it may do neither, the status its command answers and the line it says. -/
abbrev Recovered : Type :=
  Except (UInt8 × String) (Option (Terminal.Vt.Vt × String × List (String × String)))

/-- The spec's name for the operating system's report of a program that could not start: one given
more words and environment than an exec takes was found and could not be run. -/
private def failureOf : SpawnFailure → Linger.Session.Spawn.Failure
  | .directory why => .directory why
  | .notFound why => .notFound why
  | .notRunnable why => .notRunnable why
  | .tooBig why => .notRunnable why

/-- What the operating system resets of a program's start, as linger's request says it. -/
private def resetOf (reset : Linger.Session.Spawn.Reset) : SpawnReset :=
  { dispositions := reset.dispositions, mask := reset.mask, descriptors := reset.descriptors,
    hugePages := reset.hugePages }

/-- Why a program could not start, for a person. -/
private def failureText (failure : Linger.Session.Spawn.Failure) (prog cwd : String) : String :=
  match failure with
  | .directory why => s!"cannot enter the directory {cwd}: {why}"
  | .notFound _ => s!"{prog}: not found"
  | .notRunnable why => s!"{prog}: cannot be run: {why}"

/-- The session's notification socket, bound afresh at `path`, the path its program's
`NOTIFY_SOCKET` names: a file left there, which only a daemon of the session leaves, goes first.
`none`, reported, when it cannot be bound; the program's notifications then go unread. -/
private def bindNotify (path : String) : IO (Option UInt32) := do
  try
    IO.FS.removeFile path
  catch _ =>
    pure ()
  try
    return some (← dgramBind path)
  catch err =>
    report s!"linger: the program's notifications go unread: {err}"
    return none

/-- Refresh the times of the files the daemon of the session `id` keeps where a cleaner may clean,
as the session's process lists them (`Session.process.refreshed`) in its namespace's directories
(`Paths.dirs`), each to now (`Os.Shell.setTimes`); a file that is gone stays gone. -/
private def refreshFiles (id : String) : IO Unit := do
  let dirs ← Paths.dirs
  for path in Linger.Session.process.refreshed dirs.sockets dirs.state id do
    discard <| Os.Shell.setTimes path none

/-- Close the session's notification socket and remove its file, as the session ends. -/
private def unbindNotify (path : String) (fd : Option UInt32) : IO Unit := do
  if let some fd := fd then
    close fd
  try
    IO.FS.removeFile path
  catch _ =>
    pure ()

/-- The locks an image this one replaced handed over, split into the name's two locks and its daemon
lock, the one whose descriptor holds the file the session's daemon lock path names
(`Paths.Listed.daemonLockPath`, `Os.Shell.namesHeld`), which an older image did not hold, and this
one then takes (`Paths.Listed.takeDaemonLock`), as it holds the name's locks. Its exec already
happened, so whatever befalls that take the image serves on: a daemon lock it cannot take, held by
another process or not to be had at its path, it serves without, saying so, as an older linger's
daemon serves. -/
private def handedLocks (n : Paths.Listed) (handed : List UInt32) :
    IO (List UInt32 × Option UInt32) := do
  let path ← n.daemonLockPath
  let mut locks := []
  let mut daemonLock := none
  for fd in handed do
    let held ←
      try
        namesHeld fd path
      catch _ =>
        pure false
    if held && daemonLock.isNone then
      daemonLock := some fd
    else
      locks := locks ++ [fd]
  if daemonLock.isNone then
    daemonLock ←
      try
        n.takeDaemonLock
      catch err =>
        report s!"linger: taking the daemon lock {path} failed: {err}"
        pure none
    if daemonLock.isNone then
      report (daemonLockLine (← Names.said n.name))
  return (locks, daemonLock)

/-- Take over the session of the machine `M` the image this one replaced handed over at `path`, as
`__upgraded` asks, and serve it as `serve` does: the session's whole state, and the listener, the
pty, the signal pipe, the locks and every connection, open at the numbers the handoff names
(`Handoff.load`), with what the old image still owed the program and each connection. The
handoff is read and removed, and the connection that asked hears `done`. Each connection's outbox
owes its debt whole, its client shown output when the session holds it attached, and no
connection is cut, whatever it owes: the first pump's end marks it, as every pump's end does.
Once the handoff loads, a failure before the daemon serves the listener closes it
(`Os.Shell.holdThen`).

The exec already happened, and the image holds the session's program, which ends once the last
descriptor of its terminal's master closes, so nothing the image looks at again ends the session:
it derives the session's paths from the ID as the image it replaced spelled them, once the ID is a
key, with no second look at their directories (`Paths.handed`), which one changed since would
refuse, and serves without what it cannot have, its notification socket or its daemon lock, saying
so (`bindNotify`, `handedLocks`).

A handoff this image does not load, one that does not decode, which a probe that named its format
makes unlikely but cannot exclude, or one that decodes to a session no daemon hands over, leaves
no half-session: the image stops the session's program `pid`, which `__upgraded` names, and the
rest of its terminal session, as a kill does, and keeps the session to resume: the checkpoint the
replaced image saved just before its exec stays, for the first attach to resume, and the name's
end record stays as the replaced image last wrote it, which says that the session runs, never that
it ended, since nobody ended it. Its socket's file and its notification socket go, and every
descriptor the handoff named closes as the process ends. -/
def adopt (M : Session.Machine Terminal.Vt.Vt Plan) (id path : String) (pid : UInt32)
    (saveCkpt : M.State → Nat → IO Unit) (dropCkpt : IO Unit) (record : RecordFile M) : IO Unit :=
  do
  ignoreSighup
  let n ← Paths.handed id
  let sockPath ← n.socketPath
  let notifyPath ← n.notifyPath
  let bytes ←
    try
      pure (some (← IO.FS.readBinFile path))
    catch err =>
      report s!"linger: reading the handoff failed: {err}"
      pure none
  try
    IO.FS.removeFile path
  catch _ =>
    pure ()
  let some (st, w) := bytes.bind (M.load ·.toList) |
    do
      report
          s!"linger: session '{← Names.said id}': the handoff from the image this one replaced does not \
            load; stopping its program, and keeping the session to resume from its checkpoint"
      discard <| stopChild { pid }
      discard <| reapNohang pid
      try
        IO.FS.removeFile sockPath
      catch _ =>
        pure ()
      unbindNotify notifyPath none
  -- a live session has left no final screen, so one under its ID is an earlier session's, which
  -- an older linger that began this one did not remove
  try
    record.restoreFinal none
  catch err =>
    report s!"linger: removing an earlier session's final screen failed: {err}"
  let listenFd := UInt32.ofNat w.listenFd
  let (notifyFd, latest) ←
    holdThen listenFd do
        let notifyFd ← bindNotify notifyPath
        let sigRead := UInt32.ofNat w.signals.1
        let sigWrite := UInt32.ofNat w.signals.2
        -- the handed pipe, or, when its ends cannot be taken over, a pipe of this image's own,
        -- whose handlers hear the signals the exec held, which the failed adoption left blocked,
        -- and whose first byte, a 0, has the loop ask at once whether the program ended: a child's
        -- end that the replaced image's handlers wrote to the handed pipe is lost with it, as is
        -- one that a program the upgrade ran between the two images heard, as a shell does
        let signals ←
          try
            adoptSignalPipe sigRead sigWrite
            pure (some (sigRead, sigWrite))
          catch err =>
            match ← signalPipe.toBaseIO with
            | .ok (pipeRead, pipeWrite) =>
              report
                  s!"linger: the signal pipe the image this one replaced handed over could not be \
                taken over, so this image hears signals on a pipe of its own: {err}"
              discard <| (write pipeWrite (ByteArray.mk #[0]) 0).toBaseIO
              pure (some (pipeRead, pipeWrite))
            | .error made =>
              report
                  s!"linger: waiting for the program's end on a timer, and a stop signal ends the \
                daemon at once: {err}; {made}"
              pure none
        let shown (fd : Nat) : Bool := (M.peers st).any fun p => p.id == fd && p.attached
        let conns : List Conn :=
          w.conns.map fun c =>
            { fd := UInt32.ofNat c.fd, closeBy := c.closeBy,
              box := Session.outbox.owing (ByteArray.mk c.owed.toArray) (shown c.fd) }
        -- the handed locks hold the name, so its daemon lock is this image's to keep, or, from an
        -- image that held none, to take
        let (locks, daemonLock) ← handedLocks n (w.locks.map UInt32.ofNat)
        let rt : Rt M :=
          { st, listenFd, ptyFd := UInt32.ofNat w.ptyFd, childPid := UInt32.ofNat w.childPid,
            programFd :=
              w.programFd.map fun fd => { pid := UInt32.ofNat w.childPid, fd := UInt32.ofNat fd },
            conns,
            ptyIn :=
              (Session.queue.offer ptyInCap Session.queue.empty (ByteArray.mk w.ptyIn.toArray)).1,
            owned := ← IO.mkRef (conns.map (·.fd)), signals := signals.map (·.1),
            signalWrite := signals.map (·.2), locks, daemonLock, notifyFd, saveCkpt, dropCkpt,
            saveRecord := record.save, saveFinal := record.saveFinal,
            dropFinal := record.restoreFinal none, refreshFiles := refreshFiles id,
            childArgs := ← Paths.childArgs }
        let (rt, answered) ← runEffect rt (.send w.asker .done)
        let latest ← IO.mkRef (← pump rt answered)
        return (notifyFd, latest)
  try
    serveLoop id w.login latest
  finally
    if let some fd := (← latest.get).daemonLock then
      close fd
    close listenFd
    unbindNotify notifyPath notifyFd
    try
      IO.FS.removeFile sockPath
    catch _ =>
      pure ()
    for fd in (← latest.get).locks do
      close fd

/-- What a daemon took of a session it takes over from one that hands nothing over
(`Shell.Takeover`), each a descriptor of this process of an open file the replaced daemon held,
which the replaced daemon's end leaves open, and what it took before that end so that it serves
the session with nothing yet to read (`Session.Takeover.Step.ready`). -/
structure Taken where
  /-- The socket that listens at the session's path. -/
  listenFd : UInt32
  /-- The master of the program's terminal. -/
  ptyFd : UInt32
  /-- The pidfd of the session's program, which is not this daemon's child. -/
  program : Os.Shell.Pidfd
  /-- The descriptors that hold the name's two locks. -/
  locks : List UInt32
  /-- The descriptor that holds the name's daemon lock, which the daemon took as it listened on
  the socket it took, before the replaced daemon ended. -/
  daemonLock : UInt32
  /-- The path of the session's socket, which the daemon removes as it stops listening. -/
  sockPath : String

/-- Serve, as `run` does, the session of the machine `M` a daemon took over from one that hands
nothing over (`Shell.Takeover`): its program, which is not this daemon's child, on the terminal,
at the socket and under the locks `taken` holds, the daemon lock among them, the session booted
from `vt0`, the replaced daemon's last checkpoint or a blank screen, with the record fields
`fields` and the `info` fields `metadata` the replaced daemon's answer gave (`Machine.boot`),
`login` when that answer said the program is the session's login shell. The terminal takes
`vt0`'s size when it has another, which the program hears as SIGWINCH. A live session leaves no
final screen, so one under its ID is an earlier session's, which goes. The daemon binds no
notification socket, which the program's environment names none of, and hears the program's end
on its pidfd (`pollRound`). It reads nothing anew before it serves: the takeover read all it needs
before the replaced daemon ended, so the first thing it does is the `try` whose cleanup closes what
it took, as an upgraded image closes what it was handed (`adopt`), once the session ends. -/
def serveTaken (M : Session.Machine Terminal.Vt.Vt Plan) (id : String) (taken : Taken)
    (vt0 : Terminal.Vt.Vt) (fields metadata : List (String × String)) (login : Bool)
    (saveCkpt : M.State → Nat → IO Unit) (dropCkpt : IO Unit) (record : RecordFile M) : IO Unit :=
  do
  try
    setNonblock taken.listenFd
    try
      record.restoreFinal none
    catch err =>
      report s!"linger: removing an earlier session's final screen failed: {err}"
    let cols := UInt32.ofNat (Terminal.Vt.clampDim vt0.colCount)
    let rows := UInt32.ofNat (Terminal.Vt.clampDim vt0.rowCount)
    try
      if (← winsizeGet taken.ptyFd) != (cols, rows) then
        winsizeSet taken.ptyFd cols rows
    catch err =>
      report s!"linger: setting the terminal's size failed: {err}"
    let signals ←
      match ← signalPipe.toBaseIO with
      | .ok fds =>
        pure (some fds)
      | .error err =>
        report
            s!"linger: waiting for the program's end on a timer, and a stop signal ends the \
              daemon at once: {err}"
        pure none
    let latest ←
      IO.mkRef
          ({ st := M.boot vt0 fields metadata, listenFd := taken.listenFd, ptyFd := taken.ptyFd,
             childPid := taken.program.pid, programFd := some taken.program, owned := ← IO.mkRef [],
             signals := signals.map (·.1), signalWrite := signals.map (·.2), locks := taken.locks,
             daemonLock := some taken.daemonLock, saveCkpt, dropCkpt, saveRecord := record.save,
             saveFinal := record.saveFinal, dropFinal := record.restoreFinal none,
             refreshFiles := refreshFiles id, childArgs := ← Paths.childArgs } :
            Rt M)
    serveLoop id login latest
  finally
    close taken.daemonLock
    close taken.listenFd
    discard <| (IO.FS.removeFile taken.sockPath).toBaseIO
    for fd in taken.locks do
      close fd

/-- The environment's entries of the command that began this daemon, which that command handed it
on descriptor 3 (`Start.handEnvironment`), as the word `__handed` before the daemon's own words says
it did: each entry, byte for byte, in its order. The daemon reads them wait by wait, each at most
`handedWaitMs` (`Os.Shell.awaitHanded`), as `Start.handedStep` steps, and then closes descriptor 3:
it holds at most `handedCap` bytes, so it waits at most `handedCap + 1` times, and gives up at a
wait that passes with nothing read, as a command stopped mid-handoff leaves it. Bytes that are no
such environment throw, as bytes cut short by a command that ended before it had handed them all,
and so does a read it gave up. -/
def handedEnvironment : IO (List (List UInt8)) := do
  let mut held := ByteArray.empty
  let mut whole := none
  repeat
    match
      Linger.Session.process.handedStep held
        (← awaitHanded Linger.Session.process.handedWaitMs) with
    | .holds bytes =>
      held := bytes
    | .ends bytes =>
      whole := some bytes
      break
    | .refuses =>
      break
  close 3
  match whole.bind Linger.Session.process.takeEnvironment with
  | some entries =>
    return entries
  | none =>
    throw (IO.userError "descriptor 3 holds no environment a command handed this daemon")

/-- A start's first writes, `writes`, each of the kind it names and given the check its commit
asks, run in order on a thread of their own while the daemon waits for them at the begin fence
(`Disk.Fence.begin`), as the session's process hears them (`gateOf`, `hear`): each one's end, once,
then the clock, every 10 ms, until the fence decides, at most the process's `diskWaitMs` after it
began. Each write asks, right before its commit, the rename or the unlink that makes it, whether
the fence gave it up, which it did from the round its deadline passed, before it hears that
round's clock, or as it heard a write fail: one it gave up leaves the disk as it was, as one that
failed does, and no write after one that failed or was given up begins. The kinds that landed,
once the fence decided that every write landed in time; else `none`, once it told `decided` why,
at once, the write that failed in time and its error, or `none` when its deadline passed first,
put back each write that landed as it heard it land, as `undo` does, and heard the last of them
end, waiting for their thread with no deadline, so that the name goes only then
(`Disk.releases`). A thread that cannot start for them (`Os.Shell.dedicated`) begins none of them,
and the fence throws its refusal, which the command that began the daemon hears as every
command does. -/
private def beginFence (writes : List (Linger.Session.Disk.Kind × (IO Bool → IO Unit)))
    (decided : Option (Linger.Session.Disk.Kind × IO.Error) → IO Unit)
    (undo : Linger.Session.Disk.Kind → IO Unit) : IO (Option (List Linger.Session.Disk.Kind)) := do
  let since ← monotonicMs
  let deadline := since + Linger.Session.process.diskWaitMs
  let gaveUp ← IO.mkRef false
  let ended ← IO.mkRef (#[] : Array (Linger.Session.Disk.Kind × Except IO.Error Unit))
  let commit : IO Bool := do
    return !(← gaveUp.get)
  let writer ←
    Os.Shell.dedicated "the begin fence's writes"
        (do
          for (k, write) in writes do
            let failed := (← ended.get).any fun (_, result) => result matches .error _
            let result ←
              if failed || (← gaveUp.get) then
                pure (.error (IO.userError "the begin fence gave it up"))
              else
                (write commit).toBaseIO
            ended.modify (·.push (k, result)))
  let mut gate := Linger.Session.process.gateOf .begin (writes.map (·.1)) since
  let mut heard := 0
  let mut landed : List Linger.Session.Disk.Kind := []
  let mut decision : Option Bool := none
  repeat
    let over ← ended.get
    let now ← monotonicMs
    if decision.isNone && now ≥ deadline then
      gaveUp.set true
    let mut ops : List (Linger.Session.Disk.Op × Option (Linger.Session.Disk.Kind × IO.Error)) := []
    for (k, result) in over.toList.drop heard do
      match result with
      | .ok () =>
        ops := ops ++ [(.lands k, none)]
      | .error err =>
        ops := ops ++ [(.fails k, some (k, err))]
    if decision.isNone then
      ops := ops ++ [(.tick now, none)]
    heard := over.size
    for (op, failed) in ops do
      let (next, asked) := Linger.Session.process.hear gate op
      gate := next
      if let .lands k := op then
        landed := landed ++ [k]
      for act in asked do
        match act with
        | .next .proceed =>
          decision := some true
        | .next _ =>
          decision := some false
          gaveUp.set true
          decided failed
        | .undo k =>
          undo k
        | .release =>
          return none
    if decision == some true then
      return some landed
    if decision == some false then
      if heard == writes.length then
        return none
      discard <| IO.wait writer
    else
      discard <| nap deadline 10
  return none

/-- Run a session of the machine `M`, holding both ownership locks from before recovery through
final cleanup. First it closes each descriptor the command that started it left open across exec
(`Os.Shell.closeInherited`), which an image an upgrade started does not (`adopt`). `handed` is the
environment of the command that began it, as that command handed it (`handedEnvironment`), and for a
daemon begun otherwise its own, as its exec gave it (`Os.Shell.environ`): its program starts with
exactly the environment `Start.programEnv` makes of it, each entry byte for byte, whatever the shell
that started the daemon changed of the daemon's own environment, and the daemon reads `handed`'s
`SHELL` and `HOME` as linger reads a variable that names a path (`Start.varOf`): SHELL when its
session runs no program it was given, and HOME when a resumed one's directory is gone. One whose
bytes are not UTF-8, or a HOME unset or empty where the session would run in it (`Env.resumeIn`),
starts nothing, and the daemon tells why on the line the command that began it says before it begins
a daemon, answering `notDone`, and never reads it as unset or as another text. Loading under the
locks prevents a second runtime namespace from reading or overwriting a checkpoint that another
daemon is still using. The claim waits out an offline reader, and a daemon that tells nothing, but
not one that answers for the name, which `start` hears (`claimRetry`); a daemon that answers on the
name's socket while this one holds the locks is read as one ask of its `info` tells, within the
claim's wait, and one that tells nothing then owns the name as far as this daemon can tell, which
says so. The name's end record says the program runs before it starts and how it ended before the
locks are released. A start waits for no flush and for no save (`Process.begins`, `one_owner`): its
first writes, the previous final screen's removal and the record that says its program runs, each
flushed to no device, as the session's process says of the begin fence (`Process.fenceFlushes`,
`flushes_follow`, `RecordFile.writeIf`), wait at the begin fence (`beginFence`): one that fails
in time starts nothing, which its command hears as linger's own failure; writes that do not all
land within the fence's wait start nothing, which its command hears at once as a time limit that
ran out, 124 (`Process.unsaved`), while the daemon holds the name until they are over, putting back
each that lands. The record reaches the device as the loop first writes it, before its first round
(`run`), and a new session's first save is its loop's, at its first tick: `saver true`, which
creates its checkpoint and never replaces one (`start_keeps_saved`), until one lands, and
`saver false` from then on, as a resumed session's are, whose checkpoint is the one it loaded; until
its first save lands a new session removes no checkpoint either, since none is its own. A session
that does not start, for a first write or because its program cannot, leaves no checkpoint and the
record and final screen as they were. The daemon tells the command that began it what it did,
through its request, `start` or, for an attach, `asks`: that its program runs, `started`; for
`start`, that a live or saved session holds the name, `running` or `saved`, with the line
`savedLine` says of the end record it reads holding the locks, and for `resume`, that a live one
does, `running`; for either, that one that ended holds it, its daemon until its last writes are
over (`endingLine`), `failed` with `notDone`; that no session holds the name, `missing`; or else
that nothing started, `failed`, with the status that command answers. `missing` and `failed` carry
the whole line the command says, which names the session and says that it did not start, or, a
saved one, resume, and why, but for a refusal it would say before it began a daemon, which is that
refusal's line, for one that ended, which is `endingLine`, and for a refusal of `recover`, which is
the line `recover` gives.

Without `start`, as `attach` asks, the daemon resumes the saved session, or starts a new one when
none is saved: `recover true` says which, and a checkpoint that does not decode starts nothing and
stays as it is; it tells the attach what it did through `asks`, and, of a daemon that answers for
the name, nothing, taking the ticket, as the attach finds that daemon. A session it starts new holds
the name of `client`, the client whose request began the daemon, as its starter (`Start.started`); a
resumed one keeps the fields it saved. With `start`, it takes the name only when no live, ended or
saved session holds it, never resumes one, decided before the program's start by the result of one
that goes, since a session that holds the name keeps it whatever the start would do
(`Start.result`), a look at the name's checkpoint that fails otherwise than ENOENT reading as one
that found it (`Process.saved`), runs the program in `cwd` or not at all, and tells `start` what it
did. With `resume` as well, it runs only a saved session's program again, an ended one included, as
`recover false` decides, and starts nothing for a live session or one whose daemon still holds its
name as it ends, a name no session holds (`Start.resumeOf`) or a checkpoint that does not decode.
Whichever command began it, it takes that command's ticket before the session is visible, and
starts nothing when the command took it first (`Start.proceeds`). -/
def serve (M : Session.Machine Terminal.Vt.Vt Plan) (id name : String) (cwd : String)
    (argv : List String) (saver : Bool → M.State → Nat → IO Unit) (dropCkpt : IO Unit)
    (recover : Bool → IO Recovered) (record : RecordFile M) (client : String)
    (start : Option Request := none) (resume : Bool := false)
    (asks : Request := { take := pure true, tell := fun _ => pure () })
    (handed : Option (List (List UInt8)) := none) : IO Unit := do
  closeInherited
  let entries := handed.getD ((← environ).toList.map (·.data.toList))
  let pathVar (name : String) := (Linger.Session.process.varOf entries name).value name
  let deadline := (← monotonicMs) + Linger.Session.process.claimWaitMs
  let reported ← IO.mkRef false
  let retry :=
    claimRetry id name (← Paths.socketPath id) (← Paths.daemonLockPath id) deadline reported
      (start.getD asks).heard
  Paths.withSessionLockHeld id retry fun locks => do
      ignoreSighup
      let tell (r : Start.Report) : IO Unit := (start.getD asks).tell r
      let didNot (resumes : Bool) (why : String) : String :=
        s!"session '{name}' did not {if resumes then "resume" else "start"}: {why}"
      unless ← Names.reclaim name id do
        -- holding the ID, the name must still lead to it, its entry placed again where a prune
        -- took it while no process held the ID (`Names.reclaim`): a rename onto the name since
        -- the command resolved it gave the name to another session, which this one never takes
        let why := s!"the name '{name}' now leads to another session"
        tell (.failed Linger.Os.Answer.notDone.code.toUInt8 (didNot resume why).toUTF8.toList)
        if start.isNone then
          throw (IO.userError why)
        return
      -- a daemon that answers on the socket though this one holds the name's locks, as one that
      -- keeps them elsewhere would, is read as one ask of its `info` tells, within the claim's
      -- wait, as the process reads a look: one that tells nothing, its connection lost or silent,
      -- owns the name as far as this daemon can tell, which says so
      let sockPath ← Paths.socketPath id
      let some heard := Linger.Session.process.heard (← Inventory.lookFor id deadline) |
        do
          let why := s!"session is owned by another process ({sockPath})"
          tell (.failed Linger.Os.Answer.failed.code.toUInt8 (didNot resume why).toUTF8.toList)
          if start.isNone then
            throw (IO.userError why)
          return
      -- of a start, a look at the checkpoint that fails otherwise than ENOENT tells nothing of a
      -- saved session: it reads as one that found the checkpoint, whose read, holding the name's
      -- locks, refuses as every command refuses it, so that the start starts nothing
      -- (`start_keeps_saved`)
      if let some req := start then
        let saved :=
          (Linger.Session.process.saved (← Os.Shell.lookFound (← Paths.ckptPath id))).getD true
        if resume then
          match Linger.Session.process.resumes heard saved with
          | .running =>
            req.tell .running
            return
          | .ending =>
            req.tell (.failed Linger.Os.Answer.notDone.code.toUInt8 (endingLine name).toUTF8.toList)
            return
          | .missing =>
            -- its log says what its command says, so that no daemon leaves its log empty
            let why := s!"no session '{name}'"
            report s!"linger: {why}"
            req.tell (.missing why.toUTF8.toList)
            return
          | .resume =>
            pure ()
        else
          if let .held plan := Linger.Session.process.result heard saved none then
            match plan with
            | .saved =>
              -- the saved session's line, read holding the name's locks: a checkpoint that does
              -- not decode is refused as every command refuses it, and of one that does the end
              -- record says whether its program ended
              match ← recover false with
              | .error (status, why) =>
                req.tell (.failed status why.toUTF8.toList)
              | .ok _ =>
                let line := savedLine name (← record.load.toBaseIO).toOption.join
                req.tell (.saved line.toUTF8.toList)
            | .ending =>
              req.tell
                  (.failed Linger.Os.Answer.notDone.code.toUInt8 (endingLine name).toUTF8.toList)
            | _ =>
              req.tell .running
            return
      -- the daemon that answers holds the session, which the attach that began this one finds
      if heard != .nobody then
        discard <| asks.take
        return
      -- a start loads no checkpoint; anything else resumes the saved session or, when a new one
      -- may start, starts one when none is saved, and starts nothing over a checkpoint that does
      -- not decode, which stays as it is; a refusal's `why` is the line its command says: no
      -- session's, which names the name, or the refusal of a checkpoint that does not decode, and
      -- its log says it too, for an attach and for no session
      let recovered ←
        if start.isSome && !resume then
          pure (.ok none)
        else
          recover !resume
      if let .error (status, why) := recovered then
        let missing := status == Linger.Os.Answer.notFound.code.toUInt8
        tell (if missing then .missing why.toUTF8.toList else .failed status why.toUTF8.toList)
        if start.isNone || missing then
          report s!"linger: {why}"
        return
      let saved := recovered.toOption.join
      let resumes := saved.isSome
      -- a session that does not start for a variable it reads says why as its command says it
      -- before it begins a daemon, answering `notDone`, and an attach's daemon says `logged` in its
      -- log, a line that names the session
      let refuse (why logged : String) : IO Unit := do
        tell (.failed Linger.Os.Answer.notDone.code.toUInt8 why.toUTF8.toList)
        if start.isNone then
          report s!"linger: {logged}"
      -- A new session runs in `cwd` or not at all. A resume runs in its saved directory, or in
      -- the home when that is gone, HOME as its command had it, else the account's
      -- (`Env.homeDir`, `Env.resumeIn`), and then says so in the log and, through
      -- `Start.metadata`, in the info field saved_dir.
      let mut cwd := cwd
      if let some (_, dir, _) := saved then
        -- HOME only where the resume would run in it
        let present ← System.FilePath.isDir dir
        let home : Except String (Option String) := if present then .ok none else pathVar "HOME"
        match home with
        | .error why =>
          refuse why (didNot resumes why)
          return
        | .ok home =>
          let home := Linger.Os.Env.homeDir home (some (← Paths.entryHome))
          match Linger.Os.Env.resumeIn name home dir present with
          | .ok run =>
            cwd := run
            if run != dir then
              report s!"linger: session '{name}' resumes in {run}: its directory {dir} is gone"
          | .error why =>
            refuse why why
            return
      let restore := saved.map (fun (vt, _, fields) => (vt, fields))
      -- SHELL only where the session would run it, given no program
      let mut shell : Option String := none
      if argv.isEmpty then
        match pathVar "SHELL" with
        | .error why =>
          refuse why (didNot resumes why)
          return
        | .ok value =>
          shell := value
      -- The socket lock excludes another cooperating listener, even if connect
      -- failed for a reason other than a stale socket. Only a holder deletes a lock file.
      try
        IO.FS.removeFile sockPath
      catch _ =>
        pure ()
      -- The commit point, before the session is visible: the daemon takes the ticket of the
      -- request that began it, `start`'s, `resume`'s or an attach's, and when the command that
      -- asked took it first, having stopped waiting, this daemon starts nothing and tells
      -- nothing, as that command answered.
      unless Linger.Session.process.runs (← (start.getD asks).take) do
        return
      let (prog, args) := Linger.Session.process.programOf (Linger.Os.Env.shellOf shell) argv
      -- Preserve the checkpoint's terminal state and dimensions. Clamp only at
      -- the syscall boundary; resizing the restored VT would reset its margins.
      let vt0 := M.bootVt (restore.map (·.1))
      let created ← realtimeS
      -- a resumed session keeps the fields it saved; a new one starts with its starter's name
      let fields :=
        match restore with
        | some (_, saved) => saved
        | none => Linger.Session.process.started client
      let metadata (pid : String) :=
        Linger.Session.process.metadata name pid (toString created)
          (String.intercalate " " (prog :: args.toList)) cwd (saved.map fun (_, dir, _) => dir)
      -- The name is this session's from here on: should the daemon end without saying how
      -- its program ended, a reader that holds the name hears that the ending is unknown,
      -- never the previous session's, and no capture shows the previous session's final
      -- screen, which goes first, so that no record names this session beside it. These first
      -- writes, the final screen's removal and the record that says the program runs, flush
      -- nothing and wait at the begin fence (`beginFence`): one that fails in time starts
      -- nothing, which its command hears as linger's own failure once every write that landed is
      -- put back; writes that do not all land within the fence's wait start nothing, which its
      -- command hears at once as a time limit that ran out (`Process.unsaved`), while this daemon
      -- holds the name until they are over, putting back each that lands. A session that does not
      -- start once they landed puts the previous record and final screen back, flushing nothing
      -- either. A final screen that cannot be read, or put back, is reported and changes no
      -- start's answer.
      let previous ← record.load
      let previousFinal ←
        try
          record.loadFinal
        catch err =>
          report
              s!"linger: the final screen cannot be read, so a start that fails cannot put \
            it back: {err}"
          pure none
      let putFinalBack : IO Unit := do
        try
          record.restoreFinal previousFinal
        catch err =>
          report s!"linger: putting the final screen back failed: {err}"
      let putBack : IO Unit := do
        try
          record.restore previous
        finally
          putFinalBack
      -- what the fence puts back of each first write that landed, saying what it could not
      let undo : Linger.Session.Disk.Kind → IO Unit
        | .final => putFinalBack
        | .record => do
          try
            record.restore previous
          catch err =>
            report s!"linger: putting the session's record back failed: {err}"
        | .checkpoint | .handoff | .log => pure ()
      -- why the start's first writes start nothing, as the process answers each: the write
      -- that failed in time, told once the fence put back each that landed, or none when they
      -- did not all land within the fence's wait, told at once, since this daemon then holds
      -- the name until they are over, which may be long after
      let decided (failed : Option (Linger.Session.Disk.Kind × IO.Error)) : IO Unit := do
        let waited := Linger.Session.process.diskWaitMs / 1000
        let why :=
          match failed with
          | some (_, err) => toString err
          | none => s!"its first writes did not reach the disk within {waited} s"
        let told : Start.Report :=
          .failed (Linger.Session.process.unsaved failed.isNone).code.toUInt8
            (didNot resumes why).toUTF8.toList
        if failed.isNone then
          try
            (start.getD asks).tellNow told
          catch err =>
            report s!"linger: telling that the start's first writes are late failed: {err}"
        else
          tell told
        if start.isNone then
          report s!"linger: {didNot resumes why}"
      -- A start waits for no flush and for no save: the begin fence waits for its two first
      -- writes alone, and the process begins the session's program whether or not a save on disk
      -- holds the session (`Process.begins`, `one_owner`), the checkpoint a resume loaded or, for
      -- a new session, none yet, whose first save is its loop's (`run`). The record is flushed
      -- as the process says a save the begin fence waits for is, to no device (`flushes_follow`).
      let flush := Linger.Session.process.fenceFlushes .begin .record
      let some _ ←
        beginFence
            [(.final, record.dropFinalIf), (.record, (record.writeIf flush · (.running none)))]
            decided undo | return
      unless Linger.Session.process.begins restore.isSome do
        let why := "no save holds it"
        tell
            (.failed (Linger.Session.process.unsaved false).code.toUInt8
              (didNot resumes why).toUTF8.toList)
        if start.isNone then
          report s!"linger: {didNot resumes why}"
        putBack
        return
      let started ← IO.mkRef false
      -- from here until its program runs, a session that does not start leaves nothing behind
      try
        let (listenFd, daemonLock, notifyPath, notifyFd) ←
          listenThen sockPath do
              -- a failure here closes the listener (`listenThen`), which, left open, would take the
              -- connection by which this daemon's caller asks whether a live daemon holds the name,
              -- and so answer that one does
              let daemonLock ← Paths.takeDaemonLock id
              if daemonLock.isNone then
                report (daemonLockLine name)
              let notifyPath ← Paths.notifyPath id
              return (daemonLock, notifyPath, ← bindNotify notifyPath)
        try
          setNonblock listenFd
          -- before the program starts, so its end always reaches the pipe; without one, every
          -- poll round asks whether the program has ended, and a stop signal has its default
          -- action
          let signals ←
            match ← signalPipe.toBaseIO with
            | .ok fds =>
              pure (some fds)
            | .error err =>
              report
                  s!"linger: waiting for the program's end on a timer, and a stop signal ends the \
                    daemon at once: {err}"
              pure none
          let spawned ←
            trySpawnPty (UInt32.ofNat (Terminal.Vt.clampDim vt0.colCount))
                (UInt32.ofNat (Terminal.Vt.clampDim vt0.rowCount)) cwd prog args
                (resetOf Linger.Session.process.reset)
                (some
                  ((Linger.Session.process.programEnv id notifyPath entries).toArray.map
                    List.toByteArray))
          if let .error reported := spawned then
            let failure := failureOf reported
            let why := didNot resumes (failureText failure prog cwd)
            tell (.failed (Linger.Session.process.failureStatus failure) why.toUTF8.toList)
            if start.isNone then
              -- `serveDaemon` writes it to the log after `linger: `, as `main` writes every error,
              -- before it reports
              throw (IO.userError why)
            return
          let .ok (pid, ptyFd) := spawned | return
          started.set true
          tell .started
          let st := M.boot vt0 fields (metadata (toString pid))
          -- The session's checkpoint is its own once it loaded it, as a resume does, or placed
          -- it, as a new session's first save does, by a link that never replaces a file there
          -- (`start_keeps_saved`): until then no save of it replaces what the path names and its
          -- ending removes nothing there, and once it removed its checkpoint it is its own no
          -- more. Its saves and its removal run one at a time, on the disk's writer (`Offloop`).
          let own ← IO.mkRef restore.isSome
          let save (st : M.State) (wall : Nat) : IO Unit := do
            saver (!(← own.get)) st wall
            own.set true
          let drop : IO Unit := do
            if ← own.get then
              dropCkpt
              own.set false
          -- The cleanup reads the runtime as each round left it, the program's ending included,
          -- whatever fails after that round.
          let latest ←
            IO.mkRef
                ({ st, listenFd, ptyFd, childPid := pid, owned := ← IO.mkRef [],
                   signals := signals.map (·.1), signalWrite := signals.map (·.2), locks,
                   daemonLock, notifyFd, saveCkpt := save, dropCkpt := drop,
                   saveRecord := record.save, saveFinal := record.saveFinal,
                   dropFinal := record.restoreFinal none, refreshFiles := refreshFiles id,
                   childArgs := ← Paths.childArgs } :
                  Rt M)
          serveLoop id argv.isEmpty latest
        finally
          if let some fd := daemonLock then
            close fd
          close listenFd
          unbindNotify notifyPath notifyFd
          discard <| (IO.FS.removeFile sockPath).toBaseIO
      finally
        unless ← started.get do
          putBack

end Linger.Session.Shell.Daemon
