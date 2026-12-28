module

public import Os.WorldCode
public import Linger.Session.CoreCode.Start
public import Terminal.CoreCode.Replay
import Linger.Session.CoreCode.Process
import Linger.Os.CoreCode.Env
import Linger.Os.CoreCode.Answer
import Linger.Session.WorldCode.Paths
import Linger.Session.WorldCode.Names
import Linger.Session.WorldCode.Inventory
import Linger.Session.WorldCode.Client
import Linger.Session.CoreCode.Names
import Linger.Session.CoreCode.Hold
import Linger.Session.CoreCode.Offer
import Linger.Session.WorldCode.Daemon.Hold
public import Linger.Session.WorldCode.Daemon.Loop
import Linger.Session.WorldCode.Daemon.Writers

public section

/-! # Linger.Session.Shell.Daemon — a session's daemon

A daemon serves one session, in two processes. The first claims the name's locks, then starts the
session or resumes it, once its first writes are over, and runs its program (`serve`); or takes over
the session an older linger's daemon handed it, whose image it replaced (`adopt`), or one that a
daemon which hands nothing over held (`serveTaken`). Each then first logs what the host keeps from
it (`Os.Shell.lacks`) and becomes the session's holder (`holdSession`, `Daemon/Hold.lean`), which
starts the second, its worker (`work`): that one serves the session in the poll loop (`run`,
`Daemon/Loop.lean`), whose calls that can wait on a disk or on another process the writers its image
starts make (`Daemon/Writers.lean`). -/

namespace Linger.Session.Shell.Daemon

open Os.Shell
open Linger.Session (Event Effect Outcome maxClients)
open Terminal
open Terminal.Replay (Plan)

/-- The line a starting daemon logs the first time it finds a lock held: it waits for its locks up
to the process's `claimWaitMs`, the hang bound (`patient`), since an offline reader holds both only
while it loads and prints a checkpoint, which a loaded host slows. `connectUpsert` waits for this
daemon's socket or report at most `socketWaitCapMs` before it takes the request's ticket, which this
daemon takes at its commit point, once it holds its locks, has read its checkpoint and its session's
first writes are over, or as it first reports. -/
def claimWaitLine (name : String) : String :=
  s!"linger: session '{name}' is busy; waiting up to {Linger.Session.process.claimWaitMs} ms for \
    its locks"

/-- The line a daemon logs once its session's first writes have taken a second, which it waits for
before its program starts, however long the disk takes (`Process.fenceDecides`). -/
def firstWritesLine : String := "linger: waiting for the session's first writes to reach the disk"

/-- The line a daemon logs when it could not take its daemon lock (`Paths.takeDaemonLock`): it
serves without it, and a process of another runtime directory that shares the state directory
then waits for the name's locks as for a reader's, up to its deadline, before it tells that the
session is live. -/
def daemonLockLine (name : String) : String :=
  s!"linger: session '{name}' could not take its daemon lock; another runtime directory's \
    commands wait for its locks before they tell it is live"

/-- The line a command says of the session `name` when the daemon that answers for it says that its
session ended, and still holds the name once the daemon the command began has waited for it as long
as it waits for the name's locks (`claimRetry`): that daemon holds the name until its last writes
are over (`Session.Disk.Fence.release`), and, when a signal to it ended the session, until its
program has ended, so nothing starts under it meanwhile. -/
def endingLine (name : String) : String :=
  s!"session '{name}' has ended; its daemon holds the name until its program and its last writes \
    are over"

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

/-- Retry a held startup claim while the daemon waits for its holder (`Paths.holderAt`), the session
with ID `id`: never while a daemon that answers on the session's socket at `sockPath` says that its
session is live, since such a daemon owns the name for its lifetime, nor while one holds its daemon
lock at `daemonPath` in another runtime directory, which no socket here answers for, as a second
look at the lock once nobody answered tells: a daemon of this directory lets its daemon lock go
before it stops listening, so one that nobody answers for holds it no more; and for any other
holder until `deadline`: a daemon that says that its session ended, which lets the name go once its
program has ended and its last writes are over, so that a start that follows an ending waits for it,
and a daemon that tells nothing, its connection lost or silent, as a hung one does, each ask of a
daemon's `info` waiting no longer than the deadline (`Inventory.lookFor`), and read as the process
reads a look (`Process.heard`). As it gives the claim up, `heard` hears what the daemon that holds
the name told last, that its session is live or ended, which `last` keeps from look to look, since
the last one, cut short by the deadline, may tell nothing. Report the first wait. -/
private def claimRetry (id name sockPath daemonPath : String) (deadline : Nat)
    (reported : IO.Ref Bool) (last : IO.Ref (Option Start.Heard)) (heard : Start.Heard → IO Unit) :
    IO Bool := do
  let holder : Linger.Session.Claim.Holder ←
    match ← Paths.holderAt sockPath daemonPath with
    | .daemon =>
      match Linger.Session.process.heard (← Inventory.lookFor id deadline) with
      | none =>
        pure .transient
      | some .nobody =>
        last.set none
        if ← Os.Shell.lockHeld daemonPath then
          pure .daemon
        else
          pure .transient
      | some .ended =>
        last.set (some .ended)
        pure .transient
      | some .live =>
        last.set (some .live)
        pure .daemon
    | .transient =>
      last.set none
      pure .transient
  match Linger.Session.names.onLock (some holder) ((← monotonicMs) ≥ deadline) with
  | .wait =>
    unless ← reported.get do
      reported.set true
      report (claimWaitLine name)
    nap deadline 10
  | _ =>
    if let some told← last.get then
      heard told
    return false

/-- How a daemon keeps its name's end record: `Linger.Session.Shell.Record`, or nothing in a suite
that serves without one. -/
structure RecordFile (M : Session.Machine Terminal.Vt.Vt Plan) where
  /-- The record's bytes, or `none` when there is no record. -/
  load : IO (Option (List UInt8))
  /-- Replace the record, durably when the flag it is given says to flush it and flushing nothing
  otherwise. -/
  save : Bool → Linger.Session.Record → IO Unit
  /-- Put back the bytes `load` gave, or remove the record when it gave none. -/
  restore : Option (List UInt8) → IO Unit
  /-- The bytes of the name's final screen, or `none` when there is none. -/
  loadFinal : IO (Option ByteArray)
  /-- Leave the session's terminal as the name's final screen, durably when the flag it is given
  says to flush it and flushing nothing otherwise. -/
  saveFinal : Bool → M.State → IO Unit
  /-- Put back what `loadFinal` gave, or remove the final screen when it gave none. -/
  restoreFinal : Option ByteArray → IO Unit

/-- Hold the session of the machine `M` until it is over (`hold`), its workers starting from `st`
with what `w` names: first saying in the daemon's log what the host keeps from it
(`Os.Shell.lacks`). `own` says whether the checkpoint at the session's path is the session's own.
Each worker holds the listener, the terminal and the locks `w` names, and the first the connections,
if any; what `w` owes the program the holder gives it, which alone holds the keyboard `keysFd` and
the socket `notifyFd`, which it closes. -/
private def holdSession (M : Session.Machine Terminal.Vt.Vt Plan) (id : String) (own : Bool)
    (st : M.State) (w : Linger.Session.Handoff.World) (program : Program)
    (signals keysFd notifyFd : Option UInt32) : IO Unit := do
  for lack in ← Os.Shell.lacks do
    report s!"linger: {lack.line}"
  let some base :=
    M.pack st { w with ptyIn := [] } | throw (IO.userError "an ended session has no worker")
  let exe := (← IO.appPath).toString
  let handed := ([w.listenFd, w.ptyFd] ++ w.locks).map UInt32.ofNat
  hold
      { id, own := if ← Os.Shell.procfs then "/proc/self/exe" else exe,
        kept := Session.holder.begin exe own base, ptyFd := UInt32.ofNat w.ptyFd, program, signals,
        notifyFd, keysFd, handed := handed.toArray, childArgs := ← Paths.childArgs }
      exe (w.conns.map (UInt32.ofNat ·.fd)) w.ptyIn.toByteArray

/-- The request of the command that began this daemon, as `start`, `resume` and an attach do: the
command waits a bounded time for the answer, and when that wait runs out it races this daemon for
the request's ticket; when this daemon took it first, the command waits on while it lives, a
bounded time more, after which it says that it cannot tell whether the program started, and an
answer this daemon tells then is one nothing reads. -/
structure Request where
  /-- Take the ticket, once: `true` when this daemon holds it, `false` when the command took it
  first and so answered that nothing starts, or went while it waited, which calls its request off.
  -/
  take : IO Bool
  /-- Tell the command what this daemon did, holding the ticket: it takes the ticket first if
  nobody has, and tells nothing when the command took it. -/
  tell : Start.Report → IO Unit
  /-- Hear what this daemon's claim of the name's locks heard of the daemon that holds them as it
  gave the claim up, a live or an ended one (`claimRetry`). -/
  heard : Start.Heard → IO Unit := fun _ => pure ()

/-- What a daemon may start from, as its command decided from the name's checkpoint
(`Linger.App.Recovery.decide`): the saved terminal, directory and record fields to resume, `none`
for a new session, or, when it may do neither, the status its command answers and the line it says.
-/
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

/-- A socket of the session's, made afresh at `path` by `make`: a file left there, which only a
daemon of the session leaves, goes first. `none`, reported with what comes of its lack, when it
cannot be made. -/
private def bindAt (path lack : String) (make : IO UInt32) : IO (Option UInt32) := do
  discard <| (IO.FS.removeFile path).toBaseIO
  try
    return some (← make)
  catch err =>
    report s!"linger: {lack}: {err}"
    return none

/-- The session's keyboard, which listens at `path`, nonblocking, and on which each client that
types opens a line of its own. Without it what people type goes through the session's worker. -/
private def bindKeys (path : String) : IO (Option UInt32) :=
  bindAt path "what is typed goes through the session's worker" do
    return (← listenThen path setNonblock).1

/-- The session's notification socket, bound at `path`, the path its program's `NOTIFY_SOCKET`
names. Without it the program's notifications go unread. -/
private def bindNotify (path : String) : IO (Option UInt32) :=
  bindAt path "the program's notifications go unread" (dgramBind path)

/-- Refresh the times of the files the daemon of the session `id` keeps where a cleaner may clean,
as the session's process lists them (`Session.process.refreshed`) in its namespace's directories
(`Paths.dirs`), each to now (`Os.Shell.setTimes`); a file that is gone stays gone. -/
private def refreshFiles (id : String) : IO Unit := do
  let dirs ← Paths.dirs
  for path in Linger.Session.process.refreshed dirs.sockets dirs.state id do
    discard <| Os.Shell.setTimes path none

/-- Close the socket `fd` of the session's, its keyboard or its notifications', and remove its file
at `path`, as the session ends. -/
private def unbind (path : String) (fd : Option UInt32) : IO Unit := do
  if let some fd := fd then
    close fd
  discard <| (IO.FS.removeFile path).toBaseIO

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
refuse, and serves without what it cannot have, its keyboard, its notification socket or its daemon
lock, saying so (`bindKeys`, `bindNotify`, `handedLocks`).

A handoff this image does not load, one that does not decode, which a probe that named its format
makes unlikely but cannot exclude, or one that decodes to a session no daemon hands over, leaves
no half-session: the image cannot serve the session's program, and keeps the session to resume: the
checkpoint the replaced image saved just before its exec stays, for the first attach to resume, and
the name's end record stays as the replaced image last wrote it, which says that the session runs,
never that it ended, since nobody ended it. Its sockets' files go, and every descriptor the handoff
named closes as the process ends, the master of the program's terminal among them, so that the
system hangs the program up, which then ends in its own time. -/
def adopt (M : Session.Machine Terminal.Vt.Vt Plan) (id path : String) (record : RecordFile M) :
    IO Unit := do
  ignoreSighup
  let n ← Paths.handed id
  let sockPath ← n.socketPath
  let keysPath ← n.keysPath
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
            load; its program's terminal closes, and the session can be resumed from its checkpoint"
      unbind keysPath none
      unbind notifyPath none
      unbind sockPath none
  -- a live session has left no final screen, so one under its ID is an earlier session's, which
  -- an older linger that began this one did not remove
  try
    record.restoreFinal none
  catch err =>
    report s!"linger: removing an earlier session's final screen failed: {err}"
  let listenFd := UInt32.ofNat w.listenFd
  let (keysFd, notifyFd, signals, locks, daemonLock) ←
    holdThen listenFd do
        -- what was handed over is taken before anything new is opened, which would take the number
        -- of a handed descriptor that is gone, and pass for it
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
            pure (some sigRead)
          catch err =>
            match ← signalPipe.toBaseIO with
            | .ok (pipeRead, pipeWrite) =>
              report
                  s!"linger: the signal pipe the image this one replaced handed over could not be \
                taken over, so this image hears signals on a pipe of its own: {err}"
              discard <| (write pipeWrite (ByteArray.mk #[0]) 0).toBaseIO
              pure (some pipeRead)
            | .error made =>
              report
                  s!"linger: waiting for the program's end on a timer, and a stop signal ends the \
                daemon at once: {err}; {made}"
              pure none
        -- the handed locks hold the name, so its daemon lock is this image's to keep, or, from an
        -- image that held none, to take
        let (locks, daemonLock) ← handedLocks n (w.locks.map UInt32.ofNat)
        return (← bindKeys keysPath, ← bindNotify notifyPath, signals, locks, daemonLock)
  try
    let pid := UInt32.ofNat w.childPid
    holdSession M id true st
        { w with
          programFd := none, signals := (0, 0),
          locks := (locks ++ daemonLock.toList).map (·.toNat) }
        { pid, taken := w.programFd.map fun fd => { pid, fd := UInt32.ofNat fd } } signals keysFd
        notifyFd
  finally
    if let some fd := daemonLock then
      close fd
    unbind keysPath keysFd
    unbind notifyPath none
    unbind sockPath (some listenFd)
    for fd in locks do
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
  /-- The path of the session's keyboard, which the replaced daemon had none of. -/
  keysPath : String

/-- Serve, as `run` does, the session of the machine `M` a daemon took over from one that hands
nothing over (`Shell.Takeover`): its program, which is not this daemon's child, on the terminal, at
the socket and under the locks `taken` holds, the daemon lock among them, the session booted from
`vt0`, the replaced daemon's last checkpoint or a blank screen, with the record fields `fields` and
the `info` fields `metadata` the replaced daemon's answer gave (`Machine.boot`), `login` when that
answer said the program is the session's login shell. The terminal takes `vt0`'s size when it has
another, which the program hears as SIGWINCH. A live session leaves no final screen, so one under
its ID is an earlier session's, which goes. The daemon listens on a keyboard of its own, binds no
notification socket, which the program's environment names none of, and hears the program's end on
its pidfd (`Holding.round`). It reads nothing anew before it serves: the takeover read all it needs
before the replaced daemon ended, so the first thing it does is the `try` whose cleanup closes what
it took, as an upgraded image closes what it was handed (`adopt`), once the session ends. -/
def serveTaken (M : Session.Machine Terminal.Vt.Vt Plan) (id : String) (taken : Taken)
    (vt0 : Terminal.Vt.Vt) (fields metadata : List (String × String)) (login : Bool)
    (record : RecordFile M) : IO Unit := do
  let mut keysFd := none
  try
    setNonblock taken.listenFd
    try
      record.restoreFinal none
    catch err =>
      report s!"linger: removing an earlier session's final screen failed: {err}"
    keysFd ← bindKeys taken.keysPath
    let cols := UInt32.ofNat (Terminal.Vt.clampDim vt0.colCount)
    let rows := UInt32.ofNat (Terminal.Vt.clampDim vt0.rowCount)
    try
      if (← winsizeGet taken.ptyFd) != (cols, rows) then
        winsizeSet taken.ptyFd cols rows
    catch err =>
      report s!"linger: setting the terminal's size failed: {err}"
    let signals ←
      match ← signalPipe.toBaseIO with
      | .ok (sigRead, _) =>
        pure (some sigRead)
      | .error err =>
        report
            s!"linger: waiting for the program's end on a timer, and a stop signal ends the \
              daemon at once: {err}"
        pure none
    let w : Linger.Session.Handoff.World :=
      { listenFd := taken.listenFd.toNat, ptyFd := taken.ptyFd.toNat,
        childPid := taken.program.pid.toNat, signals := (0, 0),
        locks := (taken.locks ++ [taken.daemonLock]).map (·.toNat), conns := [], ptyIn := [], login,
        asker := 0 }
    holdSession M id true (M.boot vt0 fields metadata) w
        { pid := taken.program.pid, taken := some taken.program } signals keysFd none
  finally
    close taken.daemonLock
    unbind taken.keysPath keysFd
    unbind taken.sockPath (some taken.listenFd)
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

/-- How a write handed to the disk's writer stands (`Disk.Stands`), of the task of its end: in
flight, or over, and then landed or failed. -/
private def standsOf (write : Task (Except IO.Error Unit)) : BaseIO Linger.Session.Disk.Stands := do
  unless ← IO.hasFinished write do
    return .running
  match ← IO.wait write with
  | .ok () =>
    return .landed
  | .error _ =>
    return .failed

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
daemon is still using. The claim waits out an offline reader, a daemon whose session ended, which
lets the name go once its last writes are over, and a daemon that tells nothing, but not one whose
session is live, which `start` hears (`claimRetry`); a daemon that answers on the name's socket
while this one holds the locks is read as one ask of its `info` tells, within the claim's wait, and
one that tells nothing then owns the name as far as this daemon can tell, which says so. The name's
end record says the program runs before it starts and how it ended before the locks are released. A
start waits for no flush and for no save (`Process.begins`, `one_owner`), but for its first writes,
the previous final screen's removal and the record that says its program runs, each flushed to no
device, as the session's process says of the begin fence (`Process.fenceFlushes`, `flushes_follow`):
the disk's writer makes them, and the daemon waits for them however long the disk takes, since the
last of them decides and no clock does (`Process.fenceDecides`, `last_write_decides`). One that
failed starts nothing, which its command hears as linger's own failure (`Process.unsaved`). Once
they landed, the daemon takes its request's ticket: a command whose wait ran out while the disk was
slow took it first, and so answered for certain that nothing starts, and one that went while it
waited, as one a person stopped did, called its request off. A session that does not start, for a
first write, for its command or because its program cannot, puts back what of its first writes
landed (`Process.putsBack`, `refused_leaves_nothing`), so that it leaves no checkpoint and the
record and final screen as they were. The record reaches the device as the loop first writes it,
before its first round (`run`), and a new session's first save is its loop's, at its first tick:
`saver true`, which creates its checkpoint and never replaces one (`start_keeps_saved`), until one
lands, and `saver false` from then on, as a resumed session's are, whose checkpoint is the one it
loaded; until its first save lands a new session removes no checkpoint either, since none is its
own. The daemon tells the command that began it what it did, through its request, `start` or, for an
attach, `asks`: that its program runs, `started`; for `start`, that a live or saved session holds
the name, `running` or `saved`, with the line `savedLine` says of the end record it reads holding
the locks, and for `resume`, that a live one does, `running`; for either, that one that ended holds
it, its daemon until its last writes are over (`endingLine`), `failed` with `notDone`; that no
session holds the name, `missing`; or else that nothing started, `failed`, with the status that
command answers. `missing` and `failed` carry the whole line the command says, which names the
session and says that it did not start, or, a saved one, resume, and why, but for a refusal it would
say before it began a daemon, which is that refusal's line, for one that ended, which is
`endingLine`, and for a refusal of `recover`, which is the line `recover` gives.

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
did. With `resume` as well, it runs only a saved session again, an ended one included, as
`recover false` decides, and starts nothing for a live session or one whose daemon still holds its
name as it ends, a name no session holds (`Start.resumeOf`) or a checkpoint that does not decode.
Whichever command began it, it takes that command's ticket before the session is visible, and
starts nothing when the command took it first (`Start.proceeds`). -/
def serve (M : Session.Machine Terminal.Vt.Vt Plan) (id name : String) (cwd : String)
    (argv : List String) (recover : Bool → IO Recovered) (record : RecordFile M) (client : String)
    (start : Option Request := none) (resume : Bool := false)
    (asks : Request := { take := pure true, tell := fun _ => pure () })
    (handed : Option (List (List UInt8)) := none) : IO Unit := do
  closeInherited
  let entries := handed.getD ((← environ).toList.map (·.data.toList))
  let pathVar (name : String) := (Linger.Session.process.varOf entries name).value name
  let deadline := (← monotonicMs) + Linger.Session.process.claimWaitMs
  let reported ← IO.mkRef false
  let last ← IO.mkRef (none : Option Start.Heard)
  let retry :=
    claimRetry id name (← Paths.socketPath id) (← Paths.daemonLockPath id) deadline reported last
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
      discard <| (IO.FS.removeFile sockPath).toBaseIO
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
      -- the line of the command that ran, which the resume offers at its shell's prompt
      -- (`Loop.offering`)
      let offer := if argv.isEmpty then restore.bind (Linger.Session.Offer.saved ·.2) else none
      let metadata (pid : String) :=
        Linger.Session.process.metadata name pid (toString created)
            (String.intercalate " " (prog :: args.toList)) cwd (saved.map fun (_, dir, _) => dir) ++
          (offer.map ("offer", ·)).toList
      -- The name is this session's from its first writes on: should the daemon end without saying
      -- how its program ended, a reader that holds the name hears that the ending is unknown, never
      -- the previous session's, and no capture shows the previous session's final screen, which
      -- goes first, so that no record names this session beside it. A final screen that cannot be
      -- read, or put back, is reported and changes no start's answer.
      let previous ← record.load
      let previousFinal ←
        try
          record.loadFinal
        catch err =>
          report
              s!"linger: the final screen cannot be read, so a start that fails cannot put \
            it back: {err}"
          pure none
      -- the disk's writer makes them in the order asked, flushing nothing, as the process says a
      -- save the begin fence waits for is written (`flushes_follow`)
      let flush := Linger.Session.process.fenceFlushes .begin .record
      let removed ← Writers.call (.write .final) (record.restoreFinal none)
      let placed ←
        Writers.call (.write .record) do
            IO.ofExcept (← IO.wait removed)
            record.save flush (.running none)
      let stands : IO (Linger.Session.Disk.Kind → Linger.Session.Disk.Stands) := do
        let first ← standsOf removed
        let second ← standsOf placed
        return fun
          | .final => first
          | .record => second
          | .checkpoint | .log => .landed
      let decided : IO (Option Bool) := do
        return Linger.Session.process.fenceDecides .begin (← stands)
      -- the last write decides, and no clock: one the disk holds up longer than a second says so
      unless ← within 1000 1 (return (← decided).isSome) do
        report firstWritesLine
        discard <| IO.wait placed
      -- what a session that does not start puts back of them, saying what it could not
      let putBack : IO Unit := do
        let stood ← stands
        for k in Linger.Session.Disk.kinds do
          if stood k == .landed && Linger.Session.process.putsBack .begin false k then
            try
              match k with
              | .final =>
                record.restoreFinal previousFinal
              | .record =>
                record.restore previous
              | .checkpoint | .log =>
                pure ()
            catch err =>
              report s!"linger: putting back what the session's name kept failed: {err}"
      let started ← IO.mkRef false
      -- from here until its program runs, a session that does not start leaves nothing behind
      try
        unless (← decided) == some true do
          let why :=
            match ← IO.wait placed with
            | .error err => toString err
            | .ok () => "its first writes failed"
          tell
              (.failed Linger.Session.process.unsaved.code.toUInt8
                (didNot resumes why).toUTF8.toList)
          if start.isNone then
            report s!"linger: {didNot resumes why}"
          return
        -- The commit point, once the disk holds what the session's start needs and before the
        -- session is visible: the daemon takes the ticket of the request that began it, `start`'s,
        -- `resume`'s or an attach's, and when the command that asked took it first, having stopped
        -- waiting, or went while it waited, this daemon starts nothing and tells nothing, as that
        -- command answered.
        unless Linger.Session.process.runs (← (start.getD asks).take) do
          return
        -- a start waits for no save: the process begins the session's program whether or not one on
        -- disk holds the session (`Process.begins`, `one_owner`), the checkpoint a resume loaded
        -- or, for a new session, none yet, whose first save is its loop's (`run`)
        unless Linger.Session.process.begins restore.isSome do
          let why := "no save holds it"
          tell
              (.failed Linger.Session.process.unsaved.code.toUInt8
                (didNot resumes why).toUTF8.toList)
          if start.isNone then
            report s!"linger: {didNot resumes why}"
          return
        let (listenFd, daemonLock, keysPath, keysFd, notifyPath, notifyFd) ←
          listenThen sockPath fun _ => do
              -- a failure here closes the listener (`listenThen`), which, left open, would take the
              -- connection by which this daemon's caller asks whether a live daemon holds the name,
              -- and so answer that one does
              let daemonLock ← Paths.takeDaemonLock id
              if daemonLock.isNone then
                report (daemonLockLine name)
              let keysPath ← Paths.keysPath id
              let notifyPath ← Paths.notifyPath id
              return (daemonLock, keysPath, ← bindKeys keysPath, notifyPath,
                  ← bindNotify notifyPath)
        try
          setNonblock listenFd
          -- before the program starts, so its end always reaches the pipe; without one, every
          -- poll round asks whether the program has ended, and a stop signal has its default
          -- action
          let signals ←
            match ← signalPipe.toBaseIO with
            | .ok (sigRead, _) =>
              pure (some sigRead)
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
          let w : Linger.Session.Handoff.World :=
            { listenFd := listenFd.toNat, ptyFd := ptyFd.toNat, childPid := pid.toNat,
              signals := (0, 0), locks := (locks ++ daemonLock.toList).map (·.toNat), conns := [],
              ptyIn := [], login := argv.isEmpty, asker := 0 }
          holdSession M id restore.isSome (M.boot vt0 fields (metadata (toString pid))) w { pid }
              signals keysFd notifyFd
        finally
          if let some fd := daemonLock then
            close fd
          unbind keysPath keysFd
          unbind notifyPath none
          unbind sockPath (some listenFd)
      finally
        unless ← started.get do
          putBack

/-- Take the session of the machine `M` up from its holder, at the other end of `chan`, and serve it
until it is over (`run`): the worker says that it is here, hears where it starts, and is then the
session as the last round that any worker said left it (`Worker.resume`), with the descriptors that
session was packed with, which it holds at the same numbers and of which no program it runs holds
one (`Os.Shell.trySpawnPiped`). A connection it does not hold is one that closed with its
predecessor, which its first round tells the session; one it holds is owed what it was owed. The
terminal takes the session's size, where its predecessor may have set another. A session that has
ended is served as an ended one, and the writes its ending asked are asked again
(`Hold.Resumed.ending`), since its predecessor may have ended before they were over; for one that
runs a save is asked, unless its first tick asks one, since a save its predecessor had asked may be
lost.

The session's checkpoint is its own once it loaded it, as a resume does, or placed it, as a new
session's first save does, by a link that never replaces a file there (`start_keeps_saved`): until
then no save of it replaces what the path names and its ending removes nothing there, and once it
removed its checkpoint it is its own no more. A worker that follows another takes what is there as
the session's own, which that one may have saved. Its saves and its removal run one at a time, on
the disk's writer (`Offloop`).

Once the session is over the worker lets go of the listener, the terminal and the locks, and then
tells its holder so, which lets go of them in its turn: the name is free while the worker still
waits for its log to take its last lines. -/
def work (M : Session.Machine Terminal.Vt.Vt Plan) (id : String) (chan : UInt32) (held : Bool)
    (saver : Bool → M.State → Save → IO Unit) (dropCkpt : IO Unit) (record : RecordFile M) :
    IO Unit := do
  -- a stop signal ends a worker until its pipe is made, and its holder starts another
  let own : IO (Option (UInt32 × UInt32)) := do
    match ← signalPipe.toBaseIO with
    | .ok fds =>
      return some fds
    | .error err =>
      report s!"linger: a stop signal ends the session's worker at once: {err}"
      return none
  let mut signals ←
    if held then
      pure none
    else
      own
  Writers.beginLoop
  let exe := (← IO.appPath).toString
  for chunk in Session.talk.say (.here exe) do
    writeAll chan chunk
  let mut part := ByteArray.empty
  let mut words : List Linger.Session.Hold.Told := []
  while words.isEmpty do
    let some bytes ← read chan 65536 | throw (IO.userError "the session's holder ended")
    let some (told, rest) :=
      Session.talk.told
        (part ++ bytes) | throw (IO.userError "the session's holder said what is no word")
    part := rest
    words := told
  let .start start :: _ :=
    words | throw (IO.userError "the session's holder did not say where to start")
  let some r :=
    Session.worker.resume M
      start | throw (IO.userError "this image does not read the session its holder keeps")
  let w := r.world
  let listenFd := UInt32.ofNat w.listenFd
  let ptyFd := UInt32.ofNat w.ptyFd
  let conns := if held then w.conns else []
  if held then
    let ends := (UInt32.ofNat w.signals.1, UInt32.ofNat w.signals.2)
    signals ←
      if w.signals == (0, 0) then
        own
      else
        try
          adoptSignalPipe ends.1 ends.2
          pure (some ends)
        catch err =>
          report
              s!"linger: the signal pipe the last image handed over could not be taken over: {err}"
          own
  let shown (fd : Nat) : Bool := (M.peers r.st).any fun p => p.id == fd && p.attached
  let conns : List Conn :=
    conns.map fun c =>
      { fd := UInt32.ofNat c.fd, closeBy := c.closeBy,
        box := Session.outbox.owing (ByteArray.mk c.owed.toArray) (shown c.fd) }
  let failed :=
    (M.peers r.st).filterMap fun p => if conns.any (·.fd.toNat == p.id) then none else some p.id
  -- after the descriptors handed over, so that it takes no number of one that is not open
  Writers.hang
  let isOwn ← IO.mkRef start.own
  let save (st : M.State) (asked : Save) : IO Unit := do
    saver (!(← isOwn.get)) st asked
    isOwn.set true
  let drop : IO Unit := do
    if ← isOwn.get then
      dropCkpt
      isOwn.set false
  -- a base said just before an exec holds what its connections were owed, which no later worker
  -- needs: the session is packed anew at once (`rebase`)
  let noted :=
    if w.conns.any (!·.owed.isEmpty) then notedCap start.base.size
    else (start.notes.map (·.size)).sum
  -- the line this session's resume offers is still to be offered while nobody has looked at the
  -- session, since it is offered to someone attached
  let shows := M.record r.st
  let offer : Option Linger.Session.Offer.Due :=
    if shows.lookup "behind" == shows.lookup "outseq" then
      ((M.metadata r.st).lookup "offer").map ({ line := · })
    else none
  let mut rt : Rt M :=
    { st := r.st, listenFd, ptyFd, chan, part, offer, noted := (noted, start.base.size),
      world :=
        { w with
          conns := [], asker := 0 },
      ended := start.ended, conns, owned := ← IO.mkRef (conns.map (·.fd)), failed,
      signals := signals.map (·.1), signalWrite := signals.map (·.2), saveCkpt := save,
      dropCkpt := drop, saveRecord := record.save true, saveFinal := record.saveFinal,
      dropFinal := record.restoreFinal none, refreshFiles := refreshFiles id, exe,
      childArgs := ← Paths.childArgs }
  rt := words.foldl Rt.hears rt
  let cols := UInt32.ofNat (Terminal.Vt.clampDim (M.screen r.st).colCount)
  let rows := UInt32.ofNat (Terminal.Vt.clampDim (M.screen r.st).rowCount)
  try
    if (← winsizeGet ptyFd) != (cols, rows) then
      winsizeSet ptyFd cols rows
  catch err =>
    report s!"linger: setting the terminal's size failed: {err}"
  -- its first round, which tells the holder that it serves, comes before its first save, after
  -- which the checkpoint is the session's own (`Hold.Start.own`)
  rt ← settle rt
  if r.ending.isEmpty then
    let now ← monotonicMs
    if (M.wake r.st).all (now < ·) then
      rt ← rt.saveNow
  else
    for effect in r.ending do
      match effect with
      | .record _ | .checkpoint | .dropCheckpoint | .finalScreen | .dropFinalScreen | .exit =>
        rt := (← runEffect rt effect).1
      | _ =>
        pure ()
  if held && w.asker != 0 then
    let (asked, events) ← runEffect rt (.send w.asker .done)
    rt ← pump asked events
  run id rt
  for fd in listenFd :: ptyFd :: w.locks.map UInt32.ofNat do
    close fd
  discard <| rt.say .over

end Linger.Session.Shell.Daemon
