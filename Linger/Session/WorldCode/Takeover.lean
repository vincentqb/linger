module

public import Os.WorldCode
public import Linger.Session.WorldCode.Daemon
import Linger.Session.WorldCode.Daemon.Writers
import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Process
import Linger.Session.WorldCode.Client
import Linger.Session.WorldCode.Inventory
import Linger.Session.WorldCode.Names
import Linger.Session.WorldCode.Paths

public section

/-! # Linger.Session.Shell.Takeover — taking a session over from a daemon that hands nothing over

The daemon of a linger before handoffs holds the master of its program's terminal and hands it to
no later linger. A command of this linger that must speak such a session's wire begins a daemon of
its own, as `__take-over` runs it, which takes the session over in the order
`Session.Takeover.next` gives its steps (`run`): it proves that the process the command found is
the session's daemon `D`, stops it, pins its program `C`, proves it all again of the stopped `D`,
takes `D`'s terminal master, socket and locks by pidfd_getfd(2), ends `D` and serves the session
(`Daemon.serveTaken`), `C` going on. It tells the command how far it went, a line each (`Mark`),
so that the command continues a daemon this one stopped should this one end before it says that
it did. -/

namespace Linger.Session.Shell.Takeover

open Os.Shell
open Terminal.Replay (Plan)

/-- How far a takeover went, as the daemon that runs it tells the command that began it, a line
each, in the report the command named (`Paths.takeoverReportPath`). -/
inductive Mark where
  /-- Every step before the stop passed: the process is the session's daemon, this user's, holds
  the session's socket and the master of its program's terminal, is its program's parent, and is
  neither stopped, traced nor ending (`Session.Takeover.order`). -/
  | checked
  /-- The daemon that runs the takeover is about to stop the session's daemon: should it end
  before it says that it continued it or serves the session, the command continues it. -/
  | stopped
  /-- It continued the session's daemon, which it stopped, once it held none of its descriptors. -/
  | resumed
  /-- It took the session over and serves it; the session's daemon has ended. -/
  | served
  /-- It gave up, for this reason. -/
  | refused (why : String)
  deriving Repr, DecidableEq

/-- The line of a report that tells `m`, one line whatever the reason says. -/
def Mark.line : Mark → String
  | .checked => "checked"
  | .stopped => "stopped"
  | .resumed => "resumed"
  | .served => "served"
  | .refused why => "refused " ++ why.map fun c => if c == '\n' then ' ' else c

/-- The mark a report's line tells, if any (`Mark.line`). -/
def Mark.read (line : String) : Option Mark :=
  match line with
  | "checked" => some .checked
  | "stopped" => some .stopped
  | "resumed" => some .resumed
  | "served" => some .served
  | _ => (line.dropPrefix? "refused ").map fun why => .refused why.toString

/-- The marks the report at `path` tells, in order: none while it does not exist. -/
def readMarks (path : String) : IO (List Mark) := do
  match ← (IO.FS.readFile path).toBaseIO with
  | .ok text =>
    return (text.splitOn "\n").filterMap Mark.read
  | .error _ =>
    return []

/-- Tell `mark` at `path`, after the marks `told` holds: the whole report, which replaces the one
there whole (`Os.Shell.replaceFile`), so that a reader reads it whole, and then `settle`, which
removes the report while no command waits for it; `false` when it could not be written. -/
private def tellAt (path : String) (told : IO.Ref (List Mark)) (settle : IO Unit) (mark : Mark) :
    IO Bool := do
  let marks := (← told.get) ++ [mark]
  told.set marks
  let wrote ←
    try
      let text := String.join (marks.map (·.line ++ "\n"))
      Os.Shell.replaceFile Linger.Os.Env.fileMode path text.toUTF8
      pure true
    catch err =>
      Daemon.report s!"linger: telling the command how far the takeover went failed: {err}"
      pure false
  settle
  return wrote

/-- Why the system gave no descriptor or pidfd (`Os.Shell.Withheld`), in words. -/
def withheldText : Withheld → String
  | .gone => "it has ended"
  | .unsupported => "this system has no such call"
  | .denied => "this system denies it, as Yama's ptrace_scope does"
  | .missing => "there is no such descriptor"
  | .failed words => words

/-- Whether a thread or process in the state `state` (`Os.Shell.ProcStat.state`) is stopped by a
signal or a tracer, or ending. -/
private def halted (state : String) : Bool := ["T", "t", "Z", "X", "x"].contains state

/-- What a takeover found and took as it ran its steps (`run`). -/
private structure Held where
  /-- `D`'s descriptor of the session's socket, and that socket's inode. -/
  listener : Option (Nat × Nat) := none
  /-- `C`, the program `D`'s `info` answer reported. -/
  program : Option UInt32 := none
  /-- The index `N` of `C`'s terminal, `/dev/pts/N`. -/
  terminal : Option Nat := none
  /-- `D`'s descriptor of that terminal's master. -/
  master : Option Nat := none
  /-- Whether the takeover sent `D` SIGSTOP. -/
  stopped : Bool := false
  /-- A pidfd of `C`. -/
  pin : Option Pidfd := none
  /-- This process's descriptor of the master it took. -/
  ptyFd : Option UInt32 := none
  /-- This process's descriptor of the socket it took. -/
  listenFd : Option UInt32 := none
  /-- This process's descriptors of the name's locks. -/
  locks : List UInt32 := []
  /-- The descriptor that holds the name's daemon lock, which this process took as it listened on
  the socket it took, and the path of its file. -/
  daemonLock : Option (UInt32 × String) := none
  /-- What it serves the session with once `D` has ended: the screen `D` last saved, the record
  fields saved with it, and the session's name. -/
  ready : Option (Terminal.Vt.Vt × List (String × String) × String) := none

/-- Whether every user ID of `d`'s process is this user's: `none` when it is, else why not. -/
private def userStep (d : Pidfd) : IO (Option String) := do
  let me := (← getuid).toNat
  let some ids ← userIds d.pid | return some "its user IDs cannot be read"
  unless ids.all (· == me) do
    return some "it is another user's"
  return none

/-- `d`'s descriptor of the socket that listens at `path`, the session's, and that socket's inode,
or why it holds none. -/
private def listenerStep (d : Pidfd) (path : String) : IO (Except String (Nat × Nat)) := do
  let some held ← listenersAt d.pid path | return .error "its descriptors cannot be listed"
  let some found := held.head? | return .error s!"it holds no socket that listens at {path}"
  return .ok found

/-- `C`, the program whose ID `d`'s `info` answer gave in `fields`, when it is `d`'s child and has
not ended, and the index of its terminal, or why not. -/
private def parentStep (d : Pidfd) (fields : List (String × String)) :
    IO (Except String (UInt32 × Nat)) := do
  let some pid := (fields.lookup "pid").bind String.toNat? | return .error "it names no program"
  unless 0 < pid && pid ≤ 0x7FFFFFFF do
    return .error s!"it names no program, but {pid}"
  let program := UInt32.ofNat pid
  let some stat ← procStat program | return .error s!"its program {pid} has ended"
  unless stat.parent == d.pid.toNat do
    return .error s!"its program {pid} is not its child"
  if ["Z", "X", "x"].contains stat.state then
    return .error s!"its program {pid} has ended"
  let some index := stat.pts | return .error s!"its program {pid} has no terminal of /dev/pts"
  return .ok (program, index)

/-- `d`'s descriptor of the master of the terminal `/dev/pts/index`, or why it holds none. -/
private def terminalStep (d : Pidfd) (index : Nat) : IO (Except String Nat) := do
  let some found ← masters d.pid | return .error "its descriptors cannot be listed"
  let some (fd, _) := found.find? (·.2 == index)
    | return .error s!"it holds no master of /dev/pts/{index}"
  return .ok fd

/-- Whether no thread of `d`'s process is stopped by a signal or a tracer, or ending (`halted`):
`none` when none is, else why not. -/
private def stateStep (d : Pidfd) : IO (Option String) := do
  let some states ← threadStates d.pid | return some "its threads cannot be read"
  if states.any halted then
    return some s!"it is stopped, traced or ending (its threads' states: {" ".intercalate states})"
  return none

/-- Whether every thread of `d`'s process is stopped by a signal, as it reads now. -/
private def allStopped (d : Pidfd) : IO Bool := do
  let some states ← threadStates d.pid | return false
  return !states.isEmpty && states.all (· == "T")

/-- Wait until every thread of `d`'s process is stopped by a signal (`allStopped`), every 10 ms for
at most the hang bound (`Os.hangMs`), and say whether it is. -/
private def stopsBy (d : Pidfd) : IO Bool := do
  let deadline := (← monotonicMs) + Os.hangMs
  repeat
    if ← allStopped d then
      return true
    unless ← nap deadline 10 do
      return ← allStopped d
  return false

/-- Each check before the stop, run again of the stopped `d`, and of what they found then (`h`):
`d` is still this user's and holds the same socket and master, its program is the same, still its
child, not ended and still pinned, and every thread of `d` is stopped; `none` when they hold, else
why not. -/
private def recheck (d : Pidfd) (path : String) (fields : List (String × String)) (h : Held) :
    IO (Option String) := do
  if let some why← userStep d then
    return some why
  match ← listenerStep d path with
  | .error why =>
    return some why
  | .ok listener =>
    unless h.listener == some listener do
      return some "the socket it holds changed"
  match ← parentStep d fields with
  | .error why =>
    return some why
  | .ok (program, index) =>
    unless h.program == some program && h.terminal == some index do
      return some "its program changed"
  let some index := h.terminal | return some "its program's terminal is unknown"
  match ← terminalStep d index with
  | .error why =>
    return some why
  | .ok master =>
    unless h.master == some master do
      return some "the master it holds changed"
  let some pin := h.pin | return some "its program is not pinned"
  unless ← pin.alive do
    return some "its program has ended"
  unless ← allStopped d do
    return some "it no longer is stopped"
  return none

/-- This process's descriptor of the open file that `d`'s descriptor `fd` holds (`Pidfd.takeFd`),
or why there is none. -/
private def takeOne (d : Pidfd) (fd : Nat) : IO (Except String UInt32) := do
  match ← d.takeFd (UInt32.ofNat fd) with
  | .ok mine =>
    return .ok mine
  | .error why =>
    return .error (withheldText why)

/-- The lock of the file at `path`, a lock of the session's name, held for this process: by its
descriptor of the open file that one of the descriptors of `d`'s process holds, among `held`,
whose link ends with the file's name and whose file `path` names (`Os.Shell.namesHeld`), which
shares that descriptor's lock; or, where `d` holds none, as an older linger may not, the lock taken
afresh (`Os.Shell.flock`). None, saying why, when another process holds it. -/
private def takeLock (d : Pidfd) (held : List (Nat × String)) (path : String) :
    IO (Except String UInt32) := do
  let base := (System.FilePath.mk path).fileName
  for (fd, link) in held do
    if (System.FilePath.mk link).fileName == base then
      if let .ok mine← d.takeFd (UInt32.ofNat fd) then
        let named ←
          try
            namesHeld mine path
          catch _ =>
            pure false
        if named then
          return .ok mine
        close mine
  let fd ← Os.Shell.flock Linger.Os.Env.fileMode path
  if fd < 0 then
    return .error s!"another process holds {path}"
  return .ok fd.toUInt64.toUInt32

/-- Whether the master and the socket this process took, `ptyFd` and `listenFd`, are the master of
the terminal `/dev/pts/index` and the socket of the inode `inode`: `none` when they are, else why
not. -/
private def matchStep (ptyFd listenFd : UInt32) (index inode : Nat) : IO (Option String) := do
  let me ← getpid
  unless (← masterIndex me ptyFd.toNat) == some index do
    return some s!"the master it took is not that of /dev/pts/{index}"
  unless (← socketOf me listenFd.toNat) == some inode do
    return some "the socket it took is not the session's"
  return none

/-- End `d`'s process by SIGKILL, and wait for its end at most the hang bound (`Pidfd.endsBy`): a
process every thread of which was stopped cannot run again before the signal ends it, so a wait
that misses its end is reported, and the takeover goes on. -/
private def killStep (d : Pidfd) : IO Unit := do
  if ← d.signal sigkill then
    unless ← d.endsBy ((← monotonicMs) + Os.hangMs) do
      Daemon.report
          s!"linger: the daemon {d.pid} did not end within {Os.hangMs / 1000} s of SIGKILL; \
            serving its session all the same, since it cannot run again before it ends"

/-- Give up a takeover: let the name's daemon lock go, when it took it, and delete its file while
it still holds its copy of the checkpoint lock, as a holder of that lock deletes it
(`Paths.dropDaemonLock`), so that it leaves neither a held lock nor its file; close what it took,
its program's pin among it; and then, when it stopped the session's daemon `d`, continue it, once
this process holds none of its descriptors, so that no two processes read the master. -/
private def giveUp (d : Pidfd) (h : Held) : IO Unit := do
  if let some (fd, path) := h.daemonLock then
    close fd
    Paths.dropDaemonLock path
  for fd in h.ptyFd.toList ++ h.listenFd.toList ++ h.locks do
    close fd
  if let some pin := h.pin then
    pin.close
  if h.stopped then
    try
      discard <| d.signal sigcont
    catch err =>
      Daemon.report s!"linger: continuing the daemon {d.pid} failed: {err}"

/-- The daemon at the other end of `fd`, a connection to the session's socket, and its `info` answer
there: the process that listens at the socket must be `dpid`, the one the command that began this
daemon found, and this user's, pinned by a pidfd before it answers on `fd` and not reaped since, so
that the pidfd is of the process that answered, and its answer that of a daemon this linger takes
over (`older`), given within the process's `replyMs`, since the command that began this daemon waits
for it; or why not. -/
private def identify (fd dpid : UInt32) (older : List (String × String) → Bool) :
    IO (Except String (Pidfd × List (String × String))) := do
  let untold := "the system does not tell which process listens at the session's socket"
  let some (pid, uid) ← peerCred fd | return .error untold
  unless pid == dpid do
    return .error s!"the process that listens at the session's socket is {pid}, not {dpid}"
  unless uid == (← getuid) do
    return .error s!"the process {pid} that listens at the session's socket is another user's"
  let d ←
    match ← pidfdOpen pid with
    | .ok d =>
      pure d
    | .error why =>
      return .error s!"the process {pid} cannot be pinned: {withheldText why}"
  let bound := (← monotonicMs) + Linger.Session.process.replyMs
  let fields ←
    match ← Inventory.askInfo fd (← Client.Waiting.quietly (some bound)) with
    | .ok fields =>
      pure fields
    | .error (_, why) =>
      d.close
      return .error s!"its daemon did not answer: {why}"
  unless older fields do
    d.close
    return .error "its daemon hands its session over or speaks this linger's wire"
  unless ← d.alive do
    d.close
    return .error s!"the process {pid} has ended"
  return .ok (d, fields)

/-- The screen the session's daemon `D` left in its last checkpoint, which `recover` reads while
`D` is stopped, so that, as `D` then ends without running again, no later one replaces it
(`Daemon.Recovered`), and the record fields it saved; or, when there is none or it cannot be read,
a blank screen of the size of the terminal `ptyFd`, and, of a terminal of no size, the boot's. -/
private def firstScreen (M : Session.Machine Terminal.Vt.Vt Plan) (ptyFd : UInt32)
    (recover : IO Daemon.Recovered) : IO (Terminal.Vt.Vt × List (String × String)) := do
  match ← recover.toBaseIO with
  | .ok (.ok (some (vt, _, fields))) =>
    return (vt, fields)
  | .ok (.error (_, why)) =>
    Daemon.report s!"linger: the session's checkpoint gives no screen, so it starts blank: {why}"
  | .error err =>
    Daemon.report s!"linger: the session's checkpoint gives no screen, so it starts blank: {err}"
  | .ok (.ok none) =>
    pure ()
  let (cols, rows) ←
    try
      winsizeGet ptyFd
    catch _ =>
      pure (0, 0)
  if cols == 0 || rows == 0 then
    return (M.bootVt none, [])
  return (Terminal.Vt.Vt.init cols.toNat rows.toNat, [])

/-- **Take over the session with ID `id` from its daemon, the process `dpid`**, which hands nothing
over, as `__take-over` asks, telling the command that began this daemon how far it went at
`report` (`Mark`), and serve it as the machine `M` runs a session (`Daemon.serveTaken`). The
steps run in the order `Session.Takeover.next` gives them, and each check of the daemon `D` is of
the process the pidfd `identify` opened, while it reports `D` not reaped, so of no other: a step
before the stop that fails gives up with `D` untouched; one from the stop on closes what was taken
and continues `D`, which this daemon stopped. Before it ends `D` it holds all it serves the
session with (`Session.Takeover.Step.ready`): the name's daemon lock, the screen of `D`'s last
checkpoint, which `recover` reads, or a blank one (`firstScreen`), and the session's name, so
that a daemon lock it cannot take or a name it cannot read gives the session back to `D`, where,
read once `D` had ended, it would leave the program with no daemon. Once every step passed, `D`
has ended, and the session boots from that screen with the `info` fields `D`'s answer gave;
`older` tells of an answer that this linger takes the session over from such a daemon, and
`settle` runs after each mark it tells. -/
def run (M : Session.Machine Terminal.Vt.Vt Plan) (id report : String) (dpid : UInt32)
    (older : List (String × String) → Bool) (recover : IO Daemon.Recovered) (settle : IO Unit)
    (saveCkpt : M.State → Nat → IO Unit) (dropCkpt : IO Unit) (record : Daemon.RecordFile M) :
    IO Unit := do
  closeInherited
  ignoreSighup
  let told ← IO.mkRef ([] : List Mark)
  let tell := tellAt report told settle
  let refuse (why : String) : IO Unit := do
    Daemon.report s!"linger: session '{← Names.said id}' was not taken over: {why}"
    discard <| tell (.refused why)
  let sockPath ← Paths.socketPath id
  let fd ←
    match ← Client.reach id with
    | .ok fd =>
      pure fd
    | .error .busy =>
      return ← refuse "its daemon's queue of connections is full"
    | .error _ =>
      return ← refuse "no daemon answers at the session's socket"
  let identified ← identify fd dpid older
  close fd
  let (d, fields) ←
    match identified with
    | .ok found =>
      pure found
    | .error why =>
      return ← refuse why
  let held ← IO.mkRef ({} : Held)
  let failure ← IO.mkRef ""
  let fail (why : String) : IO Bool := do
    failure.set why
    return false
  let check (look : IO (Option String)) : IO Bool := do
    match ← look with
    | none =>
      return true
    | some why =>
      fail why
  let runStep (step : Linger.Session.Takeover.Step) : IO Bool := do
    match step with
    | .user =>
      check (userStep d)
    | .listener =>
      match ← listenerStep d sockPath with
      | .ok listener =>
        held.modify fun h => { h with listener := some listener }
        return true
      | .error why =>
        fail why
    | .parent =>
      match ← parentStep d fields with
      | .ok (program, index) =>
        held.modify fun h =>
            { h with
              program := some program, terminal := some index }
        return true
      | .error why =>
        fail why
    | .terminal =>
      let some index := (← held.get).terminal | fail "its program's terminal is unknown"
      match ← terminalStep d index with
      | .ok master =>
        held.modify fun h => { h with master := some master }
        return true
      | .error why =>
        fail why
    | .state =>
      unless ← check (stateStep d) do
        return false
      discard <| tell .checked
      return true
    | .stop =>
      -- told before the signal: should this daemon end once it is sent, the command continues `D`
      unless ← tell .stopped do
        return ← fail "the command that began the takeover could not be told before the stop"
      unless ← d.signal sigstop do
        return ← fail "it has ended"
      held.modify fun h => { h with stopped := true }
      unless ← stopsBy d do
        return ← fail s!"it did not stop within {Os.hangMs / 1000} s"
      return true
    | .pin =>
      let some program := (← held.get).program | fail "its program is unknown"
      match ← pidfdOpen program with
      | .ok pin =>
        held.modify fun h => { h with pin := some pin }
        return true
      | .error why =>
        fail s!"its program {program} cannot be pinned: {withheldText why}"
    | .recheck =>
      check (recheck d sockPath fields (← held.get))
    | .take =>
      let h ← held.get
      let some master := h.master | fail "its terminal's master is unknown"
      let some (listener, _) := h.listener | fail "its socket is unknown"
      match ← takeOne d master with
      | .ok fd =>
        held.modify fun h => { h with ptyFd := some fd }
      | .error why =>
        return ← fail s!"its terminal's master cannot be taken: {why}"
      match ← takeOne d listener with
      | .ok fd =>
        held.modify fun h => { h with listenFd := some fd }
      | .error why =>
        return ← fail s!"its socket cannot be taken: {why}"
      let some fds ← descriptors d.pid | fail "its descriptors cannot be listed"
      for path in [← Paths.lockPath id, ← Paths.stateLockPath id] do
        match ← takeLock d fds path with
        | .ok fd =>
          held.modify fun h => { h with locks := h.locks ++ [fd] }
        | .error why =>
          return ← fail why
      return true
    | .match =>
      let h ← held.get
      let (some ptyFd, some listenFd, some index, some (_, inode)) :=
        (h.ptyFd, h.listenFd, h.terminal, h.listener)
        | fail "what it took is unknown"
      check (matchStep ptyFd listenFd index inode)
    | .ready =>
      -- the daemon lock first, as a daemon takes it once it listens: this one listens on the
      -- socket it took from `.take` on, and `D`, older than the lock, holds none
      let path ← Paths.daemonLockPath id
      let lock ←
        try
          Paths.takeDaemonLock id
        catch err =>
          return ← fail s!"its daemon lock {path} cannot be taken: {err}"
      let some lock := lock | fail s!"another process holds its daemon lock {path}"
      held.modify fun h => { h with daemonLock := some (lock, path) }
      let some ptyFd := (← held.get).ptyFd | fail "its terminal's master is unknown"
      let (vt0, saved) ← firstScreen M ptyFd recover
      let name ←
        try
          pure ((← Names.nameOf id).getD ((fields.lookup "name").getD id))
        catch err =>
          return ← fail s!"its name cannot be read: {err}"
      held.modify fun h => { h with ready := some (vt0, saved, name) }
      return true
    | .kill =>
      -- `D` ends only once this daemon holds all it serves the session with
      unless (← held.get).ready.isSome do
        return ← fail "what it serves the session with is unknown"
      killStep d
      return true
  let guarded (step : Linger.Session.Takeover.Step) : IO Bool := do
    try
      -- of `D` while it is not reaped, and so of no other process, which might hold its ID then
      unless ← runStep step do
        return false
      if step != .kill then
        unless ← d.alive do
          return ← fail s!"the daemon {d.pid} has ended"
      return true
    catch err =>
      fail err.toString
  let mut passed : List Bool := []
  for _ in [0:Linger.Session.Takeover.order.length + 1] do
    match Linger.Session.process.takeover passed with
    | .run step =>
      passed := passed ++ [← guarded step]
    | .quit =>
      giveUp d { (← held.get) with stopped := false }
      d.close
      return ← refuse (← failure.get)
    | .resume =>
      giveUp d (← held.get)
      d.close
      if (← held.get).stopped then
        discard <| tell .resumed
      return ← refuse (← failure.get)
    | .serve =>
      -- `D` has ended, so nothing from here on reads anew: all the session is served with was
      -- read before the kill (`.ready`)
      d.close
      let h ← held.get
      let (some ptyFd, some listenFd, some program, some (daemonLock, _)) :=
        (h.ptyFd, h.listenFd, h.pin, h.daemonLock)
        | return ← refuse "what it took is unknown"
      let some (vt0, saved, name) := h.ready
        | return ← refuse "what it serves the session with is unknown"
      let field (key : String) : String := (fields.lookup key).getD ""
      let metadata :=
        Linger.Session.process.metadata name (toString program.pid) (field "created") (field "cmd")
          (field "start_dir") (fields.lookup "saved_dir")
      discard <| tell .served
      Daemon.serveTaken M id { listenFd, ptyFd, program, locks := h.locks, daemonLock, sockPath }
          vt0 saved metadata (fields.lookup "login" == some "true") saveCkpt dropCkpt record
      return
  d.close
  refuse "its steps did not end"

end Linger.Session.Shell.Takeover
