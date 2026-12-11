module

import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Names
import Linger.Session.CoreCode.Sockets
import Os.WorldCode
import Linger.Target.CoreCode.Name
import Linger.Target.CoreSpec

public section

/-! # Linger.Session.Shell.Paths — where sockets, checkpoints and logs live

Resolution order:
* sockets: `$LINGER_DIR` > `$XDG_RUNTIME_DIR/linger` > `/tmp/linger-$UID`
* state: `$LINGER_DIR` > `$XDG_STATE_HOME/linger/<host>` >
  `$HOME/.local/state/linger/<host>` > `/tmp/linger-$UID/state/<host>`

Empty XDG and HOME values fall through to the next fallback. `LINGER_DIR`
is an explicit override even when empty. The last fallback is `/tmp`, not `$TMPDIR`:
like tmux's `/tmp/tmux-$UID`, it is a short, stable location that every login context
of the same user agrees on, and `LINGER_DIR` overrides it. A caller that names its namespace,
as the Lean API's does, replaces all of this for the process (`withDirs`), and the daemons it
begins work in that namespace too (`childArgs`).

Every path is keyed by a session's ID (`Linger.Session.Names`): a valid name, which is the ID of
every session whose name was free when it was created, an older linger's sessions among them, or
a fresh ID. Every key must already be one before touching a path. Invalid input is rejected,
never converted into another session's key.
-/

namespace Linger.Session.Shell.Paths

open Linger.Target.Name (sanitize)

/-- A namespace: the directory of its sockets and their name locks, and the directory of its
state. -/
structure Dirs where
  /-- Sockets and their name locks. -/
  sockets : String
  /-- Checkpoints, end records, final screens, names, logs and reports. -/
  state : String
  deriving Repr, DecidableEq

/-- The namespace `withDirs` named for this process, which replaces the environment's. -/
private initialize named : IO.Ref (Option Dirs) ←
  IO.mkRef none

/-- Sockets and their name locks: the named namespace's, else `$LINGER_DIR` verbatim, else
`$XDG_RUNTIME_DIR/linger` when that is nonempty, else `/tmp/linger-$UID`. -/
def socketDir : IO String := do
  if let some d← named.get then
    return d.sockets
  if let some d← IO.getEnv "LINGER_DIR" then
    return d
  if let some d← IO.getEnv "XDG_RUNTIME_DIR" then
    unless d.isEmpty do
      return s!"{d}/linger"
  return s!"/tmp/linger-{← Os.Shell.getuid}"

/-- Checkpoints and logs. The default is namespaced by hostname: a
network-mounted `$HOME` is shared between machines, and two hosts each
running a session called `work` would otherwise clobber one another's
checkpoint — and resuming machine B's terminal on machine A is wrong
anyway (different working tree, different process world). An explicit
`LINGER_DIR` is taken verbatim: an override is an instruction, not an
accident. The named namespace's comes first. -/
def stateDir : IO String := do
  if let some d← named.get then
    return d.state
  if let some d← IO.getEnv "LINGER_DIR" then
    return d
  let host := sanitize (← Os.Shell.gethostname)
  if let some d← IO.getEnv "XDG_STATE_HOME" then
    unless d.isEmpty do
      return s!"{d}/linger/{host}"
  if let some home← IO.getEnv "HOME" then
    unless home.isEmpty do
      return s!"{home}/.local/state/linger/{host}"
  return s!"/tmp/linger-{← Os.Shell.getuid}/state/{host}"

/-- The namespace this process works in: the named one, else the environment's. -/
def dirs : IO Dirs := do
  return { sockets := ← socketDir, state := ← stateDir }

/-- Run `action` in the namespace `d`, whatever the environment names, and then in the one named
before. A process works in one namespace at a time. -/
def withDirs {α : Type} (d : Dirs) (action : IO α) : IO α := do
  let before ← named.get
  named.set (some d)
  try
    action
  finally
    named.set before

/-- The words that come first in the command line of a linger this process begins, a daemon or
its new image, so that it works in this process's named namespace: `__dirs`, the sockets'
directory and the state's, or none when the environment names it. -/
def childArgs : IO (List String) := do
  match ← named.get with
  | some d =>
    return ["__dirs", d.sockets, d.state]
  | none =>
    return []

/-- Make `d` and any missing directory above it, each its owner's alone
(`Linger.Os.Env.dirMode`), and give `d` that mode whether it was there or not. -/
def ensureDir (d : String) : IO Unit := do
  Os.Shell.makeDirs Linger.Os.Env.dirMode d

/-- The accepted names, as every diagnostic and help text states it. -/
def nameRule : String :=
  s!"text of at most {Linger.Target.Name.maxBytes} bytes, not blank, with no control \
    character or @, not starting with -"

/-- Return `key` unchanged when it is a valid name or a fresh ID (`Names.validKey`), and throw
with `nameRule` otherwise; a key is never rewritten into another. -/
private def checkName (key : String) : IO String := do
  if Linger.Session.Names.validKey key then
    return key
  throw (IO.userError s!"invalid session name (use {nameRule})")

/-- `s` with the case of each ASCII letter swapped. -/
private def swapCase (s : String) : String :=
  s.map fun c => if c.isLower then c.toUpper else if c.isUpper then c.toLower else c

/-- On a case-insensitive filesystem, a different spelling must not open an
existing session. Check again after creating/locking or connecting to a path. A directory
that tells case apart has no entry under the swapped spelling, because linger writes only
lower-case suffixes, so there the existing entry is the exact spelling and two lookups
settle it; only a directory that finds the swapped spelling is listed. -/
def checkSpelling (path : String) : IO Unit := do
  let p := System.FilePath.mk path
  if ← p.pathExists then
    let dir := p.parent.getD "."
    let some file := p.fileName | return
    if ← (dir / swapCase file).pathExists then
      let entries ← dir.readDir
      unless entries.any (fun entry => entry.fileName == file) do
        throw (IO.userError "session name differs from an existing filename's spelling")

/-- A session ID as a directory listing spells it, which is the spelling on disk, so its
paths need no `checkSpelling`. Only the listings below make one. -/
structure Listed where private mk ::
  /-- The ID, spelled as on disk. -/
  name : String

/-- `dir/<name><suffix>`. A name a listing read is taken as spelled, in the directory the listing
made sure of (`listNames`), so its paths cost no system call; any other must pass `checkName`,
and then `checkSpelling` after `ensureDir` creates `dir`. -/
private def pathIn (dir name suffix : String) (listed : Bool) : IO String := do
  if listed then
    return s!"{dir}/{name}{suffix}"
  let name ← checkName name
  ensureDir dir
  let path := s!"{dir}/{name}{suffix}"
  checkSpelling path
  return path

/-- `dir/<name><suffix>` once `checkName` accepts `name`, after creating `dir` with
`ensureDir` and rejecting an existing entry spelled differently (`checkSpelling`). -/
private def namedPath (dir name suffix : String) : IO String := pathIn dir name suffix false

/-- The socket of the session `name` that takes connections when `stream`, and the datagram one
otherwise, as `Session.listens` lists them in `socketDir` (`Session.listenPath`), so that the
daemon listens on what it lists and nothing else. A name a listing read is taken as spelled, as
`pathIn` takes one; any other must pass `checkName`, and then `checkSpelling` after `ensureDir`
creates the directory. -/
private def socketIn (name : String) (stream listed : Bool) : IO String := do
  let dir ← socketDir
  if listed then
    return Linger.Session.listenPath dir name stream
  let name ← checkName name
  ensureDir dir
  let path := Linger.Session.listenPath dir name stream
  checkSpelling path
  return path

/-- The session's socket, `<name>.sock` in `socketDir`. -/
def socketPath (name : String) : IO String := socketIn name true false

/-- The socket the session's daemon reads its program's `sd_notify` notifications from,
`<name>.notify` in `socketDir`, which its program's `NOTIFY_SOCKET` names. -/
def notifyPath (name : String) : IO String := socketIn name false false

/-- The notification socket of a session a listing named. -/
def Listed.notifyPath (n : Listed) : IO String := socketIn n.name false true

/-- The session's checkpoint, `<name>.ckpt` in `stateDir`. -/
def ckptPath (name : String) : IO String := do
  namedPath (← stateDir) name ".ckpt"

/-- The name's end record (`Linger.Session.Record`), `<name>.end` in `stateDir`. -/
def recordPath (name : String) : IO String := do
  namedPath (← stateDir) name ".end"

/-- The name's final screen, `<name>.final` in `stateDir`: what the screen showed when the name's
last session's program ended by itself, beside the end record that says how. -/
def finalPath (name : String) : IO String := do
  namedPath (← stateDir) name ".final"

/-- Name-ownership lock (see `Os.Shell.flock`). Lives beside the socket: same directory
lifetime, same 0700 permissions. Its holder deletes it, holding it, once no record names the
name (`Locks.release`); `Os.Shell.flock` checks that the path still names the file it locked. -/
def lockPath (name : String) : IO String := do
  namedPath (← socketDir) name ".lock"

/-- Persistent checkpoint ownership, independent of the runtime directory. Its holder deletes it,
holding it, once no record names the name, as `lockPath`'s. -/
private def stateLockPath (name : String) : IO String := do
  namedPath ((← stateDir) ++ "/.locks") name ".lock"

/-- The daemon's output log, `logs/<name>.log` in `stateDir`. -/
def logPath (name : String) : IO String := do
  namedPath ((← stateDir) ++ "/logs") name ".log"

/-- Where the daemon a `start` began tells it what it did, `logs/<name>.start-<nonce>` in
`stateDir`: a name each `start` makes its own with `nonce`. -/
def startReportPath (name nonce : String) : IO String := do
  namedPath ((← stateDir) ++ "/logs") name s!".start-{nonce}"

/-- Where a daemon that upgrades leaves its handoff for the image that replaces it,
`logs/<name>.handoff` in `stateDir`; the new image reads it and removes it. -/
def handoffPath (name : String) : IO String := do
  namedPath ((← stateDir) ++ "/logs") name ".handoff"

/-- The socket of a session a listing named. -/
def Listed.socketPath (n : Listed) : IO String := socketIn n.name true true

/-- The end record of a session a listing named. -/
def Listed.recordPath (n : Listed) : IO String := do
  pathIn (← stateDir) n.name ".end" true

/-- The lock at `path`: its descriptor, or `none` when another process holds it. A held lock
is tried again while `retry`, asked only after a failed attempt, holds. Recheck spelling after
the atomic acquisition unless a listing read the name, letting the lock go when that fails. -/
private def acquire (path : String) (retry : IO Bool) (listed : Bool) : IO (Option UInt32) := do
  let mut fd ← Os.Shell.flock Linger.Os.Env.fileMode path
  while fd < 0 do
    unless ← retry do
      break
    fd ← Os.Shell.flock Linger.Os.Env.fileMode path
  if fd < 0 then
    return none
  let held := fd.toUInt64.toUInt32
  unless listed do
    try
      checkSpelling path
    catch err =>
      Os.Shell.close held
      throw err
  return some held

/-- Failed acquisition does not run the action. Always release after the action, including
startup/read exceptions. -/
private def withLockRetrying {α : Type} (path : String) (retry : IO Bool) (action : IO α)
    (listed : Bool := false) : IO α := do
  let some fd ←
    acquire path retry
        listed | throw (IO.userError s!"session is owned by another process ({path})")
  try
    action
  finally
    Os.Shell.close fd

/-- Whether an entry of the names directory, `names/` in `stateDir`, leads to `id`: a file there
that holds it, as `Linger.Session.Shell.Names` writes each entry. A file that cannot be read
leads nowhere. -/
private def entryLeadsTo (id : String) : IO Bool := do
  let dir := (← stateDir) ++ "/names"
  if !(← System.FilePath.isDir dir) then
    return false
  for entry in ← System.FilePath.readDir dir do
    if !entry.fileName.startsWith "." then
      if let .ok text← (IO.FS.readFile entry.path).toBaseIO then
        if text.trimAscii.toString == id then
          return true
  return false

/-- Whether the lock files of an ID go as a process that holds them lets them go: whether no
socket, checkpoint or end record has it, at the paths `socket`, `checkpoint` and `ending`, and no
names entry leads to it, as `Locks.release` decides of the ID's lock file. -/
private def lockFilesGo (name socket notify checkpoint ending : String) : IO Bool := do
  let only := fun (present : Bool) => if present then [name] else []
  let records : Linger.Session.Records :=
    { sockets := only (← System.FilePath.pathExists socket),
      notifies := only (← System.FilePath.pathExists notify),
      checkpoints := only (← System.FilePath.pathExists checkpoint),
      endings := only (← System.FilePath.pathExists ending), entries := only (← entryLeadsTo name),
      locks := [name] }
  return !(Linger.Session.names.release records name).locks.contains name

/-- Act as the session's owner: take the socket lock at `socket`, then the checkpoint lock at
the path `checkpoint` gives, and run `action` only when `Claim.enters` says a process holding
them may, which `Claim.Reachable` models, with the descriptors that hold them. Both locks are let
go after the action, in reverse order, whatever it does; the checkpoint lock is tried only once
the socket lock is taken. Holding each, a process first deletes its file when `release` says no
record names the name (`Os.Shell.unlinkHeld`), so every lock file names a session or an ending
(`locks_named`). -/
private def withOwnership {α : Type} (socket : String) (checkpoint : IO String) (retry : IO Bool)
    (listed : Bool) (release : IO Bool) (action : List UInt32 → IO α) : IO α := do
  let held ← acquire socket retry listed
  try
    let (state, refused) ←
      match held with
      | none =>
        pure (none, socket)
      | some _ =>
        do
          let path ← checkpoint
          pure (← acquire path retry listed, path)
    try
      unless Linger.Session.names.enters held.isSome state.isSome do
        throw (IO.userError s!"session is owned by another process ({refused})")
      action (held.toList ++ state.toList)
    finally
      if let some fd := state then
        try
          if ← release then
            Os.Shell.unlinkHeld fd refused
        finally
          Os.Shell.close fd
  finally
    if let some fd := held then
      try
        if ← release then
          Os.Shell.unlinkHeld fd socket
      finally
        Os.Shell.close fd

/-- One attempt: a held lock fails at once. Only a starting daemon (`withSessionLockHeld`) and an
offline read whose answer rests on the name (`withSessionLockBy`, `Listed.withLockBy`) retry. -/
def withLock {α : Type} (path : String) (action : IO α) : IO α :=
  withLockRetrying path (pure false) action

/-- Whether the lock files of `name` go as their holder lets them go (`lockFilesGo`). -/
private def release (name : String) : IO Bool := do
  lockFilesGo name (← socketPath name) (← notifyPath name) (← ckptPath name) (← recordPath name)

/-- All daemon lifetimes and offline reads take both locks in the same order.
Either shared socket storage or shared checkpoint storage excludes another owner.
`retry` applies to both acquisitions. -/
def withSessionLockRetrying {α : Type} (name : String) (retry : IO Bool) (action : IO α) : IO α :=
  do
  withOwnership (← lockPath name) (stateLockPath name) retry false (release name) fun _ => action

/-- `withSessionLockRetrying`, giving the action the descriptors that hold the two locks, as a
daemon that upgrades keeps them open for the image that replaces it. -/
def withSessionLockHeld {α : Type} (name : String) (retry : IO Bool) (action : List UInt32 → IO α) :
    IO α := do
  withOwnership (← lockPath name) (stateLockPath name) retry false (release name) action

/-- Both locks, one attempt each: an offline look that its caller repeats, or one whose failure
leaves the name as it is. -/
def withSessionLock {α : Type} (name : String) (action : IO α) : IO α :=
  withSessionLockRetrying name (pure false) action

/-- Whether to try a lock of a session another process holds again: not once `deadline`, on the
monotonic clock, has passed, nor once a daemon answers on the session's socket at `sockPath`,
since a daemon holds its name for its lifetime; otherwise after 10 ms. Any other holder, an
offline reader, holds the name only while it reads, which a loaded host slows and never
changes. -/
private def heldRetry (sockPath : String) (deadline : Nat) : IO Bool := do
  if (← Os.Shell.monotonicMs) ≥ deadline then
    return false
  let live ← Os.Shell.unixConnect sockPath
  if live ≥ 0 then
    Os.Shell.close live.toUInt64.toUInt32
    return false
  Os.Shell.nap deadline 10

/-- Both locks, each tried again while another process holds it, until `deadline`, on the
monotonic clock, unless a daemon answers for the name (`heldRetry`): every offline read whose
answer rests on the name's files, which waits for another reader as long as its caller is
patient. -/
def withSessionLockBy {α : Type} (name : String) (deadline : Nat) (action : IO α) : IO α := do
  withSessionLockRetrying name (heldRetry (← socketPath name) deadline) action

/-- The name lock of a session a listing named, without retrying. -/
def Listed.withLock {α : Type} (n : Listed) (action : IO α) : IO α := do
  withLockRetrying (← pathIn (← socketDir) n.name ".lock" true) (pure false) action (listed := true)

/-- `Listed.withLock`, tried again while another process holds the lock, until `deadline`, on the
monotonic clock, unless a daemon answers for the name (`heldRetry`): a listing's look at a socket
no daemon answers on, which waits for an offline reader as long as the listing waits. -/
def Listed.withLockBy {α : Type} (n : Listed) (deadline : Nat) (action : IO α) : IO α := do
  let path ← pathIn (← socketDir) n.name ".lock" true
  withLockRetrying path (heldRetry (← n.socketPath) deadline) action (listed := true)

/-- Both locks of a session a listing named, each tried again while `retry` says so. A listing
makes sure of the directories it reads, not of the persistent lock directory, so this does. -/
private def Listed.withSessionLockRetrying {α : Type} (n : Listed) (retry : IO Bool)
    (action : IO α) : IO α := do
  withOwnership (← pathIn (← socketDir) n.name ".lock" true)
      (do
        let locks := (← stateDir) ++ "/.locks"
        ensureDir locks
        pathIn locks n.name ".lock" true)
      retry true
      (do
        lockFilesGo n.name (← n.socketPath) (← n.notifyPath)
            (← pathIn (← stateDir) n.name ".ckpt" true) (← pathIn (← stateDir) n.name ".end" true))
      fun _ => action

/-- `withSessionLock` for a session a listing named. -/
def Listed.withSessionLock {α : Type} (n : Listed) (action : IO α) : IO α :=
  n.withSessionLockRetrying (pure false) action

/-- `withSessionLockBy` for a session a listing named. -/
def Listed.withSessionLockBy {α : Type} (n : Listed) (deadline : Nat) (action : IO α) : IO α := do
  n.withSessionLockRetrying (heldRetry (← n.socketPath) deadline) action

/-- Valid session IDs among `dir`'s entries ending in `suffix`, as the directory spells them. -/
private def listNames (dir suffix : String) : IO (List Listed) := do
  ensureDir dir
  return (← System.FilePath.readDir dir).toList.filterMap fun e =>
      ((e.fileName.dropSuffix? suffix).map (·.toString)).bind fun key =>
        if Linger.Session.Names.validKey key then some ⟨key⟩ else none

/-- Session IDs present as sockets, live or stale. -/
def listSocketNames : IO (List Listed) := do
  listNames (← socketDir) Linger.Session.socketSuffix

/-- Checkpoint IDs (resumable sessions after a reboot). -/
def listCkptNames : IO (List Listed) := do
  listNames (← stateDir) ".ckpt"

/-- The names of end records, each the last session to hold its name, or a saved tmux pane a
kill hid. -/
def listRecordNames : IO (List Listed) := do
  listNames (← stateDir) ".end"

/-- The names of lock files, in the runtime directory and in the state directory's `.locks`, once
each; a directory that is not there holds none, and is not made. -/
def listLockNames : IO (List Listed) := do
  let inDir := fun (dir : String) => do
    if ← System.FilePath.isDir dir then
      listNames dir ".lock"
    else
      pure []
  let runtime ← inDir (← socketDir)
  let state ← inDir ((← stateDir) ++ "/.locks")
  return runtime ++ state.filter fun n => !runtime.any (·.name == n.name)

end Linger.Session.Shell.Paths
