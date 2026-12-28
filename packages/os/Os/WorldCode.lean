module

import all Os.WorldSpec
public import Os.CoreSpec
import Os.CoreCode.Wait
import Os.CoreCode.Write
import Os.CoreCode.Lock
import Os.CoreCode.Listen
public import Os.CoreCode.Tool
public import Os.CoreCode.Lack
public import Std.Async.Signal
import Std.Async.System

public section

/-! # Os.Shell — the POSIX surface callers use

Every binding of `Os.WorldSpec`, in namespace `Os.Boundary`, is private, and each is wrapped here
under its own name, so this module is the program's only route to `packages/os/c/shim.c`. The
wrappers check what the C side cannot represent and state the binding's contract. A few operations
are thin wrappers over Lean core's own primitives rather than our shim — `getpid`, `chmod`,
`monotonicMs`, `realtimeS`, `stdinIsTty`, `gethostname`, `linkNew`, `getuid`, `lockHeld` and the
looks that read `ENOENT` alone as nothing there, `readFound` and `lookFound` — so the shim is
smaller for them. A listing is the shim's (`listFound`): Lean's own reads no errno once readdir(3)
returns NULL, so a listing that failed partway reads as the names it read before. The environment
is the shim's (`environ`): Lean's own listing changes
an entry that is not UTF-8. A process's words and directory are read from Linux's `/proc` in Lean
(`cmdlineOf`, and `dirOf` through `readLink`); on a host without it, the
command line asks a tool for a process's directory (`Tool.run`, `getcwdOf`), and a daemon, which
runs no tool, tells neither (`Os.Lack`). Another process's state, user ids and descriptors are
read from Linux's `/proc` in Lean too (`procStat`, `threadStates`, `userIds`, `descriptors`,
`masters`, `listenersAt`), and a pidfd refers to that process alone (`pidfdOpen`), as a descriptor
it holds does once taken (`Pidfd.takeFd`). A detached start runs `/bin/sh` through Lean's spawn
(`spawnDetached`), and a fresh daemon closes what it was left open reading `/proc`
(`closeInherited`). A terminal's raw mode is `/bin/stty`'s, which runs once the process is in the
terminal's foreground (`termRaw`), and its handback tcsetattr(3)'s, which starts no process and no
thread (`termRestore`). A thread linger starts it starts once it found that one can start
(`dedicated`), since Lean's runtime ends the process when one cannot.

Strings passed to the shim are checked for NUL before conversion to C strings.
Rejecting an unrepresentable value prevents a path or argument from silently
becoming its prefix. Empty strings retain each operation's documented meaning.
-/

namespace Os.Shell

/-- Reading will not block; on a listening socket, a connection is waiting. These poll(2)
bits are fixed here, and `packages/os/c/shim.c` `_Static_assert`s them against each platform's ABI. -/
def POLLIN : UInt32 := 0x001

/-- Writing will not block. -/
def POLLOUT : UInt32 := 0x004

/-- An error condition; reported even when not requested. -/
def POLLERR : UInt32 := 0x008

/-- The peer hung up; reported even when not requested. -/
def POLLHUP : UInt32 := 0x010

/-- The descriptor is not open; reported even when not requested. -/
def POLLNVAL : UInt32 := 0x020

private def checkCString (what : String) (value : String) : IO Unit := do
  if value.contains '\x00' then
    throw (IO.userError s!"{what}: NUL cannot be represented in a POSIX string")

private def checkCommand (what prog : String) (args : Array String) : IO Unit := do
  checkCString s!"{what} program" prog
  for arg in args do
    checkCString s!"{what} argument" arg

private def checkWinsize (cols rows : UInt32) : IO Unit := do
  if cols > 0xFFFF || rows > 0xFFFF then
    throw (IO.userError "winsize: columns and rows must fit unsigned 16-bit fields")

/-- Daemon-side: survive controlling-terminal death. -/
def ignoreSighup : IO Unit := Boundary.ignoreSighup

/-- prctl(2)'s PR_SET_THP_DISABLE on Linux: from then on this process takes no transparent huge
page, nor does a process it starts that keeps the opt-out, as fork and exec do. Elsewhere it does
nothing, and a refusal is ignored. -/
def disableThp : IO Unit := discard Boundary.disableThp

/-- From now on neither this process nor one it starts dumps a core: the soft limit of a core,
setrlimit(2)'s RLIMIT_CORE, is 0, and the hard one stays, so that one that crashes is gone at once
however much memory it holds, and the system still tells that it crashed. -/
def noCore : IO Unit := Boundary.noCore

/-- close(2); a close error is not actionable and is ignored. -/
def close (fd : UInt32) : IO Unit := Boundary.close fd

/-- Make reads and writes on `fd` return instead of blocking; throws if `fcntl` fails. -/
def setNonblock (fd : UInt32) : IO Unit := Boundary.setNonblock fd

/-- The terminal open on `fd`, opened again by its name (ttyname_r(3)) for an open file description
of this process's own: nonblocking, close-on-exec, and never this process's controlling terminal. A
read or a write through it returns instead of waiting (`read`, `write`), whatever another process
that holds the terminal does, and the description `fd` holds, which the process that started this
one shares, keeps its flags. None where there is none to have: `fd` holds no terminal, or the master
of a pseudoterminal, whose name is the multiplexer's and opens another, or its name leads to none
this user may open, as after su(1), or to another terminal, as in another mount namespace. -/
def ttyOpenAgain (fd : UInt32) : IO (Option UInt32) := do
  let again ← Boundary.ttyOpenAgain fd
  return if again < 0 then none else some again.toUInt64.toUInt32

/-- One read of at most 64 KiB. `none` = EOF (including pty EIO after the child
dies); `some #[]` = would block; EINTR is retried in C; other errors throw. `max = 0`
is refused: `read(fd, buf, 0)` returns 0 without testing for end of file, and `none`
here publicly means EOF. -/
def read (fd : UInt32) (max : USize) : IO (Option ByteArray) := do
  if max == 0 then
    throw (IO.userError "read: max must be positive (0 cannot distinguish EOF)")
  Boundary.read fd max

/-- No descriptor: poll(2) skips a negative one, so that a slot of a poll that watches nothing holds
this. -/
def closedFd : UInt32 := 0xFFFFFFFF

/-- poll(2). `fds` and `events` are parallel arrays; returns `revents`
per fd (all zero on timeout or EINTR). `timeoutMs < 0` waits forever.
Fails if the arrays differ in length, exceed 4096 fds or poll(2) itself fails — the
daemon polls its listener, its pty and at most `maxClients` clients, well under it. -/
def poll (fds events : Array UInt32) (timeoutMs : Int32) : IO (Array UInt32) :=
  Boundary.poll fds events timeoutMs

/-- One write attempt from `off`, and what it did, one value for each outcome
(`Os.Write.Result`): the bytes it wrote, none when `off` is at or past the end; nothing because
the descriptor is nonblocking and full, which the shim reports as `-EAGAIN`; or nothing because
the reader is gone, EPIPE, ECONNRESET, or EIO from a terminal whose other side has closed, which
the shim reports as `-1`. A daemon meets the last two as normal events. EINTR is retried; other
errors throw. -/
def write (fd : UInt32) (bytes : ByteArray) (off : USize) : IO Os.Write.Result := do
  let n ← Boundary.write fd bytes off
  if n ≥ 0 then
    return .wrote n.toNatClampNeg
  if n == -1 then
    return .gone
  return .full

/-- One write attempt of at most `max` bytes from `off`, and what it did, as `write` tells it. On a
nonblocking descriptor it never waits. On one that blocks it waits wherever the descriptor has no
room for all of the piece, which a look before it (`poll`) rules out only where nothing else takes
that room between the look and the write and the piece is no more than the least room a look tells
of. -/
def writePiece (fd : UInt32) (bytes : ByteArray) (off max : Nat) : IO Os.Write.Result :=
  write fd (bytes.extract off (off + max)) 0

/-- Write all of `bytes`, attempt after attempt, each from where the last one stopped, as
`Os.Write.next` decides after each: a descriptor that is full, as one another program left
nonblocking is, is waited on until it can take more, with no deadline, as a blocking write waits
for its reader; a reader that is gone throws, saying the peer is gone; and `write`'s own errors
throw. -/
def writeAll (fd : UInt32) (bytes : ByteArray) : IO Unit := do
  let mut off : Nat := 0
  repeat
    match Os.Write.next bytes.size off (← write fd bytes (USize.ofNat off)) with
    | .write to =>
      off := to
    | .await =>
      let _ ← poll #[fd] #[POLLOUT] (-1)
    | .done =>
      return
    | .gone =>
      throw (IO.userError s!"write_all: peer gone (fd {fd})")

/-- Why a program could not start, in a new terminal (`Os.Shell.trySpawnPty`) or on pipes
(`Os.Shell.trySpawnPiped`), with the operating system's words. -/
inductive SpawnFailure where
  /-- Its directory could not be entered. -/
  | directory (why : String)
  /-- No program of its name was found. -/
  | notFound (why : String)
  /-- Its program was found and could not be run. -/
  | notRunnable (why : String)
  /-- Its program was found and given more words and environment than an exec takes, which the
  operating system reports as `E2BIG` (`Os.Exec.Within`). -/
  | tooBig (why : String)
  deriving Repr, DecidableEq

/-- The operating system's words for why the program could not start. -/
def SpawnFailure.why : SpawnFailure → String
  | .directory why | .notFound why | .notRunnable why | .tooBig why => why

/-- What failed, in the operating system's words: entering the directory, or running the
program. -/
private def failureWords : SpawnFailure → String
  | .directory why => s!"spawn_pty: chdir: {why}"
  | .notFound why | .notRunnable why | .tooBig why => s!"spawn_pty: execve: {why}"

/-- What a spawned program starts without, of the state this process would pass on to it: a
handler it installed ends at exec by itself, but an ignored signal, the signal mask, each
descriptor not marked close-on-exec and an opt-out of transparent huge pages survive exec, and with
them whatever the command that started this process left there. -/
structure SpawnReset where
  /-- Every signal back at its default action. -/
  dispositions : Bool := true
  /-- No signal blocked. -/
  mask : Bool := true
  /-- No descriptor open from 3 up. -/
  descriptors : Bool := true
  /-- The opt-out of transparent huge pages cleared. -/
  hugePages : Bool := true
  deriving Repr, DecidableEq

/-- posix_openpt + execve. A bare program is searched in the child's PATH;
slash-qualified programs run directly. Executable text without a shebang runs
through `/bin/sh`, preserving execvp's fallback.
The child's environment is this process's, unchanged, or with `env`, exactly its entries, in order
and byte for byte, each holding no NUL, as an exec takes them; a program then lists them as they
were given (`Os.Env.Lists`). `cwd = ""` inherits; a cwd the child cannot enter fails the start,
whatever `$HOME` is: a resume chooses its directory before (`Linger.Os.Env.resumeDir`). Dimensions
must fit 16 bits.

Returns `(pid, master)`: the child, with its terminal on descriptors 0, 1 and 2, SIGPIPE and
SIGHUP at their defaults and, as `reset` asks, every signal at its default action, none blocked,
no other descriptor open and its opt-out of transparent huge pages cleared, and the pty master,
close-on-exec and blocking. The C side closes
the descriptors with `close_range` where Linux has it, and else one by one below the soft limit
on open files. A program that cannot start is a `SpawnFailure`, one given more words and
environment than an exec takes among them (`SpawnFailure.tooBig`, `Os.Exec.Within`); the other
setup failures in the child throw. The C side reports both over a close-on-exec pipe, so no pid is
returned for a program that never ran. -/
def trySpawnPty (cols rows : UInt32) (cwd prog : String) (args : Array String) (reset : SpawnReset)
    (env : Option (Array ByteArray) := none) : IO (Except SpawnFailure (UInt32 × UInt32)) := do
  checkWinsize cols rows
  checkCString "spawnPty cwd" cwd
  checkCommand "spawnPty" prog args
  if let some entries := env then
    for entry in entries do
      if entry.data.contains 0 then
        throw (IO.userError "spawnPty: an environment entry holds a NUL")
  let spawned ←
    Boundary.spawnPty cols rows cwd prog args env.isSome (env.getD #[]) reset.dispositions
        reset.mask reset.descriptors reset.hugePages
  match spawned with
  | .ok packed =>
    return .ok ((packed >>> 32).toUInt32, packed.toUInt32)
  | .error (1, why) =>
    return .error (.directory why)
  | .error (2, why) =>
    return .error (.notFound why)
  | .error (4, why) =>
    return .error (.tooBig why)
  | .error (_, why) =>
    return .error (.notRunnable why)

/-- `trySpawnPty`, throwing when the program cannot start; `reset` asks for all four resets
unless the caller says otherwise, and the program inherits this process's environment unless
`env` gives its own. -/
def spawnPty (cols rows : UInt32) (cwd prog : String) (args : Array String)
    (reset : SpawnReset := {}) (env : Option (Array ByteArray) := none) : IO (UInt32 × UInt32) := do
  match ← trySpawnPty cols rows cwd prog args reset env with
  | .ok started =>
    return started
  | .error failure =>
    throw (IO.userError (failureWords failure))

/-- A program `trySpawnPiped` started: its pid and this process's ends of the pipes that are its
standard input, output and error, each close-on-exec, so that no other program this process
starts inherits one, and blocking. -/
structure Piped where
  /-- The program's process id, which leads a session and process group of its own when it was
  started isolated. -/
  pid : UInt32
  /-- The write end of the program's standard input. -/
  input : UInt32
  /-- The read end of its standard output. -/
  output : UInt32
  /-- The read end of its standard error. -/
  errors : UInt32
  deriving Repr, DecidableEq

/-- fork + execve, the program's standard input, output and error each a pipe whose other end this
process keeps (`Piped`). A bare program is searched in PATH and a slash-qualified one runs
directly, and executable text without a shebang runs through `/bin/sh`, as for `trySpawnPty`. The
program runs with this process's environment and directory, unchanged, and starts with every
signal at its default action, none blocked, no descriptor open but 0, 1 and 2 and its opt-out of
transparent huge pages cleared, whatever this process holds, as SIGPIPE, which Lean's runtime
ignores in it. With `isolated` it leads a new session and process group, with no terminal;
otherwise it shares this process's group and terminal, as a program a shell runs in the foreground
does.

A program that cannot start is a `SpawnFailure`, `notFound`, `notRunnable` or `tooBig` as for
`trySpawnPty`, which the C side reports over a close-on-exec pipe after reaping the child, so no
pid is returned for a program that never ran; the other setup failures throw. Between fork and
exec the child makes only async-signal-safe calls. -/
def trySpawnPiped (prog : String) (args : Array String) (isolated : Bool) :
    IO (Except SpawnFailure Piped) := do
  checkCommand "spawnPiped" prog args
  match ← Boundary.spawnPiped prog args isolated true with
  | .ok (first, second) =>
    return .ok
        { pid := (first >>> 32).toUInt32, input := first.toUInt32,
          output := (second >>> 32).toUInt32, errors := second.toUInt32 }
  | .error (2, why) =>
    return .error (.notFound why)
  | .error (4, why) =>
    return .error (.tooBig why)
  | .error (_, why) =>
    return .error (.notRunnable why)

/-- Open the other end of the pty whose master is open on `master`, by its name (ptsname(3)):
close-on-exec, and never this process's controlling terminal. While it is open the terminal has not
closed, so that once no program holds it a read of `master` finds nothing, and never the end, until
one opens it again. Throws when `master` is no pty's master or its other end does not open. -/
def ptyPeer (master : UInt32) : IO UInt32 := Boundary.ptyPeer master

/-- (cols, rows) of the tty behind `fd`. Throws when TIOCGWINSZ fails, for example on a
descriptor that is not a terminal. -/
def winsizeGet (fd : UInt32) : IO (UInt32 × UInt32) := do
  let packed ← Boundary.winsizeGet fd
  return ((packed >>> 32).toUInt32, packed.toUInt32)

/-- Set (cols, rows); on a pty master the kernel then signals SIGWINCH to the foreground
process group, if the size changed. Dimensions that would wrap the kernel's unsigned
16-bit fields throw before the call; zero remains representable and means unspecified to
POSIX. A failed TIOCSWINSZ throws. -/
def winsizeSet (fd cols rows : UInt32) : IO Unit := do
  checkWinsize cols rows
  Boundary.winsizeSet fd cols rows

/-- Bind + listen on a unix socket path; returns the listening fd, close-on-exec and
blocking. Throws on an empty or over-long path, or when socket, bind or listen fails.
Caller unlinks stale paths first (`connect` distinguishes stale from live). The kernel's
pending-connection backlog is separate from the daemon's admitted-client bound. -/
def unixListen (path : String) : IO UInt32 := do
  checkCString "unixListen path" path
  Boundary.unixListen path

/-- Run `setup` holding the listening socket `fd`, which the caller then serves: when `setup`
throws, close `fd` and throw what `setup` threw, so that no failure between taking a listener and
serving it leaves a socket whose connections no one accepts. What `setup` returns, the caller
holds `fd` with, and closes `fd` once it serves no more; the socket's path, if it has one, is the
caller's to remove. -/
def holdThen {α : Type} (fd : UInt32) (setup : IO α) : IO α := do
  try
    setup
  catch err =>
    close fd
    throw err

/-- Listen at `path` (`unixListen`) and run `setup` of the listener, holding it (`holdThen`): the
listener and what `setup` returned, or, when `setup` throws, the listener closed and what `setup`
threw. -/
def listenThen {α : Type} (path : String) (setup : UInt32 → IO α) : IO (UInt32 × α) := do
  let fd ← unixListen path
  return (fd, ← holdThen fd (setup fd))

/-- A datagram socket bound at `path`, close-on-exec and nonblocking, which `read` reads one
datagram at a time: `some` an empty array when none waits, and `none` for an empty one. Throws on
an empty or over-long path, or when socket or bind fails; the caller unlinks a stale path first. -/
def dgramBind (path : String) : IO UInt32 := do
  checkCString "dgramBind path" path
  Boundary.dgramBind path

/-- Send `bytes` as one datagram to the socket bound at `path`: whether it was sent whole, which it
is not when no socket is bound there or its queue has no room. -/
def dgramSend (path : String) (bytes : ByteArray) : IO Bool := do
  checkCString "dgramSend path" path
  return (← Boundary.dgramSend path bytes) == bytes.size.toInt64

/-- Connect to the Unix stream socket at `path`, close-on-exec: the connected descriptor, or why
none connected, one value for each outcome (`Os.Connect.Failure`): `busy` when a process listens
there and its queue of connections is full, which a nonblocking connect reports at once on Linux,
`refused` when none listens there, which XNU also says of a full queue, `missing` when nothing is
at the path and `failed` for anything else, an empty or over-long path's included. With
`nonblocking`, a full queue fails at once and a connected descriptor stays nonblocking, its caller
owning its reply deadline; without it, a connect to a full queue waits for as long as the queue
stays full, on Linux. Failing to create or configure the socket throws, and so does a path that
holds a NUL, before it reaches the OS. -/
def unixConnect (path : String) (nonblocking : Bool := false) :
    IO (Except Os.Connect.Failure UInt32) := do
  checkCString "unixConnect path" path
  return match ← Boundary.unixConnect path nonblocking with
    | .ok fd => .ok fd
    | .error 0 => .error .busy
    | .error 1 => .error .refused
    | .error 2 => .error .missing
    | .error _ => .error .failed

/-- A connected pair of Unix stream sockets, both close-on-exec and blocking: what one end writes
the other reads, either way, and each end reads its end of input once the other is closed. Throws
when socketpair or fcntl fails. -/
def socketPair : IO (UInt32 × UInt32) := do
  let packed ← Boundary.socketPair
  return (packed.toUInt32, (packed >>> 32).toUInt32)

/-- Write no more on the connected socket `fd` (shutdown(2) with SHUT_WR): the other end reads its end
of input once it has read what was written, and `fd` still reads what that end writes. Throws when
the call fails, as macOS says once the other end has closed (ENOTCONN, untested there). -/
def shutWrite (fd : UInt32) : IO Unit := Boundary.shutWrite fd

/-- Accept on a nonblocking listen fd. `≥ 0` is the accepted fd; `-1` = nothing to
accept, including a connection aborted before it was taken. Other failures, such as
descriptor exhaustion, throw. The accepted fd is close-on-exec and blocking on every
platform; callers that poll it set nonblocking. -/
def accept (fd : UInt32) : IO Int64 := Boundary.accept fd

/-- The process at the other end of the Unix stream connection `fd` and its effective user, as the
kernel recorded them when that end listened or connected (`SO_PEERCRED` on Linux, `LOCAL_PEERPID`
and `getpeereid` on macOS, untested there): for a connection to a listener, the process that
called listen(2) and its user then. `none` when the kernel cannot tell, as for a descriptor that is
no such connection. -/
def peerCred (fd : UInt32) : IO (Option (UInt32 × UInt32)) := do
  match ← (Boundary.peerCred fd).toBaseIO with
  | .ok (pid, uid) =>
    return if 0 < pid && pid ≤ 0x7FFFFFFF then some (pid, uid) else none
  | .error _ =>
    return none

/-- The process at the other end of the Unix stream connection `fd`, as `peerCred` reads it: for a
connection to a listener, the process that listens. `none` when the kernel cannot tell. -/
def peerPid (fd : UInt32) : IO (Option UInt32) := do
  return (← peerCred fd).map (·.1)

/-- Whether `path` names the file the descriptor `fd` holds open, as `fstat` and `stat` report
their device and inode numbers (the world claim `Os.Lock.Tells`); `false` when the path names
another file or none. Other failures throw. -/
def namesHeld (fd : UInt32) (path : String) : IO Bool := do
  checkCString "namesHeld path" path
  Boundary.namesHeld fd path

/-- The exclusive non-blocking lock of the lock file at `path`, created with the mode `mode` if
missing and given exactly that mode, as `writeFile` gives one: `≥ 0` is the held fd
(close-on-exec) of the file the path names, `-1` means another process holds it, and other open,
mode or lock failures throw. Chosen over an `O_EXCL`/`mkdir` lock because the kernel
releases it when the holder dies — no staleness timeout to invent, nothing left behind by a
SIGKILL or a power cut. The kernel locks a file, not a path, and a holder may delete the lock
file (`unlinkHeld`), so once it holds a file's lock this checks that the path still names that
file (`namesHeld`), and locks the path's file again when not, as `Os.Lock.next` decides, at most
`Os.Lock.attempts` times in all:
while a process holds the lock of the file the path names, no other process deletes or replaces
it, since only a holder deletes it, so no two processes hold the lock of the file a path names.
Keep the fd open for the lifetime of the lock. -/
def flock (mode : UInt32) (path : String) : IO Int64 := do
  checkCString "flock path" path
  for attempt in [0:Os.Lock.attempts] do
    let fd ← Boundary.flock path mode
    if fd < 0 then
      return fd
    let held := fd.toUInt64.toUInt32
    let named ←
      try
        namesHeld held path
      catch error =>
        Boundary.close held
        throw error
    match Os.Lock.next attempt named with
    | .hold =>
      return fd
    | .again =>
      Boundary.close held
    | .busy =>
      Boundary.close held
      return -1
  return -1

/-- Delete the lock file at `path` while holding its lock as `fd`, which `flock` gave for that
path: only a holder deletes a lock file, so a process that locked the file meanwhile finds the
path no longer names it and locks the path's file again (`flock`). A path that no longer names
the held file is left as it is. The caller then closes `fd`, which lets the lock go. -/
def unlinkHeld (fd : UInt32) (path : String) : IO Unit := do
  if ← namesHeld fd path then
    IO.FS.removeFile path

/-- Whether a process holds the lock `flock` takes of the file at `path`: a shared attempt of its
own, through Lean's runtime, on a descriptor it opens to read (`IO.FS.Handle.tryLock`, flock(2)
with `LOCK_SH | LOCK_NB` on a close-on-exec descriptor), which never waits, fails while one does.
The attempt's shared lock goes at once, as the descriptor closes, so it keeps `flock` from taking
the lock only that long, and no two probes keep each other out; a path that names nothing holds no
lock, and the probe creates nothing. Other failures throw. -/
def lockHeld (path : String) : IO Bool := do
  checkCString "lockHeld path" path
  let handle ←
    try
      IO.FS.Handle.mk path .read
    catch
    | .noFileOrDirectory .. =>
      return false
    | error =>
      throw error
  let shared ← handle.tryLock (exclusive := false)
  if shared then
    handle.unlock
  return !shared

/-- Make the name `dst` name the file `src` names, as link(2) does, through Lean's runtime
(`IO.FS.hardLink`), only while `dst` names nothing: `true` once it does, `false` when `dst` names
something, which stays as it is, as link(2) refuses with `EEXIST` (`Os.Place.NoReplace`). Any other
failure throws. -/
def linkNew (src dst : String) : IO Bool := do
  checkCString "linkNew source" src
  checkCString "linkNew destination" dst
  match ← (IO.FS.hardLink src dst).toBaseIO with
  | .ok () =>
    return true
  | .error (.alreadyExists ..) =>
    return false
  | .error error =>
    throw error

/-- Rename `src` to `dst` in one step, only while `dst` names nothing: `true` once renamed,
`false` when `dst` names something, which stays as it is, as `src` does (`Os.Place.NoReplace`).
That is renameat2(2) with `RENAME_NOREPLACE` on Linux and renamex_np(2) with `RENAME_EXCL` on
macOS. A file system that cannot rename without replacing throws, as does any other failure;
neither falls back to a rename that replaces. -/
def renameNew (src dst : String) : IO Bool := do
  checkCString "renameNew source" src
  checkCString "renameNew destination" dst
  Boundary.renameNew src dst

/-- Set the access and modification times of the entry at `path` to `seconds` since the epoch, or
to now with `none`, as utimensat(2) does with `AT_SYMLINK_NOFOLLOW`, so that a link's own times are
set and not those of what it names; its status change time becomes now: `true` once set, `false`
when `path` names nothing. Any other failure throws. -/
def setTimes (path : String) (seconds : Option Nat) : IO Bool := do
  checkCString "setTimes path" path
  Boundary.setTimes path seconds.isNone (UInt64.ofNat (seconds.getD 0))

/-- Ask the device to keep what the file system holds of the file at `path`, or with
`directory` of the directory there, which must be one: open it read-only, flush it and close
it. That is fsync(2), and on macOS fcntl(F_FULLFSYNC), since fsync there leaves the data in the
drive's own cache, with fsync where the file system does not offer it. A directory's flush
keeps the names a rename made in it. `true` once flushed; `false` only for a directory on a file
system that cannot flush one, as some network and FUSE ones cannot. A path that cannot be opened,
or any other failed flush, throws, as does a FIFO, which is never waited on. -/
def fsyncPath (path : String) (directory : Bool := false) : IO Bool := do
  checkCString "fsyncPath path" path
  Boundary.fsyncPath path directory

/-- Write `bytes` as the whole of the file at `path`, with exactly the mode `mode`, through the one
descriptor that opens it: open(2) creates the file with that mode, which the umask may narrow and
never widen, so it is never open to more than `mode` allows, or empties the one there, and
fchmod(2) then gives it the mode whole, before a byte goes in (`writeAll`); with `fresh`, only
where no file is, and one already there throws and keeps its mode and its bytes. Not durable: a
crash may leave part of the bytes, which `replaceFile` never does. -/
def writeFile (mode : UInt32) (path : String) (bytes : ByteArray) (fresh : Bool := false) :
    IO Unit := do
  checkCString "writeFile path" path
  let fd ← Boundary.openFile path mode fresh
  try
    writeAll fd bytes
  finally
    close fd

/-- Make the directory at `path` with exactly the mode `mode`: mkdir(2) makes it with that mode,
which the umask may narrow and never widen, and chmod(2) then gives it the mode whole. `true`
once made; `false` when something is already there, which keeps its mode. -/
def makeDir (mode : UInt32) (path : String) : IO Bool := do
  checkCString "makeDir path" path
  Boundary.makeDir path mode

/-- What `openDir` finds at a path. -/
inductive DirFound where
  /-- Nothing is there. -/
  | missing
  /-- A link is, which `openDir` did not open through. -/
  | link
  /-- Something that is not a directory is, a link to one or to nothing that `openDir` followed
  included. -/
  | other
  /-- A directory, which the descriptor `fd` holds open, owned by the user `owner`, with the mode
  bits `mode`, as fstat(2) reports them of what the descriptor holds. -/
  | directory (fd owner mode : UInt32)
  deriving Repr, DecidableEq

/-- Open the directory at `path`, read-only and close-on-exec, through a link at the path's last
name only when `follow`, and say what is there (`DirFound`): the owner and the mode of a directory
come from the descriptor that holds it, fstat(2), so that a caller judges what it holds, whatever
the path names by then, and closes the descriptor. Any failure but nothing, a link or something
else being there throws, in the system's words. -/
def openDir (path : String) (follow : Bool) : IO DirFound := do
  checkCString "openDir path" path
  match ← Boundary.openDir path follow with
  | .ok (fd, owner, mode) =>
    return .directory fd owner mode
  | .error (0, _) =>
    return .missing
  | .error (1, _) =>
    return .link
  | .error (2, _) =>
    return .other
  | .error (_, words) =>
    throw (IO.userError s!"openDir: {path}: {words}")

/-- Give the file the descriptor `fd` holds exactly the mode `mode`, fchmod(2): the file it holds,
whatever its path names by then, which a chmod by path may not reach. -/
def fchmod (fd mode : UInt32) : IO Unit := Boundary.fchmod fd mode

/-- Make the directory at `path` and each missing one above it, each with exactly the mode `mode`
(`makeDir`), so none is ever open to more than `mode` allows, as the XDG base directory
specification asks of a directory it names that is missing, and give `path` itself exactly
`mode` whether this made it or it was there. A directory already there above `path` keeps its
mode, and a file in the place of one throws. -/
def makeDirs (mode : UInt32) (path : String) : IO Unit := do
  checkCString "makeDirs path" path
  unless ← System.FilePath.isDir path do
    let mut above := if path.startsWith "/" then "/" else ""
    for part in path.splitOn "/" do
      if part.isEmpty then
        continue
      above := if above.isEmpty || above == "/" then above ++ part else above ++ "/" ++ part
      unless ← System.FilePath.isDir above do
        unless ← makeDir mode above do
          unless ← System.FilePath.isDir above do
            throw (IO.userError s!"makeDirs: {above} is not a directory")
  IO.Prim.setAccessRights path mode

/-- Replace the file at `path` with `bytes`, whole and durably, with exactly the mode `mode`: write
them to the temporary sibling `path ++ ".tmp"`, made with that mode before a byte goes in
(`writeFile`), flush it (`fsyncPath`), rename it over `path` and flush the directory that holds
them. A crash leaves the old file or the new one at `path`, never part of either, and the new one
once this returns, as far as the device keeps what it flushed; on a file system that cannot flush a
directory, as far as it keeps the rename. A failure throws; one before the rename leaves `path` as
it was. -/
def replaceFile (mode : UInt32) (path : String) (bytes : ByteArray) : IO Unit := do
  let tmp := path ++ ".tmp"
  writeFile mode tmp bytes
  let _ ← fsyncPath tmp
  IO.FS.rename tmp path
  let dir := ((System.FilePath.mk path).parent.map (·.toString)).getD ""
  let _ ← fsyncPath (if dir.isEmpty then "." else dir) (directory := true)

/-- Replace the file at `path` with `bytes`, whole, with exactly the mode `mode`, and flush nothing:
write them to the temporary sibling `path ++ ".tmp"`, made with that mode before a byte goes in
(`writeFile`), and rename it over `path`, so that a caller that must not wait for the device waits
for none of its flushes. A process that reads `path` finds the old file or the new one, never part
of either; a crash may leave either, or a file whose bytes the device never got, until a
`replaceFile` of the path returns. A sibling that is no regular file once written, as a FIFO is,
which `replaceFile`'s flush refuses, goes, and this throws, so that none is renamed onto `path`,
where a read of it would wait. A failure throws; one before the rename leaves `path` as it was. -/
def placeFile (mode : UInt32) (path : String) (bytes : ByteArray) : IO Unit := do
  let tmp := path ++ ".tmp"
  writeFile mode tmp bytes
  let written ← (System.FilePath.metadata tmp).toBaseIO
  unless written.toOption.any (·.type == .file) do
    discard <| (IO.FS.removeFile tmp).toBaseIO
    throw (IO.userError s!"{path} was not replaced: {tmp} is not a regular file")
  IO.FS.rename tmp path

/-- Replace the file at `path` with `bytes`, whole and durably, with exactly the mode `mode`, as
`replaceFile` does, through a temporary sibling of this writer's own, which names this process and
a random number and which it makes only where no file is (`writeFile` with `fresh`), so that no two
writers of one file share a sibling and none writes over another's: written, flushed
(`fsyncPath`), renamed over `path`, and the directory that holds them flushed. A crash leaves the
old file or the new one at `path`, never part of either, and the new one once this returns, as far
as the device keeps what it flushed. A failure throws and leaves `path` as it was; one of the
sibling's flush or of the rename removes the sibling. -/
def replaceFresh (mode : UInt32) (path : String) (bytes : ByteArray) : IO Unit := do
  let tmp := s!"{path}.{← IO.Process.getPID}-{← IO.rand 0 0xFFFFFFFF}.new"
  writeFile mode tmp bytes (fresh := true)
  try
    discard <| fsyncPath tmp
    IO.FS.rename tmp path
  catch error =>
    discard <| (IO.FS.removeFile tmp).toBaseIO
    throw error
  let dir := ((System.FilePath.mk path).parent.map (·.toString)).getD ""
  discard <| fsyncPath (if dir.isEmpty then "." else dir) (directory := true)

/-- Create the file at `path` holding `bytes`, whole and durably, with exactly the mode `mode`, only
where no file is: write them to a temporary sibling, made with that mode before a byte goes in
(`writeFile`), the one `sibling` names where it names one, which this empties first where a file is
there and leaves where its flush fails, as `replaceFile` does its own, for a file whose writers take
turns, and otherwise a fresh one that names this process and a random number, which goes where its
flush fails; flush it (`fsyncPath`), link it at `path`, which the file system refuses when a file is
there, remove the sibling and flush the directory. `true` once created; `false` when a file was at
`path`, which stays as it was. Any other failure throws and leaves `path` as it was. -/
def createFile (mode : UInt32) (path : String) (bytes : ByteArray)
    (sibling : Option String := none) : IO Bool := do
  let unique := s!"{path}.{← IO.Process.getPID}-{← IO.rand 0 0xFFFFFFFF}.new"
  let tmp := sibling.getD unique
  writeFile mode tmp bytes (fresh := sibling.isNone)
  try
    discard <| fsyncPath tmp
  catch error =>
    -- a named sibling stays for the next of its writers, as `replaceFile` leaves its own
    if sibling.isNone then
      discard <| (IO.FS.removeFile tmp).toBaseIO
    throw error
  let linked ←
    try
      match ← (IO.FS.hardLink tmp path).toBaseIO with
      | .ok () =>
        pure true
      | .error (.alreadyExists ..) =>
        pure false
      | .error error =>
        throw error
    finally
      match ← (IO.FS.removeFile tmp).toBaseIO with
      | .ok () | .error (.noFileOrDirectory ..) =>
        pure ()
      | .error error =>
        throw error
  if linked then
    let dir := ((System.FilePath.mk path).parent.map (·.toString)).getD ""
    let _ ← fsyncPath (if dir.isEmpty then "." else dir) (directory := true)
  return linked

/-- What a failed call says, in the system's words, on one line: the first line of Lean's runtime's
text of `error`, its kind, the system's code and words, without the line that names the path, which
the words that tell of the failure name. -/
private def failedWords (error : IO.Error) : String := ((toString error).splitOn "\n").headD ""

/-- What a read of the whole file at `path` finds, through Lean's runtime (`IO.FS.readBinFile`):
its bytes; nothing, only where the system says that no file is there, `ENOENT`, which Lean's
runtime alone reports as `noFileOrDirectory`; and otherwise that the read failed, in the system's
words on one line (`failedWords`), as where a permission is refused, a name on the way is no
directory or the device fails, which tells nothing of what is there. -/
def readFound (path : String) : IO (Os.Found ByteArray) := do
  checkCString "readFound path" path
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .ok bytes =>
    return .found bytes
  | .error (.noFileOrDirectory ..) =>
    return .missing
  | .error error =>
    return .failed (failedWords error)

/-- What a read of at most `max` bytes from the start of the file at `path` finds, through Lean's
runtime (`IO.FS.Handle.mk`, for reading, and `IO.FS.Handle.read`): its first `max` bytes, or all of
them where it holds fewer, read without the rest of the file; nothing, only where the system says
that no file is there, `ENOENT`; and otherwise that the read failed, in the system's words on one
line (`failedWords`), as `readFound` says them. -/
def readHeadFound (path : String) (max : Nat) : IO (Os.Found ByteArray) := do
  checkCString "readHeadFound path" path
  let read : IO ByteArray := do
    let handle ← IO.FS.Handle.mk path .read
    let mut got := ByteArray.empty
    -- each round reads a byte at least, or the file has ended
    for _ in [0:max] do
      if max ≤ got.size then
        break
      let chunk ← handle.read (max - got.size).toUSize
      if chunk.isEmpty then
        break
      got := got ++ chunk.extract 0 (max - got.size)
    return got
  match ← read.toBaseIO with
  | .ok bytes =>
    return .found bytes
  | .error (.noFileOrDirectory ..) =>
    return .missing
  | .error error =>
    return .failed (failedWords error)

/-- What a look at `path` finds, through Lean's runtime (`System.FilePath.metadata`, stat(2), which
follows a link): something; nothing, only where the system says that nothing is there, `ENOENT`;
and otherwise that the look failed, in the system's words on one line (`failedWords`), which tells
nothing of what is there. -/
def lookFound (path : String) : IO (Os.Found Unit) := do
  checkCString "lookFound path" path
  match ← (System.FilePath.metadata path).toBaseIO with
  | .ok _ =>
    return .found ()
  | .error (.noFileOrDirectory ..) =>
    return .missing
  | .error error =>
    return .failed (failedWords error)

/-- What a listing of the directory at `path` finds (`Boundary.listDir`): the name of each entry in
it, `.` and `..` aside, in the order the system gives them, which holds every name the directory
holds throughout the listing (`Os.Dir.Whole`); nothing, only where the system says that no
directory is there, `ENOENT`; and otherwise that the listing failed, in the system's words, as
where `path` names something that is no directory, where the directory may not be read, or where
readdir(3) failed partway, with EIO or ESTALE, which tells nothing of what is there. -/
def listFound (path : String) : IO (Os.Found (List String)) := do
  checkCString "listFound path" path
  match ← Boundary.listDir path with
  | .ok names =>
    return .found names.toList
  | .error (0, _) =>
    return .missing
  | .error (_, words) =>
    return .failed words

/-- Whether this process can start a thread now: one that returns at once, started and joined. -/
def threadRoom : IO Bool := Boundary.threadRoom

/-- The texts of the refusals to start a thread this process made (`noThread`), each once. -/
private initialize refusals : IO.Ref (Array String) ←
  IO.mkRef #[]

/-- This process's refusal to start a thread for `what`, as none can start now (`threadRoom`): an
error that says so, whose text this process keeps, once, so that `isNoThread` tells it from every
other error, one whose text another program wrote among them. -/
def noThread (what : String) : BaseIO IO.Error := do
  let text := s!"{what}: no thread can start now"
  refusals.modify fun texts => if texts.contains text then texts else texts.push text
  return .userError text

/-- Whether `err` is a refusal to start a thread this process made (`noThread`): an error whose
whole text is one such a refusal had. -/
def isNoThread : IO.Error → BaseIO Bool
  | .userError text => return (← refusals.get).contains text
  | _ => return false

/-- Run `act` on a thread of its own, as `IO.asTask` does with `Task.Priority.dedicated`, once this
process found that it can start one (`threadRoom`), and otherwise throw its refusal (`noThread`),
saying that `what` could not start, having started nothing: Lean's runtime ends the whole process
when a task's thread cannot start, as under a limit of processes (RLIMIT_NPROC) that the user's
others reach, which would leave a terminal raw. A thread that starts elsewhere between the two can
still take the room found. -/
def dedicated {α : Type} (what : String) (act : IO α) : IO (Task (Except IO.Error α)) := do
  unless ← threadRoom do
    throw (← noThread what)
  IO.asTask act Task.Priority.dedicated

/-- What `spawnDetached`'s `/bin/sh` runs, its words after it the log, a umask that leaves no
permission the log's mode does not give and what the program holds on descriptor 3, `0` for the
shell's input and `-` for nothing, then the program and the program's words. It exits 127,
starting nothing, unless the program is an executable file, at its path or, for a name without a
slash, one `command -v` finds; else it ignores SIGHUP, SIGINT and SIGQUIT, closes descriptors 3
to 9, those a POSIX shell can name, and starts the program as an `&` job by `exec`, which runs a
file and never a builtin or a function, its input `/dev/null` and its output and errors appended to
the log, in a group whose redirection puts on descriptor 3 what the third word says, and writes the
job's pid. It ignores SIGINT and SIGQUIT itself: a shell without job control has an `&` job ignore
them, as POSIX says, but bash's `exec` gives a job back the actions the shell began with, so that
a job that execs ignores them only where its shell does. A shell gives an `&` job `/dev/null` for
input before any redirection of its own, so the shell's input reaches the job only on another
descriptor, and a group's redirection, unlike one `exec` makes alone, stays open in every command
the group runs, as POSIX says. The job opens the log under that umask, so that a log removed since
`readyLog` made it is made again with no permission its mode does not give, and then takes back the
shell's own umask before it execs. It first unsets any function the environment gave it by the name
of a regular builtin it runs. -/
private def detachScript : String :=
  "log=$1 mask=$2 hand=$3; shift 3; unset -f command echo test umask; case $1 in " ++
    "*/*) test -f \"$1\" && test -x \"$1\" ;; *) command -v \"$1\" >/dev/null 2>&1 ;; " ++
    "esac || exit 127; trap '' HUP INT QUIT; exec 3>&- 4>&- 5>&- 6>&- 7>&- 8>&- 9>&-; " ++
    "own=$(umask); umask \"$mask\"; " ++
    "{ { umask \"$own\"; exec \"$@\"; } </dev/null >>\"$log\" 2>&1 & } 3<&\"$hand\"; " ++
    "echo \"$!\""

/-- `act`, with each of descriptors 0, 1 and 2 that this process has closed taken meanwhile by an
end of a socket pair, which closes on exec: Lean's runtime makes a spawn's pipes in this process
and moves them onto the child's 0, 1 and 2 with `dup2`, so a pipe it made on one of those could
end up closed in the child, by a `dup2` onto itself, which leaves it close-on-exec, or by the close
of the pipe's other end. The ends from 3 up are closed at once. -/
private def holdingStdio {α : Type} (act : IO α) : IO α := do
  let mut held := #[]
  -- two pairs take three descriptors
  for _ in [0:2] do
    let (first, second) ← socketPair
    for fd in [first, second] do
      if fd < 3 then
        held := held.push fd
      else
        close fd
  try
    act
  finally
    for fd in held do
      close fd

/-- Give the log at `path` exactly the mode `mode`: make it empty with that mode where there is
none (`writeFile`, with `fresh`), and give one already there that mode, unless it is a directory,
which throws. -/
private def readyLog (mode : UInt32) (path : String) : IO Unit := do
  unless ← System.FilePath.pathExists path do
    try
      writeFile mode path ByteArray.empty (fresh := true)
      return
    catch err =>
      unless ← System.FilePath.pathExists path do
        throw err
  if ← System.FilePath.isDir path then
    throw (IO.userError s!"spawnDetached: the log {path} is a directory")
  IO.Prim.setAccessRights path mode

/-- Start `prog` with `args` detached from this process, by `/bin/sh`, which Lean's spawn starts in
a session and a process group of its own and which starts the program as an `&` job and ends
(`detachScript`): the program runs in that session and group, leading neither, and is the child of
no process of this one, so no zombie of it stays here. A program named without a slash is looked up
on `PATH`, and an executable file that is not an image runs as a shell script, as `execvp` runs one.
Its input is `/dev/null`, and its output and errors are appended to `logPath`, made with exactly the
mode `logMode` where there is none and given that mode where there is one (`readyLog`), and made
again with no permission that mode does not give should it be removed before the program opens it,
or to `/dev/null` when `logPath` is empty; its umask is this process's. It starts with SIGHUP,
SIGINT and SIGQUIT ignored, which the shell ignores before it starts it, and every other
signal below 32 at its default action and none blocked, as Lean's runtime starts the shell whatever
this process ignores or blocks, SIGPIPE among them, which the runtime ignores in it; above them, on
glibc, it ignores glibc's own two, 32 and 33, as every program the runtime starts begins, and a
program that uses them, as one of Lean's, takes them back as it starts; it holds no
descriptor from 3 to 9 but what it is handed, and those from 10 up that this process holds open
across exec, which only a process that started this one leaves, since linger and Lean's runtime open
each of theirs close-on-exec (a fresh daemon closes them, `closeInherited`).
Its environment is this process's as the shell's `exec` passes it on, which a shell may change: bash
4.2, for one, adds `SHLVL=0` where it has no `SHLVL`, sets `PWD` to the directory it runs in where
`PWD` names another or none, drops `OLDPWD` and resets an exported `IFS`; a program that must read
this process's own is handed it.

With `handed`, the program holds on descriptor 3 the reading end of a pipe, the shell's input, to
which this process writes `handed`, on a thread of its own, and then closes it, so that a program
that reads it to its end (`awaitHanded`) reads exactly `handed`, however long, and neither this
process nor the shell waits for it to: a program that ends first leaves it unread, and one that
holds it open unread, as a stopped one does, holds up that thread, and this process's end, which
waits for its threads, only once `handed` outgrows what the pipe holds.

Returns the program's pid once the shell that started it has ended, which may be before the program
is exec'd. A program that is no executable file throws, its shell's 127, and starts nothing, as
does one whose name begins with `-`, which a shell reads as an option; a shell that ends with
another status but 0, or writes no pid, throws with what it wrote on its errors, which a shell
that writes a pid may also have written to, as bash warns of a locale it lacks; an exec that fails
after the shell looked reaches the log alone. It throws, starting nothing, when no thread can start
(`dedicated`), and, once its shell is reaped, when one could before the shell started and not
after. -/
def spawnDetached (logMode : UInt32) (prog : String) (args : Array String) (logPath : String)
    (handed : Option ByteArray := none) : IO UInt32 := do
  checkCommand "spawnDetached" prog args
  checkCString "spawnDetached log path" logPath
  if prog.startsWith "-" then
    throw (IO.userError s!"spawnDetached: {prog} begins with '-', which a shell reads as an option")
  unless logPath.isEmpty do
    readyLog logMode logPath
  let log := if logPath.isEmpty then "/dev/null" else logPath
  let mask := String.ofList (Nat.toDigits 8 (0o777 - (logMode.toNat &&& 0o777)))
  unless ← threadRoom do
    throw (← noThread s!"spawnDetached for {prog}")
  let child ←
    holdingStdio <|
        IO.Process.spawn
          { cmd := "/bin/sh",
            args :=
              #["-c", detachScript, "sh", log, mask, if handed.isSome then "0" else "-", prog] ++
                args,
            stdin := .piped, stdout := .piped, stderr := .piped, setsid := true }
  -- the write holds the pipe's one writing end, which closes once it has written all it hands, and
  -- here at once when it hands nothing
  let (input, child) ← child.takeStdin
  let started ←
    (do
          if let some bytes := handed then
            discard <|
                dedicated "spawnDetached"
                  (do
                    input.write bytes
                    input.flush)
          dedicated "spawnDetached" child.stderr.readBinToEnd).toBaseIO
  let errors ←
    match started with
    | .ok errors =>
      pure errors
    | .error failure =>
      -- a thread could start before the shell did and not after: the shell, which ends once it has
      -- started the program, is reaped, and a program handed something reads its input's end
      discard <| child.stdout.readBinToEnd.toBaseIO
      discard <| child.wait.toBaseIO
      throw failure
  let out ← child.stdout.readBinToEnd
  let status ← child.wait
  let errors ← IO.ofExcept (← IO.wait errors)
  if status == 127 then
    throw (IO.userError s!"spawnDetached: {prog} is no executable file")
  let pid := ((String.fromUTF8? out).bind fun text => text.trimAscii.toString.toNat?).getD 0
  unless status == 0 && 0 < pid && pid ≤ 0x7FFFFFFF do
    let said := (String.fromUTF8? errors).getD s!"{errors.size} bytes, not UTF-8"
    throw (IO.userError s!"spawnDetached: /bin/sh exited {status}: {said.trimAscii.toString}")
  return pid.toUInt32

/-- One wait for what the process that started this one hands it on descriptor 3
(`spawnDetached`'s `handed`), which a caller reads only when told it was handed something, as a
word of its command line can tell it: a program started otherwise may find there a descriptor its
runtime opened, as Lean's runtime opens one where 3 is free. It waits at most `ms` for descriptor
3 to be readable, and then gives what one read of it gives: `some` of the bytes read, at most
64 KiB, `some` of none at its end, and `none` once the wait has passed with nothing read, as a
writer that stopped, as a command stopped with SIGSTOP does, or that holds its end open and writes
no more, leaves it. A read that fails throws. It never closes descriptor 3: its caller does, once
it has read all it takes (`close`), as a daemon's reader does (`Linger.Session.Start.handedStep`),
which bounds how many waits it makes. -/
def awaitHanded (ms : Nat) : IO (Option ByteArray) := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    let now ← IO.monoMsNow
    if deadline ≤ now then
      return none
    let ready ← poll #[3] #[POLLIN] (Int32.ofNat (min 0x7FFFFFFF (deadline - now)))
    if ready.any (· != 0) then
      match ← read 3 65536 with
      | none =>
        return some ByteArray.empty
      | some bytes =>
        unless bytes.isEmpty do
          return some bytes
  return none

/-- POSIX reads `0` as "every process in my group" and a negative `pid_t` as a
process group, so the process bindings take a proof that the pid is neither, which this check
returns. An out-of-range `UInt32` becomes negative in the C cast, which is the same hazard. -/
def checkPid (what : String) (pid : UInt32) : IO (PLift (0 < pid ∧ pid ≤ 0x7FFFFFFF)) := do
  if valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF then
    return ⟨valid⟩
  throw (IO.userError s!"{what}: {pid} is not a process id (0 and negative values are selectors)")

/-- kill(2); ESRCH (already gone) is not an error, and other failures throw. -/
def kill (pid sig : UInt32) : IO Unit := do
  let ⟨valid⟩ ← checkPid "kill" pid
  Boundary.kill pid sig valid

/-- kill(pid, 0): is the process alive (and visible to us)? -/
def alive (pid : UInt32) : IO Bool := do
  let ⟨valid⟩ ← checkPid "alive" pid
  Boundary.alive pid valid

/-- What a non-blocking wait for a child found. -/
inductive Reaped where
  /-- The child is still running. -/
  | running
  /-- The child is not ours to wait for, or is already reaped. -/
  | unreapable
  /-- The child exited with this code. -/
  | exited (code : UInt8)
  /-- A signal with this number killed the child. -/
  | signaled (signal : UInt8)
  deriving Repr, DecidableEq

/-- A non-blocking wait for the child `pid`, which reaps it once it has ended unless `keep`. -/
private def waitNohang (what : String) (pid : UInt32) (keep : Bool) : IO Reaped := do
  let ⟨valid⟩ ← checkPid what pid
  let status ← Boundary.waitpidNohang pid keep valid
  if status == -1 then
    return .running
  if status < 0 then
    return .unreapable
  if status < 256 then
    return .exited status.toInt.toNat.toUInt8
  return .signaled (status - 256).toInt.toNat.toUInt8

/-- WNOHANG wait, saying how a reaped child ended: its exit code, or the signal that killed it.
`unreapable` covers `ECHILD` (not our child, or already reaped) and every other non-`EINTR`
failure alike, so a caller polls `alive` rather than waiting forever. -/
def reapNohang (pid : UInt32) : IO Reaped := waitNohang "reapNohang" pid false

/-- `reapNohang` that leaves an ended child unreaped, so its zombie keeps its pid, and with it
the id of the session it leads, from every other process until a reap. -/
def peekNohang (pid : UInt32) : IO Reaped := waitNohang "peekNohang" pid true

/-- Send `sig` to `pid` only while it is a child of this process that has not been reaped, which a
peek tells without reaping it (`peekNohang`), and say whether it was sent. A child that has ended
and is not reaped is a zombie, which keeps its pid from every other process and which the signal
reaches harmlessly; a pid that is not this process's child, or no longer is one, gets no signal.
It holds while this process reaps the child only after this returns, as a caller that reaps the
child on another thread meanwhile would let the pid go between the peek and the signal. -/
def signalChild (pid sig : UInt32) : IO Bool := do
  if (← peekNohang pid) == .unreapable then
    return false
  kill pid sig
  return true

/-- A pipe that becomes readable whenever a child of this process ends or the process hears
SIGHUP, SIGINT, SIGQUIT or SIGTERM, so a poll loop can wait for its program's end, and hear the
system stop it, instead of asking on a timer: its read end, then its write end. It carries one
byte for each kind of signal that came since the last read (`signalRead`), however many of that
kind came: 0 for a child's end, else the signal's number, the kinds of `Os.Signal.kinds`. Call it,
or `adoptSignalPipe`, once per process, before starting the program: it installs the process's
handlers for those five signals, so the four stop signals no longer end the process, and unblocks
them. A handler runs on whichever thread the kernel gives its signal to: Lean runs `main` on a
thread it starts (`lean_run_main`, with a 1 GiB stack) and joins, so the process's first thread
runs no Lean code and takes signals as any other. Both ends close on exec. When it fails, it gives
the five signals their default actions, which the process may have set aside, as a job a shell
starts with `&` ignores SIGINT and SIGQUIT, `ignoreSighup` ignores SIGHUP and a process may
inherit SIGCHLD ignored, which has its children reaped unread, and unblocks them all the same, so
a process left without handlers is ended by any stop signal and reads how its program ended. -/
def signalPipe : IO (UInt32 × UInt32) := do
  let packed ← Boundary.signalPipe 0xFFFFFFFF 0xFFFFFFFF
  return (packed.toUInt32, (packed >>> 32).toUInt32)

/-- `signalPipe` for the pipe whose ends are `read` and `write`, as an image `execImage` started
inherits them: the bytes the previous image's handlers wrote that nobody read are still in it, as
an older build may have left any number of each kind, and are kept, one of each kind; then the
handlers are installed and the signals unblocked, every thread of the new image having begun with
them blocked. On Linux a signal the exec kept pending is delivered before this returns. On macOS
XNU left it with the process's first thread, which the unblock, process-wide there, unblocks but
does not wake: that thread takes it with the next signal the process takes (`Os.Signal.Piped`).
Both ends close on exec again. When they cannot be taken over, as when either is not open, or a
number is no descriptor, it throws and leaves the signals as the exec left them, blocked, so the
caller makes a pipe of its own (`signalPipe`), whose handlers then hear a signal that came
meanwhile. -/
def adoptSignalPipe (read write : UInt32) : IO Unit := do
  if read == 0xFFFFFFFF || write == 0xFFFFFFFF then
    throw (IO.userError "adoptSignalPipe: not a descriptor")
  discard <| Boundary.signalPipe read write

/-- What the signal pipe's read end `fd` holds (`signalPipe`), without waiting: its bytes, in the
order they came, and none when it holds none; then each kind among them may come again, a byte of
its own, so that a read holds no kind twice, however many of it came (`Os.Signal.Piped`). A kind
that comes while this reads is read now or at the next read, and acting on what this returns
after it returns loses none: a child that ended meanwhile is found by the reap that follows. -/
def signalRead (fd : UInt32) : IO ByteArray := Boundary.signalRead fd

/-- This process's environment as its exec gave it, each entry's bytes up to its NUL, in order,
none changed: an entry with no `=`, one with nothing before it, one whose value holds `=` and one
that is not UTF-8 among them, which Lean's own listing (`Std.Internal.UV.System.osEnviron`) turns
into U+FFFD (`Os.Env.Lists`). -/
def environ : IO (Array ByteArray) := Boundary.environ

/-- `act`, an exec or a start of a program, with each of `keep` left open across it at its number:
each closes on exec, as every descriptor linger opens does, but while `act` runs, and does again
once it is over, so that no program this process starts later holds one. A descriptor that is not
open fails before `act`. -/
private def keeping {α : Type} (keep : Array UInt32) (act : IO α) : IO α := do
  try
    for fd in keep do
      Boundary.closeOnExec fd false
    act
  finally
    for fd in keep do
      discard <| (Boundary.closeOnExec fd true).toBaseIO

/-- Replace this process's program with the one at `prog`, run with `args` as its words after its
name and with this process's environment, by `execve`, which keeps the process's id, its children
and every descriptor not marked close-on-exec (the world claim `Os.Exec.Keeps`): each of `keep`
stays open at its number in the new image (`keeping`). SIGCHLD and the four stop signals are blocked
in the calling thread first, whose mask every thread of the new image begins with, so one that comes
before the new image calls `signalPipe` or `adoptSignalPipe` waits for it, pending, which the exec
keeps; until the exec, the image's other threads take them, and their handlers write to the pipe.
Returns only when the exec fails: each descriptor of `keep` is then marked close-on-exec again, as
it was, and the mask is put back, and it throws with the reason, so the process carries on as it
was. -/
def execImage (prog : String) (args : Array String) (keep : Array UInt32) : IO Unit := do
  checkCommand "execImage" prog args
  keeping keep (Boundary.execImage prog args)

/-- Start the program at `prog` with `args` as this process's child, on its input, output and errors
and with its environment, in its group, and give its pid, which stays the child's until this process
reaps it (`reapNohang`), and the read end of the pipe on which it says that it could not start
(`spawnReport`), which closes on exec and the caller closes. It holds each of `keep` open at its
number (`keeping`), and nothing else this process holds past 2, whose descriptors all close on exec.
It starts with every signal at its default action and none blocked.

It does not wait for the child's exec, which waits for the file system that holds `prog`: a child
that cannot start says so on that pipe and exits with 127, like any other end of it. It throws when
no child could be made. -/
def spawnKeeping (prog : String) (args : Array String) (keep : Array UInt32) :
    IO (UInt32 × UInt32) := do
  checkCommand "spawnKeeping" prog args
  match ← keeping keep (Boundary.spawnPiped prog args false false) with
  | .ok (first, _) =>
    return ((first >>> 32).toUInt32, first.toUInt32)
  | .error (_, why) =>
    throw (IO.userError s!"{prog}: {why}")

/-- Why the child whose report pipe's read end is `report` could not start (`spawnKeeping`): the
step that failed and the operating system's words, `none` for one that has said nothing, as before
its exec and after one that went. It never waits, and takes what it reads: a child that ended has
said all it will. -/
def spawnReport (report : UInt32) : IO (Option String) := Boundary.spawnReport report

/-- Send `sig` to every process of the process group `pgid` at once, kill(2) of `-pgid`, and say
whether the group had one. A `pgid` of 0 or 1 throws before the call: kill(2) reads `-1` as every
process the caller may signal. -/
def signalGroup (pgid sig : UInt32) : IO Bool := do
  if valid : 1 < pgid ∧ pgid ≤ 0x7FFFFFFF then
    Boundary.killGroup pgid sig valid
  else
    throw (IO.userError s!"signalGroup: {pgid} is not a process group linger may signal")

/-- WNOHANG waitpid as a shell reports it. `-1` the requested child is still running; `-2` it
is not reapable, as for `reapNohang`; `≥ 0` the exit status, 128 plus the signal's number if
signalled, with the zombie reaped. -/
def waitpidNohang (pid : UInt32) : IO Int64 := do
  match ← reapNohang pid with
  | .running =>
    return -1
  | .unreapable =>
    return -2
  | .exited code =>
    return code.toNat.toInt64
  | .signaled signal =>
    return 128 + signal.toNat.toInt64

/-- CLOCK_MONOTONIC in ms — checkpoint cadence, poll deadlines. Lean
core's `IO.monoMsNow` supplies natural-number milliseconds directly. -/
def monotonicMs : IO Nat := IO.monoMsNow

/-- Sleep before a wait's next look, as `Os.Wait.next` decides for a wait with `deadline`
on the monotonic clock: at least 1 ms and at most `step`, never past the deadline. `false`,
without sleeping, once the deadline has passed, when the wait has missed what it waited for.
Every bounded wait sleeps through this (`scripts/gates.sh`). -/
def nap (deadline step : Nat) : IO Bool := do
  match Os.Wait.next deadline step (← monotonicMs) with
  | none =>
    return false
  | some ms =>
    IO.sleep ms.toUInt32
    return true

/-- This process's real user id, once it has read it: none changes it, since linger never calls
setuid. -/
private initialize realUid : IO.Ref (Option UInt32) ←
  IO.mkRef none

/-- The user ids that a Linux `/proc/<pid>/status` states, the numbers of its `Uid:` line: the
real, effective, saved and filesystem ones. -/
private def statusUids (status : String) : List Nat :=
  ((status.splitOn "\n").find? (·.startsWith "Uid:")).elim [] fun line =>
    ((line.drop 4).toString.split (fun c => c == '\t' || c == ' ')).toStringList.filterMap
      String.toNat?

/-- The real user id that a Linux `/proc/self/status` states: the first number of its `Uid:`
line. -/
private def statusUid (status : String) : Option Nat := (statusUids status).head?

/-- The user id `/usr/bin/id -ru` prints, or what it wrote to its errors when it printed none: run
on pipes this process keeps (`trySpawnPiped`), never through Lean's runtime, which reaps a program
it starts in the background and, on Linux, while it runs, takes SIGCHLD from the handler of a
signal pipe (`signalPipe`), as a daemon's. Its input ends at once, its output is read to its end
and then its errors, of which the line it writes fits in their pipe, and it is reaped once it has
ended, looking every 10 ms until `Os.hangMs` passes: one still running then is killed with its
group, SIGKILL, and reaped so. -/
private def idRu : IO (Except String Nat) := do
  let piped ←
    match ← trySpawnPiped "/usr/bin/id" #["-ru"] true with
    | .ok piped =>
      pure piped
    | .error failure =>
      return .error failure.why
  close piped.input
  let drain (fd : UInt32) : IO ByteArray := do
    try
      let mut bytes := ByteArray.empty
      repeat
        let some chunk ← read fd 4096 | break
        if chunk.isEmpty then
          break
        bytes := bytes ++ chunk
      return bytes
    finally
      close fd
  let out ← (drain piped.output).toBaseIO
  let err ← (drain piped.errors).toBaseIO
  let reapBy (deadline : Nat) : IO Reaped := do
    let mut ended ← reapNohang piped.pid
    while ended == .running do
      unless ← nap deadline 10 do
        break
      ended ← reapNohang piped.pid
    return ended
  let mut ended ← reapBy ((← monotonicMs) + Os.hangMs)
  if ended == .running then
    discard <| (signalGroup piped.pid 9).toBaseIO
    ended ← reapBy ((← monotonicMs) + Os.hangMs)
  let said := ((err.toOption.bind String.fromUTF8?).getD "").trimAscii.toString
  match ended, (out.toOption.bind String.fromUTF8?).bind (·.trimAscii.toString.toNat?) with
  | .exited 0, some uid =>
    return .ok uid
  | _, _ =>
    return .error said

/-- getuid(2): the real user id, which names the default socket directory, read once per process.
On Linux it is the first number of the `Uid:` line of `/proc/self/status`. Where no `/proc` tells
it, as on macOS, it is the id of the account database's entry for the process's effective user id,
as Lean's runtime reads it (`Std.Async.System.getCurrentUser`, which asks libuv for the entry of
geteuid(2)), the real user id unless linger runs set-user-ID. For an effective user the database
has no entry for, it is what `/usr/bin/id -ru` prints (`idRu`). Throws when none tells it. -/
def getuid : IO UInt32 := do
  if let some uid← realUid.get then
    return uid
  let proc ←
    try
      pure (statusUid (← IO.FS.readFile "/proc/self/status"))
    catch _ =>
      pure none
  let account ←
    if proc.isSome then
      pure none
    else
      try
        pure ((← Std.Async.System.getCurrentUser).userId.map (·.toNat))
      catch _ =>
        pure none
  let uid ←
    match proc <|> account with
    | some uid =>
      pure uid
    | none =>
      match ← idRu with
      | .ok uid =>
        pure uid
      | .error said =>
        throw (IO.userError s!"getuid: /usr/bin/id -ru printed no user id: {said}")
  unless uid < UInt32.size do
    throw (IO.userError s!"getuid: {uid} is no user id")
  realUid.set (some uid.toUInt32)
  return uid.toUInt32

/-- Is stdin a terminal? Thin wrapper over Lean core. -/
def stdinIsTty : IO Bool := do
  (← IO.getStdin).isTty

/-- POSIX `chmod`. Lean core already wraps `chmod(2)` (`lean_chmod`), so
this is core, not our shim. -/
def chmod (path : @& String) (mode : UInt32) : IO Unit := IO.Prim.setAccessRights path mode

/-- Our own pid. Lean core wraps `getpid(2)` (`lean_io_process_get_pid`). -/
def getpid : IO UInt32 := IO.Process.getPID

/-- Whether this host has Linux's `/proc`, once this process has looked. -/
private initialize procProbe : IO.Ref (Option Bool) ←
  IO.mkRef none

/-- Whether this host has Linux's `/proc`, which a process's words and directory are read from:
whether `/proc/self` is a directory, looked at once a process. -/
def procfs : IO Bool := do
  if let some known← procProbe.get then
    return known
  let found ← System.FilePath.isDir "/proc/self"
  procProbe.set (some found)
  return found

/-- What this host keeps from a session's daemon (`Os.Lack.of`): every lack without `/proc`, none
with it. -/
def lacks : IO (List Os.Lack) := return Os.Lack.of (← procfs)

/-- The flags of a descriptor, from the octal `flags:` line of its `/proc/self/fdinfo` entry. -/
private def fdFlags (info : String) : Option Nat :=
  (info.splitOn "\n").findSome? fun line =>
    (line.dropPrefix? "flags:").bind fun rest =>
      let digits := rest.toString.trimAscii.toString
      if !digits.isEmpty && digits.all (fun c => '0' ≤ c && c ≤ '7') then
        some (digits.foldl (fun n c => 8 * n + (c.toNat - '0'.toNat)) 0)
      else none

/-- Close each descriptor from 3 up that this process holds open across exec, as Linux's
`/proc/self/fdinfo` tells, whose flags hold `02000000`, `O_CLOEXEC` on x86 and Arm, for one that
closes on exec: one the process that started this one left open, since linger and Lean's runtime
open each of theirs close-on-exec. A daemon started fresh does it first, so it holds nothing of the
command that started it, of which `spawnDetached` closes 3 to 9 alone; an image an upgrade started
keeps every descriptor, which it adopts. It reads `/proc` itself and runs nothing; on a host without
`/proc` it closes none (`Os.Lack.descriptors`). -/
def closeInherited : IO Unit := do
  unless ← procfs do
    return
  for entry in ← System.FilePath.readDir "/proc/self/fd" do
    let some fd := entry.fileName.toNat? | continue
    if fd < 3 then
      continue
    -- the listing's own descriptor is gone, or its number is this read's, which closes on exec
    let some info := (← (IO.FS.readFile s!"/proc/self/fdinfo/{fd}").toBaseIO).toOption | continue
    if let some flags := fdFlags info then
      if (flags &&& 0o2000000) == 0 then
        close fd.toUInt32

/-- The home of the account linger runs as, as the account database has it: the home of the
entry for the real user id (getpwuid_r(3) of getuid(2)), `""` where there is no entry, it names no
home, its bytes are not UTF-8 or the lookup fails. It reads no environment variable, and every
home linger takes from the account comes from here. -/
def accountHome : IO String := do
  try
    return (String.fromUTF8? (← Boundary.accountHome)).getD ""
  catch _ =>
    return ""

/-- tcgetpgrp(3) on the terminal open on `fd`, a pty master: its foreground process group, or
`none` when it has none or `fd` is no terminal. -/
def foregroundGroup (fd : UInt32) : IO (Option UInt32) := do
  let group ← Boundary.tcgetpgrp fd
  return if 0 < group && group ≤ 0x7FFFFFFF then some group.toNatClampNeg.toUInt32 else none

/-- Whether the terminal open on `fd`, a pty master, echoes what is typed, its termios `ECHO`
flag as the program last set it on its own end (`tcgetattr`): `none` when `fd` is no terminal. -/
def echoOf (fd : UInt32) : IO (Option Bool) := do
  let flag ← Boundary.ttyEcho fd
  return if flag < 0 then none else some (flag == 1)

/-- The settings of the terminal open on `fd`, the bytes of its `struct termios` as tcgetattr(3)
reads them, which `termRestore` puts back. Throws when `fd` is no terminal. -/
def termGet (fd : UInt32) : IO ByteArray := Boundary.termGet fd

/-- What the symbolic link at `path` names, as readlink(2) reads it: `none` when no link is there,
as for a descriptor's link under `/proc` once the descriptor has closed, or when what it names is
4096 bytes long or more, which no socket's link is. Other failures throw. -/
def readLink (path : String) : IO (Option String) := do
  checkCString "readLink path" path
  let target ← Boundary.readLink path
  return if target.isEmpty then none else some target

/-- At most `cap` bytes of what `handle` reads before its end. -/
private def readUpTo (handle : IO.FS.Handle) (cap : Nat) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  while bytes.size < cap do
    let chunk ← handle.read (cap - bytes.size).toUSize
    if chunk.isEmpty then
      break
    bytes := bytes ++ chunk
  return bytes

/-- The words `pid` runs with, as `/proc/<pid>/cmdline` holds them, at most its first 4096 bytes,
read by this process itself: `[]` when they cannot be read, as for a process that has ended, and
on a host without `/proc` (`Os.Lack.words`). A word that is no UTF-8 shows its bytes as U+FFFD, and
one the 4096 bytes cut short shows the part they hold. -/
def cmdlineOf (pid : UInt32) : IO (List String) := do
  discard <| checkPid "cmdlineOf" pid
  unless ← procfs do
    return []
  let bytes ←
    try
      IO.FS.withFile s!"/proc/{pid}/cmdline" .read (readUpTo · 4096)
    catch _ =>
      pure ByteArray.empty
  let words :=
    (bytes.toList.splitOn 0).map fun word =>
      (String.fromUTF8? (ByteArray.mk word.toArray)).getD
        (String.ofList (word.map fun b => if b < 0x80 then Char.ofNat b.toNat else '\uFFFD'))
  -- every word ends with NUL, so the split leaves an empty last piece
  return if words.getLast? == some "" then words.dropLast else words

/-- The directory the process `pid` is in, read by this process itself, which runs nothing for it:
what `/proc/<pid>/cwd` names, whole, since readlink(2) of `/proc` fails rather than cut a path
short (ENAMETOOLONG); `""` when it cannot be read, as for a process that has ended or one this
user may not trace, and on a host without `/proc` (`Os.Lack.directory`). -/
def dirOf (pid : UInt32) : IO String := do
  discard <| checkPid "dirOf" pid
  unless ← procfs do
    return ""
  try
    return (← readLink s!"/proc/{pid}/cwd").getD ""
  catch _ =>
    return ""

/-- What the operating system reports of the foreground of the terminal open on `fd`, a pty
master: the leader of its foreground process group, that process's words and its directory, as
`foregroundGroup`, `cmdlineOf` and `dirOf` read them; `none` when the terminal has no foreground
group or its leader has ended, so that neither its words nor its directory can be read, and on a
host without `/proc`, which this process reads neither from (`Os.Lack.words`). -/
def foreground (fd : UInt32) : IO (Option (UInt32 × List String × String)) := do
  unless ← procfs do
    return none
  let some group ← foregroundGroup fd | return none
  let words ← cmdlineOf group
  let dir ← dirOf group
  return if words.isEmpty && dir.isEmpty then none else some (group, words, dir)

/-- A file of `/proc`, read whole, the bytes of none when it is not there. -/
private def procFile (path : String) : IO ByteArray := do
  try
    IO.FS.readBinFile path
  catch err =>
    match err with
    | .noFileOrDirectory .. =>
      return ByteArray.empty
    | _ =>
      throw err

/-- The inodes of the sockets the process `pid` holds, by the link of each of its descriptors
under `/proc/<pid>/fd`: `none` when the process has ended, whose descriptors are gone. A `/proc`
that is not there, or that will not let this process read the descriptors, throws. -/
private def socketInodes (pid : UInt32) : IO (Option (List Nat)) := do
  let entries ←
    try
      some <$> System.FilePath.readDir s!"/proc/{pid}/fd"
    catch err =>
      match err with
      | .noFileOrDirectory .. =>
        unless ← System.FilePath.pathExists "/proc/self/fd" do
          throw (IO.userError "listening: there is no /proc to read a process's descriptors from")
        pure none
      | _ =>
        throw err
  let some entries := entries | return none
  let mut inodes := []
  for entry in entries do
    if let some inode := (← readLink entry.path.toString).bind Os.Listen.socketInode then
      inodes := inode :: inodes
  return some inodes

/-- What the process `pid` listens on or is bound to, each once (the world claim
`Os.Listen.Reports`): each Unix stream or sequenced-packet socket it holds that listens, by its
path, each Unix datagram socket it holds bound to a path, each TCP socket that listens, by its port,
and each UDP socket bound to a port; nothing for a process that has ended. On Linux it reads the
inode of each socket the process holds from its descriptors' links under `/proc/<pid>/fd`, and
each socket's endpoint from the tables of its network namespace, `/proc/<pid>/net/unix`, `tcp`,
`tcp6`, `udp` and `udp6` (`Os.Listen.unixRows`, `tcpRows` and `udpRows`), so a socket it holds
from another namespace goes unreported, and a Unix path that holds a newline before words that
read as a table's row reads cut short. On macOS it is libproc's report of each descriptor
(`Os.Listen.ofReport`), untested there. A process of another user's throws. -/
def listening (pid : UInt32) : IO (List Os.Listen.Endpoint) := do
  let ⟨valid⟩ ← checkPid "listening" pid
  if System.Platform.isOSX then
    return ((← Boundary.socketsOf pid valid).toList.filterMap Os.Listen.ofReport).eraseDups
  let some held ← socketInodes pid | return []
  if held.isEmpty then
    return []
  let net := s!"/proc/{pid}/net"
  let rows :=
    Os.Listen.unixRows (← procFile s!"{net}/unix") ++
      Os.Listen.tcpRows (← procFile s!"{net}/tcp") ++
      Os.Listen.tcpRows (← procFile s!"{net}/tcp6") ++
      Os.Listen.udpRows (← procFile s!"{net}/udp") ++
      Os.Listen.udpRows (← procFile s!"{net}/udp6")
  return Os.Listen.report held rows

/-- Machine hostname; empty only if the platform call fails. -/
def gethostname : IO String := do
  try
    Std.Async.System.getHostName
  catch _ =>
    pure ""

/-- Sleep `ms` between the looks of a wait with no deadline. Only the waits named at its uses
take it (`scripts/gates.sh`), each on something that ends without waiting on its waiter: a process
that stopped itself until it is continued, a talk's program, whose input closed or which was
killed, and a session's program that `linger kill` asked to end, which says that it waits. -/
def pause (ms : Nat) : IO Unit := IO.sleep ms.toUInt32

/-- How much of each of a tool's outputs linger keeps: 64 KiB. -/
def Tool.cap : Nat := 64 * 1024

/-- What a tool gave that ended within its patience (`Tool.run`). -/
structure Tool.Ran where
  /-- Its exit status, 128 + N when signal N ended it. -/
  status : UInt32
  /-- What it wrote to its standard output, at most `Tool.cap` bytes of it. -/
  out : ByteArray
  /-- What it wrote to its standard error, at most `Tool.cap` bytes of it. -/
  err : ByteArray

/-- Read `handle` to its end, keeping at most `cap` bytes of it: past them it reads on and keeps
nothing more, so that the tool never waits on a full pipe. -/
private def Tool.drain (handle : IO.FS.Handle) (cap : Nat) : IO ByteArray := do
  let mut kept := ByteArray.empty
  while true do
    let chunk ← handle.read 4096
    if chunk.isEmpty then
      break
    if kept.size < cap then
      kept := kept ++ chunk.extract 0 (cap - kept.size)
  return kept

/-- Run the tool at the absolute path `exe` with `args`, in `/`, with this process's environment
as `env` changes it, its standard input `/dev/null`, or with `terminal` this process's own, as
`stty` sets the terminal it reads, and both outputs on pipes, in this process's group and session:
what it gave, once it has ended and both its outputs have closed within `patienceMs`. A tool still
running then is killed (SIGKILL) while it is unreaped, so the kill reaches no other process, and
reaped, so that nothing it was asked happens after linger gave it up, and the call gives `none`,
as it does when its outputs stay open past the deadline; a tool that SIGKILL leaves running for a
second more, as one stuck in the kernel, is left to a task that reaps it, where one can start. It
throws, starting nothing, when no thread can start to read its outputs (`dedicated`), and, once the
tool is killed and reaped, when one could before it started and not after. -/
def Tool.run (exe : String) (args : Array String) (env : Array (String × Option String) := #[])
    (patienceMs : Nat := Os.Tool.patienceMs) (terminal : Bool := false) : IO (Option Tool.Ran) := do
  unless exe.startsWith "/" do
    throw (IO.userError s!"Tool.run: {exe} is not an absolute path")
  checkCommand "Tool.run" exe args
  unless ← threadRoom do
    throw (← noThread s!"Tool.run for {exe}")
  let child ←
    IO.Process.spawn
        { cmd := exe, args, cwd := some (System.FilePath.mk "/"), env,
          stdin := if terminal then .inherit else .null, stdout := .piped, stderr := .piped }
  let drains ←
    (do
          let out ← dedicated "Tool.run" (Tool.drain child.stdout Tool.cap)
          let err ← dedicated "Tool.run" (Tool.drain child.stderr Tool.cap)
          return (out, err)).toBaseIO
  let (out, err) ←
    match drains with
    | .ok both =>
      pure both
    | .error failure =>
      -- no thread reads one of its outputs: the tool is killed while it is unreaped, then reaped
      try
        child.kill
      catch _ =>
        pure ()
      discard <| child.wait.toBaseIO
      throw failure
  let deadline := (← monotonicMs) + patienceMs
  let mut exited ← child.tryWait
  while exited.isNone do
    unless ← nap deadline 5 do
      break
    exited ← child.tryWait
  let some status := exited |
    do
      try
        child.kill
      catch _ =>
        pure ()
      let reaped := (← monotonicMs) + 1000
      let mut gone := (← child.tryWait).isSome
      while !gone do
        unless ← nap reaped 5 do
          break
        gone := (← child.tryWait).isSome
      unless gone do
        discard <| (dedicated "Tool.run" child.wait).toBaseIO
      return none
  while !((← IO.hasFinished out) && (← IO.hasFinished err)) do
    unless ← nap deadline 5 do
      return none
  let some out := (← IO.wait out).toOption | return none
  let some err := (← IO.wait err).toOption | return none
  return some { status, out, err }

/-- The directory the process `pid` is in, as a command tells it: `dirOf`'s on a host with
`/proc`; on one without, as macOS, what `/usr/sbin/lsof` reports of the process's `cwd`, when it
answers within `Tool.patienceMs` and what it reports is a directory's absolute path shorter than
1023 bytes, since libproc, which lsof reads there, cuts a longer path short. `""` when neither
tells it, as for a process that has ended or one of another user's. lsof prints a name it cannot
print whole escaped, as one with a byte the locale does not print, which then names no
directory. A daemon never asks it, since a daemon runs no tool (`scripts/gates.sh`). -/
def getcwdOf (pid : UInt32) : IO String := do
  discard <| checkPid "getcwdOf" pid
  if ← procfs then
    return ← dirOf pid
  let ran ←
    try
      Tool.run "/usr/sbin/lsof" #["-b", "-w", "-a", "-p", toString pid, "-d", "cwd", "-Fn"]
    catch _ =>
      pure none
  let some ran := ran | return ""
  let lines := ((String.fromUTF8? ran.out).getD "").splitOn "\n"
  let named : Option String := lines.findSome? fun line => (line.dropPrefix? "n").map (·.toString)
  let some name := named | return ""
  unless name.startsWith "/" && name.utf8ByteSize < 1023 && (← System.FilePath.isDir name) do
    return ""
  return name

/-- Signals a process catches instead of letting them end it at once, so that it cleans up first,
as a client hands its terminal back, and then ends as the signal ends a program that does not
catch it (`raiseSignal`): each signal's waiter, from Lean core's `Std.Async`, and the task that
resolves, with the signal's number, when the signal comes. -/
structure Watched where
  /-- Each watched signal's waiter and the task its signal resolves. -/
  waiters : Array (Std.Async.Signal.Waiter × Std.Async.AsyncTask Int) := #[]

/-- The signals that end an interactive program, which hands its terminal back first, as it does
when it leaves by itself: SIGTERM, as a logout sends, SIGHUP, as a closed window sends, and
SIGINT, which a terminal in raw mode never sends for ^C. -/
def handbackSignals : List Std.Async.Signal := [.sigterm, .sighup, .sigint]

/-- Start catching one signal: its waiter, and the task that resolves when it comes. A waiter that
starts and cannot wait is stopped. -/
private def watchOne (signal : Std.Async.Signal) :
    IO (Std.Async.Signal.Waiter × Std.Async.AsyncTask Int) := do
  let waiter ← Std.Async.Signal.Waiter.mk signal true
  try
    return (waiter, ← waiter.wait)
  catch err =>
    waiter.stop
    throw err

/-- Catch `signals` until `Watched.stop`: each, when it comes, resolves its task instead of taking
its default action. A signal that cannot be watched keeps its default action. -/
def watch (signals : List Std.Async.Signal) : IO Watched := do
  let mut waiters := #[]
  for signal in signals do
    if let .ok watched← (watchOne signal).toBaseIO then
      waiters := waiters.push watched
  return { waiters }

/-- The first of the watched signals that has come, in the order `watch` was given them, by the
number the operating system gave it: `none` while none has. A caller that ends on a signal says
which one, so that it ends as that signal, and no other, ends a program. -/
def Watched.came (w : Watched) : IO (Option UInt8) := do
  for (_, task) in w.waiters do
    if (← task.getState) == IO.TaskState.finished then
      if let .ok number← IO.wait task then
        if 0 < number && number < 256 then
          return some number.toNat.toUInt8
  return none

/-- Stop catching the watched signals, which take their default actions again. Never throws, so
a cleanup that ends with it cannot lose what follows. -/
def Watched.stop (w : Watched) : IO Unit := do
  for (waiter, _) in w.waiters do
    try
      waiter.stop
    catch _ =>
      pure ()

/-- Run `body` catching `signals`, as `watch` does, and stop catching them once it has ended,
however it ended, so that what `body` cleans up it cleans up with the signals still caught. The
result is `body`'s, or the error it threw, unless one of the signals came before they took their
default actions again, even after `body` had decided: then it is `stopped` with the first that
came, as `Watched.came` says, so a signal that comes is never lost. -/
def watching {α : Type} (signals : List Std.Async.Signal) (stopped : UInt8 → α)
    (body : Watched → IO α) : IO α := do
  let watched ← watch signals
  let result ← (body watched).toBaseIO
  watched.stop
  if let some signal← watched.came then
    return stopped signal
  IO.ofExcept result

/-- The resizes of this process's terminal, as SIGWINCH tells them: the signal a terminal's driver
sends its foreground process group once its size has changed, which takes no action by default,
and which a program that paints a screen reads as a sign to paint all of it again, at the size the
terminal has by then, even after a resize that ended at the size it began at, since the terminal
may have changed its screen as it resized (`Resizes.came`). -/
structure Resizes where
  /-- SIGWINCH's waiter, which goes on listening once it has heard one, and the task that the first
  SIGWINCH not yet told resolves: `none` where SIGWINCH cannot be heard. -/
  waiter : Option (Std.Async.Signal.Waiter × IO.Ref (Std.Async.AsyncTask Int)) := none

/-- Whether this process hears SIGWINCH, so that `Resizes.came` tells each resize: where it does
not, a caller sees a resize only as a change of its terminal's size. -/
def Resizes.heard (r : Resizes) : Bool := r.waiter.isSome

/-- Hear SIGWINCH until `Resizes.stop`: each that comes is told by `Resizes.came` instead of taking
its default action, none. A process that cannot hear it hears none (`Resizes.heard`). Never
throws. -/
def resizes : IO Resizes := do
  match ← (watchOne .sigwinch).toBaseIO with
  | .ok (waiter, task) =>
    return { waiter := some (waiter, ← IO.mkRef task) }
  | .error _ =>
    return {}

/-- Whether SIGWINCH came since the last call, or since `resizes` began to hear it: however many
came meanwhile are told once, so a caller paints its screen once for them, at the size it reads of
its terminal after the call, the size the last of them left. Always `false` where SIGWINCH is not
heard (`Resizes.heard`). -/
def Resizes.came (r : Resizes) : IO Bool := do
  let some (waiter, task) := r.waiter | return false
  if (← (← task.get).getState) != IO.TaskState.finished then
    return false
  -- the next task, which a SIGWINCH that came once the last task had resolved resolves at once:
  -- told with the last, it gives way to the task of the next SIGWINCH to come
  let mut next ← waiter.wait
  if (← next.getState) == IO.TaskState.finished then
    next ← waiter.wait
  task.set next
  return true

/-- Stop hearing SIGWINCH, which takes its default action, none, again. Never throws, so a cleanup
that ends with it cannot lose what follows. -/
def Resizes.stop (r : Resizes) : IO Unit := do
  if let some (waiter, _) := r.waiter then
    try
      waiter.stop
    catch _ =>
      pure ()

/-- End this process as `signal` ends a program that does not catch it, once nothing in it catches
the signal any more, as after `Watched.stop`: flush standard output and standard error, then send
the signal to this process, so that whoever waits for the process sees the signal itself, as a
program that catches a signal to clean up ends once it has. Returns only when the signal does not
end the process, as when it is blocked or ignored. -/
def raiseSignal (signal : UInt8) : IO Unit := do
  try
    (← IO.getStdout).flush
    (← IO.getStderr).flush
  catch _ =>
    pure ()
  kill (← getpid) signal.toUInt32

/-- Unix epoch seconds — `created` timestamps in listings. -/
def realtimeS : IO UInt64 := do
  return UInt64.ofNat (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

/-- Standard input's descriptor. -/
def stdinFd : UInt32 := 0

/-- Standard output's descriptor. -/
def stdoutFd : UInt32 := 1

/-- Standard error's descriptor. -/
def stderrFd : UInt32 := 2

/-- SIGTTOU, with which a terminal's driver stops a process in its background that sets the
terminal: 22 on Linux and on macOS. -/
private def sigttou : UInt32 := 22

/-- What Linux's `/proc/<pid>/stat`, or a thread's `/proc/<pid>/task/<tid>/stat`, states of its
process or thread after its name (`procStat`). -/
structure ProcStat where
  /-- Its state, a letter: `R` running, `S` and `D` asleep, `T` stopped by a signal, `t` stopped by
  a tracer, `Z` ended and not yet reaped and `X` being reaped, among others. -/
  state : String
  /-- Its parent's id. -/
  parent : Nat
  /-- Its process group. -/
  group : Nat
  /-- Its session. -/
  session : Nat
  /-- Its controlling terminal's device number, as Linux packs it, the major in bits 8 to 19
  and the minor in bits 0 to 7 and 20 to 31: 0 for none. -/
  terminal : Nat
  deriving Repr, DecidableEq

/-- The index `N` of the terminal `/dev/pts/N` that is the controlling terminal of the process a
stat states, by its device number: major 136, Linux's for every terminal of `/dev/pts`, whose minor
is `N`; `none` for no terminal or a terminal of another kind. -/
def ProcStat.pts (s : ProcStat) : Option Nat :=
  if (s.terminal >>> 8) &&& 0xFFF == 136 then
    some ((s.terminal &&& 0xFF) ||| ((s.terminal >>> 12) &&& 0xFFF00))
  else none

/-- What a Linux `/proc/<pid>/stat` states of its process after the process's name, which may hold
any byte and ends at the line's last `)`. -/
private def statFields (stat : String) : Option ProcStat :=
  match stat.splitOn ")" with
  | [] | [_] => none
  | pieces =>
    match ((pieces.getLast?.getD "").splitOn " ").filter (· != "") with
    | state :: parent :: group :: session :: terminal :: _ => do
      return { state, parent := ← parent.toNat?, group := ← group.toNat?,
               session := ← session.toNat?, terminal := ← terminal.toNat? }
    | _ => none

/-- What the stat file at `path` states (`statFields`): `none` when it tells nothing, as of a
process or thread that has ended. -/
private def statAt (path : String) : IO (Option ProcStat) := do
  match ← (IO.FS.readFile path).toBaseIO with
  | .ok text =>
    return statFields text
  | .error _ =>
    return none

/-- What Linux's `/proc/<pid>/stat` states of the process `pid` (`statFields`): `none` when it
tells nothing, as of a process that has ended. -/
private def statOf (pid : Nat) : IO (Option ProcStat) := statAt s!"/proc/{pid}/stat"

/-- What Linux's `/proc/<pid>/stat` states of the process `pid`: `none` when it tells nothing, as of
a process that has ended and been reaped, and on a host without `/proc`. -/
def procStat (pid : UInt32) : IO (Option ProcStat) := do
  discard <| checkPid "procStat" pid
  statOf pid.toNat

/-- The process group `pgid`'s processes, by `/proc`, in no order: none on a host without it. -/
def groupMembers (pgid : UInt32) : IO (List UInt32) := do
  let .ok (.found names) ← (listFound "/proc").toBaseIO | return []
  let mut found := []
  for name in names do
    let some pid := name.toNat? | continue
    if (← statOf pid).any (·.group == pgid.toNat) then
      found := pid.toUInt32 :: found
  return found

/-- The state of each thread of the process `pid`, by `/proc/<pid>/task/<tid>/stat`, in no order:
`none` when none can be read, as of a process that has ended and been reaped, and on a host
without `/proc`. A thread that ends while they are read is left out. -/
def threadStates (pid : UInt32) : IO (Option (List String)) := do
  discard <| checkPid "threadStates" pid
  let some entries := (← (System.FilePath.readDir s!"/proc/{pid}/task").toBaseIO).toOption
    | return none
  let mut states := []
  for entry in entries do
    if let some stat← statAt s!"{entry.path}/stat" then
      states := stat.state :: states
  return if states.isEmpty then none else some states

/-- The user ids of the process `pid`, as its `/proc/<pid>/status` states them: the real, the
effective, the saved and the filesystem one; `none` when they cannot be read, as of a process that
has ended and been reaped, and on a host without `/proc`. -/
def userIds (pid : UInt32) : IO (Option (List Nat)) := do
  discard <| checkPid "userIds" pid
  let some status := (← (IO.FS.readFile s!"/proc/{pid}/status").toBaseIO).toOption | return none
  let ids := statusUids status
  return if ids.isEmpty then none else some ids

/-- Each descriptor the process `pid` holds and what its link under `/proc/<pid>/fd` names, in no
order: `none` when they cannot be listed, as for a process that has ended, one this user may not
trace, and on a host without `/proc`. A descriptor that closes while they are read is left out. -/
def descriptors (pid : UInt32) : IO (Option (List (Nat × String))) := do
  discard <| checkPid "descriptors" pid
  let some entries := (← (System.FilePath.readDir s!"/proc/{pid}/fd").toBaseIO).toOption
    | return none
  let mut held := []
  for entry in entries do
    let some fd := entry.fileName.toNat? | continue
    if let some link := (← (readLink entry.path.toString).toBaseIO).toOption.join then
      held := (fd, link) :: held
  return some held

/-- The index `N` of the terminal `/dev/pts/N` whose master the descriptor `fd` of the process `pid`
holds, by the `tty-index:` line of `/proc/<pid>/fdinfo/<fd>`, which Linux writes for a master
alone, opened by `/dev/ptmx` or `/dev/pts/ptmx`, which its link names: `none` for a descriptor that
holds no master, one that has closed, a process that has ended or one this user may not trace, and
on a host without `/proc`. -/
def masterIndex (pid : UInt32) (fd : Nat) : IO (Option Nat) := do
  discard <| checkPid "masterIndex" pid
  let some link := (← (readLink s!"/proc/{pid}/fd/{fd}").toBaseIO).toOption.join | return none
  unless link == "/dev/ptmx" || link == "/dev/pts/ptmx" do
    return none
  let some info := (← (IO.FS.readFile s!"/proc/{pid}/fdinfo/{fd}").toBaseIO).toOption
    | return none
  return (info.splitOn "\n").findSome? fun line =>
      (line.dropPrefix? "tty-index:").bind (·.toString.trimAscii.toString.toNat?)

/-- Each descriptor of the process `pid` that holds a pseudo-terminal's master, with the index of
its terminal (`masterIndex`): `none` when its descriptors cannot be listed (`descriptors`). -/
def masters (pid : UInt32) : IO (Option (List (Nat × Nat))) := do
  let some held ← descriptors pid | return none
  let mut found := []
  for (fd, _) in held do
    if let some index← masterIndex pid fd then
      found := (fd, index) :: found
  return some found

/-- The inode of the socket the descriptor `fd` of the process `pid` holds, by its link under
`/proc/<pid>/fd`: `none` for a descriptor that holds no socket, one that has closed, a process that
has ended or one this user may not trace, and on a host without `/proc`. -/
def socketOf (pid : UInt32) (fd : Nat) : IO (Option Nat) := do
  discard <| checkPid "socketOf" pid
  return (← (readLink s!"/proc/{pid}/fd/{fd}").toBaseIO).toOption.join.bind Os.Listen.socketInode

/-- Each descriptor of the process `pid` that holds a Unix stream or sequenced-packet socket that
listens at `path`, with the socket's inode, by the socket table of the process's network namespace,
`/proc/<pid>/net/unix`, which names a socket by the path it was bound to as it was given
(`Os.Listen.unixRows`): `none` when its descriptors cannot be listed (`descriptors`). -/
def listenersAt (pid : UInt32) (path : String) : IO (Option (List (Nat × Nat))) := do
  let some held ← descriptors pid | return none
  let table ← (procFile s!"/proc/{pid}/net/unix").toBaseIO
  let rows := Os.Listen.unixRows (table.toOption.getD ByteArray.empty)
  let listening := (rows.filter (·.endpoint == some (.unix path true))).map (·.inode)
  let listener (fd : Nat) (link : String) : Option (Nat × Nat) :=
    (Os.Listen.socketInode link).bind fun inode =>
      if listening.contains inode then some (fd, inode) else none
  return some (held.filterMap fun (fd, link) => listener fd link)

/-- Why the system gave no descriptor of another process or of what one holds. -/
inductive Withheld where
  /-- The process has ended, or the file asked for is gone. -/
  | gone
  /-- This system has no such call, as Linux before 5.3, for a pidfd, or 5.6, for a descriptor
  another process holds, and macOS. -/
  | unsupported
  /-- This process may not ask it, as of another user's process, or of a process that is not its
  descendant where Yama's ptrace scope is 1 or more. -/
  | denied
  /-- The process holds no such descriptor. -/
  | missing
  /-- Any other failure, in the system's words. -/
  | failed (words : String)
  deriving Repr, DecidableEq

/-- Why the shim gave nothing, by the kind its C side tells and the system's words. -/
private def withheldOf (kind : UInt8) (words : String) : Withheld :=
  match kind with
  | 0 => .gone
  | 1 => .unsupported
  | 2 => .denied
  | 3 => .missing
  | _ => .failed words

/-- A descriptor the shim returned, or why there is none, by the kind its C side tells. -/
private def withheld : Except (UInt8 × String) UInt32 → Except Withheld UInt32
  | .ok fd => .ok fd
  | .error (kind, words) => .error (withheldOf kind words)

/-- A pidfd: a descriptor of this process that refers to one process alone, for as long as it is
open (`pidfdOpen`). -/
structure Pidfd where
  /-- The id the process had when the descriptor was opened, which another process may hold once
  this one has ended and been reaped. -/
  pid : UInt32
  /-- The descriptor. -/
  fd : UInt32
  deriving Repr, DecidableEq

/-- A pidfd of the process `pid`, pidfd_open(2), which closes on exec: a signal through it
(`Pidfd.signal`) reaches that process alone, or none once it has ended, whatever process holds its
id then, and it polls readable once the process has ended (`Pidfd.ended`). While it reports its
process not yet reaped (`Pidfd.alive`), no other process holds the id, so what `/proc/<pid>` told
before that report was of this process. Linux before 5.3 and macOS have none (`unsupported`). -/
def pidfdOpen (pid : UInt32) : IO (Except Withheld Pidfd) := do
  let ⟨valid⟩ ← checkPid "pidfdOpen" pid
  return (withheld (← Boundary.pidfdOpen pid valid)).map fun fd => { pid, fd }

/-- Send `sig` to the pidfd's process, pidfd_send_signal(2): `true` once sent, `false` once that
process has ended and been reaped, which no signal reaches; other failures throw, as for a process
this user may not signal and on macOS. -/
def Pidfd.signal (p : Pidfd) (sig : UInt32) : IO Bool := Boundary.pidfdSignal p.fd sig

/-- Whether the pidfd's process has not been reaped yet, signal 0 through the pidfd: while it has
not, no other process holds its id, even once it has ended. -/
def Pidfd.alive (p : Pidfd) : IO Bool := p.signal 0

/-- Whether the pidfd's process has ended, every thread of it: whether the pidfd polls readable. -/
def Pidfd.ended (p : Pidfd) : IO Bool := do
  return (← poll #[p.fd] #[POLLIN] 0).any (· &&& POLLIN != 0)

/-- Wait until the pidfd's process has ended (`Pidfd.ended`) or the monotonic clock passes
`deadline`, and say whether it ended. -/
def Pidfd.endsBy (p : Pidfd) (deadline : Nat) : IO Bool := do
  repeat
    if ← p.ended then
      return true
    unless ← nap deadline 10 do
      return ← p.ended
  return false

/-- A descriptor in this process of the open file that the descriptor `fd` of the pidfd's process
holds, pidfd_getfd(2), which closes on exec: the same open file, whose offset, status flags and
`flock(2)` lock the two descriptors share, and which stays open while either holds it. The system
gives one only of a process this one may trace, of this user, and, where Yama's ptrace scope is 1
or more, a descendant (`denied`); Linux before 5.6 and macOS have none (`unsupported`). -/
def Pidfd.takeFd (p : Pidfd) (fd : UInt32) : IO (Except Withheld UInt32) := do
  return withheld (← Boundary.pidfdGetfd p.fd fd)

/-- Close the pidfd. -/
def Pidfd.close (p : Pidfd) : IO Unit := Os.Shell.close p.fd

/-- The number of SIGSTOP, which stops a process and which no process can catch, ignore or block:
19 on Linux, 17 on macOS. -/
def sigstop : UInt32 := if System.Platform.isOSX then 17 else 19

/-- The number of SIGCONT, which continues a stopped process: 18 on Linux, 19 on macOS. -/
def sigcont : UInt32 := if System.Platform.isOSX then 19 else 18

/-- The number of SIGKILL, which ends a process and which no process can catch, ignore or block: 9
on Linux and macOS. -/
def sigkill : UInt32 := 9

/-- A process held for signals once it was judged to be the one meant (`pin`): with a pidfd opened
before the judgement, where the host has pidfds, so that a signal reaches the process judged or
none, whatever process holds its id later; elsewhere with the judgement, made again before each
signal (`Pin.signal`). -/
structure Pin where
  /-- The id the process had when it was pinned. -/
  pid : UInt32
  /-- The pidfd opened before the judgement, where the host has pidfds. -/
  pidfd : Option Pidfd
  /-- The judgement: whether the process that holds `pid` now is the one meant. -/
  judge : IO Bool

/-- Whether `action` answered `true`, a throw counting as `false`. -/
private def holds (action : IO Bool) : IO Bool := do
  try
    action
  catch _ =>
    return false

/-- Whether `first` answered `true` and then `next` did, `next` asked only once `first` has, a throw
counting as `false`. -/
private def holdsThen (first next : IO Bool) : IO Bool := do
  try
    if ← first then
      next
    else
      return false
  catch _ =>
    return false

/-- Pin the process `pid` once `judge` says it is the one meant: open a pidfd of it first, then
judge it, then ask through the pidfd whether its process has not been reaped yet (`Pidfd.alive`),
since until it is no other process holds the id, so that what the judgement read was of the pinned
process. `none`, with nothing left open, when the judgement refuses or throws, or the process has
been reaped, before the judgement or during it. A host without pidfds (`unsupported`: macOS, Linux
before 5.3) gives a pin without one, once the judgement holds and kill(2)'s signal 0 then finds the
pid (`alive`), between which another process could take the id. -/
def pin (pid : UInt32) (judge : IO Bool) : IO (Option Pin) := do
  match ← pidfdOpen pid with
  | .ok fd =>
    if ← holdsThen judge fd.alive then
      return some { pid, pidfd := some fd, judge }
    fd.close
    return none
  | .error .unsupported =>
    if ← holdsThen judge (alive pid) then
      return some { pid, pidfd := none, judge }
    return none
  | .error _ =>
    return none

/-- Send `sig` to the pinned process, and say whether it was sent: through its pidfd, which reaches
it alone, and nothing once it has been reaped (`Pidfd.signal`); without one, by kill(2) of its pid
once its judgement holds again, between which another process could take the id, the window a host
without pidfds leaves. -/
def Pin.signal (p : Pin) (sig : UInt32) : IO Bool := do
  match p.pidfd with
  | some fd =>
    fd.signal sig
  | none =>
    unless ← holds p.judge do
      return false
    kill p.pid sig
    return true

/-- Whether the pinned process has not been reaped yet: signal 0 through its pidfd, or, without
one, its judgement and then kill(2)'s signal 0 (`alive`). -/
def Pin.alive (p : Pin) : IO Bool := do
  match p.pidfd with
  | some fd =>
    holds fd.alive
  | none =>
    holdsThen p.judge (Os.Shell.alive p.pid)

/-- Close the pin's pidfd, if it has one. -/
def Pin.close (p : Pin) : IO Unit := do
  if let some fd := p.pidfd then
    fd.close

/-- `f` with the process `pid` pinned (`pin`), the pin closed once `f` returns or throws: `none`
when `pin` gives none, and then `f` does not run. -/
def withPin {α : Type} (pid : UInt32) (judge : IO Bool) (f : Pin → IO α) : IO (Option α) := do
  let some p ← pin pid judge | return none
  try
    return some (← f p)
  finally
    p.close

/-- The hexadecimal number on the line of a Linux `/proc/self/status` that begins with `key`, as it
writes each of a process's signal masks, in lowercase. -/
private def statusHex (status key : String) : Option Nat :=
  (status.splitOn "\n").findSome? fun line =>
    (line.dropPrefix? key).bind fun rest =>
      let digits := rest.toString.trimAscii.toString
      let digit (c : Char) : Option Nat :=
        if c.isDigit then some (c.toNat - '0'.toNat)
        else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
      if digits.isEmpty then none
      else digits.foldl (fun n c => n.bind fun n => (digit c).map (16 * n + ·)) (some 0)

/-- What `/bin/ps` prints of this process's `field`, a number, when it answers within
`Tool.patienceMs`: on a host without `/proc`, as macOS. -/
private def psNumber (field : String) : IO (Option Nat) := do
  let some ran ← Tool.run "/bin/ps" #["-o", s!"{field}=", "-p", toString (← getpid)] | return none
  if ran.status != 0 then
    return none
  return ((String.fromUTF8? ran.out).getD "").trimAscii.toString.toNat?

/-- This process's process group, once this process has read it (`ownGroup`). -/
private initialize groupProbe : IO.Ref (Option UInt32) ←
  IO.mkRef none

/-- This process's process group, read once a process, since no process of linger calls
setpgid(2) or setsid(2) on itself: the one Linux's `/proc/self/stat` states, and on a host without
`/proc`, as macOS, the one `/bin/ps` prints. Throws when neither tells. -/
private def ownGroup : IO UInt32 := do
  if let some group← groupProbe.get then
    return group
  let group ←
    if ← procfs then
      pure ((← statOf (← getpid).toNat).map (·.group))
    else
      psNumber "pgid"
  let some group := group.filter (fun g => 0 < g && g ≤ 0x7FFFFFFF)
    | throw (IO.userError "ownGroup: neither /proc nor /bin/ps tells this process's group")
  groupProbe.set (some group.toUInt32)
  return group.toUInt32

/-- Whether SIGTTOU sent to `group`, this process's process group, stops this process, which the
kernel asks before tcsetattr(3) signals a process in its terminal's background (Linux's
`tty_check_change`, XNU's `ttioctl`): the signal is neither ignored nor blocked, nor caught, and
the group is not orphaned, since a member has its parent in another group of the same session,
which can continue it. On Linux `/proc/thread-self/status` tells the signal's disposition and the
mask of the calling thread, which the kernel reads as this process sets the terminal (`stty`), and
the members looked at are this process and its ancestors in its group. On a host
without `/proc`, as macOS, `/bin/ps` tells only the group's job control count (`jobc`), naught
when the group is orphaned: Apple's `ps` builds no keyword for what a process ignores, and XNU's
`kinfo_proc` holds no thread's mask. -/
private def ttouStops (group : UInt32) : IO Bool := do
  unless ← procfs do
    return (← psNumber "jobc").any (0 < ·)
  let status ←
    try
      IO.FS.readFile "/proc/thread-self/status"
    catch _ =>
      IO.FS.readFile "/proc/self/status"
  let bit := 1 <<< (sigttou.toNat - 1)
  for key in ["SigBlk:", "SigIgn:", "SigCgt:"] do
    let some mask := statusHex status key | return false
    if mask &&& bit != 0 then
      return false
  let me := (← getpid).toNat
  let some own ← statOf me | return false
  let mut member := me
  let mut seen : List Nat := []
  while !seen.contains member do
    seen := member :: seen
    let some stat ← statOf member | return false
    let some above ← statOf stat.parent | return false
    if above.group != group.toNat then
      return above.session == own.session
    member := stat.parent
  return false

/-- Send SIGTTOU to `group`, this process's own, as the kernel sends it before tcsetattr(3) in a
terminal's background, and on Linux return once this process has been continued, which it sees as
SIGCONT, or once the signal no longer stops it (`ttouStops`), as when its group has been orphaned
meanwhile. Linux gives a signal sent to a process first to the process's main thread, on which
Lean's runtime waits for the thread that runs `main`, so the thread that sent it runs on until the
stop reaches it: without the wait it would look at the terminal again before it stopped, and once
continued act on what it saw then. XNU stops a process as the signal is sent, the sender with it. -/
private def stopSelf (group : UInt32) : IO Unit := do
  let send : IO Unit :=
    if 1 < group then discard <| signalGroup group sigttou
    else do
      kill (← getpid) sigttou
  unless ← procfs do
    send
    return
  let waiter ← Std.Async.Signal.Waiter.mk .sigcont false
  try
    let continued ← waiter.wait
    send
    while (← continued.getState) != IO.TaskState.finished do
      unless ← ttouStops group do
        return
      pause 10
  finally
    waiter.stop

/-- Return once this process may set the terminal open on `fd` as tcsetattr(3) lets a process set
it: at once when the terminal is not its controlling terminal or has no foreground process group
(`foregroundGroup` is `none`), and when the terminal's foreground group is this process's own.
Otherwise this process is in the terminal's background, and it stops as tcsetattr would have
stopped it, by SIGTTOU to its whole group, as the kernel sends it, and looks again once it is
continued (`stopSelf`), so that a shell's `bg` stops it again and its `fg` lets it go on. When the
signal would not stop it (`ttouStops`), it returns, and what then happens is the kernel's, as for
tcsetattr: a setting goes through when SIGTTOU is ignored or blocked, and fails with EIO in an
orphaned group, which no shell can continue. On a host without `/proc`, which
tells no mask, it stops at most once, and stops its whole group even when it ignores or blocks
SIGTTOU, where the kernel would stop none of the group's other members: sent to this process
alone, the signal would stop it, when it neither ignores nor blocks it, and leave the rest of a
background pipeline running, a job that bash's and zsh's `fg` wait on without continuing it. -/
private def holdForeground (fd : UInt32) : IO Unit := do
  let me ← getpid
  let mut stopped := false
  while true do
    let some front ← foregroundGroup fd | return
    if front == me then
      return
    let own ← ownGroup
    if front == own || (stopped && !(← procfs)) then
      return
    unless ← ttouStops own do
      return
    stopped := true
    stopSelf own

/-- Run `/bin/stty` with `args` on the terminal open on this process's standard input, once this
process may set it (`holdForeground`) and has set it as it found it, at once, as the kernel lets
this process set its terminal, with this process's own disposition and mask of SIGTTOU, stopping
it in its terminal's background and failing with EIO in an orphaned group (`Boundary.termSet`):
what it printed. `stty` runs by `/bin/sh`, which ignores SIGTTOU for it, since Lean's runtime
starts a program with every signal at its default action, and `stty` would then be stopped where
this process, which ignores or blocks the signal, may set its terminal. Throws with what it said
when it fails, and when it does not end within `Tool.patienceMs`. -/
private def stty (args : Array String) : IO String := do
  holdForeground stdinFd
  Boundary.termSet stdinFd (← termGet stdinFd)
  let hung := IO.userError s!"stty did not end within {Os.Tool.patienceMs} ms"
  let some ran ←
    Tool.run "/bin/sh" (#["-c", "trap '' TTOU; exec /bin/stty \"$@\"", "sh"] ++ args) (terminal :=
        true) | throw hung
  unless ran.status == 0 do
    let said := ((String.fromUTF8? ran.err).getD "").trimAscii.toString
    throw (IO.userError s!"stty exited {ran.status}: {said}")
  return (String.fromUTF8? ran.out).getD ""

/-- A terminal's settings as `termRaw` found them, which `termRestore` puts back: the bytes of its
`struct termios` (`termGet`). -/
structure TermState where
  /-- The bytes of its `struct termios`, as tcgetattr(3) read them. -/
  saved : ByteArray

/-- The operands that put a terminal in raw mode as cfmakeraw(3) does, its reads returning once a
byte has come: on macOS `raw`, which calls it (Apple's adv_cmds, `f_raw`); elsewhere the flags
glibc's clears, and its character size, one by one, since GNU's `raw` leaves echo on. -/
private def rawOperands : Array String :=
  if System.Platform.isOSX then #["raw"]
  else
    #["-ignbrk", "-brkint", "-parmrk", "-istrip", "-inlcr", "-igncr", "-icrnl", "-ixon", "-opost",
      "-echo", "-echonl", "-icanon", "-isig", "-iexten", "-parenb", "cs8", "min", "1", "time", "0"]

/-- Put the terminal open on standard input, `fd`, in raw mode as cfmakeraw(3) does
(`rawOperands`), and return what its settings were: tcgetattr(3)'s (`termGet`), then `/bin/stty`
with the raw operands, each once this process may set the terminal (`holdForeground`), so that in
the terminal's background it stops, as tcsetattr(3) would have stopped it, until it is brought to
the foreground. Linux's `stty` sets a terminal once it has written what it was given (TCSADRAIN),
macOS's at once. Throws when `fd` is not standard input, which `stty` sets, when `fd` is no
terminal (`termGet`), and when `stty` fails or does not end within `Tool.patienceMs`, having then
put back the settings it found as `termRestore` puts them back, as far as they can be. -/
def termRaw (fd : UInt32) : IO TermState := do
  unless fd == stdinFd do
    throw (IO.userError s!"termRaw: {fd} is not standard input, which stty sets")
  holdForeground fd
  let saved ← termGet fd
  try
    discard <| stty rawOperands
  catch err =>
    try
      Boundary.termSet fd saved
    catch _ =>
      pure ()
    throw err
  return { saved }

/-- Put back the settings `termRaw` found on the terminal open on standard input, `fd`, at once, as
tcsetattr(3) with TCSANOW sets them in this process: no process and no thread, so that a process
that can start neither hands its terminal back. In the terminal's background the kernel stops this
process as it stops any that sets its terminal there (SIGTTOU), until it is in the foreground,
unless it ignores or blocks the signal, and fails the setting with EIO in an orphaned group, which
no shell can continue. Throws when `fd` is not standard input, when `state` holds no terminal's
settings, and when tcsetattr fails. -/
def termRestore (fd : UInt32) (state : TermState) : IO Unit := do
  unless fd == stdinFd do
    throw (IO.userError s!"termRestore: {fd} is not standard input, which termRaw sets")
  Boundary.termSet fd state.saved

end Os.Shell
