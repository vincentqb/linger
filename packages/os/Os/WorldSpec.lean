module

public import Os.CoreSpec

public section

/-! # The foreign declarations, and the world claims the waits, the exec and the names rest on

Every `@[extern]` in the program, each bound 1:1 to a wrapper in `packages/os/c/shim.c` (syscall +
errno only; object arguments are borrowed `@&`, so the shim never manages refcounts).
Nothing here has a Lean body to prove. Every binding is private: `Os.WorldCode`, the one module
that imports this one, wraps each binding under the same name in `Os.Shell`, checks the
arguments the C side cannot represent, and states the contract in the wrapper's docstring.
A binding that signals or waits for a process takes a proof that its pid is a real one, which
the C call never sees. `Linger.Os.Suites.Shim` and the live suites exercise those contracts.

The world claim `Wait.Lasts` says that a sleep lasts at least as long as it was asked to, which
the bounded waits of `Os.Shell.nap` rest on, `Exec.Keeps` that an exec keeps the process, its
children and the descriptors it does not close, which an upgrade of a session's daemon rests on,
`Exec.Within` that an exec takes at most `Os.Exec.argCap` bytes of words and environment, which
what a command hands its daemon rests on, `Env.Lists` that a program lists the environment its
exec was given, byte for byte, which a session's program's environment rests on
(`Os.Shell.environ`), `Place.NoReplace` that a link or a rename that may not replace never
replaces a name, which the names of sessions rest on, `Place.Durable` that a directory keeps
what linger placed in it, or removed, through a crash once linger flushed it, which a name's
survival of a power cut rests on, `Dir.Whole` that a listing that reports no error holds every
name its directory holds throughout it, which what a sweep and a prune keep of a session rest on
(`Os.Shell.listFound`), `Lock.Tells` that `fstat` and `stat` tell
the file a descriptor holds from the one a path names, which a lock that its holder may delete
rests on (`Os.Shell.flock`), `Signal.Group` that a signal to a process group reaches every
member, which a session's ending rests on (`Os.Shell.signalGroup`), `Signal.Piped` that the
signal pipe's reads tell each kind of signal that came, none twice in a read, which a daemon's
stop rests on (`Os.Shell.signalRead`), `Channel.Kept` that a connected pair of sockets gives what
was written to it whatever became of the writer, which a session that outlives its worker rests on
(`Os.Shell.socketPair`), and one that keeps what a client typed before it left (`Os.Shell.accept`),
and `Listen.Reports` that what `Os.Shell.listening` reports a process listens on is exactly what it
holds, which says that linger listens on no IP port. -/

namespace Os.Boundary

@[extern "linger_ignore_sighup"]
private opaque ignoreSighup : IO Unit

@[extern "linger_disable_thp"]
private opaque disableThp : IO Int64

@[extern "linger_no_core"]
private opaque noCore : IO Unit

@[extern "linger_close"]
private opaque close (fd : UInt32) : IO Unit

@[extern "linger_set_nonblock"]
private opaque setNonblock (fd : UInt32) : IO Unit

@[extern "linger_read"]
private opaque read (fd : UInt32) (max : USize) : IO (Option ByteArray)

@[extern "linger_write"]
private opaque write (fd : UInt32) (bytes : @& ByteArray) (off : USize) : IO Int64

@[extern "linger_poll"]
private opaque poll (fds : @& Array UInt32) (events : @& Array UInt32) (timeoutMs : Int32) :
    IO (Array UInt32)

@[extern "linger_spawn_pty"]
private opaque spawnPty (cols rows : UInt32) (cwd : @& String) (prog : @& String)
    (args : @& Array String) (exact : Bool) (exactEnv : @& Array ByteArray)
    (dispositions mask descriptors hugePages : Bool) : IO (Except (UInt8 × String) UInt64)

@[extern "linger_spawn_piped"]
private opaque spawnPiped (prog : @& String) (args : @& Array String) (isolated piped : Bool) :
    IO (Except (UInt8 × String) (UInt64 × UInt64))

@[extern "linger_spawn_report"]
private opaque spawnReport (fd : UInt32) : IO (Option String)

@[extern "linger_pty_peer"]
private opaque ptyPeer (master : UInt32) : IO UInt32

@[extern "linger_winsize_get"]
private opaque winsizeGet (fd : UInt32) : IO UInt64

@[extern "linger_winsize_set"]
private opaque winsizeSet (fd cols rows : UInt32) : IO Unit

@[extern "linger_unix_listen"]
private opaque unixListen (path : @& String) : IO UInt32

@[extern "linger_unix_connect"]
private opaque unixConnect (path : @& String) (nonblocking : Bool) : IO (Except UInt8 UInt32)

@[extern "linger_socket_pair"]
private opaque socketPair : IO UInt64

@[extern "linger_shut_write"]
private opaque shutWrite (fd : UInt32) : IO Unit

@[extern "linger_accept"]
private opaque accept (fd : UInt32) : IO Int64

@[extern "linger_flock"]
private opaque flock (path : @& String) (mode : UInt32) : IO Int64

@[extern "linger_open_file"]
private opaque openFile (path : @& String) (mode : UInt32) (fresh : Bool) : IO UInt32

@[extern "linger_make_dir"]
private opaque makeDir (path : @& String) (mode : UInt32) : IO Bool

@[extern "linger_open_dir"]
private opaque openDir (path : @& String) (follow : Bool) :
    IO (Except (UInt8 × String) (UInt32 × UInt32 × UInt32))

@[extern "linger_list_dir"]
private opaque listDir (path : @& String) : IO (Except (UInt8 × String) (Array String))

@[extern "linger_fchmod"]
private opaque fchmod (fd mode : UInt32) : IO Unit

@[extern "linger_rename_new"]
private opaque renameNew (src dst : @& String) : IO Bool

@[extern "linger_set_times"]
private opaque setTimes (path : @& String) (now : Bool) (seconds : UInt64) : IO Bool

@[extern "linger_names_held"]
private opaque namesHeld (fd : UInt32) (path : @& String) : IO Bool

@[extern "linger_fsync_path"]
private opaque fsyncPath (path : @& String) (directory : Bool) : IO Bool

@[extern "linger_kill"]
private opaque kill (pid sig : UInt32) (valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF) : IO Unit

@[extern "linger_alive"]
private opaque alive (pid : UInt32) (valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF) : IO Bool

@[extern "linger_waitpid_nohang"]
private opaque waitpidNohang (pid : UInt32) (keep : Bool) (valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF) :
    IO Int64

@[extern "linger_signal_pipe"]
private opaque signalPipe (adoptRead adoptWrite : UInt32) : IO UInt64

@[extern "linger_signal_read"]
private opaque signalRead (fd : UInt32) : IO ByteArray

@[extern "linger_environ"]
private opaque environ : IO (Array ByteArray)

@[extern "linger_close_on_exec"]
private opaque closeOnExec (fd : UInt32) (closes : Bool) : IO Unit

@[extern "linger_exec_image"]
private opaque execImage (prog : @& String) (args : @& Array String) : IO Unit

@[extern "linger_kill_group"]
private opaque killGroup (pgid sig : UInt32) (valid : 1 < pgid ∧ pgid ≤ 0x7FFFFFFF) : IO Bool

@[extern "linger_tcgetpgrp"]
private opaque tcgetpgrp (fd : UInt32) : IO Int64

@[extern "linger_tty_echo"]
private opaque ttyEcho (fd : UInt32) : IO Int64

@[extern "linger_term_get"]
private opaque termGet (fd : UInt32) : IO ByteArray

@[extern "linger_term_set"]
private opaque termSet (fd : UInt32) (settings : @& ByteArray) : IO Unit

@[extern "linger_thread_room"]
private opaque threadRoom : IO Bool

@[extern "linger_dgram_bind"]
private opaque dgramBind (path : @& String) : IO UInt32

@[extern "linger_dgram_send"]
private opaque dgramSend (path : @& String) (bytes : @& ByteArray) : IO Int64

@[extern "linger_read_link"]
private opaque readLink (path : @& String) : IO String

@[extern "linger_account_home"]
private opaque accountHome : IO ByteArray

@[extern "linger_sockets_of"]
private opaque socketsOf (pid : UInt32) (valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF) : IO (Array String)

@[extern "linger_peer_cred"]
private opaque peerCred (fd : UInt32) : IO (UInt32 × UInt32)

@[extern "linger_pidfd_open"]
private opaque pidfdOpen (pid : UInt32) (valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF) :
    IO (Except (UInt8 × String) UInt32)

@[extern "linger_pidfd_signal"]
private opaque pidfdSignal (pidfd sig : UInt32) : IO Bool

@[extern "linger_pidfd_getfd"]
private opaque pidfdGetfd (pidfd fd : UInt32) : IO (Except (UInt8 × String) UInt32)

@[extern "linger_open_image"]
private opaque openImage (pid : UInt32) (valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF) :
    IO (Except (UInt8 × String) UInt32)

@[extern "linger_exec_fd"]
private opaque execFd (fd : UInt32) (name : @& String) (args : @& Array String) : IO Unit

end Os.Boundary

namespace Os.Wait

/-- A sleep of `ms` milliseconds asked for when the monotonic clock reads `now` returns, and the
clock then reads `after now ms`, at least `ms` later. A clock reading, after `IO.sleep ms`
returns, less than `ms` above the one before it falsifies it, as would a sleep that never
returns. -/
@[expose, reducible]
def Lasts (after : Nat → Nat → Nat) : Prop := ∀ now ms, now + ms ≤ after now ms

end Os.Wait

namespace Os.Exec

/-- An `execve` that succeeds replaces the program a process runs and nothing else of what the
process is: a process with id `pid`, children `children` and the descriptors `kept` open without
close-on-exec, by number, is, after the exec, `exec pid children kept`, with the same id, the
same children and the same descriptors open at the same numbers. A new image that reads another
id, misses a child of the old one, or finds a kept descriptor closed or holding something else
falsifies it. -/
@[expose, reducible]
def Keeps (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat) : Prop :=
  ∀ pid children kept, exec pid children kept = (pid, children, kept)

/-- An exec takes at most `cap` bytes of words and environment together: `starts argv envp` says
whether an exec of a program with the words `argv`, its name first, and the environment `envp`, each
word and entry its bytes and then a NUL, starts it. One whose words and environment take more than
`cap` bytes fails with E2BIG and starts nothing, so a program that runs was given at most `cap`
bytes of them, however many words and entries they are, each one shorter than the most an exec
takes of one, Linux's 128 KiB. An exec of more than `cap` bytes that starts its program falsifies
it, as does one that fails otherwise than with E2BIG. Of an exec of at most `cap` bytes it says
nothing: Linux takes less with a smaller stack limit, and macOS takes 1 MiB. -/
@[expose, reducible]
def Within (cap : Nat) (starts : List (List UInt8) → List (List UInt8) → Bool) : Prop :=
  ∀ argv envp, starts argv envp = true → ((argv ++ envp).map (·.length + 1)).sum ≤ cap

end Os.Exec

namespace Os.Env

/-- An exec passes a program the environment it is given, entry for entry, and the program lists
it as it was passed: `listed envp` is what a program that `Os.Shell.spawnPty` starts with exactly
the entries `envp` lists of its own environment (`Os.Shell.environ`), each entry's bytes up to its
NUL, in order. For entries that hold no NUL, as a C string cannot, that is `envp` itself, byte for
byte: an entry with no `=`, one with nothing before its `=`, one whose value holds `=` and one that
is not UTF-8 included. A listing that misses, adds, reorders or changes an entry falsifies it, as
Lean's own listing (`Std.Internal.UV.System.osEnviron`) does, which turns bytes that are not UTF-8
into U+FFFD. -/
@[expose, reducible]
def Lists (listed : List (List UInt8) → List (List UInt8)) : Prop :=
  ∀ envp, (∀ e ∈ envp, 0 ∉ e) → listed envp = envp

end Os.Env

namespace Os.Place

/-- A link (`Os.Shell.linkNew`), or a rename that may not replace (`Os.Shell.renameNew`), never
replaces what a name names. `placed rename names src dst` is what the names of a directory name
once linger placed `src`'s file at `dst`, linking it or, with `rename`, renaming it, from what
they named before, `names`: each name the file it names, or `none`; and `none` when the call
failed. Onto a name that names a file it fails, changing nothing. When it succeeds, `dst` names
the file `src` named, a rename leaves `src` naming nothing, and no other name changes. Two
processes that place onto one name at once therefore leave it naming the first one's file, and
the second fails. A call that succeeds while `dst` names a file, or that leaves `dst` naming
another file, falsifies it. A file system that cannot rename without replacing fails every
rename, which the claim allows. -/
@[expose, reducible]
def NoReplace
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)) :
    Prop :=
  ∀ rename names src dst,
    ((names dst).isSome → placed rename names src dst = none) ∧
      ∀ after,
        placed rename names src dst = some after →
          src ≠ dst ∧
            after dst = names src ∧
            after src = (if rename then none else names src) ∧
            ∀ other, other ≠ src → other ≠ dst → after other = names other

/-- The file system keeps what a directory names through a crash, power loss included, once linger
flushed it. `afterCrash flushes old new` is what a reader finds at a path once the machine crashed
after linger changed what the path names from `old` to `new`, each `none` for no file, and the
change returned: placing a file there by a link or a rename that may not replace
(`Os.Shell.linkNew`, `Os.Shell.renameNew`), or by a rename that replaces what the path named, as
rename(2) does, its bytes flushed to the device before as `flushes.bytes` says, or removing the file
there; and then flushing the directory as `flushes.directory` says (`Os.Shell.fsyncPath`). Once
both flushes returned the path holds `new`. Without the first a crash may leave an empty file or
part of one, as ext4's delayed allocation leaves a file linked before its bytes reached the device;
without the second, `old`. A reader that finds anything but `new` at the path after a crash that
came once both flushes returned falsifies it. No check cuts the power. -/
@[expose, reducible]
def Durable (afterCrash : Flushes → Option ByteArray → Option ByteArray → Option ByteArray) :
    Prop := ∀ old new, afterCrash ⟨true, true⟩ old new = new

end Os.Place

namespace Os.Dir

/-- A listing that reports no error holds every name its directory holds throughout it, as POSIX
specifies readdir(3), which returns each entry that is neither added nor removed while it runs:
`listed held` is what `Os.Shell.listFound` reports of a directory that holds each name of `held`,
`.` and `..` aside, from before the listing began until it returned, beside any others that come or
go as it runs, and of a path where no directory is, where `held` is empty. A report of names
(`Os.Found.found`) holds each name of `held`, and a report that no directory is there
(`Os.Found.missing`), which ENOENT alone says, comes only where `held` is empty. A report of names
that misses one of `held` falsifies it, as Lean's own listing (`System.FilePath.readDir`) returns
when readdir(3) fails partway, with EIO or ESTALE, since it reads no errno once readdir(3) returns
NULL, and so does a report that no directory is there of one that holds a name throughout. Of the
names that come or go as it runs it says nothing, nor of a report of why it failed
(`Os.Found.failed`), which it always allows. -/
@[expose, reducible]
def Whole (listed : List String → Os.Found (List String)) : Prop :=
  ∀ held,
    (∀ names, listed held = .found names → ∀ name ∈ held, name ∈ names) ∧
      (listed held = .missing → held = [])

end Os.Dir

namespace Os.Lock

/-- `fstat` and `stat` tell the file a descriptor holds from the one a path names: `reads named`
is what `Os.Shell.namesHeld` answers of a descriptor that holds a file open and a path, when the
path names that file (`named`) and when it names another file or none, as once the file was
unlinked and another created there. A file a descriptor holds open keeps its device and inode
numbers, which no other file has while it is open, so the answer is true exactly when the path
names the held file. A path that names the held file and reads false, or names another or none
and reads true, falsifies it. -/
@[expose, reducible]
def Tells (reads : Bool → Bool) : Prop := ∀ named, reads named = named

end Os.Lock

namespace Os.Signal

/-- A signal to a process group reaches every process of the group. `member pgid pid` says
whether the process `pid` is in the process group `pgid` when `Os.Shell.signalGroup` signals it,
and `reaches pgid pid` whether that signal reaches `pid`: kill(2) of `-pgid` delivers to every
member at once, one forked since included. A member the signal misses falsifies it. A process
that left the group, with `setsid` or `setpgid`, is no member. -/
@[expose, reducible]
def Group (member reaches : Nat → Nat → Bool) : Prop :=
  ∀ pgid pid, member pgid pid = true → reaches pgid pid = true

/-- The signal pipe tells each kind of signal that came. `reads held came` is what the reads of a
process's signal pipe (`Os.Shell.signalPipe`, `Os.Shell.signalRead`) hold, in order, each kind by
its byte in `kinds`, over a run that has drained the pipe: of the kinds `held`, that came before an
image an upgrade's exec started adopted the pipe (`Os.Shell.adoptSignalPipe`) and that the old
image did not read, bytes in the pipe it handed over or signals the kernel holds pending, and of
those that came after the adopt, `came`, with `held` empty for a process that adopted no pipe.
Each read holds no kind twice, however many of it came, since a handler writes a kind's byte only
while the pipe holds none and an adopt keeps one byte of each kind the pipe held. The reads
together hold only kinds that were held or came, since only a handler and an adopt, which puts
back bytes the pipe held, write to the pipe; every kind that came; and every held kind too, once
any kind came after the adopt. That last is all macOS gives. The exec leaves every thread of the
new image blocking the pipe's signals until the adopt unblocks them, and XNU adds a signal that
every thread blocks to the `uu_siglist` of the process's first thread, which waits in the join of
the thread Lean runs `main` on (`lean_run_main`) and runs no Lean code; the unblock, process-wide
on XNU, where `sigprocmask` walks every thread, sets an AST on the caller alone and wakes no
thread, so a held kind waits for the next signal the process takes, whose wake runs the first
thread's handlers one after another, and a read between two of them may come before the held
kind's byte, so the next signal's read need not hold it. Linux hands every held kind to the
unblocking thread before the unblock returns. Completeness speaks of a drained run alone: a prefix
whose last byte is still unread holds less. A read that holds a kind twice, or one that neither
was held nor came, a kind that came and no read holds, or a held kind no read holds although a
kind came after the adopt, falsifies it. -/
@[expose, reducible]
def Piped (reads : List UInt8 → List UInt8 → List (List UInt8)) : Prop :=
  ∀ held came,
    (∀ b ∈ held ++ came, b ∈ kinds) →
      (∀ r ∈ reads held came, r.Nodup) ∧
        (∀ r ∈ reads held came, ∀ b ∈ r, b ∈ held ∨ b ∈ came) ∧
        (∀ b ∈ came, ∃ r ∈ reads held came, b ∈ r) ∧
        (came ≠ [] → ∀ b ∈ held, ∃ r ∈ reads held came, b ∈ r)

end Os.Signal

namespace Os.Dgram

/-- Datagrams sent to a Unix socket's path arrive whole and in order. `received cap sent` is what
the datagram socket bound there reads, one read of at most `cap` bytes for each datagram, of the
datagrams `sent`, sent to it one after another, each sent whole (`Os.Shell.dgramSend` answered
that it sent all of it) and each of at most `cap` bytes: exactly those datagrams, in the order
they were sent, none cut short, merged, split, repeated or reordered. A read that returns part of
one of them, two at once or one out of its order falsifies it. Of a datagram the socket's queue
had no room for, which the send refuses, it says nothing. -/
@[expose, reducible]
def Whole (received : Nat → List (List UInt8) → List (List UInt8)) : Prop :=
  ∀ cap sent, (∀ d ∈ sent, d.length ≤ cap) → received cap sent = sent

end Os.Dgram

namespace Os.Channel

/-- Two connected stream sockets, a pair (`Os.Shell.socketPair`) or a connection and the socket that
took it (`Os.Shell.unixConnect`, `Os.Shell.accept`), give at one end what was written to the other,
whatever became of the process that wrote it. `read written` is what the reads of one end hold, in
order, until they come to the end of its input, once every process that held the other end has
closed it or ended, killed or not, of the bytes `written` that the writes to that end took, in
order: exactly those bytes. A byte that a write took and no read holds, as though it had gone with
its writer, falsifies it, and so does one that a read holds twice, out of its order, or that no
write took. -/
@[expose, reducible]
def Kept (read : List UInt8 → List UInt8) : Prop := ∀ written, read written = written

end Os.Channel

namespace Os.Listen

/-- What `Os.Shell.listening` reports a process listens on is exactly what it holds: `reported pid`
is its report of the process `pid`, and `held pid` the endpoint of each socket the process holds
open that listens or is bound: each stream or sequenced-packet socket that listens, a Unix one by
the path it is bound to and a TCP one by its port, and each datagram socket bound to an address, a
Unix one by its path and a UDP one by its port. A report that misses an endpoint the process holds
falsifies it, and so does one that names an endpoint it does not hold: a connection's socket, a
stream or sequenced-packet socket bound that does not listen, a socket the process has closed, or
any socket of a process that has ended. On Linux the report reads the socket tables of the
process's network namespace, which write a Unix socket's path as it is, so a socket the process
holds from another namespace, and a Unix path that holds a newline followed by what reads as a line
of the table, are outside what this claims. -/
@[expose, reducible]
def Reports (reported held : Nat → List Endpoint) : Prop := ∀ pid e, e ∈ reported pid ↔ e ∈ held pid

end Os.Listen
