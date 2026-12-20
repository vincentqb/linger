module

public import Linger.Session.CoreSpec

public section

/-! # What session headlines assume of the world

The world claims the session headlines take as hypotheses, each over the foreign behaviour it
constrains, which it takes as a parameter, and each with the observation that would falsify it:
what the file system keeps of what linger saves, what a cleaner of a shared directory removes of
what linger keeps there, what a program in raw mode reads, what a started program sees of its
start, what a pty reports of its foreground and of its echo, that a terminal's master reads its
end once no process holds the terminal, how SIGKILL and poll(2) behave, that every process on the
host reads one monotonic clock, that the effect executor answers every effect, and that the
operating system grants a lock only when no process holds it.
The takeover of a session whose daemon's build hands nothing over rests on more, which no headline
takes, since the takeover's order is pure (`Session.Takeover.next`) and what it does is tested: that
a connection names the process that listens and its user, that a pidfd refers to its process alone,
that SIGSTOP holds a process until SIGCONT or SIGKILL, that a descriptor taken from another process
is its open file, that a terminal's master and its program name one index, that a program outlives
its parent's SIGKILL while its master stays open, and that a process's image opens by `/proc`. -/

namespace Linger.Session

/-- The file system keeps what linger saves as a name's end record whole: once linger saved
`bytes`, writing them to a temporary file and renaming that over the record, a reader reads
exactly `bytes` until linger saves or removes the record again. A reader that sees part of a
record, an older one, or a mix of two falsifies it. -/
@[expose, reducible]
def Record.Kept (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  ∀ bytes, afterSave bytes = some bytes

/-- The file system keeps what linger replaces whole and durably through a crash, power loss
included. `afterCrash old new synced` is what a reader finds at a path once the machine crashed
while linger replaced the file there, which held `old` (`none` for no file), with `new`: writing
a temporary sibling, flushing it to the device, renaming it over the path and flushing the
directory (`Os.Shell.replaceFile`); `synced` says whether both flushes had returned. Once they
have, the path holds `new` whole; before, it holds the old file or the new one, never part of
either. A reader that finds anything else there after a crash, such as an empty file, a file cut
short, a mix of two, or the old file once both flushes returned, falsifies it. No suite cuts the
power: the resume suite kills a daemon with SIGKILL while it saves, which tests the tear and not
the flush. -/
@[expose, reducible]
def Disk.Durable (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray) : Prop :=
  ∀ old new,
    afterCrash old new true = some new ∧
      (afterCrash old new false = old ∨ afterCrash old new false = some new)

/-- A cleaner of a shared directory removes only what has aged there. `removes now e` says whether
a run at `now`, in seconds of the wall clock, of a cleaner of a directory others share, `/tmp` or
XDG_RUNTIME_DIR, removes the entry `e` it finds there: only an empty directory, or an entry whose
newest time, of its access, modification and status change times, is at least `Cleaner.leastAge`
old. systemd-tmpfiles removes what is older than the age of the directory's `tmpfiles.d` line, ten
days for `/tmp` by default; macOS's daily `110.clean-tmps` removes files and empty directories of
`/tmp` older than three days by default; and the XDG Base Directory Specification lets a cleaner
of XDG_RUNTIME_DIR take a file whose access time a program has not refreshed for six hours. A run
may remove a file a process holds open or locked, as systemd-tmpfiles before 254 and macOS's do,
and a socket a process listens on. A run that removes an entry, other than an empty directory,
whose newest time is less than `Cleaner.leastAge` old falsifies it, and so does a host whose
`tmpfiles.d` ages `/tmp` by less. -/
@[expose, reducible]
def Cleaner.Ages (removes : Nat → Cleaner.Entry → Bool) : Prop :=
  ∀ now e, removes now e = true → e.emptyDirectory = true ∨ e.newest + Cleaner.leastAge ≤ now

/-- The kernel hands a program whose terminal is in raw mode exactly the bytes linger writes to
its session's pty, in order: `reads mode written` is what a program whose terminal is in `mode`
reads once linger wrote `written`. A program in raw mode that reads a byte linger did not write,
misses one it wrote or reads two in another order falsifies it, a control byte as much as any
other. Of any other mode it says nothing: in the cooked mode a terminal starts in, the line
discipline edits lines and turns ^C into SIGINT instead of a byte to read. -/
@[expose, reducible]
def Pty.Delivers (reads : Pty.Mode → ByteArray → ByteArray) : Prop :=
  ∀ written, reads .raw written = written

/-- The operating system reports a pty's foreground process, its words and its directory, as the
process sees them. `reported master` is what linger reads of the terminal whose master is
`master` (`Os.Shell.foreground`): the leader of its foreground process group, with that process's
words and directory; `seen master` is the same leader as it sees itself, the words it runs with
and the directory it is in. A report that names a process other than the foreground group's
leader, or other words or another directory than that process sees, falsifies it. Of a terminal
with no foreground group, or whose group's leader has ended, the report is `none`, and the claim
says nothing. Linux's `/proc` answers, which linger reads itself; a host without it, as macOS,
answers nothing linger reads without running a tool, which a daemon never does, so there every
report is `none` (`Os.Lack.words`). -/
@[expose, reducible]
def Pty.Foreground (reported seen : UInt32 → Option Foreground) : Prop :=
  ∀ master fg, reported master = some fg → seen master = some fg

/-- A pty reports whether it echoes what is typed as its program last set it. `reported master` is
what linger reads of the terminal whose master is `master` (`Os.Shell.echoOf`), its termios `ECHO`
flag, and `set master` is that flag as the program last set it on its own end of the terminal, as
`stty echo` and `stty -echo` do: the two ends share one setting. A report of echo off from a
terminal whose program last turned it on, or of echo on from one whose program turned it off,
falsifies it. Of a descriptor that is no terminal the report is `none`, and the claim says
nothing. -/
@[expose, reducible]
def Pty.Echo (reported set : UInt32 → Option Bool) : Prop :=
  ∀ master echo, reported master = some echo → set master = some echo

/-- A terminal's master reads its end once no process holds the terminal. `hangs held` says whether
the master of a pseudo-terminal whose program ended polls readable and reads its end, which
`Os.Shell.read` gives as `none`, with `held` whether another process still holds the terminal's
slave open, as a background job its program left does: it does when none does, since the system
hangs a terminal up once the last descriptor of its slave closes, so that a program that alone
held its terminal closes it as it ends. A master that reads no end once the program that alone
held its terminal ended falsifies it. Of a terminal another process still holds it says nothing. -/
@[expose, reducible]
def Pty.Hangs (hangs : Bool → Bool) : Prop := hangs false = true

/-- The operating system runs what linger asks, and nothing else. A program that `start dir prog
args envp reset` starts sees the words `prog` and then `args` and runs in `dir`; what it lists of
its environment is the entries `envp`, each byte for byte, as an exec passes them on
(`Os.Env.Lists`), with nothing of the environment the daemon that starts it runs with. A program
that cannot start is `none`. A started program that sees other words or another directory
falsifies it. -/
@[expose, reducible]
def Spawn.Runs
    (start :
      String → String → Array String → List (List UInt8) → Spawn.Reset → Option Spawn.Started) :
    Prop :=
  ∀ dir prog args envp reset started,
    start dir prog args envp reset = some started →
      started.argv = prog :: args.toList ∧ started.dir = dir

/-- The operating system starts a program as clean as its start asks. A program that `start dir
prog args envp reset` starts has its session's terminal on descriptors 0, 1 and 2, and with
`reset.dispositions` ignores no signal, with `reset.mask` blocks none, with `reset.descriptors`
has no other descriptor open, and with `reset.hugePages` has its opt-out of transparent huge pages
clear, whatever the command that asked for the session ignored, blocked, left open or opted out
of. A program so started that finds a signal ignored or blocked, a descriptor from 3 up open,
another file than its terminal on 0, 1 or 2, or its opt-out of transparent huge pages set
falsifies it, as its `SigIgn`, `SigBlk`, `fd` and `THP_enabled` entries under `/proc` show on
Linux. -/
@[expose, reducible]
def Spawn.Clean
    (start :
      String → String → Array String → List (List UInt8) → Spawn.Reset → Option Spawn.Started) :
    Prop :=
  ∀ dir prog args envp reset started,
    start dir prog args envp reset = some started →
      (∀ fd, fd < 3 → started.descriptor fd = some .terminal) ∧
        (reset.dispositions = true → ∀ sig, started.ignored sig = false) ∧
        (reset.mask = true → ∀ sig, started.blocked sig = false) ∧
        (reset.descriptors = true → ∀ fd, 3 ≤ fd → started.descriptor fd = none) ∧
        (reset.hugePages = true → started.hugePages = true)

/-- SIGKILL ends a process within the hang bound. `gone sig ms pid` says whether the process `pid`
has ended `ms` milliseconds after signal `sig` reached it: SIGKILL, which no process can catch,
ignore or block, has ended each process it reached once the hang bound, `Os.hangMs`, has passed,
whatever the process was doing and however loaded the host. A process that SIGKILL reached and
that still runs that long after falsifies it, as one stuck in the kernel does. A signal reaches
only a running process of the sender's user, so of a terminal session linger's signals miss a
process that left it with `setsid`, one that runs as another user and one forked after linger
looked for the session's processes; on macOS, and on Linux before 5.3, a pid freed and reused
between reading its session and signalling it could receive them instead. -/
@[expose, reducible]
def Signal.Ends (gone : UInt32 → Nat → Nat → Bool) : Prop :=
  ∀ pid ms, Os.hangMs ≤ ms → gone 9 ms pid

/-- poll(2) waits out its timeout. `quiet timeout ms` says that a poll with that timeout returned
after `ms` milliseconds with none of its descriptors ready and no signal caught. Such a poll
returns no sooner than its timeout, and, with a negative timeout, which waits for an event,
never. A ready descriptor or a signal may end a poll sooner, as the SIGCHLD a daemon hears its
program end by does, and a loaded host may end it later. A poll that returns before its timeout
with nothing ready and no signal caught falsifies it, as does one with a negative timeout that
returns so at all. -/
@[expose, reducible]
def Poll.Sleeps (quiet : Int32 → Nat → Prop) : Prop :=
  ∀ timeout ms, quiet timeout ms → 0 ≤ timeout.toInt ∧ timeout.toInt ≤ ms

/-- Every process on the host reads one monotonic clock. `read process instant` is what `process`
reads of the host's monotonic clock (`Os.Shell.monotonicMs`), in milliseconds, at `instant`, the
instants numbered in the order they come: of two reads, by one process or by two, the later is
never below the earlier, so that a time one process read compares with a time another read, as an
attached client compares when it attached with when another session's daemon dated its ask. A
read below one that a process made before it falsifies it: a process in a Linux time namespace of
its own, whose monotonic clock Linux offsets, can read one. -/
@[expose, reducible]
def Clock.Shared (read : Nat → Nat → Nat) : Prop :=
  ∀ first second earlier later, earlier ≤ later → read first earlier ≤ read second later

/-- A connection to a listening Unix socket names the process that listens and its user.
`cred pid uid` is what a client reads of its connection's other end (`Os.Shell.peerCred`) when the
process `pid`, running as the user `uid`, called listen(2) on the socket: that process and that
user, as SO_PEERCRED records them on Linux, whichever process serves the socket now. A connection
that names another process or another user falsifies it. -/
@[expose, reducible]
def Peer.Names (cred : Nat → Nat → Option (Nat × Nat)) : Prop :=
  ∀ pid uid, cred pid uid = some (pid, uid)

/-- A pidfd refers to its process alone, which keeps its id until it is reaped. `answers pid reaped`
is what a signal 0 through a pidfd of the process `pid` answers (`Os.Shell.Pidfd.alive`) once the
process has, with `reaped`, or has not yet been reaped, whether or not it has ended: that it was
sent until the process is reaped, and never after, whatever process holds the id then. Linux frees
an id only as it reaps its process, so while the answer is `true` the id names that process alone,
and what `/proc/<pid>` told before the answer was of it. An answer that a signal reached a reaped
process, or missed one not yet reaped, falsifies it. Linux before 5.3 and macOS have no pidfds. -/
@[expose, reducible]
def Pidfd.Pins (answers : Nat → Bool → Bool) : Prop := ∀ pid reaped, answers pid reaped = !reaped

/-- A process that SIGSTOP stopped runs nothing of its own until SIGCONT or SIGKILL reaches it.
`answers ms` says whether a process every thread of which SIGSTOP has stopped, each in state `T`
of its `/proc/<pid>/task/<tid>/stat`, answers within `ms` milliseconds what is sent to it then,
before any SIGCONT or SIGKILL: it never does, since Linux stops a thread only on its way back to
the process's own code, and a stopped thread leaves the stop only for SIGCONT, which continues the
process as it was, or SIGKILL, which ends it there. An answer from a process so stopped, or a
descriptor it opens or closes meanwhile, falsifies it. -/
@[expose, reducible]
def Stop.Holds (answers : Nat → Bool) : Prop := ∀ ms, answers ms = false

/-- A descriptor taken from another process holds that process's open file. `shares pid fd` says,
of a descriptor this process took (`Os.Shell.Pidfd.takeFd`, pidfd_getfd(2)) of the descriptor `fd`
of the process `pid`, whether it holds the open file `fd` holds: the same file, a socket of the
same inode or the master of the same terminal, whose offset, status flags and `flock(2)` lock the
two share, the lock held and the file open while either descriptor is; `none` when the system gave
none. A taken descriptor of another file, one that misses what the file reads, or one whose lock
ends with the process it was taken from falsifies it. The system gives one only of a process this
one may trace: of this user's, and, where Yama's ptrace scope is 1 or more, as Ubuntu's default,
of a descendant alone; Linux before 5.6 and macOS give none. -/
@[expose, reducible]
def Getfd.Shares (shares : Nat → Nat → Option Bool) : Prop :=
  ∀ pid fd shared, shares pid fd = some shared → shared = true

/-- A pseudo-terminal's master and the program it runs name one terminal by one index. `master n`
is what linger reads (`Os.Shell.masterIndex`) of a descriptor that holds the master of
`/dev/pts/n`, the `tty-index:` line of its `/proc/<pid>/fdinfo` entry, and `program n` what it reads
(`Os.Shell.ProcStat.pts`) of a process whose controlling terminal is `/dev/pts/n`, by the device
number its `/proc/<pid>/stat` states: both are `n`. A master read with another index or none, or a
program whose terminal's number names another, falsifies it. -/
@[expose, reducible]
def Pty.Index (master program : Nat → Option Nat) : Prop :=
  ∀ n, master n = some n ∧ program n = some n

/-- A program outlives its parent's SIGKILL while its terminal's master stays open. `runs held`
says whether a program that leads a session of its own on a pseudo-terminal, whose master its
parent holds, still runs and reads its terminal once SIGKILL has ended the parent, when another
process holds the master too, with `held`: it does, since the system ends no child with its parent
and hangs a terminal up only once the last descriptor of its master closes. A program that ends,
or hears SIGHUP, while another process holds its master falsifies it. Of a program whose master no
other process holds it says nothing: that one hears SIGHUP. A program that asked to be signalled
as its parent ends, by `prctl(PR_SET_PDEATHSIG)`, is outside it. -/
@[expose, reducible]
def Kill.Spares (runs : Bool → Bool) : Prop := runs true = true

/-- A process's image opens by its `/proc` entry, whatever a path names now. `opened pid` is the
file linger opens (`Os.Shell.openImage`) of the process `pid` by its link `/proc/<pid>/exe`, by its
device and inode numbers, and `runs pid` the file the process runs: the same, even once the path it
was started from names another file or none. An open that gives another file falsifies it. macOS
has no `/proc`, and opens none. -/
@[expose, reducible]
def Exe.Opens (opened runs : Nat → Option Nat) : Prop :=
  ∀ pid image, opened pid = some image → runs pid = some image

end Linger.Session

namespace Linger.Session.Driver

/-- The effect executor answers every effect: `execute st world eff` gives the world it leaves and
the effect's reply, which may say that the effect failed, its client gone, its checkpoint unsaved,
its input dropped or its stopped program's ending unknown. This is a premise about executing effects, not an
assumption that the event driver succeeds. An effect that raises instead of answering, as a
write a client's transport refuses could, falsifies it. -/
@[expose, reducible]
def Responds {S World Plan ε : Type}
    (execute : S → World → (eff : Effect Plan) → Except ε (World × Reply eff)) : Prop :=
  ∀ st world eff, ∃ answer, execute st world eff = .ok answer

end Linger.Session.Driver

namespace Linger.Session.Claim

/-- The operating system grants a lock only when no process holds it, as `flock` does on the file
a lock file's path names, when only a holder deletes that file and a process that locks a file
then checks that the path still names it, and locks the path's file again when not
(`Os.Shell.flock`, which `Os.Lock.Tells` lets tell them apart). Two processes holding the lock
of the file one path names at once falsify it. -/
@[expose, reducible]
def Exclusive (grant : State → Nat → Nat → Bool) : Prop :=
  ∀ s actor resource, grant s actor resource = true → s.locks resource = none

end Linger.Session.Claim
