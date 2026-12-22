module

public section

/-! # What the OS boundary's headlines and world claims are stated in

The hang bound, what a look at a path found, what a change of a directory flushes, how a polling
wait runs against the monotonic clock, what one write attempt reports and what a full write does
after it, why a connect failed, what a process listens on, the most an exec takes and the kinds of
signal the signal pipe carries. Bodies are exposed: each definition here
is its own specification. The world claim the waits rest on, that a sleep lasts at least as long as
it was asked to, is `Os.Wait.Lasts`, the one an upgrade's exec rests on, that it keeps the process,
its children and the descriptors it does not close, is `Os.Exec.Keeps`, the one what a command hands
its daemon rests on, that an exec takes at most `Os.Exec.argCap` bytes, is `Os.Exec.Within`, the one
a program's environment rests on, that it lists what its exec was given, is `Os.Env.Lists`, the one
a daemon's stop rests on, that the signal pipe tells each kind that came once, is `Os.Signal.Piped`,
and the one a report of what a process listens on rests on, that it is exact, is
`Os.Listen.Reports`, each beside the foreign declarations in `Os.WorldSpec`; the other claims about
a session's processes and descriptors are the session's, in `Linger.Session.WorldSpec`. The wrong
decisions the kills put in place of a wait's, a full write's and a lock's are in
`Os.CoreSpec.Wrong`. -/

namespace Os

/-- **The hang bound**, ten seconds: how long a wait gives a peer that has not answered, a tool
run, a daemon or a lock's holder, before it takes the peer as hung. A loaded host slows an answer
and never changes it, so no verdict rests on a shorter wait (`tool_patient`). -/
@[expose]
def hangMs : Nat := 10000

/-- **What a look at a path found**, as the operating system answered it: nothing there, which
ENOENT alone says, so that no other failure ever reads as no file; what is there; or a failure
that tells nothing of what is there, in the system's words, which a reader acts on by doing
nothing. -/
inductive Found (α : Type) where
  /-- Nothing is there: the system answered ENOENT, the one answer that says so. -/
  | missing
  /-- What is there. -/
  | found (a : α)
  /-- The look failed otherwise, as these words say, which tells nothing of what is there. -/
  | failed (why : String)
  deriving Repr, DecidableEq

/-- What a look at a path finds where `a` is what is there, `none` for nothing, when it does not
fail. -/
@[expose]
def Found.ofOption {α : Type} : Option α → Found α
  | none => .missing
  | some a => .found a

end Os

namespace Os.Place

/-- What linger flushes to the device as it changes what a path of a directory names
(`Os.Shell.fsyncPath`): the bytes of the file it places there, before it places them, and the
directory, once the change returned. -/
structure Flushes where
  /-- Flush the file's bytes before placing them, where the change places a file. -/
  bytes : Bool
  /-- Flush the directory once the change returned. -/
  directory : Bool
  deriving Repr, DecidableEq

end Os.Place

namespace Os.Wait

/-- A wait from `now` gives up after `looks` looks: it looks, and while `next` asks for a sleep
of `ms`, sleeps until the clock reads `after now ms` and looks again, until `next` reports that
its deadline has passed. -/
inductive Ends (next : Nat → Option Nat) (after : Nat → Nat → Nat) : Nat → Nat → Prop where
  /-- The deadline has passed: this look is the last. -/
  | missed {now : Nat} (h : next now = none) : Ends next after now 1
  /-- A sleep of `ms`, then the looks that follow. -/
  |
  slept {now ms looks : Nat} (h : next now = some ms)
    (rest : Ends next after (after now ms) looks) : Ends next after now (looks + 1)

end Os.Wait

namespace Os.Write

/-- What one write attempt did, as `Os.Shell.write` reports it, one value for each outcome. -/
inductive Result where
  /-- It wrote this many bytes, from where it was asked to begin. -/
  | wrote (n : Nat)
  /-- It wrote nothing: the descriptor is nonblocking and takes no more until its reader reads,
  which the operating system reports as `EAGAIN`. -/
  | full
  /-- It wrote nothing: the reader is gone, which the operating system reports as `EPIPE` or
  `ECONNRESET`, or as `EIO` from a terminal whose other side has closed. -/
  | gone
  deriving Repr, DecidableEq

/-- What a full write does after an attempt. -/
inductive Next where
  /-- Write again, from this offset. -/
  | write (off : Nat)
  /-- Wait until the descriptor can take more, then write again from where the attempt began. -/
  | await
  /-- Stop: every byte is written. -/
  | done
  /-- Stop: the reader is gone, so the bytes not written yet never will be. -/
  | gone
  deriving Repr, DecidableEq

end Os.Write

namespace Os.Connect

/-- Why one connect to the Unix stream socket at a path failed, as `Os.Shell.unixConnect` reports
it, one value for each outcome. -/
inductive Failure where
  /-- A process listens there and its queue of connections is full, so a nonblocking connect
  fails at once, which Linux reports as `EAGAIN`. -/
  | busy
  /-- No process listens there, which the operating system reports as `ECONNREFUSED`, as XNU also
  reports a full queue. -/
  | refused
  /-- Nothing is at the path, `ENOENT`. -/
  | missing
  /-- Anything else, as a path that is no socket on XNU or one this process may not reach. -/
  | failed
  deriving Repr, DecidableEq

end Os.Connect

namespace Os.Lock

/-- What a lock attempt does once it holds a lock file's lock and has asked whether the path still
names the file it holds (`Os.Shell.namesHeld`). -/
inductive Next where
  /-- Keep the lock: the path names the file it holds. -/
  | hold
  /-- Let it go and lock the path's file again. -/
  | again
  /-- Let it go and answer that another process holds the lock. -/
  | busy
  deriving Repr, DecidableEq

/-- **What a lock attempt does**, of `attempts` attempts in all: attempt `attempt`, counting from
0, once it holds a lock and has learned whether the path still names the file it holds (`named`),
keeps the lock when it does, and otherwise lets it go and locks the path's file again, or, after
the last attempt, answers that another process holds the lock. -/
@[expose]
def Next.of (attempts attempt : Nat) (named : Bool) : Next :=
  if named then .hold else if attempt + 1 < attempts then .again else .busy

end Os.Lock

namespace Os.Listen

/-- What a socket a process holds listens on or is bound to, as `Os.Shell.listening` reports it:
a Unix socket by the path it is bound to, or an IP port, on any address. A path in the abstract
namespace, which names no file, is spelled from `@`. -/
inductive Endpoint where
  /-- A Unix socket bound to `path`: one that takes connections, a stream or sequenced-packet
  socket that listens, when `stream`, and a datagram socket otherwise. -/
  | unix (path : String) (stream : Bool)
  /-- A TCP socket that listens on `port`. -/
  | tcp (port : Nat)
  /-- A UDP socket bound to `port`. -/
  | udp (port : Nat)
  deriving Repr, DecidableEq

/-- The IP port of an endpoint: `none` for a Unix socket, which has none. -/
@[expose]
def Endpoint.port : Endpoint → Option Nat
  | .unix .. => none
  | .tcp port | .udp port => some port

end Os.Listen

namespace Os.Exec

/-- **The most an exec takes** of words and environment together, each word and entry its bytes
and then a NUL: 6 MiB. Linux takes at most three quarters of its default stack limit of 8 MiB,
which is 6 MiB, and less under a smaller limit, and macOS takes 1 MiB, so an exec of more fails
with E2BIG on both (`Os.Exec.Within`). -/
@[expose]
def argCap : Nat := 6 * 1024 * 1024

end Os.Exec

namespace Os.Signal

/-- **The kinds of signal the signal pipe carries**, each by the byte it tells it with: 0 for
SIGCHLD, a child's end, and SIGHUP, SIGINT, SIGQUIT and SIGTERM, which the system stops a process
with at logout or shutdown, by their numbers, the same on Linux and macOS (`Os.Signal.Piped`). -/
@[expose]
def kinds : List UInt8 := [0, 1, 2, 3, 15]

end Os.Signal
