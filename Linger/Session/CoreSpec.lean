module

public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec.Frozen
public import Linger.Target.CoreSpec
public import Os.CoreSpec
public import Terminal.CoreSpec

public section

/-! # What session headlines are stated in

The values a session exchanges with its clients and its runtime (messages, client records, events
and effects, and the end record a name keeps), what a command answers for each way a session ends,
what a session hears of its shell's commands from the shell's marks, the caps its state keeps and
how long its changes may go unsaved, the time its events tell it, and predicates over the session's
operations, which they take as parameters: which messages fit a frame or look at the session, and
what a decoder reads from a chunked stream, the bounds a state keeps, what every format linger
writes reads back as and what every format an older linger wrote reads as, the events a session
handles when every effect succeeds, where the state a daemon runs comes from and the states it
reaches, what a session does as an event ends it, what a connection may do after its messages and
the sizes a message owes the pty, what changes the screen and what reaches the program, the
reachable states and histories of the daemon's byte queues, and a model of how daemons and offline
readers claim a session's resources, and the names that lead to sessions' IDs. Bodies are exposed:
each definition here is its own specification. What the headlines assume of the world, the effect
executor's answers among it, is in `Linger.Session.WorldSpec`, the bytes older lingers wrote in
`Linger.Session.CoreSpec.Frozen`, and the wrong parts the kills put in place of the program's in
`Linger.Session.CoreSpec.Wrong`. -/

namespace Linger.Session

/-- How a session's program ended, as linger saw it. -/
inductive Outcome where
  /-- The program exited with this code. -/
  | exited (code : UInt8)
  /-- A signal with this number killed the program. -/
  | signaled (signal : UInt8)
  /-- linger did not see how the program ended. -/
  | unknown
  deriving Repr, DecidableEq, Inhabited

/-- The exit status a caller sees for a program that ended this way, as a shell reports it: the
code, 128 plus the signal's number, or 125, the status a wrapper reports for its own failure,
when linger did not see the end. -/
@[expose]
def Outcome.status : Outcome → UInt32
  | .exited code => code.toUInt32
  | .signaled signal => 128 + signal.toUInt32
  | .unknown => 125

/-- The answer that tells how a program ended: its status, as a shell reports it, or, when linger
did not see the end, that linger could not find out. -/
@[expose]
def Outcome.answer : Outcome → Os.Answer
  | .unknown => .failed
  | outcome => .program outcome.status

/-- What a daemon last saw of its program: the progress it declared (`!`, `⣷`, `⣤`), whether its
shell's marks say a command runs (`⣷`), whether new lines entered the session's history since it
was last looked at (`∙`), and whether, since then, the program rang the bell or posted a desktop
notification (`⚑`), as `info` reports `progress`, `running`, `unseen` and `asks`, and, as its end
record says, when that ask began. -/
structure Seen where
  /-- The progress the program last declared, ConEmu's OSC `9;4`; `none` when it declared none
  or removed it. -/
  progress : Option Terminal.Mediation.Progress
  /-- The shell's marks say a command runs: a `C` that no `D` or `A` has followed. -/
  running : Bool
  /-- New lines entered the session's history since the session was last looked at. -/
  unseen : Bool
  /-- A bell or a notification since the session was last looked at. -/
  asks : Bool
  /-- When the ask began, in milliseconds of the host's monotonic clock, as the daemon dates what
  it publishes in the end record: `none` when there is no ask, for an ask the daemon's image found
  standing when it began, and in what a session's machine answers, whose clock is its last tick's.
  A client takes an ask with no start as one that began before it attached. -/
  askedAt : Option Nat := none
  deriving Repr, DecidableEq

/-- A command's ending, as its shell reported it with its marks: the command line the `C` that
started it gave, and the exit status its `D` gave, when that `D` gave one. -/
structure Finished where
  /-- The command line the `C` gave, as the mediator read it. -/
  cmdline : Terminal.Mediation.Cmdline
  /-- The exit status the `D` gave, as the shell reports it. -/
  status : Option Nat
  deriving Repr, DecidableEq

/-- What a session heard of its shell's commands, from the shell's OSC 133 marks: the command
line of the command that runs, while a `C` started one that no `D` or `A` has followed, and the
ending of the last command that finished since the session was last looked at. -/
structure Commands where
  /-- The command a `C` started, with its command line, until a `D` or an `A` follows it. -/
  running : Option Terminal.Mediation.Cmdline := none
  /-- The ending of the last command that finished since the session was last looked at. -/
  finished : Option Finished := none
  deriving Repr, DecidableEq

/-- What a mark tells a session of its shell's commands, as the marks' standard means it, from
what the session heard before: `A`, a prompt, means no command runs, so a `D` after it is no
ending; `B` tells nothing; `C` starts a command, which replaces an ending nobody saw; and `D` is
the ending of the command a `C` started, with the status it gives, while with no command running
it is no ending. -/
@[expose]
def Commands.hear (c : Commands) : Terminal.Mediation.Mark → Commands
  | .prompt => { c with running := none }
  | .input => c
  | .runs cmdline => { running := some cmdline, finished := none }
  | .finished status =>
    match c.running with
    | some cmdline => { running := none, finished := some ⟨cmdline, status⟩ }
    | none => c

/-- What a connection may do, as it asks when it attaches: type into the session, or only watch
it. A connection that never attached, as `send` and `kill` open, is writable. -/
inductive Mode where
  /-- Its keystrokes reach the program, and it may end the session and disconnect every
  client. -/
  | writable
  /-- It watches: its keystrokes are dropped, and its requests to change the session refused. -/
  | readOnly
  deriving Repr, DecidableEq, Inhabited

/-- What a name's end record says. -/
inductive Record where
  /-- A session took the name, and its program had not ended when this was written; with
  `seen`, what its daemon then saw of the output. -/
  | running (seen : Option Seen)
  /-- The program of the session that last held the name ended this way. -/
  | ended (outcome : Outcome)
  /-- The daemon of the session that last held the name was stopped by this signal, as the system
  stops it at logout or shutdown, and saved the session first, as it stood when the signal came:
  its program did not end by itself, and `resume` runs it again from that screen. -/
  | saved (signal : UInt8)
  /-- A kill dismissed the saved tmux pane of this name, which linger only read: no session took
  the name and no program ran, so nothing ended. -/
  | dismissed
  deriving Repr, DecidableEq

/-- How a session ended, as linger tells whoever asks: its program ended, or its daemon was
stopped by a signal first and saved it. A saved session's program has no outcome to report: its
daemon ended it, and `resume` runs it again. -/
inductive Ending where
  /-- The program ended this way, by itself or once a kill stopped it; `unknown` when linger did
  not see how. -/
  | program (outcome : Outcome)
  /-- The daemon was stopped by this signal, and saved the session. -/
  | saved (signal : UInt8)
  /-- No session ended: a kill dismissed the saved tmux pane of this name, which linger never
  ran. -/
  | dismissed
  deriving Repr, DecidableEq

/-- The end record a session that ended this way leaves its name. -/
@[expose]
def Ending.record : Ending → Record
  | .program outcome => .ended outcome
  | .saved signal => .saved signal
  | .dismissed => .dismissed

/-- The answer that tells how a session ended: its program's, as `Outcome.answer` gives it, or,
for a session a signal to its daemon saved, `saved` with that signal, whose status says which
signal, as a shell reports a job that signal stopped, and never a status of its program, which
did not end by itself and runs again on `resume`; and, for a dismissed tmux pane, that no
session has the name, `notFound`, as for a name no session ever took: linger never ran it, and a
dismissal hides it, so no signal and no status of a program is true of it. -/
@[expose]
def Ending.answer : Ending → Os.Answer
  | .program outcome => outcome.answer
  | .saved signal => .saved signal
  | .dismissed => .notFound

/-- What linger keeps of its sessions, by the key each file is kept under: one fact a file, a
live session's socket and its notification socket, a saved session's checkpoint and the end record of the last session to
hold a key, each keyed by the session's ID, which also marks a saved tmux pane as dealt with,
the names directory's entries, each a name and the ID it leads to, and the lock files a process
takes to act on an ID, which mean nothing of their own. -/
structure Records where
  /-- The IDs of the sockets in the runtime directory. -/
  sockets : List String
  /-- The IDs of the checkpoints in the state directory. -/
  checkpoints : List String
  /-- The IDs of the end records in the state directory. -/
  endings : List String
  /-- The names of the names directory's entries and the IDs they lead to. -/
  entries : List String := []
  /-- The names of the lock files, in the runtime directory and the state directory's `.locks`. -/
  locks : List String := []
  /-- The IDs of the notification sockets in the runtime directory, each a live session's, at
  the path its program's `NOTIFY_SOCKET` names. -/
  notifies : List String := []
  deriving Repr, DecidableEq

/-- Whether linger keeps a record of `key`, a name or an ID: its socket, its notification socket,
its checkpoint, its end record, or an entry of the names directory that names it or leads to
it. -/
@[expose]
def Records.holds (r : Records) (key : String) : Bool :=
  r.sockets.contains key || r.notifies.contains key || r.checkpoints.contains key ||
    r.endings.contains key ||
    r.entries.contains key

/-- What a process that held `name`'s locks leaves of the lock files as it lets them go: every other
name's lock, and each lock of `name` a session's record still holds, the rest of the records as
they were. -/
@[expose]
def Locks.releaseOf (records : Records) (name : String) : Records :=
  { records with locks := records.locks.filter fun held => held != name || records.holds held }

end Linger.Session

namespace Linger.Session.Start

/-- What `start` does with the name it is given. -/
inductive Plan where
  /-- No session holds the name: take it. -/
  | take
  /-- A live session holds the name: refuse, and say so. -/
  | running
  /-- A saved session holds the name: refuse, and say so, without resuming it. -/
  | saved
  deriving Repr, DecidableEq

/-! ### A request's answer

A command that asks a daemon for a program, as `start` and `resume` do, waits a bounded time for
the daemon's report. When that wait runs out, the two race for the request's ticket: the daemon
takes it at its commit point, before the session is visible, and the command takes it when it
stops waiting. Whoever takes it decides whether the program runs, so the command's answer cannot
contradict what happens. A daemon that took it runs the program only once a save on disk holds the
session, so a session that a crash ends after the command heard it runs is one a resume finds. A
command whose daemon took the ticket waits a bounded time more for it to say; past that, the
command says that it cannot tell whether the program runs, which that daemon alone decides, rather
than an answer the daemon could make false. -/

/-- Who took a request's ticket. -/
inductive Taker where
  /-- The daemon, at its commit point: it runs the program, or reports why it could not. -/
  | daemon
  /-- The command, when its wait ran out: the daemon runs nothing. -/
  | command
  deriving Repr, DecidableEq

/-- What a command answers about the program it asked for. -/
inductive Answer where
  /-- The program runs. -/
  | started
  /-- The program does not run. -/
  | notStarted
  /-- The daemon took the ticket and did not say, within the command's waits, whether the program
  runs: that daemon decides it, and the command cannot tell. -/
  | unknown
  deriving Repr, DecidableEq

/-- A request for a program, as the command and its daemon move it on. -/
structure Request where
  /-- Who took the ticket, once someone has. -/
  taker : Option Taker := none
  /-- Whether the daemon has decided: run the program, or not. -/
  settled : Bool := false
  /-- Whether a save on disk held the session when the daemon decided: its first, for a new
  session, or the checkpoint a resume loads. -/
  saved : Bool := false
  /-- Whether the program runs. -/
  runs : Bool := false
  /-- What the command answered, once it has. -/
  answer : Option Answer := none
  deriving Repr, DecidableEq

/-- How a request moves on, given the daemon's decision whether to run the program from whether
it took the ticket (`proceeds`), its decision whether to begin it from whether a save on disk holds
the session (`begins`), and the command's answer from whether it took the ticket and what it knows
of whether the program runs, `none` when the daemon that took the ticket did not say (`answer`).
Taking the ticket is one atomic step for either side, as unlinking one file name is: of two
unlinks of a name, one succeeds. -/
inductive Step (proceeds begins : Bool → Bool) (answer : Bool → Option Bool → Answer) :
    Request → Request → Prop where
  /-- The daemon reaches its commit point first and takes the ticket. -/
  |
  daemonTakes (r : Request) (free : r.taker = none) :
    Step proceeds begins answer r { r with taker := some .daemon }
  /-- Once someone took the ticket, the daemon decides, once: it runs the program when it took
  the ticket and decides to, when a save on disk holds the session (`saved`) and it decides to
  begin it, and when the program could start (`ok`). -/
  |
  daemonDecides (r : Request) (taken : r.taker.isSome = true) (fresh : r.settled = false)
    (saved ok : Bool) :
    Step proceeds begins answer r
      { r with
        settled := true, saved, runs := proceeds (r.taker == some .daemon) && begins saved && ok }
  /-- The command's wait runs out first: it takes the ticket and answers. -/
  |
  commandTakes (r : Request) (free : r.taker = none) (unanswered : r.answer = none) :
    Step proceeds begins answer r
      { r with
        taker := some .command, answer := some (answer true (some r.runs)) }
  /-- The daemon took the ticket: the command answers once the daemon has decided. -/
  |
  commandAnswers (r : Request) (lost : r.taker = some .daemon) (decided : r.settled = true)
    (unanswered : r.answer = none) :
    Step proceeds begins answer r { r with answer := some (answer false (some r.runs)) }
  /-- The daemon took the ticket and did not say, within the command's waits, what it decided, if
  it has: the command answers without knowing whether the program runs. -/
  |
  commandGivesUp (r : Request) (lost : r.taker = some .daemon) (unanswered : r.answer = none) :
    Step proceeds begins answer r { r with answer := some (answer false none) }

/-- The states a request reaches from its start, by either side's steps in any order. -/
inductive Reachable (proceeds begins : Bool → Bool) (answer : Bool → Option Bool → Answer) :
    Request → Prop where
  /-- Nobody has taken the ticket. -/
  | init : Reachable proceeds begins answer {}
  /-- One step further. -/
  |
  step {r s : Request} :
    Reachable proceeds begins answer r →
      Step proceeds begins answer r s → Reachable proceeds begins answer s

end Linger.Session.Start

namespace Linger.Session.Stop

/-! ### How a session's processes end

A session's program leads its own terminal session and its own process group. When the session
ends, by a kill, by a signal to its daemon or by the program's own end, its daemon signals the
program's process group, and the rest of its terminal session, with each `Send` of the session's
ending in turn, then tells how the session ended and writes the end record. A process that left the
terminal session with `setsid` is out of reach. -/

/-- How long the processes of an ending session have after each signal: after the one that asks
them to end, before SIGKILL ends what remains, and after SIGKILL, before the stop takes what still
runs as stuck: the hang bound, `Os.hangMs`, since a loaded host slows a program that saves its work
and never changes that it would. -/
@[expose]
def grace : Nat := Os.hangMs

/-- Whom one signal of an ending reaches. -/
inductive Target where
  /-- The program alone, by its pid. -/
  | program
  /-- The program's whole process group, which it leads, by one signal to the group, and the
  rest of its terminal session. -/
  | group
  deriving DecidableEq, Repr

/-- One signal of an ending: whom it reaches, which signal, and how many milliseconds the daemon
then waits for them to end. -/
structure Send where
  /-- Whom the signal reaches. -/
  target : Target
  /-- The signal's number. -/
  signal : UInt32
  /-- How long the daemon then waits, in milliseconds. -/
  wait : Nat
  deriving DecidableEq, Repr

/-- Whether a signal to `target` reaches the process `pid`, of the program `program` whose process
group `inGroup program` tells: the program alone, or every process the group signal reaches. -/
@[expose]
def reach (program : Nat) (inGroup : Nat → Nat → Bool) : Target → Nat → Bool
  | .program, pid => pid == program
  | .group, pid => inGroup program pid

/-- Of the processes `alive`, those still running after `send`: `reaches send.target pid` says
whether its signal reaches `pid`, and `gone signal ms pid` whether `pid` has ended `ms`
milliseconds after `signal` reached it. -/
@[expose]
def survivors (reaches : Target → Nat → Bool) (gone : UInt32 → Nat → Nat → Bool) (alive : List Nat)
    (send : Send) : List Nat :=
  alive.filter fun pid => !(reaches send.target pid && gone send.signal send.wait pid)

/-- How a daemon ends its program, the program's whole process group and every other process of
its terminal session: the signals it sends, in order, each to the group and with the
milliseconds it then waits for them to end. SIGHUP first, as a terminal that hangs up sends, so a
program can save its work, then SIGKILL to whatever outlives the grace. `stops_exactly` holds a
session's ending to it, so a change to its signals, their order, whom each reaches or how long the
daemon then waits is a change of that claim. -/
@[expose]
def ending : List Send := [⟨.group, 1, grace⟩, ⟨.group, 9, grace⟩]

end Linger.Session.Stop

namespace Linger.Session.Wire

/-- The protocol level a daemon speaks, which `info` reports as `protocol`, so a client can
refuse a request an older daemon cannot serve before sending it. Level 1 refuses a message it
does not know; level 2 also says how a program ended (`Msg.ended`); level 3 attaches with the
mode the client asks for (`Msg.attach`, tag 18) and reads the attach of levels 1 and 2, tag 3,
which carried only a size, as a message it does not know, so across a mismatch either side
refuses the other's attach; level 4 also says when a signal stopped the daemon, which saved the
session (`Msg.saved`, tag 19), where an older client would hear only that its connection was
lost; level 5 also says, first in an `info` answer, how many bytes of the connection's input the
daemon dropped, when it dropped any (`Msg.dropped`, tag 22), which an older client that sent input
reads as a message it does not know, and a connection that never typed never hears. A
daemon that reports no level predates the field and drops an unknown message silently. An attach
refuses a daemon of any earlier level, as one that reports none. -/
@[expose]
def protocol : Nat := 5

/-- Largest payload a frame may carry. Reads from the OS are ≤ 64 KiB, so honest senders stay
far below; a frame claiming more is either corruption or an attack, and the decoder turns it
into a connection error rather than memory growth. -/
@[expose]
def maxPayload : Nat := 262144

/-- The most bytes of a session's record text an `info` answer carries, 1 MiB: a daemon answers
the `info` of a session whose text is longer with its refusal (`infoRefusal`) instead. -/
@[expose]
def infoCap : Nat := 1048576

/-- The refusal a daemon answers the `info` of a session whose record text is longer than
`infoCap` bytes with, as an error: `info reply exceeds the byte limit`, in UTF-8. -/
@[expose]
def infoRefusal : List UInt8 := "info reply exceeds the byte limit".toUTF8.toList

/-- The message vocabulary. Payload-carrying constructors keep raw
bytes; numeric fields are encoded LE at the payload layer. `unknown`
makes the decoder total: a tag from a newer peer is data. -/
inductive Msg where
  /-- client → daemon: bytes for the pty (keystrokes, pastes). -/
  | input (bytes : List UInt8)
  /-- daemon → client: bytes from the pty (also used for history/restore). -/
  | output (bytes : List UInt8)
  /-- client → daemon: my terminal is now cols×rows, 0 in either for a terminal with no size. -/
  | resize (cols rows : UInt32)
  /-- client → daemon: I am a live client with these rights, on a cols×rows terminal; stream
  output to me. -/
  | attach (mode : Mode) (cols rows : UInt32)
  /-- client → daemon: disconnect every attached client (incl. me). -/
  | detachAll
  /-- client → daemon: terminate the session. -/
  | kill
  /-- client → daemon: describe yourself (one-shot). -/
  | info
  /-- daemon → client: `k\tv\n` lines, one per field of the session's record. -/
  | infoReply (bytes : List UInt8)
  /-- client → daemon: send scrollback and the screen as output frames, then `done`. -/
  | history
  /-- daemon → client: the session ended, with the status a shell would report for its
  program (`Outcome.status`). -/
  | exited (status : UInt32)
  /-- client → daemon: hold this connection open until the child exits. -/
  | wait
  /-- daemon → client: end of a request/reply exchange. -/
  | done
  /-- daemon → client: request failed, human-readable reason. -/
  | err (msg : List UInt8)
  /-- client → daemon: send the current screen (grid only, plain text) as
  output frames, then `done`. `linger capture` — and it marks the session
  seen (a capture is a look). -/
  | screen
  /-- daemon → client: how the session's program ended, sent just before `exited`, which
  carries the same ending as the status a shell would report. -/
  | ended (outcome : Outcome)
  /-- daemon → client: this signal stopped the daemon, which saved the session before its
  program ended; no status follows, since the program has none to report. -/
  | saved (signal : UInt8)
  /-- client → daemon: replace your image with the program at this path, which carries the
  session over without ending it, as a command does when it hands the daemon over to its own
  binary. -/
  | upgrade (exe : List UInt8)
  /-- daemon → client: how many bytes of this connection's input the daemon dropped since the
  connection came, as many as `Peer.droppedCap` at most, the session's program having left them
  no room (`Buf.Queue.offer`); first in an `info` answer, when it dropped any
  (`Effect.dropsTold`). -/
  | dropped (bytes : UInt32)
  /-- any tag this version does not know: skipped, never fatal. -/
  | unknown (tag : UInt8) (payload : List UInt8)
  deriving Repr, DecidableEq, Inhabited

/-- A message the encoder may send: its bytes fit one frame's payload, and an `unknown` message
carries a tag this version leaves unassigned, 3, the attach of levels 1 and 2, 11 to 13, the
label requests of versions before the session record had fields of its own, 21, the description
request of versions before a session's name said what it is, or one above 22, so that it cannot
read back as a known one. -/
@[expose]
def Msg.Fits : Msg → Prop
  | .input bytes | .output bytes | .infoReply bytes | .err bytes | .upgrade bytes =>
    bytes.length ≤ maxPayload
  | .unknown tag payload =>
    payload.length ≤ maxPayload ∧
      (tag = 3 ∨ (11 ≤ tag.toNat ∧ tag.toNat ≤ 13) ∨ tag.toNat = 21 ∨ 23 ≤ tag.toNat)
  | _ => True

/-- A request that looks at the session: an attach, which shows its screen, or a capture of
it. -/
@[expose]
def Msg.Looks : Msg → Prop
  | .attach _ _ _ | .screen => True
  | _ => False

/-- A message with the bytes an `input` carries left out, so that two messages the same but for
the input a person typed read the same. -/
@[expose]
def Msg.blind : Msg → Msg
  | .input _ => .input []
  | m => m

/-- What a decoder reads from chunks fed one after another, starting in state `d`, as the
runtime's read loop feeds one chunk each poll round: the state after the last chunk, and every
message read, in order. -/
@[expose]
def feedAll {D : Type} (feed : D → List UInt8 → D × List Msg) (d : D) :
    List (List UInt8) → D × List Msg
  | [] => (d, [])
  | c :: cs =>
    let r := feed d c
    let rest := feedAll feed r.1 cs
    (rest.1, r.2 ++ rest.2)

/-- The length a frame's header announces of its payload, from its four length bytes, the least
significant first. -/
@[expose]
def announced (l0 l1 l2 l3 : UInt8) : Nat :=
  l0.toNat + 256 * (l1.toNat + 256 * (l2.toNat + 256 * l3.toNat))

/-- **The whole frames of a stream, and the bytes after them**: each frame in turn, a tag, the
payload's length in four bytes (`announced`) and the payload, while a frame's header announces at
most `maxPayload` bytes and the stream holds them all; then the header of a frame that announces
more, all of the stream a decoder needs to fail, or else the bytes of a frame the stream does not
hold whole. -/
@[expose]
def frames (bytes : List UInt8) : List (List UInt8) × List UInt8 :=
  match bytes with
  | t :: l0 :: l1 :: l2 :: l3 :: rest =>
    if maxPayload < announced l0 l1 l2 l3 then ([], [t, l0, l1, l2, l3])
    else
      if rest.length < announced l0 l1 l2 l3 then ([], bytes)
      else
        ((t :: l0 :: l1 :: l2 :: l3 :: rest.take (announced l0 l1 l2 l3)) ::
            (frames (rest.drop (announced l0 l1 l2 l3))).1,
          (frames (rest.drop (announced l0 l1 l2 l3))).2)
  | _ => ([], bytes)
termination_by bytes.length
decreasing_by all_goals simp only [List.length_drop, List.length_cons]; omega

/-- **What a decoder holds of a stream**: the bytes after the stream's whole frames (`frames`), of
a frame the stream does not hold whole, or the header that fails it. -/
@[expose]
def held (bytes : List UInt8) : List UInt8 := (frames bytes).2

/-- What a stream holds past its first `n` whole frames: the frames after them, then what a
decoder holds of it (`held`). -/
@[expose]
def after (n : Nat) (bytes : List UInt8) : List UInt8 :=
  ((frames bytes).1.drop n).flatten ++ (frames bytes).2

/-- Whether a message from its daemon ends an attach: how the session's program ended, the status
of that ending, that a signal stopped the daemon, which saved the session, or a refusal. -/
@[expose]
def Msg.ends : Msg → Bool
  | .ended _ | .exited _ | .saved _ | .err _ => true
  | _ => false

/-- Whether a message tells how a session ended, as `Ending.told` tells it: how its program ended,
the status of that ending, or that a signal stopped the daemon, which saved the session. -/
@[expose]
def Msg.Tells : Msg → Prop
  | .ended _ | .exited _ | .saved _ => True
  | _ => False

/-- **The bytes an attach client writes to its terminal** of the messages one read of its
daemon's connection brings: each output's payload, in order, up to the first message that ends the
attach (`Msg.ends`). -/
@[expose]
def shown : List Msg → List UInt8
  | [] => []
  | .output bytes :: rest => bytes ++ shown rest
  | m :: rest => if m.ends then [] else shown rest

/-- **A codec**: how linger frames each message a client and its daemon exchange (`encode`) and
reads messages back from the bytes a connection brings, with a decoder (`D`) that starts as one
that read nothing (`start`), reads one chunk after another (`feed`) and may fail (`failed`), how
the bytes a person types travel to a session's program (`inputFrames`), which protocol levels an
attach admits (`admits`), and how the fields of a daemon's `info` answer read under this
version's names (`named`). -/
structure Codec where
  /-- The bytes of one message's frame. -/
  encode : Msg → List UInt8
  /-- What a decoder holds of the frames a connection's bytes brought. -/
  D : Type
  /-- The decoder of a connection that brought nothing. -/
  start : D
  /-- Whether a decoder failed, its connection's framing broken: both ends drop a connection whose
  decoder failed, rather than hold its bytes without bound. -/
  failed : D → Bool
  /-- Read one chunk with a decoder: the decoder after it, and the messages the chunk completed,
  in order. -/
  feed : D → List UInt8 → D × List Msg
  /-- The `input` messages that carry typed bytes to a session's program, in order. -/
  inputFrames : List UInt8 → List Msg
  /-- Whether an attach goes to a daemon whose `info` answer reports the protocol level `level`,
  `none` for an answer that reports no level. -/
  admits : Option Nat → Bool
  /-- A daemon's `info` answer, its fields read under this version's names. -/
  named : List (String × String) → List (String × String)

/-- Total: a payload that is no ending this version knows reads as `unknown`, so a newer
daemon's ending is never misreported as an exit code or a signal. -/
@[expose]
def readOutcome : List UInt8 → Outcome
  | 0 :: code :: _ => .exited code
  | 1 :: signal :: _ => .signaled signal
  | _ => .unknown

/-- The frame of a message whose tag is `tag` and whose payload is `payload`: the tag, the
payload's length in four bytes, the least significant first, and the payload. -/
@[expose]
def frame (tag : UInt8) (payload : List UInt8) : List UInt8 :=
  tag ::
      [UInt8.ofNat payload.length, UInt8.ofNat (payload.length / 256),
        UInt8.ofNat (payload.length / 65536), UInt8.ofNat (payload.length / 16777216)] ++
    payload

/-- **The frames of the requests a linger sends an older daemon**, as every linger that has them
frames them: a request for the session's record (`info`, tag 6) and one to end it (`kill`, tag 5),
each with no payload, as every linger since the first that spoke the wire, the daemons a takeover
reaches among them; and a request to replace the daemon's image with the program at a path
(`upgrade`, tag 20), whose payload is the path, as every linger since the first that handed a
session over, at format 1; `none` for every other message. -/
@[expose]
def frozen : Msg → Option (List UInt8)
  | .info => some (frame 6 [])
  | .kill => some (frame 5 [])
  | .upgrade exe => some (frame 20 exe)
  | _ => none

end Linger.Session.Wire

/-! ## What the bytes of a name's end record hold -/

namespace Linger.Session.Record

/-- Back from `progressCode`; any other number is no progress. -/
@[expose]
def progressOfCode : UInt8 → Option Terminal.Mediation.Progress
  | 1 => some .normal
  | 2 => some .error
  | 3 => some .indeterminate
  | 4 => some .paused
  | _ => none

/-- What a daemon saw, back from `seenByte`, with no start; `none` for a byte no answer has. -/
@[expose]
def seenOfByte (flags : UInt8) : Option Seen :=
  if flags < 40 then
    some
      { progress := progressOfCode (flags / 8), running := flags &&& 1 != 0,
        unseen := flags &&& 2 != 0, asks := flags &&& 4 != 0 }
  else none

/-- The number these bytes hold, base 256, the most significant first. -/
@[expose]
def bytesNat (bytes : List UInt8) : Nat := bytes.foldl (fun n b => 256 * n + b.toNat) 0

/-- The record these bytes hold, or `none` for bytes no version 1, 3 or 4 record has. -/
@[expose]
def decode : List UInt8 → Option Record
  | [0x4C, 0x4E, 0x47, 0x45, 1, 0] => some (.running none)
  | [0x4C, 0x4E, 0x47, 0x45, 3, 0, flags] => (seenOfByte flags).map fun seen => .running (some seen)
  | 0x4C :: 0x4E :: 0x47 :: 0x45 :: 4 :: 0 :: flags :: start =>
    (seenOfByte flags).map fun seen =>
      .running (some { seen with askedAt := some (bytesNat start) })
  | [0x4C, 0x4E, 0x47, 0x45, 1, 1, kind, code] => some (.ended (Wire.readOutcome [kind, code]))
  | [0x4C, 0x4E, 0x47, 0x45, 1, 2, signal] => some (.saved signal)
  | [0x4C, 0x4E, 0x47, 0x45, 1, 3] => some .dismissed
  | _ => none

/-- The newest format of the end records this version writes, a running session's whose ask has a
start. -/
@[expose]
def version : Nat := 4

/-- The formats of the end records this version reads: every format from the first to the newest
it writes. -/
@[expose]
def formats : List Nat := List.range' 1 version

/-- The first bytes of an end record of format `v`: `"LNGE"`, then the format's number, one
byte. -/
@[expose]
def header (v : Nat) : List UInt8 := [0x4C, 0x4E, 0x47, 0x45, UInt8.ofNat v]

/-- Whether `bytes` begin with the header of format `v`, as an end record of that format does. -/
@[expose]
def headed (v : Nat) (bytes : List UInt8) : Bool := bytes.take (header v).length == header v

/-- What an end record says its daemon saw: a running record's, and nothing of any other. -/
@[expose]
def seenOf : Record → Option Seen
  | .running seen => seen
  | _ => none

/-- What a reader holding the name learns from the name's end record file: with no file, that no
session has taken the name (`none`); from an ended record, how its program ended; from a saved
record, that a signal stopped its daemon, which saved the session, and no outcome of its
program; from a dismissed record, that a kill dismissed a saved tmux pane and nothing ended; and
from a running record, whose session gave the name up without saying how it ended,
or from bytes that are no record, that its program's ending is unknown. -/
@[expose]
def answer : Option (List UInt8) → Option Ending
  | none => none
  | some bytes =>
    match decode bytes with
    | some (.ended outcome) => some (.program outcome)
    | some (.saved signal) => some (.saved signal)
    | some .dismissed => some .dismissed
    | _ => some (.program .unknown)

/-- **An end record an older linger wrote**, frozen: the format its header names, its bytes, what
a reader holding the name learns from them, and what a summary reads from them of what the
session's daemon saw. -/
structure Reference where
  /-- The format its header names. -/
  format : Nat
  /-- Its bytes, as a linger of that format wrote them. -/
  bytes : List UInt8
  /-- What a reader holding the name learns from them. -/
  answer : Ending
  /-- What a summary reads from them of what the session's daemon saw, which it would otherwise
  ask the daemon: `none` for a record that publishes nothing, so that the summary asks. -/
  seen : Option Seen

/-- **An end record of each format**, from the first to the newest this version writes, as a
daemon of a linger that writes it wrote it, or its encoder, compiled from its sources: what a
reader holding the name learns from each, and what a summary reads from each of what the
session's daemon saw. Of format 1, the record of a program SIGHUP ended, as the daemon of linger
build 161 wrote it at a kill, which publishes nothing; of formats 2, 3 and 4, the records of
running sessions, whose ending a reader does not learn, as the daemons of linger builds 198, 241
and 439 wrote them: format 2's publishes nothing, so that a summary asks the daemon, as every
reader since format 3 has; format 3's that its daemon saw nothing; and format 4's an ask, the bell
the session rang, with the start its daemon gave it; and of format 3 again, the record of a
running session whose program declared progress under way, as the encoder of linger build 215,
compiled from its sources, wrote it of what its own machine saw: that build wrote 1 for a program
working, as every later build writes it for a command running, so it publishes a command running
and no progress, as a reader of every later build reads it. -/
@[expose]
def references : List Reference :=
  [{ format := 1, bytes := [0x4C, 0x4E, 0x47, 0x45, 1, 1, 1, 1], answer := .program (.signaled 1),
     seen := none },
    { format := 2, bytes := [0x4C, 0x4E, 0x47, 0x45, 2, 0, 1], answer := .program .unknown,
      seen := none },
    { format := 3, bytes := [0x4C, 0x4E, 0x47, 0x45, 3, 0, 0], answer := .program .unknown,
      seen := some { progress := none, running := false, unseen := false, asks := false } },
    { format := 4, bytes := [0x4C, 0x4E, 0x47, 0x45, 4, 0, 4, 144, 154, 189, 242],
      answer := .program .unknown,
      seen :=
        some
          { progress := none, running := false, unseen := false, asks := true,
            askedAt := some 2426060274 } },
    { format := 3, bytes := [0x4C, 0x4E, 0x47, 0x45, 3, 0, 1], answer := .program .unknown,
      seen := some { progress := none, running := true, unseen := false, asks := false } }]

end Linger.Session.Record

namespace Linger.Session

open Linger.Session.Wire (Msg)

/-- Most connections a session holds; a session refuses and closes one more. The daemon
stops accepting at the same count. -/
@[expose]
def maxClients : Nat := 16

/-- Most fields a session's record holds of its own, its starter, its description and an import's
provenance: booting keeps only the first this many restored fields. -/
@[expose]
def maxFields : Nat := 64

/-- The keys of the fields a session's record holds of its own: `started_by`, the name its
starter gave, which a session started new holds from its start (`Start.started`), `description`,
which an older linger's `describe` set and no command sets now, and the `tmux.` fields with which
a tmux import records the pane it came from, which only the import sets. -/
@[expose]
def recordField (key : String) : Bool :=
  key == "started_by" || key == "description" || key.startsWith "tmux."

/-- How long a session's changes may go unsaved: a session asks for a checkpoint save no later
than this after the first change no save holds, and saves on its own at most once in it. A
minute, in natural-number milliseconds, so that adding it to a deadline cannot wrap. -/
@[expose]
def ckptIntervalMs : Nat := 60000

/-- What a client attached to a session, or waiting for its end, hears when the session ends this
way: how its program ended and then the status a shell would report for that, or that a signal
stopped the daemon, which saved the session; nothing for a dismissed tmux pane, which no daemon
ran. -/
@[expose]
def Ending.told : Ending → List Msg
  | .program outcome => [.ended outcome, .exited outcome.status]
  | .saved signal => [.saved signal]
  | .dismissed => []

/-- The most bytes of a connection's input a session counts as dropped: as many as a `UInt32`
holds, so that its `info` answer tells the count exactly (`Wire.Msg.dropped`). -/
@[expose]
def Peer.droppedCap : Nat := 4294967295

/-- A connection as the protocol shows it: its identifier, its terminal's size from its latest
attach or resize message, whether it attached, and so receives the session's output, the mode it
attached with, its place in the attach order, whether it waits for the session's end, as
`linger wait` does, how many bytes of its input the daemon dropped, and whether it attached while
the scanner passed a string to the connections attached before it. -/
structure Peer where
  /-- The connection's identifier, as in `Event.connected`. -/
  id : Nat
  /-- Terminal width from the latest attach or resize message, 0 for a terminal with no size. -/
  cols : UInt32 := 80
  /-- Terminal height from the latest attach or resize message, 0 for a terminal with no size. -/
  rows : UInt32 := 24
  /-- The connection attached and receives the session's output. -/
  attached : Bool := false
  /-- What the connection may do: the mode it attached with, and `writable` before it attaches.
  Its rights come from this alone, never from its size. -/
  mode : Mode := .writable
  /-- Attach order: of the attached writable connections whose terminals have a size, the newest
  sizes the session. -/
  seq : Nat := 0
  /-- `linger wait` parked it until the session's end. -/
  waiting : Bool := false
  /-- How many bytes of the connection's input the daemon dropped since it came, the session's
  program having left them no room, as many as `Peer.droppedCap` at most. -/
  dropped : Nat := 0
  /-- The connection attached while the scanner passed a string to the connections attached before
  it (`Output.passes`), and is shown what a connection outside the string is shown
  (`Output.outside`) until the string ends (`Output.joinedAfter`). -/
  joined : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- What the operating system reports of the foreground of a session's terminal: the leader of
its foreground process group, with the words that process runs with and its directory, as the
world claim `Pty.Foreground` says. -/
structure Foreground where
  /-- The process's id, which is its group's. -/
  pid : Nat
  /-- Its words, its program's name first. -/
  argv : List String
  /-- The directory it runs in. -/
  dir : String
  deriving DecidableEq, Repr

/-- What the daemon read of the world as it was about to answer a request: the clocks, so that
`info` can say how long ago the program last wrote, its terminal's foreground, so that `info` can
say what runs there, and whether its terminal echoes what is typed. -/
structure Observation where
  /-- The monotonic clock in milliseconds, as `.tick` reads it. -/
  nowMs : Nat
  /-- The real-time clock, in seconds since the epoch. -/
  wallS : Nat
  /-- Whether the session's program is its login shell: it started with no command. -/
  login : Bool
  /-- The terminal's foreground, when the operating system reports one. -/
  foreground : Option Foreground
  /-- Whether the terminal echoes what is typed, its `ECHO` flag as the program last set it, when
  the operating system reports it. -/
  echo : Option Bool := none
  deriving DecidableEq, Repr

/-- What the runtime feeds in. All byte payloads are `List UInt8`; the
runtime converts at the fd boundary. -/
inductive Event where
  /-- A connection was accepted. -/
  | connected (id : Nat)
  /-- A connection sent this message: its framer, the decoder of `Session.wire`, read it from the
  connection's bytes. -/
  | msg (id : Nat) (m : Wire.Msg)
  /-- A connection sent bytes its framer cannot read, a frame over `Wire.maxPayload`: the
  connection closes. -/
  | malformed (id : Nat)
  /-- A connection ended, or the runtime retired it. -/
  | closed (id : Nat)
  /-- The child wrote output to the pty. -/
  | ptyOut (chunk : List UInt8)
  /-- The session's program ended this way. The runtime reports it as soon as it sees the program
  end, whether or not anything else still holds the pty, and the session then ends what of the
  program's process group and terminal session outlives it (`Effect.stopProgram`) before anyone
  hears how it ended. -/
  | childExited (outcome : Outcome)
  /-- The session's program ended this way once the daemon stopped it, as a kill asks: the
  runtime's answer to `Effect.stopProgram`. -/
  | stopped (outcome : Outcome)
  /-- The daemon heard this terminating signal, SIGHUP, SIGINT, SIGQUIT or SIGTERM, as the system
  sends at logout or shutdown: the environment stopping linger, not the program ending. -/
  | signal (signal : UInt8)
  /-- A poll round ended; `nowMs` is the monotonic clock in milliseconds. -/
  | tick (nowMs : Nat)
  /-- The daemon read the world, as it does before it answers a request: what `info` then
  reports of the session's present. -/
  | observed (observation : Observation)
  /-- The last `.checkpoint` effect failed to save. -/
  | checkpointFailed
  /-- The program sent the session this notification, one datagram to the socket its
  `NOTIFY_SOCKET` names, as `sd_notify` sends one, of at most `Notify.cap` bytes. -/
  | notified (datagram : List UInt8)
  /-- The daemon dropped a frame of this many bytes of the connection `id`'s input, the session's
  program having left it no room: the runtime's answer to `Effect.typePty`. -/
  | dropped (id : Nat) (bytes : Nat)
  deriving Repr

/-- The most bytes of one notification a daemon reads: a read takes one datagram, and the kernel
discards the rest of a longer one. -/
@[expose]
def Notify.cap : Nat := 4096

/-- The most assignments of one notification a session reads. -/
@[expose]
def Notify.keys : Nat := 64

/-- The most notifications a daemon reads in one poll round; the rest wait for the next. -/
@[expose]
def Notify.perRound : Nat := 16

/-- A notification's lines, split at each newline. -/
@[expose]
def Notify.lines : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: rest =>
    if b = 0x0A then [] :: Notify.lines rest
    else
      match Notify.lines rest with
      | line :: more => (b :: line) :: more
      | [] => [[b]]

/-- The assignment a line makes: its key, before its first `=`, and its value, after it; none
for a line with no `=`. -/
@[expose]
def Notify.assignment : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if b = 0x3D then some ([], rest)
    else (Notify.assignment rest).map fun (key, value) => (b :: key, value)

/-- The assignments a notification makes, as `sd_notify` sends them: its lines, each a key, `=`
and a value, the first `Notify.keys` of them; a line with no `=` makes none. -/
@[expose]
def Notify.assignments (datagram : List UInt8) : List (List UInt8 × List UInt8) :=
  ((Notify.lines datagram).filterMap Notify.assignment).take Notify.keys

/-- `READY`, the key that says a program is ready. -/
@[expose]
def Notify.readyKey : List UInt8 := [0x52, 0x45, 0x41, 0x44, 0x59]

/-- `STATUS`, the key whose value is a program's status text. -/
@[expose]
def Notify.statusKey : List UInt8 := [0x53, 0x54, 0x41, 0x54, 0x55, 0x53]

/-- Whether a program said it is ready in the notifications `sent`: one of them assigns
`READY=1`. Every other assignment, `RELOADING=1`, `STOPPING=1`, `MAINPID=` and `WATCHDOG=1`
among them, tells a session nothing. -/
@[expose]
def Notify.ready (sent : List (List UInt8)) : Bool :=
  sent.any fun d => (Notify.assignments d).contains (Notify.readyKey, [0x31])

/-- The status text a program last gave in the notifications `sent`, in order: the value of the
last `STATUS=` assignment, `none` before any. -/
@[expose]
def Notify.status (sent : List (List UInt8)) : Option (List UInt8) :=
  ((sent.flatMap Notify.assignments).filterMap fun (key, value) =>
      if key = Notify.statusKey then some value else none).getLast?

/-- The notifications a session's events bring it, in order. -/
@[expose]
def Notify.heard : List Event → List (List UInt8)
  | [] => []
  | .notified d :: evs => d :: Notify.heard evs
  | _ :: evs => Notify.heard evs

/-- What a session's program owns, as its session keeps it, each field from the one source its
standard names: its window's title, which OSC 0 and OSC 2 set on the session's terminal; whether
it rang the bell or posted a desktop notification, a BEL, an OSC 9 that is no ConEmu sub-command
or an OSC 777 `notify`, since the session was last looked at, and that notification's text; what
its shell's OSC 133 marks told of its commands; what the operating system last reported of its
terminal, its foreground and its echo among it; whether it said it is ready and the status
text it last gave, through `sd_notify`'s socket; and the progress it last declared with ConEmu's
OSC `9;4`. No other output and no client writes one; a look clears what is told only until
someone sees it (`fields_from_owners`). -/
structure Owned where
  /-- The window's title, as the session's terminal holds it. -/
  title : String
  /-- A bell or a notification since the session was last looked at. -/
  asks : Bool
  /-- The text of the last notification since the session was last looked at. -/
  notice : Option (List UInt8)
  /-- What the shell's marks told of its commands. -/
  commands : Commands
  /-- What the operating system last reported of the session's terminal. -/
  observed : Option Observation
  /-- The program said it is ready. -/
  ready : Bool
  /-- The status text the program last gave. -/
  status : Option (List UInt8)
  /-- The progress the program last declared, `none` before any or once it removed it. -/
  progress : Option Terminal.Mediation.Progress
  deriving Repr, DecidableEq

/-- What one chunk of output tells of what the program owns, as the terminal package's mediator
heard it: the title the terminal holds after it, whether it rang the bell or posted a
notification, the text of its last notification, its last progress report, and the shell's marks,
in order, each as `Commands.hear` says it tells; `seen` says that a client is attached, which sees
the output as it arrives, so that it leaves no ask, no notification and no ending to tell. A
progress report sets the progress, or removes it, whoever watches. -/
@[expose]
def Owned.hear (o : Owned) (title : String) (asks : Bool) (notice : Option (List UInt8))
    (progress : Option (Option Terminal.Mediation.Progress)) (marks : List Terminal.Mediation.Mark)
    (seen : Bool) : Owned :=
  { o with
    title, asks := !seen && (o.asks || asks), notice := if seen then none else notice.or o.notice,
    progress := progress.getD o.progress,
    commands :=
      { running := (marks.foldl Commands.hear o.commands).running,
        finished := if seen then none else (marks.foldl Commands.hear o.commands).finished } }

/-- What a look leaves of what the program owns: no ask, no notification and no ending to tell,
the rest as it was. -/
@[expose]
def Owned.look (o : Owned) : Owned :=
  { o with
    asks := false, notice := none, commands := { o.commands with finished := none } }

/-- What the daemon's reading of the world leaves of what the program owns: that reading. -/
@[expose]
def Owned.observe (o : Owned) (observation : Observation) : Owned :=
  { o with observed := some observation }

/-- What a notification the program sent leaves of what it owns: ready once it said so, and the
status text it gave last, the rest as it was. -/
@[expose]
def Owned.notify (o : Owned) (datagram : List UInt8) : Owned :=
  { o with
    ready := o.ready || Notify.ready [datagram], status := (Notify.status [datagram]).or o.status }

/-- A notification's text as UTF-8, as a window title is read: the longest of its bytes and the
bytes less one, two or three at the end that is UTF-8, since the mediator's cap may cut a
character short; `none` when none is. -/
@[expose]
def noticeText (bytes : List UInt8) : Option String :=
  [0, 1, 2, 3].findSome? fun cut =>
    String.fromUTF8? (ByteArray.mk (bytes.take (bytes.length - cut)).toArray)

/-- A command line as text, as a window title is read: the longest of its bytes and the bytes
less one, two or three at the end that is UTF-8, since a cap may cut a character short, followed
by `…` when that is not the whole command line; `none` when no text of it reads. -/
@[expose]
def cmdlineText (cmdline : Terminal.Mediation.Cmdline) : Option String :=
  match
    [0, 1, 2, 3].findSome? fun cut =>
      (String.fromUTF8?
            (ByteArray.mk (cmdline.bytes.take (cmdline.bytes.length - cut)).toArray)).map
        fun text => (text, cut == 0) with
  | some (text, all) =>
    if text.isEmpty then none else some (if cmdline.whole && all then text else text ++ "…")
  | none => none

/-- The keys a session's record gives its program's texts under, in its order: `title`,
`notice`, `lastcmd` and `status_text` (`Owned.texts`). -/
@[expose]
def Owned.textKeys : List String := ["title", "notice", "lastcmd", "status_text"]

/-- **The texts of what its program owns `o` that a session's record gives**, in its order and
each only when it is not empty: `title`, its window's title as the terminal holds it; `notice`,
its last notification's text, as UTF-8 (`noticeText`); `lastcmd`, the command line of the last
command that finished, as text (`cmdlineText`); and `status_text`, the status text it last gave,
as UTF-8. The record gives each text as it reads; the `info` text that carries the record scrubs
every character of every field (`Info.text`), these texts' too (`fields_from_owners`,
`drops_counted`). -/
@[expose]
def Owned.texts (o : Owned) : List (String × String) :=
  (if o.title.isEmpty then [] else [("title", o.title)]) ++
    (match o.notice.bind noticeText with
    | some text => if text.isEmpty then [] else [("notice", text)]
    | none => []) ++
    ((o.commands.finished.bind fun f => cmdlineText f.cmdline).map (("lastcmd", ·))).toList ++
    match o.status.bind noticeText with
    | some text => if text.isEmpty then [] else [("status_text", text)]
    | none => []

/-- The time a session's events have told it: the latest time among their ticks, or 0 before
any tick. A daemon's ticks read the monotonic clock as each poll round ends, so this is the time
of the last tick, and an event after them happened no earlier. -/
@[expose]
def clock : List Event → Nat
  | [] => 0
  | .tick now :: evs => max now (clock evs)
  | _ :: evs => clock evs

/-- What the runtime executes, given the type of a captured repaint. -/
inductive Effect (Plan : Type) where
  /-- Send one message to a connection. -/
  | send (id : Nat) (m : Msg)
  /-- Stream a captured repaint to a connection ahead of its later output. -/
  | replay (id : Nat) (plan : Plan)
  /-- Close a connection. -/
  | close (id : Nat)
  /-- Write bytes to the child through the pty. -/
  | writePty (bytes : List UInt8)
  /-- Write the bytes of the connection `id`'s input to the child through the pty, as `writePty`
  writes the session's own. The runtime answers whether it dropped them, the program having left
  them no room. -/
  | typePty (id : Nat) (bytes : List UInt8)
  /-- Set the pty's window size. -/
  | resizePty (cols rows : UInt32)
  /-- End the session's processes: each signal of the session's ending in turn, SIGHUP first, to
  the program's whole process group and every other process of its terminal session, until they
  end, the program among them unless it has ended by itself. The runtime answers how the program
  ended. -/
  | stopProgram
  /-- Save a checkpoint of the session. -/
  | checkpoint
  /-- Delete the session's checkpoint. -/
  | dropCheckpoint
  /-- Save the session's terminal, its screen and its scrollback, as the name's final screen: what
  a capture of the name shows once the session has ended, until the next session takes the name
  or a kill discards it. -/
  | finalScreen
  /-- Leave this as the name's end record, which the daemon writes before it gives the name
  up. -/
  | record (record : Record)
  /-- Stop the daemon; no later event is handled. -/
  | exit
  /-- Replace the daemon's image with the program at `exe`, which carries the session over, and
  answer connection `id`: once the new image serves, or with why the old one keeps serving. -/
  | upgrade (id : Nat) (exe : List UInt8)
  deriving Repr, DecidableEq

/-- Whether a session's ending is seen as it happens, among these connections: one of them is
attached, of either mode, and so is told how the session ended right after the screen it shows.
A watcher is told the same ending as a typist, so it sees it too. A connection that only waits
for the ending, as `wait` opens, hears the outcome but is shown no screen, and does not see it. -/
@[expose]
def seenBy (roster : List Peer) : Bool := roster.any (·.attached)

/-- An effect with the bytes it writes to the program left out, so that a write of what a person
typed reads the same whatever they typed. -/
@[expose]
def Effect.blind {Plan : Type} : Effect Plan → Effect Plan
  | .writePty _ => .writePty []
  | .typePty id _ => .typePty id []
  | e => e

/-- Two traces of events that differ at most in the input clients type: event by event, the same
event, or two messages from one connection, each of which fits a frame, the same but for the bytes
an `input` message carries. -/
inductive Typed : List Event → List Event → Prop where
  /-- No events. -/
  | nil : Typed [] []
  /-- The same event, then traces that differ at most in input. -/
  |
  same (ev : Event) {evs evs' : List Event} (rest : Typed evs evs') : Typed (ev :: evs) (ev :: evs')
  /-- Two messages from one connection that fit a frame and differ in the input they carry alone,
  then traces that differ at most in input. -/
  |
  msg (id : Nat) (m m' : Wire.Msg) (fits : m.Fits) (fits' : m'.Fits) (blind : m.blind = m'.blind)
    {evs evs' : List Event} (rest : Typed evs evs') : Typed (.msg id m :: evs) (.msg id m' :: evs')

/-- How an event ends the session, if it does, when `seen` says whether its ending is seen as it
happens (`seenBy`): how the session ended, and whether its last screen stays saved. A program's
own end leaves the session as its result exactly while nobody has seen it: seen as it happens, it
is discarded as a kill discards it, and with nobody attached its last screen is saved until the
first attach shows it (`Linger.App.Recovery.visit`). A terminating signal to the daemon leaves it
saved to resume, which is no ending, seen or not; a kill discards it. -/
@[expose]
def Event.ends (seen : Bool) : Event → Option (Ending × Bool)
  | .childExited outcome => some (.program outcome, !seen)
  | .stopped outcome => some (.program outcome, false)
  | .signal number => some (.saved number, true)
  | _ => none

/-- Whether an effect sends a frame of a rendered reply: an `output` frame of a history or
screen capture, or a frame of an `info` reply. -/
@[expose]
def Effect.rendered {Plan : Type} : Effect Plan → Bool
  | .send _ (.output _) | .send _ (.infoReply _) => true
  | _ => false

/-- What an effect carries of an `info` answer's record text: the payload of an `infoReply`
frame, and nothing of any other effect. -/
@[expose]
def Effect.infoPayload {Plan : Type} : Effect Plan → Option (List UInt8)
  | .send _ (.infoReply bytes) => some bytes
  | _ => none

/-- What an effect carries of a capture or of program output: the payload of an `output` frame,
and nothing of any other effect. -/
@[expose]
def Effect.outputPayload {Plan : Type} : Effect Plan → Option (List UInt8)
  | .send _ (.output bytes) => some bytes
  | _ => none

/-- Whether an effect resizes the pty. -/
@[expose]
def Effect.resizes {Plan : Type} : Effect Plan → Bool
  | .resizePty _ _ => true
  | _ => false

/-- Whether an effect streams a repaint. -/
@[expose]
def Effect.replays {Plan : Type} : Effect Plan → Bool
  | .replay .. => true
  | _ => false

/-- Whether an effect ends the session's processes. -/
@[expose]
def Effect.stops {Plan : Type} : Effect Plan → Bool
  | .stopProgram => true
  | _ => false

/-- Whether an effect saves a checkpoint. -/
@[expose]
def Effect.saves {Plan : Type} : Effect Plan → Bool
  | .checkpoint => true
  | _ => false

/-- Whether an effect sends an `output` frame: program output to an attached connection, or a
frame of a capture's reply. -/
@[expose]
def Effect.isOutput {Plan : Type} : Effect Plan → Bool
  | .send _ (.output _) => true
  | _ => false

/-- Whether an effect tells a connection how the session ended: it sends a message that tells it
(`Wire.Msg.Tells`), how the program ended, that ending's status, or that a signal stopped the
daemon, which saved the session. -/
@[expose]
def Effect.tells {Plan : Type} : Effect Plan → Bool
  | .send _ (.ended _) | .send _ (.exited _) | .send _ (.saved _) => true
  | _ => false

/-- Whether an effect is one that only a session's end asks for: its end record, its final screen
or its exit. -/
@[expose]
def Effect.final {Plan : Type} : Effect Plan → Bool
  | .record _ | .finalScreen | .exit => true
  | _ => false

/-- Whether an effect is one a connection can read: a message it sends is one the encoder may
send, within one frame's payload (`Wire.Msg.Fits`); every other effect sends no frame. -/
@[expose]
def Effect.Fits {Plan : Type} : Effect Plan → Prop
  | .send _ m => m.Fits
  | _ => True

/-- What a message's effects `effs` answer its connection `id`: no frame of a rendered reply
(`Effect.rendered`), or one reply, its rendered frames in one run that `done` to the connection
ends, and no other rendered frame. -/
@[expose]
def Effect.OneReply {Plan : Type} (id : Nat) (effs : List (Effect Plan)) : Prop :=
  effs.all (!·.rendered) ∨
    ∃ pre frames post,
      effs = pre ++ frames ++ Effect.send id .done :: post ∧
        frames.all (·.rendered) ∧ (pre ++ post).all (!·.rendered)

/-- What an event that ends the session asks first: that the session's processes end
(`Effect.stopProgram`), unless the event is the stopped program's end, the runtime's answer to
that stop; and, at the program's own end, right after the stop, that the name keep the program's
final screen (`Effect.finalScreen`). -/
@[expose]
def Event.stopsAt {Plan : Type} : Event → List (Effect Plan)
  | .childExited _ => [.stopProgram, .finalScreen]
  | .signal _ => [.stopProgram]
  | _ => []

/-- **What a session does as an event ends it** (`Event.ends`), at a state whose connections the
protocol shows as `peers`, seen as it happens when one of them is attached (`seenBy`), given the
output it flushes, the last of the program's output that its attached connections are owed: in
order, it ends the session's processes and, at its program's own end, keeps the final screen
(`Event.stopsAt`); flushes that output; tells each connection attached or waiting, in the order
of `peers`, how the session ended (`Ending.told`); closes every connection; leaves the ending's end
record; keeps its checkpoint, or drops it, as the ending says; and exits, last. Nothing for an
event that does not end the session. -/
@[expose]
def Ending.effects {Plan : Type} (ev : Event) (peers : List Peer) (flush : List (Effect Plan)) :
    List (Effect Plan) :=
  match ev.ends (peers.any (·.attached)) with
  | none => []
  | some (ending, keep) =>
    ev.stopsAt ++ flush ++
      (peers.filter fun p => p.attached || p.waiting).flatMap
        (fun p => ending.told.map (Effect.send p.id)) ++
      peers.map (fun p => Effect.close p.id) ++
      [.record ending.record, if keep then .checkpoint else .dropCheckpoint, .exit]

/-- Whether an effect drops the session's checkpoint. -/
@[expose]
def Effect.drops {Plan : Type} : Effect Plan → Bool
  | .dropCheckpoint => true
  | _ => false

/-- Whether an effect asks the daemon to exit. -/
@[expose]
def Effect.exits {Plan : Type} : Effect Plan → Bool
  | .exit => true
  | _ => false

/-- xterm's report that the terminal lost focus: `CSI O`. -/
@[expose]
def focusOut : List UInt8 := [0x1B, 0x5B, 0x4F]

/-- xterm's report that the terminal gained focus: `CSI I`. -/
@[expose]
def focusIn : List UInt8 := [0x1B, 0x5B, 0x49]

/-- Whether an effect is one a connection's close may ask: a save of the checkpoint, or the report
that the terminal lost focus (`focusOut`), owed to a program that asked for focus reports once the
last connection that could type is gone. -/
@[expose]
def Effect.closeOnly {Plan : Type} : Effect Plan → Bool
  | .checkpoint => true
  | .writePty bytes => bytes == focusOut
  | _ => false

/-- Whether an event is a tick of the session's clock. -/
@[expose]
def Event.isTick : Event → Bool
  | .tick _ => true
  | _ => false

/-- Whether a connection's messages, read in order from its attachment `attached` and its mode
`mode`, reach a kill while it may write: a watcher's kill is refused, an attach of a connection
not yet attached gives it the mode it asks for, and a writer's `detachAll` hangs up every attached
connection, its own included, after which nothing it sent acts. -/
@[expose]
def Kill.reached (attached : Bool) (mode : Mode) : List Wire.Msg → Bool
  | [] => false
  | .kill :: rest => mode != .readOnly || Kill.reached attached mode rest
  | .attach asked _ _ :: rest =>
    if attached then Kill.reached attached mode rest else Kill.reached true asked rest
  | .detachAll :: rest => (mode == .readOnly || !attached) && Kill.reached attached mode rest
  | _ :: rest => Kill.reached attached mode rest

/-- Whether effects are exactly the stop of the session's processes and then the close of the
connection `id`. -/
@[expose]
def Kill.only {Plan : Type} (id : Nat) : List (Effect Plan) → Bool
  | [.stopProgram, .close closed] => closed == id
  | _ => false

/-- Whether an event is a writer's kill: a message from a connection, which `client?` finds, that
`Kill.reached` reads as a kill, from the connection's record. -/
@[expose]
def Event.kills (client? : Nat → Option Peer) : Event → Bool
  | .msg id m => (client? id).any fun c => Kill.reached c.attached c.mode [m]
  | _ => false

/-- Whether an event is a connection's leaving: its close, or bytes from a connection, which
`client?` finds, that its framer cannot read, which the session closes. -/
@[expose]
def Event.leaves (client? : Nat → Option Peer) : Event → Bool
  | .closed _ => true
  | .malformed id => (client? id).isSome
  | _ => false

/-- Whether an effect is one a message from a connection that cannot write, or bytes its framer
cannot read, may ask: a message to the connection `id`, its close, or a save of the checkpoint,
which a last attached watcher's close asks of a session that changed. -/
@[expose]
def Effect.only {Plan : Type} (id : Nat) : Effect Plan → Bool
  | .send to _ | .close to => to == id
  | .checkpoint => true
  | _ => false

/-- The size an effect asks the pty for, its columns and rows, if it resizes the pty. -/
@[expose]
def Effect.ptySize {Plan : Type} : Effect Plan → Option (Nat × Nat)
  | .resizePty cols rows => some (cols.toNat, rows.toNat)
  | _ => none

/-- What a connection may do: whether it is attached, and its mode. -/
structure Rights where
  /-- The connection attached and receives the session's output. -/
  attached : Bool
  /-- The mode it attached with, and `writable` before it attaches. -/
  mode : Mode
  deriving Repr, DecidableEq

/-- A connection's rights, as its record holds them. -/
@[expose]
def Rights.of (c : Peer) : Rights := ⟨c.attached, c.mode⟩

/-- Whether rights are a watcher's: attached read-only. -/
@[expose]
def Rights.watcher (r : Rights) : Bool := r.attached && r.mode == .readOnly

/-- Whether a connection, whose record is `client` if the session holds one, cannot write: the
session holds no record of it, as of a connection that never connected or whose frames failed to
decode, which the session closed, or it is a watcher. -/
@[expose]
def Rights.inert (client : Option Peer) : Bool := (client.map Rights.of).all Rights.watcher

/-- The rights a connection holds after its messages, read in order from the rights `r`: an attach
of a connection not yet attached gives it the mode it asks for; a kill from a connection that is no
watcher, or a `detachAll` from one that is attached, ends what its messages do, since the session
then closes the connection; no other message changes them. -/
@[expose]
def Rights.read : Rights → List Wire.Msg → Rights
  | r, [] => r
  | r, .attach asked _ _ :: rest =>
    if r.attached then Rights.read r rest else Rights.read ⟨true, asked⟩ rest
  | r, .kill :: rest => if r.mode == .readOnly then Rights.read r rest else r
  | r, .detachAll :: rest => if r.mode == .readOnly || !r.attached then Rights.read r rest else r
  | r, _ :: rest => Rights.read r rest

/-- **The rights of the connection `id` after an event**, at a state whose records `client?` finds
and which holds `count` connections: a connection the session holds no record of gains a writer's
rights, unattached, when it connects while the session holds fewer than `maxClients`; a message
from it gives it the rights `Rights.read` gives that message from its record's, and bytes its
framer cannot read leave it none, since the session closes it; its close ends its rights; and no
other event changes them. -/
@[expose]
def Rights.after (client? : Nat → Option Peer) (count : Nat) (ev : Event) (id : Nat) :
    Option Rights :=
  match ev with
  | .connected i =>
    if i == id && (client? id).isNone then
      if count < maxClients then some ⟨false, .writable⟩ else none
    else (client? id).map Rights.of
  | .msg i m =>
    if i == id then (client? id).map fun c => Rights.read (Rights.of c) [m]
    else (client? id).map Rights.of
  | .malformed i => if i == id then none else (client? id).map Rights.of
  | .closed i => if i == id then none else (client? id).map Rights.of
  | _ => (client? id).map Rights.of

/-- Whether a message is one this version does not know: an `unknown`. -/
@[expose]
def Unknown.is : Wire.Msg → Bool
  | .unknown _ _ => true
  | _ => false

/-- The refusal of a message this version does not know, to the connection `id` that sent it. -/
@[expose]
def Unknown.refusal {Plan : Type} (id : Nat) : Effect Plan :=
  .send id (.err "unknown message".toUTF8.toList)

/-- Whether a connection's record sizes the session: attached, writable, and with a terminal that
has a size. A watcher never does, nor does a terminal with no size yet. -/
@[expose]
def Size.sizes (c : Peer) : Bool := c.attached && c.mode == .writable && c.cols != 0 && c.rows != 0

/-- The record that owns the session's size among the records `roster`: of those that size the
session (`Size.sizes`), the one that attached last (`Peer.seq`), the later in the roster on a
tie. -/
@[expose]
def Size.owner (roster : List Peer) : Option Peer :=
  roster.foldl (fun best c => if Size.sizes c && best.all (·.seq ≤ c.seq) then some c else best)
    none

/-- The records `roster` with the record `c` in place of each that has its identifier. -/
@[expose]
def Size.placed (roster : List Peer) (c : Peer) : List Peer :=
  roster.map fun b => if b.id == c.id then c else b

/-- Whether the record `c` of an attached connection, in place of its own among the records
`roster` (`Size.placed`), applies its size: it sizes the session and owns the size, which it does
at once when it attached in the messages at hand (`fresh`), since an attach ranks above every
connection attached before it. -/
@[expose]
def Size.owns (roster : List Peer) (c : Peer) (fresh : Bool) : Bool :=
  Size.sizes c && (fresh || (Size.owner (Size.placed roster c)).any (·.id == c.id))

/-- The size a request of `cols` by `rows` gives a terminal whose size is `size`: none when the
terminal's size already meets it, exactly or once clamped, and otherwise the request clamped as the
terminal clamps it (`Terminal.Vt.clampDim`). -/
@[expose]
def Size.next (size : Nat × Nat) (cols rows : UInt32) : Option (Nat × Nat) :=
  if
      (size.1 == cols.toNat && size.2 == rows.toNat) ||
        (size.1 == Terminal.Vt.clampDim cols.toNat &&
          size.2 == Terminal.Vt.clampDim rows.toNat) then
    none
  else some (Terminal.Vt.clampDim cols.toNat, Terminal.Vt.clampDim rows.toNat)

/-- **The size rule**, at one message, from the connection whose record reads as `c`, among the
records `roster` the session held before the messages at hand, with `fresh` whether the connection
attached in them, and `size` the terminal's size: the size the message gives the pty, if any, and
the record and `fresh` after it; none when the message ends what the connection does, as a kill from
a connection that is no watcher does, or a `detachAll` from one that is attached.
An attach of a connection not yet attached, or a resize from an attached one, applies its size
when its record owns the size after it (`Size.owns`); a resize from a connection not attached
applies its size, when it has no zero, while no record sizes the session. -/
@[expose]
def Size.ask (roster : List Peer) (c : Peer) (fresh : Bool) (size : Nat × Nat) :
    Wire.Msg → Option (Option (Nat × Nat) × Peer × Bool)
  | .attach mode cols rows =>
    if c.attached then some (none, c, fresh)
    else
      some
        (if
              Size.owns roster
                { c with
                  attached := true, mode, cols, rows }
                true then
            Size.next size cols rows
          else none,
          { c with
            attached := true, mode, cols, rows },
          true)
  | .resize cols rows =>
    if c.attached then
      some
        (if
              Size.owns roster
                { c with
                  cols, rows }
                fresh then
            Size.next size cols rows
          else none,
          { c with
            cols, rows },
          fresh)
    else
      some
        (if (Size.owner (Size.placed roster c)).isNone && cols != 0 && rows != 0 then
            Size.next size cols rows
          else none,
          c, fresh)
  | .kill => if c.mode == .readOnly then some (none, c, fresh) else none
  | .detachAll => if c.mode == .readOnly || !c.attached then some (none, c, fresh) else none
  | _ => some (none, c, fresh)

/-- The sizes the size rule gives the pty at messages, in order (`Size.ask`), each from the
terminal's size the sizes before it leave. -/
@[expose]
def Size.asks (roster : List Peer) : Peer → Bool → Nat × Nat → List Wire.Msg → List (Nat × Nat)
  | _, _, _, [] => []
  | c, fresh, size, m :: rest =>
    match Size.ask roster c fresh size m with
    | none => []
    | some (next, c', fresh') => next.toList ++ Size.asks roster c' fresh' (next.getD size) rest

/-- **The sizes the pty is owed at an event**, at a state whose records `client?` finds and whose
connections are `roster`, with a terminal whose size is `size`: at a message from a connection the
state holds a record of, the size the size rule gives that message, from its record and never from
what the session asks; none at any other event. -/
@[expose]
def Size.owed (client? : Nat → Option Peer) (roster : List Peer) (size : Nat × Nat) :
    Event → List (Nat × Nat)
  | .msg id m =>
    match client? id with
    | none => []
    | some c => Size.asks roster c false size [m]
  | _ => []

/-- **The terminal's size after an event**, as the size rule gives it, at a state whose records
`client?` finds and whose connections are `roster`, with a terminal whose size is `size`: the last
size the pty is owed at the event (`Size.owed`), and `size` when it is owed none. -/
@[expose]
def Size.after (client? : Nat → Option Peer) (roster : List Peer) (size : Nat × Nat) (ev : Event) :
    Nat × Nat := (Size.owed client? roster size ev).getLast?.getD size

/-- The session after a trace of events, given its transition: each event starts from the state
the previous one left, and the effects come out in the order the events asked for them. -/
@[expose]
def trace {S E F : Type} (step : S → E → S × List F) (s : S) : List E → S × List F
  | [] => (s, [])
  | ev :: evs =>
    let r := step s ev
    let rest := trace step r.1 evs
    (rest.1, r.2 ++ rest.2)

/-- Where the state a daemon runs comes from: a boot, with the terminal, the record fields and the
metadata the session starts with, as a start or a resume gives them; or an upgrade's handoff,
whatever bytes the old image wrote, which the new image loads or refuses. -/
inductive Origin (V : Type) where
  /-- A boot, with the terminal the session starts with, its record fields and its metadata. -/
  | boot (vt : V) (fields metadata : List (String × String))
  /-- An upgrade's handoff: the bytes the old image wrote. -/
  | handed (bytes : List UInt8)

/-- The state a session starts from, given how it boots and how it loads a handoff: a boot's, or
the state a handoff's bytes load into, none for bytes it refuses. -/
@[expose]
def Origin.start {V S W : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) : Origin V → Option S
  | .boot vt fields metadata => some (boot vt fields metadata)
  | .handed bytes => (load bytes).map (·.1)

/-- **The states a daemon runs**: the state a session reaches from an origin after a trace of
events, given how it boots, how it loads a handoff and its transition; none from a handoff it
refuses. A daemon boots or loads a handoff, then steps each event in turn until one asks it to
exit, so every state it runs is one of these, and a headline over every origin and trace holds of
each. -/
@[expose]
def reach {V S W F : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List F) (o : Origin V)
    (pre : List Event) : Option S := (o.start boot load).map fun s => (trace step s pre).1

/-- Whether `p` holds of the terminal an origin starts with: of a boot's, the terminal it boots
with; of a handoff, always, since the terminal its load takes is one the checkpoint codec
decoded. -/
@[expose]
def Origin.holds {V : Type} (p : V → Prop) : Origin V → Prop
  | .boot vt _ _ => p vt
  | .handed _ => True

/-- Whether an origin starts the scanner of the program's output in step with the terminal,
given how a handoff loads, whether a terminal's parser holds no partial sequence (`quiet`), and a
state's terminal and scanner: a boot's terminal is quiet, and a handoff's bytes load, when they
load, a quiet terminal with its scanner outside any sequence, as a daemon of this version saves
one. -/
@[expose]
def Origin.InStep {V S W : Type} (load : List UInt8 → Option (S × W)) (quiet : V → Bool)
    (terminal : S → V) (scanner : S → Terminal.Mediation.Scan) : Origin V → Prop
  | .boot vt _ _ => quiet vt = true
  | .handed bytes => ∀ r, load bytes = some r → quiet (terminal r.1) = true ∧ scanner r.1 = .ground

/-- The effects a daemon asks for over the events `rest` after a trace `pre` from an origin,
given how it boots, how it loads a handoff and its transition, in order: none from a handoff it
refuses. -/
@[expose]
def traceAfter {V S W F : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List F) (o : Origin V)
    (pre rest : List Event) : Option (List F) :=
  (reach boot load step o pre).map fun s => (trace step s rest).2

/-- The handoff the state a daemon reaches from an origin after a trace saves, with what the
daemon kept for it (`w`), given how it boots, loads a handoff, steps and saves one: none from a
handoff it refuses, and none when the state saves none. -/
@[expose]
def saveAt {V S W F : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List F)
    (save : S → W → Option (List UInt8)) (o : Origin V) (pre : List Event) (w : W) :
    Option (List UInt8) := (reach boot load step o pre).bind (save · w)

/-- **Whether a trace leaves the session unended**: no event of the trace `pre` ended it. A
state holds no part of a frame, which a connection's framer holds in front of the session, so a
handoff of an unended state loses nothing of the trace that reached it. -/
@[expose]
def Trace.unended (pre : List Event) : Bool := pre.all fun ev => (ev.ends true).isNone

/-- **What a writer's `detachAll` asks**, from the connection `id`, at a state whose connections
are `roster`: the close of every attached connection, in roster order, its own among them when it
is attached, and then `done` to it. -/
@[expose]
def DetachAll.effects {Plan : Type} (roster : List Peer) (id : Nat) : List (Effect Plan) :=
  (roster.filter (·.attached)).map (fun p => Effect.close p.id) ++ [.send id .done]

/-- **The ending protocol** (`ending_protocol`), of a machine, how it boots, how it loads a
handoff and its transition, observed through its connections `peers` and its terminal `terminal`:
at every state the machine reaches, an event that ends the session asks for exactly what
`Ending.effects` lists, given the output it flushes, and leaves the terminal as it was; any other
event asks for no end record, final screen or exit, and, before any ending, tells no connection how
the session ended; and, before any ending, a `wait` from a connection the protocol shows leaves
that connection waiting, so that the ending, which tells each connection attached or waiting, tells
it. -/
@[expose, reducible]
def EndingProtocol {V S W T Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (peers : S → List Peer) (terminal : S → T) : Prop :=
  (∀ (o : Origin V) (pre : List Event) (ev : Event),
      ((ev.ends true).isSome = true →
          (reach boot load step o pre).map (fun s => (step s ev).2) =
              (reach boot load step o pre).map
                (fun s => Ending.effects ev (peers s) ((step s ev).2.filter Effect.isOutput)) ∧
            (reach boot load step o (pre ++ [ev])).map terminal =
              (reach boot load step o pre).map terminal) ∧
        ((ev.ends true).isNone = true →
          (reach boot load step o pre).all (fun s => (step s ev).2.all (!·.final)) = true ∧
            ((∀ e ∈ pre, (e.ends true).isNone) →
              (reach boot load step o pre).all (fun s => (step s ev).2.all (!·.tells)) = true))) ∧
    ∀ (o : Origin V) (pre : List Event) (id : Nat),
      (∀ e ∈ pre, (e.ends true).isNone) →
        (reach boot load step o pre).all
            (fun s =>
              !(peers s).any (·.id == id) ||
                (peers (step s (.msg id .wait)).1).any fun p => p.id == id && p.waiting) =
          true

/-- **What a connection may do** (`writers_only`), of a machine, how it boots, how it loads a
handoff and its transition, observed through the record an identifier finds (`client?`), its
connections (`roster`), its terminal and the terminal's size (`size`): at every state the machine
reaches, a message from a connection that cannot write (`Rights.inert`), and bytes from it its
framer cannot read, ask only effects addressed to it and saves (`Effect.only`); a message this
version does not know (`Unknown.is`), from a connection the state holds a record of, asks exactly
its refusal; every event leaves a connection the rights `Rights.after` gives it, and asks the pty
exactly the sizes the size rule owes it (`Size.owed`), read from the messages and never from the
effects; a message leaves the terminal the size the rule gives it (`Size.after`); a message of
either kind leaves the terminal as it was; and so do bytes a framer cannot read, whoever sent
them; and a writer's `detachAll` asks exactly the close of every attached connection and then
`done` (`DetachAll.effects`), and its `upgrade`, from a connection not attached, asks exactly the
upgrade it names. -/
@[expose, reducible]
def WritersOnly {V S W T Plan : Type} [DecidableEq Plan]
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (roster : S → List Peer) (terminal : S → T)
    (size : S → Nat × Nat) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg),
    (reach boot load step o pre).all
          (fun s =>
            (!Rights.inert (client? s id) ||
                (step s (.msg id m)).2.all (Effect.only id) &&
                  (step s (.malformed id)).2.all (Effect.only id)) &&
              (client? s id).all
                (fun _ => !Unknown.is m || (step s (.msg id m)).2 == [Unknown.refusal id]) &&
              (client? (step s ev).1 id).map Rights.of ==
                Rights.after (client? s) (roster s).length ev id &&
              (step s ev).2.filterMap Effect.ptySize ==
                Size.owed (client? s) (roster s) (size s) ev &&
              size (step s (.msg id m)).1 ==
                Size.after (client? s) (roster s) (size s) (.msg id m)) =
        true ∧
      (reach boot load step o (pre ++ [.msg id m])).map terminal =
        (reach boot load step o pre).map
          (fun s =>
            bif Rights.inert (client? s id) || Unknown.is m then terminal s
            else terminal (step s (.msg id m)).1) ∧
      (reach boot load step o (pre ++ [.malformed id])).map terminal =
        (reach boot load step o pre).map terminal ∧
      ∀ s,
        reach boot load step o pre = some s →
          ∀ c,
            client? s id = some c →
              c.mode = .writable →
              (step s (.msg id .detachAll)).2 = DetachAll.effects (roster s) id ∧
                (c.attached = false →
                  ∀ exe, (step s (.msg id (.upgrade exe))).2 = [.upgrade id exe])

/-- **Typed input is never recorded** (`input_unrecorded`), of a machine, how it boots, how it
loads a handoff and its transition: from every origin, two traces that differ only in the input
their messages carry (`Typed`) reach the same state, and ask the same effects but for what they
write the program (`Effect.blind`). -/
@[expose, reducible]
def InputUnrecorded {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan)) : Prop :=
  ∀ (o : Origin V) (evs evs' : List Event),
    Typed evs evs' →
      reach boot load step o evs = reach boot load step o evs' ∧
        (o.start boot load).map (fun s => (trace step s evs).2.map Effect.blind) =
          (o.start boot load).map (fun s => (trace step s evs').2.map Effect.blind)

/-- **The stop's discipline** (`stops_exactly`), of a machine, how it boots, how it loads a handoff
and its transition, observed through the record an identifier finds (`client?`) and its terminal,
with its stop sequence `ending`, from the origin `o` after the trace `pre`, at the event `ev` and at
the message `m` of the connection `id`, on a host where `gone sig ms pid` says whether the process
`pid` has ended `ms` milliseconds after the signal `sig` reached it, and `member pgid pid` and
`reaches pgid pid` whether `pid` is in the process group `pgid` and whether a signal to that group
reaches it: at every state the machine reaches, only an ending or a writer's kill asks the stop,
and only a tick, a connection's leaving and an ending a save, of which only an ending deletes the
checkpoint; a writer's kill (`Event.kills` at `.msg`) asks exactly the stop and the close of its
connection (`Kill.only`), and leaves the terminal as it was; and a connection's close asks at most
a save and the report that the program lost focus (`Effect.closeOnly`), and leaves the terminal as
it was. The stop sequence is linger's ending (`Stop.ending`), its signals, their order, whom each
reaches and how long the daemon then waits: SIGHUP to the program's group, then SIGKILL to it,
each followed by the grace; and it leaves running no process of any list `alive` of members of the
program's group. `stops_exactly` takes what this rests on of the host as hypotheses: that SIGKILL
ends a process within the grace (`Signal.Ends gone`), and that a signal to a group reaches each of
its members (`Os.Signal.Group member reaches`). -/
@[expose, reducible]
def StopsExactly {V S W T Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (terminal : S → T) (ending : List Stop.Send) (o : Origin V)
    (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg) (gone : UInt32 → Nat → Nat → Bool)
    (member reaches : Nat → Nat → Bool) : Prop :=
  ∀ (program : Nat) (alive : List Nat),
    alive.all (member program) = true →
      (reach boot load step o pre).all
            (fun s =>
              !((step s ev).2.any Effect.stops) ||
                ((ev.ends true).isSome || ev.kills (client? s))) =
          true ∧
        (reach boot load step o pre).all
            (fun s =>
              (!((step s ev).2.any Effect.saves) ||
                  (ev.isTick || ev.leaves (client? s) || (ev.ends true).isSome)) &&
                (!((step s ev).2.any Effect.drops) || (ev.ends true).isSome)) =
          true ∧
        (reach boot load step o pre).all
            (fun s => !(Event.msg id m).kills (client? s) || Kill.only id (step s (.msg id m)).2) =
          true ∧
        (reach boot load step o (pre ++ [.msg id m])).map terminal =
          (reach boot load step o pre).map
            (fun s =>
              bif (Event.msg id m).kills (client? s) then terminal s
              else terminal (step s (.msg id m)).1) ∧
        (reach boot load step o pre).all (fun s => (step s (.closed id)).2.all Effect.closeOnly) =
          true ∧
        (reach boot load step o (pre ++ [.closed id])).map terminal =
          (reach boot load step o pre).map terminal ∧
        ending = Stop.ending ∧
        ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive = []

/-! ## What reaches the screen and the program -/

/-- The bytes an effect writes the program's terminal, if it writes it. -/
@[expose]
def Effect.pty? {Plan : Type} : Effect Plan → Option (List UInt8)
  | .writePty bytes | .typePty _ bytes => some bytes
  | _ => none

/-- Whether the writes to the program's terminal among effects lead them: none follows an effect
of another kind. -/
@[expose]
def Effect.ptyLeads {Plan : Type} (effs : List (Effect Plan)) : Bool :=
  (effs.dropWhile (·.pty?.isSome)).all (·.pty?.isNone)

/-- **The screen and the scanner after an event**, from the screen and the scanner `m` before it:
a chunk of the program's output feeds the screen (`feed`) and moves the scanner as the mediation
`mediate` does; an ending returns the scanner to ground and keeps the screen; any other event
keeps the scanner and resizes the screen (`resize`) at each size the event's effects `effs` ask
the pty, in order. -/
@[expose]
def Mediated.after {V Plan : Type} (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (m : V × Terminal.Mediation.Scan) (effs : List (Effect Plan)) :
    Event → V × Terminal.Mediation.Scan
  | .ptyOut chunk => (feed m.1 chunk, (mediate m.1 m.2 chunk).scan)
  | .childExited _ | .stopped _ | .signal _ => (m.1, .ground)
  | _ => ((effs.filterMap Effect.ptySize).foldl (fun v size => resize v size.1 size.2) m.1, m.2)

/-- **The screen is the program's output** (`screen_is_output`), of a machine, how it boots, how
it loads a handoff and its transition, whose screen and scanner `screen` and `scanner` observe:
from every origin, each event leaves the screen and the scanner as `Mediated.after` gives them
from those before it, through the terminal's `feed` and `resize` and the mediation `mediate`; and
a boot starts from its terminal, with the scanner at ground. So the screen is the start's, fed
every chunk the program wrote and resized at every pty resize, in order, and nothing else changes
it; an ending changes the scanner alone. -/
@[expose, reducible]
def ScreenIsOutput {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (screen : S → V) (scanner : S → Terminal.Mediation.Scan) (feed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V) : Prop :=
  (∀ (o : Origin V) (pre : List Event) (ev : Event),
      (reach boot load step o (pre ++ [ev])).map (fun s => (screen s, scanner s)) =
        (reach boot load step o pre).map fun s =>
          Mediated.after feed resize mediate (screen s, scanner s) (step s ev).2 ev) ∧
    ∀ (vt : V) (fields metadata : List (String × String)),
      screen (boot vt fields metadata) = vt ∧ scanner (boot vt fields metadata) = .ground

/-- Whether a connection other than `id`, among the records `roster`, can type: it is attached
and writable. -/
@[expose]
def Hears.others (roster : List Peer) (id : Nat) : Bool :=
  roster.any fun c => c.id != id && c.attached && c.mode == .writable

/-- The focus report owed as the connection whose record is `c` leaves, to a program that asked
for focus reports (`events`), when `others` says whether another connection can type: `focusOut`
when it was the last that could. -/
@[expose]
def Hears.left (events others : Bool) (c : Peer) : List (List UInt8) :=
  if events && !others && c.attached && c.mode == .writable then [focusOut] else []

/-- **What messages write the program**, read in order from the rights `r` of the connection that
sent them, to a program that asked for focus reports when `events` says, when `others` says
whether another connection can type: the bytes of each input message from a connection that is no
watcher; `focusIn` when an attach of a connection not yet attached, asking to write, makes it the
first that can; and nothing after a message that ends what the connection does, a kill from a
connection that is no watcher or a `detachAll` from an attached one (`Rights.read`). -/
@[expose]
def Hears.msgs (events others : Bool) : Rights → List Wire.Msg → List (List UInt8)
  | _, [] => []
  | r, .input bytes :: rest =>
    (if r.mode == .readOnly then [] else [bytes]) ++ Hears.msgs events others r rest
  | r, .attach asked _ _ :: rest =>
    if r.attached then Hears.msgs events others r rest
    else
      (if events && !others && asked == .writable then [focusIn] else []) ++
        Hears.msgs events others ⟨true, asked⟩ rest
  | r, .kill :: rest => if r.mode == .readOnly then Hears.msgs events others r rest else []
  | r, .detachAll :: rest =>
    if r.mode == .readOnly || !r.attached then Hears.msgs events others r rest else []
  | r, _ :: rest => Hears.msgs events others r rest

/-- **What the program is owed at an event**, in order, at a state whose records `client?` finds
and whose connections are `roster`, whose program asked for focus reports when `events` says, and
whose screen and scanner are `m`: at a message from a connection the state holds a record of, what
`Hears.msgs` gives that message from the rights of its record; at bytes from it its framer cannot
read, which the session closes, and at its close, the report it owes as it leaves (`Hears.left`);
at a chunk of output, in one write, the answers the mediation `mediate` gives to the queries in
it, if any; and nothing at any other event. -/
@[expose]
def Hears.owed {V : Type}
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (events : Bool) (client? : Nat → Option Peer) (roster : List Peer)
    (m : V × Terminal.Mediation.Scan) : Event → List (List UInt8)
  | .msg id m =>
    (client? id).elim [] fun c => Hears.msgs events (Hears.others roster id) (Rights.of c) [m]
  | .malformed id | .closed id => (client? id).elim [] (Hears.left events (Hears.others roster id))
  | .ptyOut chunk =>
    if (mediate m.1 m.2 chunk).replies.isEmpty then [] else [(mediate m.1 m.2 chunk).replies]
  | _ => []

/-- **The program hears exactly its input, its focus reports and its answers**
(`program_hears_exactly`), of a machine, how it boots, how it loads a handoff and its transition,
whose records `client?` finds and whose connections are `roster`, and whose screen, scanner and
terminal modes `screen`, `scanner` and `modes` observe, with the mediation `mediate`: at every
state the machine reaches, each event writes the program's terminal
exactly what `Hears.owed` gives; a chunk of output asks those writes before any other effect
(`Effect.ptyLeads`); and an input message asks nothing but writes to the program's terminal. -/
@[expose, reducible]
def HearsExactly {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (roster : S → List Peer) (screen : S → V)
    (scanner : S → Terminal.Mediation.Scan) (modes : V → Terminal.Vt.Modes)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8),
    (reach boot load step o pre).map (fun s => (step s ev).2.filterMap Effect.pty?) =
        (reach boot load step o pre).map
          (fun s =>
            Hears.owed mediate (modes (screen s)).focusEvents (client? s) (roster s)
              (screen s, scanner s) ev) ∧
      (reach boot load step o pre).all
          (fun s =>
            Effect.ptyLeads (step s (.ptyOut chunk)).2 &&
              (step s (.msg id (.input chunk))).2.all (·.pty?.isSome)) =
        true

/-- The bytes of the connection `id`'s input an event says the daemon dropped: a drop's frame, of
that connection, and none at any other event. -/
@[expose]
def Event.droppedOf (id : Nat) : Event → Nat
  | .dropped i bytes => if i = id then bytes else 0
  | _ => 0

/-- What an `info` answer to the connection `id` tells first of the bytes of its input the daemon
dropped, `bytes`: nothing when it dropped none, and else a `dropped` message that counts them, as
many as `Peer.droppedCap` at most, so that the count it tells is never 0. -/
@[expose]
def Effect.dropsTold {Plan : Type} (id bytes : Nat) : List (Effect Plan) :=
  if bytes = 0 then [] else [.send id (.dropped (UInt32.ofNat (min bytes Peer.droppedCap)))]

/-- The line an `info` answer's text gives a field of the session's record, as characters: its key,
a tab, its value and a newline, each character of the key and the value a terminal would not
print shown as U+FFFD (`Terminal.Render.scrub`). -/
@[expose]
def Info.line (field : String × String) : List Char :=
  field.1.toList.map Terminal.Render.scrub ++ '\t' :: field.2.toList.map Terminal.Render.scrub ++
    ['\n']

/-- **The text an `info` answer carries of a session's record** `record`: the line of each field
(`Info.line`), in order, in UTF-8. -/
@[expose]
def Info.text (record : List (String × String)) : List UInt8 :=
  (record.flatMap Info.line).flatMap String.utf8EncodeChar

/-- The keys of the fields a session's record gives of the build that answers rather than of the
session: the protocol level of its wire, its version, its build's number, the format of the
handoffs it writes and that it renames sessions. -/
@[expose]
def Info.built : List String := ["wire", "version", "build", "handoff", "renames"]

/-- **A connection's `info` tells how much of its input the daemon dropped, and carries the
session's record** (`drops_counted`), of a machine, how it boots, how it loads a handoff and its
transition, whose records of connections `client?` finds, whose record its `info` answers list
(`record`) and whose `info` answers carry the text `infoText`: from every origin, once a trace
admits the connection `id`, of which no record was held before, and goes on with events none of
which admits another connection under it, while the session holds its record, the answer to an
`info` it asks for tells first, as `Effect.dropsTold` does, the bytes of every frame of its input
the trace says the daemon dropped since its admission, as many as `Peer.droppedCap` at most, and
tells no other count; and when the state's text is at most `Wire.infoCap` bytes, the rest of the
answer is its record frames, sent to the connection, none empty, whose payloads joined in order
are the text, then `done`, and nothing else, since a client reads an answer up to its `done`; and
when the text is longer, the rest is the refusal `Wire.infoRefusal` alone, so that no answer
carries a record cut short; and at every state the text is the record's, a line of each field in
order (`Info.text`). A daemon feeds the drop of a frame back before it steps the connection's next
message (`Driver.settle`), so the `info` after a connection's frames counts every byte of them it
dropped. -/
@[expose, reducible]
def CountsDrops {V S W Plan : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (record : S → List (String × String))
    (infoText : S → List UInt8) : Prop :=
  (∀ (o : Origin V) (pre post : List Event) (id : Nat) (s : S),
      (reach boot load step o pre).bind (client? · id) = none →
        Event.connected id ∉ post →
        reach boot load step o (pre ++ Event.connected id :: post) = some s →
        (client? s id).isSome = true →
        ∃ rest : List (Effect Plan),
          (step s (.msg id .info)).2 =
              Effect.dropsTold id (min (post.map (Event.droppedOf id)).sum Peer.droppedCap) ++
                rest ∧
            (∀ bytes, Effect.send id (.dropped bytes) ∉ rest) ∧
            ((infoText s).length ≤ Wire.infoCap →
              ∃ frames : List (List UInt8),
                rest =
                    frames.map (fun p => Effect.send id (.infoReply p)) ++ [Effect.send id .done] ∧
                  frames.flatten = infoText s ∧ ∀ p ∈ frames, p ≠ []) ∧
            (Wire.infoCap < (infoText s).length →
              rest = [Effect.send id (.err Wire.infoRefusal)])) ∧
    ∀ (s : S), infoText s = Info.text (record s)

/-! ## What clients see of the screen -/

/-- **The pty's resizes and the repaints messages ask**, in order, read from the record `c` of the
connection `id` that sent them, among the records `roster` the session held before them, with
`fresh` whether the connection attached in them, and `size` and `v` the terminal's size and
screen: at each message, the new size the size rule gives it, if any
(`Size.ask`), as a resize of the pty, then, at the message that attaches the connection, the
repaint (`start`) of the screen as that size leaves it (`resize`), to that connection; and nothing
after a message that ends what the connection does. -/
@[expose]
def Repaint.msgs {V Plan : Type} (resize : V → Nat → Nat → V) (start : V → Plan)
    (roster : List Peer) (id : Nat) :
    Peer → Bool → Nat × Nat → V → List Wire.Msg → List (Effect Plan)
  | _, _, _, _, [] => []
  | c, fresh, size, v, m :: rest =>
    match Size.ask roster c fresh size m with
    | none => []
    | some (next, c', fresh') =>
      next.toList.map (fun size => Effect.resizePty (UInt32.ofNat size.1) (UInt32.ofNat size.2)) ++
        (if !c.attached && c'.attached then
          [Effect.replay id (start (next.elim v fun size => resize v size.1 size.2))]
        else []) ++
        Repaint.msgs resize start roster id c' fresh' (next.getD size)
          (next.elim v fun size => resize v size.1 size.2) rest

/-- **The pty's resizes and the repaints owed at an event**, in order, at a state whose records
`client?` finds and whose connections are `roster`, with a terminal whose size is `size` and whose
screen is `v`: at a message from a connection the state holds a record of, what that message asks
(`Repaint.msgs`), from its record; none at any other event. -/
@[expose]
def Repaint.owed {V Plan : Type} (resize : V → Nat → Nat → V) (start : V → Plan)
    (client? : Nat → Option Peer) (roster : List Peer) (size : Nat × Nat) (v : V) :
    Event → List (Effect Plan)
  | .msg id m =>
    match client? id with
    | none => []
    | some c => Repaint.msgs resize start roster id c false size v [m]
  | _ => []

/-- Whether a message attaches a connection not yet attached, from the connection whose record
`c` the session holds: the message is an attach, and the connection is not attached. -/
@[expose]
def Repaint.first (c : Option Peer) : Wire.Msg → Bool
  | .attach .. => c.any (!·.attached)
  | _ => false

/-- Whether effects ask nothing before their first repaint but the pty's resizes, then writes of
the focus-in report (`focusIn`) to the program's terminal. -/
@[expose]
def Repaint.leads {Plan : Type} (effs : List (Effect Plan)) : Bool :=
  ((effs.takeWhile (!·.replays)).dropWhile (·.resizes)).all (·.pty? == some focusIn)

/-- **The bytes an event releases to the attached connections**, from the screen and the scanner
`m` before it: at a chunk of output, the visible bytes the mediation `mediate` gives of it; at an
ending, those the scanner held, which `finish` releases; no bytes at any other event but a message,
or bytes a connection's framer cannot read, of which it says nothing (`none`), since a message's
output frames answer its own connection's captures. -/
@[expose]
def Output.released {V : Type}
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan)
    (m : V × Terminal.Mediation.Scan) : Event → Option (List UInt8)
  | .ptyOut chunk => some (mediate m.1 m.2 chunk).visible
  | .childExited _ | .stopped _ | .signal _ => some (finish m.2).1
  | .msg _ _ | .malformed _ => none
  | _ => some []

/-- **Whether the scanner passes a string** to the connections inside it, byte by byte: a data
string past `holdCap` bytes (`Scan.oscPass`), or an image or a kitty graphics command
(`Scan.strPass`), also after a C1 byte within one, which it holds for the byte after it. -/
@[expose]
def Output.passes : Terminal.Mediation.Scan → Bool
  | .oscPass _ | .strPass _ _ => true
  | .c1 inner => Output.passes inner
  | _ => false

/-- **The scanner of a connection outside the string** the scanner `s` passes, one that attached
after the string began: it withholds the rest of the string to its end, as a scanner that showed
the connection none of it does, owing it no CAN and no bell (`Scan.oscDrop`, `Scan.strDrop`); any
other scanner is as it is. -/
@[expose]
def Output.outside : Terminal.Mediation.Scan → Terminal.Mediation.Scan
  | .oscPass escSeen => .oscDrop escSeen false
  | .strPass escSeen _ => .strDrop false escSeen false false
  | .c1 inner => .c1 (Output.outside inner)
  | s => s

/-- **Whether a string goes on through an event**, from the screen and the scanner `m` before it:
through a chunk of output, the scanner passes a string (`Output.passes`) before each of the
chunk's bytes and after its last, as the mediation `mediate` reads them; an ending ends it, and
any other event leaves it as it was. -/
@[expose]
def Output.continues {V : Type}
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (m : V × Terminal.Mediation.Scan) : Event → Bool
  | .ptyOut chunk =>
    (List.range (chunk.length + 1)).all fun k => Output.passes (mediate m.1 m.2 (chunk.take k)).scan
  | .childExited _ | .stopped _ | .signal _ => false
  | _ => true

/-- **Whether a connection is outside the string after an event** (`Peer.joined`), from its record
`c` and the screen and the scanner `m` before the event: an attach of the connection not yet
attached (`Repaint.first`) leaves it outside exactly when the scanner passes a string
(`Output.passes`), and a connection outside one stays outside while the string goes on
(`Output.continues`), and no longer. -/
@[expose]
def Output.joinedAfter {V : Type}
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (m : V × Terminal.Mediation.Scan) (c : Peer) : Event → Bool
  | .msg id msg => if id == c.id && Repaint.first (some c) msg then Output.passes m.2 else c.joined
  | ev => c.joined && Output.continues mediate m ev

/-- **A cut within what a terminal reads as one**: the cut of `bytes` after their first `k` falls
within a UTF-8 character, which a terminal that wrote the bytes before the cut alone would draw as
U+FFFD, or within a whole OSC of at most 64 KiB, from its `ESC ]` to the BEL or ST that ends it, its
payload without BEL, ESC, CAN or SUB, inside which a client that left between the two frames would
leave its terminal. -/
@[expose]
def Output.Splits (bytes : List UInt8) (k : Nat) : Prop :=
  ∃ i unit,
    i < k ∧
      k < i + unit.length ∧
      unit <+: bytes.drop i ∧
      ((∃ c : Char, unit = String.utf8EncodeChar c) ∨
        ∃ p t,
          unit = [0x1B, 0x5D] ++ p ++ t ∧
            unit.length ≤ 65536 ∧
            (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) ∧ (t = [0x07] ∨ t = [0x1B, 0x5C]))

/-- **Output frames of bytes**: frames whose payloads give the bytes, in order, each nonempty and
at most 64 KiB, with no cut between two of them within a UTF-8 character or a whole OSC that fits
one frame (`Output.Splits`). -/
@[expose]
def Output.Frames (bytes : List UInt8) (frames : List (List UInt8)) : Prop :=
  frames.flatten = bytes ∧
    (∀ frame ∈ frames, frame ≠ [] ∧ frame.length ≤ 65536) ∧
    ∀ n, 0 < n → n < frames.length → ¬Output.Splits bytes (frames.take n).flatten.length

/-- **Bytes sent to the attached connections** among the records `roster`, as the effects `effs`:
to each attached connection, in roster order, the same output frames of the bytes
(`Output.Frames`), but to each one outside the string the scanner passes (`Peer.joined`) the same
output frames of `after`, what a connection outside it is shown. -/
@[expose]
def Output.Sent {Plan : Type} (roster : List Peer) (bytes after : List UInt8)
    (effs : List (Effect Plan)) : Prop :=
  ∃ frames joined : List (List UInt8),
    effs =
        (roster.filter (·.attached)).flatMap
          (fun c =>
            (if c.joined then joined else frames).map fun frame =>
              Effect.send c.id (.output frame)) ∧
      Output.Frames bytes frames ∧ Output.Frames after joined

/-- **Clients see the screen** (`clients_see_screen`), of a machine, how it boots, how it loads a
handoff and its transition, whose records `client?` finds and whose connections are `roster`,
whose screen and scanner `screen` and `scanner` observe, with a terminal of `cols` columns and
`rows` rows that `resize` resizes, the mediation `mediate`, which `finish` ends, the repaint
`start` of a screen, the text `screenText` a capture of a screen shows and the text `historyText` a
capture of its history shows: at every state the machine reaches, each event
asks the pty's resizes and the repaints `Repaint.owed` gives, in order, so that an attach is
answered by a repaint of the screen as its size leaves it, to its connection alone; an attach of
a connection not yet attached (`Repaint.first`) asks nothing before its repaint but the pty's
resize and the focus-in report, in that order (`Repaint.leads`); a chunk of output asks nothing
but writes to the program's terminal and output frames; at every event but a connection's message
or bytes its framer cannot read, the output frames are the bytes the event releases
(`Output.released`), the same frames to each attached connection, in roster order, in frames that
fit and that cut no UTF-8 character and no whole OSC that fits a frame (`Output.Sent`), so that a
client that leaves between two frames leaves its terminal outside both, but to a connection that
attached while the scanner passed a string (`Output.passes`), which it never was inside, the bytes
the event releases to a connection outside the string (`Output.outside`) until the string ends
(`Output.joinedAfter`); the output frames of a message, and of bytes a framer cannot read, go to
its connection alone; a capture of the screen, from a connection the state holds a record of,
carries the screen's text, its output frames' payloads (`Effect.outputPayload`) joined in order;
a capture of the history, from such a connection, carries the history's text likewise; and a
resize from an attached connection asks nothing but the pty's resize, neither an output frame nor
a repaint: a client keeps the screen it holds and lays it out at its new size itself. -/
@[expose, reducible]
def ClientsSeeScreen {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (roster : S → List Peer) (screen : S → V)
    (scanner : S → Terminal.Mediation.Scan) (cols rows : V → Nat) (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan) (start : V → Plan)
    (screenText historyText : V → List UInt8) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (s : S),
    reach boot load step o pre = some s →
      ∀ (ev : Event) (id : Nat) (m : Wire.Msg) (chunk : List UInt8),
        (step s ev).2.filter (fun e => e.resizes || e.replays) =
            Repaint.owed resize start (client? s) (roster s) (cols (screen s), rows (screen s))
              (screen s) ev ∧
          (Repaint.first (client? s id) m = true → Repaint.leads (step s (.msg id m)).2 = true) ∧
          (step s (.ptyOut chunk)).2.all (fun e => e.pty?.isSome || e.isOutput) = true ∧
          (∀ bytes after,
            Output.released mediate finish (screen s, scanner s) ev = some bytes →
              Output.released mediate finish (screen s, Output.outside (scanner s)) ev =
                some after →
              Output.Sent (roster s) bytes after ((step s ev).2.filter Effect.isOutput)) ∧
          (∀ c c',
            client? s id = some c →
              client? (step s ev).1 id = some c' →
              c'.joined = Output.joinedAfter mediate (screen s, scanner s) c ev) ∧
          ((step s (.msg id m)).2.filter Effect.isOutput).all (Effect.only id) = true ∧
          ((step s (.malformed id)).2.filter Effect.isOutput).all (Effect.only id) = true ∧
          ((client? s id).isSome = true →
            ((step s (.msg id .screen)).2.filterMap Effect.outputPayload).flatten =
              screenText (screen s)) ∧
          ((client? s id).isSome = true →
            ((step s (.msg id .history)).2.filterMap Effect.outputPayload).flatten =
              historyText (screen s)) ∧
          ((client? s id).any (·.attached) = true →
            ∀ cols rows, (step s (.msg id (.resize cols rows))).2.all (·.resizes) = true)

/-- **The session's bounds**, at every state a daemon runs, given how it boots, how it loads a
handoff and its transition, read through its connections as the protocol shows them, its fields and
its next tick: it holds at most `maxClients` connections and `maxFields` fields of its own; every
event asks only effects a connection can read (`Effect.Fits`); a message answers its connection once
at most (`Effect.OneReply`) and resizes the pty once at most; and once a tick leaves the session
asking for another, that one, when it comes, leaves it asking for none. -/
@[expose, reducible]
def Bounds {V S W Plan : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (peers : S → List Peer) (fields : S → List (String × String)) (nextTick : S → Option Nat) :
    Prop :=
  ∀ (o : Origin V) (pre : List Event) (s : S),
    reach boot load step o pre = some s →
      (peers s).length ≤ maxClients ∧
        (fields s).length ≤ maxFields ∧
        (∀ ev, ∀ e ∈ (step s ev).2, e.Fits) ∧
        (∀ id m,
          Effect.OneReply id (step s (.msg id m)).2 ∧
            ((step s (.msg id m)).2.filter (·.resizes)).length ≤ 1) ∧
        ∀ now t₁,
          nextTick (trace step s [.tick now]).1 = some t₁ →
            nextTick (trace step s [.tick now, .tick t₁]).1 = none

end Linger.Session

namespace Linger.Session

/-- Writes of one kind a daemon does off its loop, so that a slow disk holds up no answer and no
output: the one running, on a thread of its own, and the latest one asked for while it ran, which
runs when it ends, in place of any asked for before it. -/
structure Offloop (R W : Type) where
  /-- The write running. -/
  running : Option R := none
  /-- The latest write asked for while one ran. -/
  waiting : Option W := none

/-- What a daemon decides of a write of one kind it asks for off its loop: while one runs, the new
write waits in place of any that waited, so that writes never queue and the latest state is the
one that reaches the disk; otherwise it starts now, as the write this returns. -/
@[expose]
def Offloop.askOf {R W : Type} (o : Offloop R W) (w : W) : Offloop R W × Option W :=
  if o.running.isSome then ({ o with waiting := some w }, none) else (o, some w)

/-- What a daemon's off-loop writes become once it asks for `w`: its decision `ask` says whether
`w` waits or which write starts now, and `start` runs a write on a thread of its own. -/
@[expose]
def Offloop.run {R W : Type} (ask : Offloop R W → W → Offloop R W × Option W) (start : W → R)
    (o : Offloop R W) (w : W) : Offloop R W :=
  match ask o w with
  | (o, none) => o
  | (o, some w) => { o with running := some (start w) }

/-- What a daemon's off-loop writes of one kind hear: a write asked for, or the end of the one
running. -/
inductive Offloop.Op (W : Type) where
  /-- The daemon asks for this write. -/
  | ask (w : W)
  /-- The running write ended. -/
  | done

/-- Whether an event is the end of the running write. -/
@[expose]
def Offloop.Op.isDone {W : Type} : Offloop.Op W → Bool
  | .ask _ => false
  | .done => true

/-- A daemon's off-loop writes of one kind, each its own result, and the writes started so far,
once it hears `op`: its decisions `ask`, for a write asked for, and `done`, when the running one
ends, say which write starts now, if any, and that write then runs. -/
@[expose]
def Offloop.cycle {W : Type} (ask : Offloop W W → W → Offloop W W × Option W)
    (done : Offloop W W → Offloop W W × Option W) (o : Offloop W W × List W) (op : Offloop.Op W) :
    Offloop W W × List W :=
  match
    (match op with
    | .ask w => ask o.1 w
    | .done => done o.1) with
  | (s, none) => (s, o.2)
  | (s, some w) => ({ s with running := some w }, o.2 ++ [w])

/-- **A daemon's off-loop writes of one kind coalesce**, given its decisions `ask`, for a write
asked for, and `done`, when the running one ends (`Offloop.cycle`): the last write asked for is
the last to start once the ends after it come, or waits while none has; and the writes started
outnumber the ends heard by one at most, so that one runs at a time. -/
@[expose, reducible]
def Offloop.Coalesces (ask : {R W : Type} → Offloop R W → W → Offloop R W × Option W)
    (done : {R W : Type} → Offloop R W → Offloop R W × Option W) : Prop :=
  ∀ {W : Type} (earlier : List (Offloop.Op W)) (w : W) (ends : Nat),
    (((earlier ++ (.ask w : Offloop.Op W) :: List.replicate ends .done).foldl
              (Offloop.cycle ask done) ({}, [])).2.getLast? =
          some w ∨
        ends = 0 ∧
          ((earlier ++ (.ask w : Offloop.Op W) :: List.replicate ends .done).foldl
                (Offloop.cycle ask done) ({}, [])).1.waiting =
            some w) ∧
      ∀ ops : List (Offloop.Op W),
        (ops.foldl (Offloop.cycle ask done) ({}, [])).2.length ≤
          (ops.filter Offloop.Op.isDone).length + 1

/-- What a daemon's poll waits, in milliseconds from `now`, for the earliest of the deadlines it
holds: the time until it, at most `Int32`'s largest, and no wait for one already past; or `-1`,
which poll's standard reads as waiting for an event however long that takes, when it holds
none. -/
@[expose]
def Poll.timeoutOf (now : Nat) (deadlines : List Nat) : Int32 :=
  (deadlines.min?.map fun due => Int32.ofNat (min (due - now) 2147483647)).getD (-1)

/-- How a program has set its terminal to hand it input. -/
inductive Pty.Mode where
  /-- Raw, as `cfmakeraw` and `stty raw -echo` leave it: no line editing, echo, signal, flow
  control or end-of-file characters, and no byte translated or stripped. -/
  | raw
  /-- Any other setting, among them the cooked mode a terminal starts in, whose line discipline
  edits lines and turns ^C, ^Z and ^\ into signals instead of input. -/
  | other
  deriving Repr, DecidableEq

/-- Why a program could not start in a new terminal, with the operating system's words. -/
inductive Spawn.Failure where
  /-- Its directory could not be entered. -/
  | directory (why : String)
  /-- No program of its name was found. -/
  | notFound (why : String)
  /-- Its program was found and could not be run. -/
  | notRunnable (why : String)
  deriving Repr, DecidableEq

/-- What a program's start resets, of the process state it would otherwise inherit from the
process that starts it, and through that process from the command that asked for the session: a
handler ends at exec by itself, but an ignored signal, the signal mask and each open descriptor
survive exec. -/
structure Spawn.Reset where
  /-- Every signal goes back to its default action. -/
  dispositions : Bool
  /-- No signal stays blocked. -/
  mask : Bool
  /-- No descriptor stays open from 3 up, past the three of the program's terminal. -/
  descriptors : Bool
  deriving Repr, DecidableEq

/-- What one of a started program's descriptors refers to. -/
inductive Spawn.Descriptor where
  /-- The terminal of the program's session. -/
  | terminal
  /-- Any other open file, such as one the command that asked for the session left open. -/
  | other
  deriving Repr, DecidableEq

/-- What a program sees of its start: its words, the directory it runs in, and the signals and
descriptors it starts with. What it lists of its environment is the one its exec was given
(`Os.Env.Lists`). -/
structure Spawn.Started where
  /-- Its words, its program's name first. -/
  argv : List String
  /-- The directory it runs in. -/
  dir : String
  /-- Whether it ignores each signal, by number. One it does not ignore has its default action,
  since no handler survives exec. -/
  ignored : Nat → Bool
  /-- Whether it blocks each signal, by number. -/
  blocked : Nat → Bool
  /-- What each descriptor, by number, refers to, `none` for one that is closed. -/
  descriptor : Nat → Option Spawn.Descriptor

end Linger.Session

namespace Linger.Session.Start

/-- What a start of a name comes to, from whether a live session and a saved one hold the name
and how its program's start went: the program runs, a session holds the name, as the plan says
which, or no session holds it and the program could not start, for this reason. -/
inductive Result where
  /-- No session held the name, and the program runs in the new session. -/
  | started
  /-- A session holds the name, so nothing starts. -/
  | held (plan : Plan)
  /-- No session held the name, and the program could not start. -/
  | failed (why : Spawn.Failure)
  deriving Repr, DecidableEq

/-! ### What a start asks for

An environment's entries are bytes, as an exec takes them and a program lists them: each entry
holds no NUL, which ends it, and need not be UTF-8 or hold a `=`. -/

/-- The name of an environment entry: its bytes before its first `=`, and all of them for an entry
that holds none. -/
@[expose]
def nameOf (entry : List UInt8) : List UInt8 := entry.takeWhile (· != 61)

/-- The entry that sets the variable `name` to `value`, as an exec takes it: `NAME=VALUE`, in
UTF-8. -/
@[expose]
def entryOf (name value : String) : List UInt8 :=
  name.toUTF8.data.toList ++ 61 :: value.toUTF8.data.toList

/-- The variables a session sets for its program, for a linger of version `version` and a session
of ID `id` whose daemon reads its program's notifications at the socket `notify`, each with its
value: the session's ID, the terminal linger is, an xterm of 256 colours that keeps and repaints
24-bit colour too, with linger's name and version, and the socket. -/
@[expose]
def sessionVars (version id notify : String) : List (String × String) :=
  [("LINGER_SESSION", id), ("TERM", "xterm-256color"), ("COLORTERM", "truecolor"),
    ("TERM_PROGRAM", "linger"), ("TERM_PROGRAM_VERSION", version), ("NOTIFY_SOCKET", notify)]

/-- Whether a start leaves out an entry of the command's environment: one of linger's own, whose
name begins `LINGER_`, which linger reads from the command that runs it and a session's program
sees none of but the session's `LINGER_SESSION`, and one of a variable the session sets. -/
@[expose]
def replaced (entry : List UInt8) : Bool :=
  "LINGER_".toUTF8.data.toList.isPrefixOf (nameOf entry) ||
    ["TERM", "COLORTERM", "TERM_PROGRAM", "TERM_PROGRAM_VERSION", "NOTIFY_SOCKET"].any fun name =>
      name.toUTF8.data.toList == nameOf entry

/-- The environment a session's program starts with, for a linger of version `version`, a session
of ID `id` whose daemon reads its program's notifications at the socket `notify`, and a command
whose environment's entries are `command`: each of the command's entries but those a start leaves
out (`replaced`), in its order and byte for byte, an entry with no `=`, one with nothing before it
and one that is not UTF-8 among them, and then each of the session's variables (`sessionVars`) as
`NAME=VALUE`. -/
@[expose]
def programEnv (version id notify : String) (command : List (List UInt8)) : List (List UInt8) :=
  command.filter (!replaced ·) ++ (sessionVars version id notify).map fun var => entryOf var.1 var.2

/-- The value the entries `entries` give the variable `name`, as `getenv` finds it: the bytes after
`NAME=` of the first entry that begins with them, and none when no entry does. -/
@[expose]
def valueOf (entries : List (List UInt8)) (name : String) : Option (List UInt8) :=
  entries.findSome? (name.toUTF8.data.toList ++ [61]).isPrefixOf?

/-- What a daemon reads of a variable that names a path, SHELL or HOME, of the entries its command
handed it: what linger reads of such a variable (`Os.Env.pathPolicy`), of the value the entries give
it (`valueOf`), so that a value that is not UTF-8 is never read as unset or as another text. -/
@[expose]
def varOf (entries : List (List UInt8)) (name : String) : Os.Env.PathRead :=
  Os.Env.pathPolicy (valueOf entries name)

/-- Whether an exec can hand on an environment's entries as they are: none holds a NUL, which ends
an entry. -/
@[expose, reducible]
def Handable (entries : List (List UInt8)) : Prop := ∀ entry ∈ entries, 0 ∉ entry

/-- What a clean start resets: every signal goes back to its default action, none stays blocked,
and no descriptor stays open past the three of the program's terminal. -/
@[expose]
def cleanReset : Spawn.Reset := { dispositions := true, mask := true, descriptors := true }

/-- What a session's `info` reports of its start: its name, its program's pid, when it started, its
command and the directory its program runs in, then, for a resume that runs it elsewhere than its
saved directory, that directory. -/
@[expose]
def metadataOf (name pid created cmd dir : String) (saved : Option String) :
    List (String × String) :=
  [("name", name), ("pid", pid), ("created", created), ("cmd", cmd), ("start_dir", dir)] ++
    ((saved.filter (· != dir)).map fun d => ("saved_dir", d)).toList

/-! ### How a command hands its environment to its daemon -/

/-- The words that begin the bytes in which a command hands its environment to the daemon it
begins (`handEnvironment`): the format's name and version, and how many entries follow. -/
@[expose]
def handedHeader (count : Nat) : String := s!"linger-env 1 {count}"

/-- The most bytes a daemon reads of the environment handed to it, more than an exec takes of
words and environment together: at most 6 MiB on Linux and 1 MiB on macOS. -/
@[expose]
def handedCap : Nat := 8 * 1024 * 1024

/-- The bytes in which a command hands its environment's entries, `entries`, to the daemon it
begins, which reads them on its descriptor 3: the header (`handedHeader`) and then each entry, byte
for byte, each followed by NUL. `takeEnvironment` reads them back. -/
@[expose]
def handEnvironment (entries : List (List UInt8)) : ByteArray :=
  ((handedHeader entries.length).toUTF8.data.toList ++ 0 :: entries.flatMap (· ++ [0])).toByteArray

/-- The parts of `bytes` that a NUL ends, each without its NUL, after `parts`, which are in reverse
order, and with `part`, reversed, before the first: `none` when bytes follow the last NUL. -/
@[expose]
def nulEnded (parts : List (List UInt8)) (part : List UInt8) :
    List UInt8 → Option (List (List UInt8))
  | [] => if part.isEmpty then some parts.reverse else none
  | b :: rest =>
    if b = 0 then nulEnded (part.reverse :: parts) [] rest else nulEnded parts (b :: part) rest

/-- The environment's entries `handEnvironment` handed in `bytes`, in order, `none` for bytes it did
not write: parts that a NUL ends, the first the header, which counts the others, each of which is
an entry, byte for byte. -/
@[expose]
def takeEnvironment (bytes : ByteArray) : Option (List (List UInt8)) :=
  match nulEnded [] [] bytes.data.toList with
  | some (header :: entries) =>
    if header = (handedHeader entries.length).toUTF8.data.toList then some entries else none
  | _ => none

/-- What a daemon's reader of the environment a command handed it does after one wait for more of
it (`Os.Shell.awaitHanded`). -/
inductive Handed where
  /-- It holds these bytes, and waits again. -/
  | holds (bytes : ByteArray)
  /-- The command has handed all it hands, these bytes. -/
  | ends (bytes : ByteArray)
  /-- It gives up: the command stopped handing bytes before it had handed them all, as one stopped
  with SIGSTOP does, or handed more than a daemon reads. -/
  | refuses

/-- What a daemon's reader of the environment a command handed it does after one wait for more of
it, from the bytes it holds and what the wait gave: `none` when the wait passed with nothing read,
which it refuses; no bytes at the handoff's end, where it ends with what it holds; and otherwise a
chunk, which it holds after what it held while that stays within `handedCap`, and refuses past
it. -/
@[expose]
def handedStep (held : ByteArray) : Option ByteArray → Handed
  | none => .refuses
  | some chunk =>
    if chunk.size = 0 then .ends held
    else if held.size + chunk.size ≤ handedCap then .holds (held ++ chunk) else .refuses

/-- How many waits a daemon's reader of the environment a command handed it makes, stepping by
`step` from the bytes it holds, when the waits give `seen`, in order: one for each after which it
holds bytes and waits again, and one for the wait it ends or gives up at, while the waits last. -/
@[expose]
def Handed.polls (step : ByteArray → Option ByteArray → Handed) (held : ByteArray) :
    List (Option ByteArray) → Nat
  | [] => 0
  | seen :: rest =>
    match step held seen with
    | .holds bytes => Handed.polls step bytes rest + 1
    | _ => 1

/-! ### Who a start leaves owning a name -/

/-- What `start` does with a name, from whether a live session and a saved one hold it: a live
session comes first, its daemon owning the saved state too, then a saved one, and a name no session
holds is taken. -/
@[expose]
def planOf (live saved : Bool) : Plan := if live then .running else if saved then .saved else .take

/-- What a start of a name comes to, from whether a live session and a saved one hold it and how
its program's start went: a session that holds the name keeps it, as `planOf` says which, and under
a name no session holds the program runs, or fails for its own reason. -/
@[expose]
def expected (live saved : Bool) (fails : Option Spawn.Failure) : Result :=
  if live || saved then .held (planOf live saved) else fails.elim .started .failed

end Linger.Session.Start

namespace Linger.Session.Driver

/-- A transport operation reports whether its target disconnected; a checkpoint
reports whether saving failed; a write of a connection's input whether it was dropped; stopping
the program reports how it ended. Other effects cannot enqueue feedback. -/
abbrev Reply {Plan : Type} : Effect Plan → Type
  | .send .. | .replay .. | .close .. | .checkpoint | .typePty .. => Bool
  | .stopProgram => Outcome
  | _ => Unit

/-- The reply of an effect that succeeded, when a stopped program ended as `ending` says: its
target stayed connected, its checkpoint was saved, its input was kept, or its program ended that
way. -/
@[expose]
def success {Plan : Type} (ending : Outcome) : (eff : Effect Plan) → Reply eff
  | .send .. | .replay .. | .close .. | .checkpoint | .typePty .. => false
  | .stopProgram => ending
  | .writePty .. | .resizePty .. | .dropCheckpoint | .finalScreen | .record _ | .exit |
    .upgrade .. => ()

/-- What an effect that succeeded feeds back to the session: a stop's reply, how its program
ended, as the event `stopped ending`, and nothing for any other effect, since its target stayed
connected and its checkpoint was saved. -/
@[expose]
def fedBack {Plan : Type} (ending : Outcome) : Effect Plan → List Event
  | .stopProgram => [.stopped ending]
  | _ => []

/-- A transition whose effects each carry the state its event leaves, the state a driver executes
them with. -/
@[expose]
def withState {S E F : Type} (step : S → E → S × List F) (s : S) (ev : E) : S × List (S × F) :=
  ((step s ev).1, (step s ev).2.map ((step s ev).1, ·))

/-- The events a session handles when a driver hands it `events` and every effect succeeds:
`Handles step ending s events handled exits` says that from state `s` a session with transition
`step` handles `handled`, which is `events` in order, each followed by what its effects feed back
before the next (`fedBack ending`). An event whose effects ask the daemon to exit is the last one
handled, and `exits` says whether one did. At most one `handled` and `exits` fit `s` and
`events`. -/
inductive Handles {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (ending : Outcome) :
    S → List Event → List Event → Bool → Prop where
  /-- No event is left, and none asked the daemon to exit. -/
  | done (s : S) : Handles step ending s [] [] false
  /-- An event whose effects ask the daemon to exit is the last one handled. -/
  |
  exit (s : S) (ev : Event) (rest : List Event) (asks : Effect.exit ∈ (step s ev).2) :
    Handles step ending s (ev :: rest) [ev] true
  /-- Any other event is handled, then what its effects feed back, then the events after it. -/
  |
  next (s : S) (ev : Event) (rest handled : List Event) (exits : Bool)
    (stays : Effect.exit ∉ (step s ev).2)
    (later :
      Handles step ending (step s ev).1 ((step s ev).2.flatMap (fedBack ending) ++ rest) handled
        exits) :
    Handles step ending s (ev :: rest) (ev :: handled) exits

/-- The driver's state between events. -/
structure Result (S World : Type) where
  /-- The session state. -/
  st : S
  /-- The interpreter's world. -/
  world : World
  /-- An event's effects requested exit, so no later event is consumed. -/
  exiting : Bool := false

/-- The events an effect's reply feeds back to the session: a transport effect whose connection
went away feeds back its close, a save that failed the failure, a write of a connection's input
that was dropped the drop, and the stop how the program ended. -/
@[expose]
def feedback {Plan : Type} : (eff : Effect Plan) → Reply eff → List Event
  | .send id _, gone => if gone then [.closed id] else []
  | .replay id _, gone => if gone then [.closed id] else []
  | .close id, gone => if gone then [.closed id] else []
  | .checkpoint, failed => if failed then [.checkpointFailed] else []
  | .typePty id bytes, dropped => if dropped then [.dropped id bytes.length] else []
  | .stopProgram, outcome => [.stopped outcome]
  | .writePty _, _ | .resizePty .., _ | .dropCheckpoint, _ | .finalScreen, _ | .record _, _ | .exit,
    _ | .upgrade .., _ => []

/-- How deep an event is in the chain of feedback: an event from outside, which may stop the
program; the program's end once the daemon stopped it; a connection's close; a failed save or a
dropped input. -/
@[expose]
def eventDepth : Event → Nat
  | .checkpointFailed | .dropped .. => 0
  | .closed _ => 1
  | .stopped _ => 2
  | _ => 3

/-- A strict upper bound on the depth of the events an effect's reply feeds back. -/
@[expose]
def effectDepth {Plan : Type} : Effect Plan → Nat
  | .stopProgram => 3
  | .send .. | .replay .. | .close .. => 2
  | .checkpoint | .typePty .. => 1
  | _ => 0

/-- How the driver performs one event's effects: it asks `execute` for each in turn, with the
state the event left and the world the previous one left, and collects the events each reply
feeds back (`feedback`), in the order of the effects. -/
@[expose]
def performs {S Plan World : Type} {m : Type → Type} [Monad m]
    (execute : S → World → (eff : Effect Plan) → m (World × Reply eff)) (st : S) (world : World)
    (effs : List (Effect Plan)) : m (World × List Event) :=
  effs.foldlM
    (fun acc eff => do
      let answer ← execute st acc.1 eff
      pure (answer.1, acc.2 ++ feedback eff answer.2))
    (world, [])

/-- How the driver settles one event, with the session's transition `step`: unless the daemon is
exiting, the session steps the event, the driver performs the effects it asks for (`performs`),
and the daemon exits if one asks it to; otherwise the driver settles in turn each event the
replies fed back, before any other. A reply feeds back only events shallower than the event that
asked for its effect (`eventDepth`), which keeps this total for any transition and drops none of
the session's, whose effects are never deeper than their event. -/
@[expose]
def settle {S Plan World : Type} {m : Type → Type} [Monad m]
    (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → m (World × Reply eff)) (r : Result S World)
    (ev : Event) : m (Result S World) :=
  if r.exiting then pure r
  else do
    let answered ← performs execute (step r.st ev).1 r.world (step r.st ev).2
    if (step r.st ev).2.any Effect.exits then
      pure { st := (step r.st ev).1, world := answered.1, exiting := true }
    else
      (answered.2.filter (eventDepth · < eventDepth ev)).attach.foldlM
          (fun r follow => settle step execute r follow.val)
          { st := (step r.st ev).1, world := answered.1 }
termination_by eventDepth ev
decreasing_by exact of_decide_eq_true (List.mem_filter.mp follow.property).2

/-- **What the daemon's driver does with a batch of events**, with the session's transition
`step` and an executor `execute` of effects in any monad: it settles each event in turn
(`settle`), so it performs every effect in the order the session asks for it, feeds the events
each reply feeds back to the session before the next event of the batch, and stops once an
event's effects ask the daemon to exit. -/
@[expose]
def spec {S Plan World : Type} {m : Type → Type} [Monad m]
    (step : S → Event → S × List (Effect Plan))
    (execute : S → World → (eff : Effect Plan) → m (World × Reply eff)) (r : Result S World)
    (events : List Event) : m (Result S World) := events.foldlM (settle step execute) r

end Linger.Session.Driver

namespace Linger.Session

/-- **A driver**: how the daemon runs a batch of events through a session's transition `step`,
with an executor `execute` of effects in any monad and over any world: from the driver's state
between events, it hands the events to `step` and asks `execute` for the effects they ask for. -/
structure Driver where
  /-- Run the batch `events` through `step` from `r`, asking `execute` for each effect. -/
  run :
    {S Plan : Type} →
      (S → Event → S × List (Effect Plan)) →
        {m : Type → Type} →
          [Monad m] →
          {World : Type} →
          (S → World → (eff : Effect Plan) → m (World × Driver.Reply eff)) →
            Driver.Result S World → List Event → m (Driver.Result S World)

end Linger.Session

namespace Linger.Session.Driver

/-- **The daemon's driver performs the model** (`daemon_performs_model`), of a driver `D`: over
every transition `step`, in every lawful monad and over every world, it runs every batch of events
from every state of the driver as `spec` runs it, with every executor `execute` of effects. -/
@[expose, reducible]
def PerformsModel (D : Driver) : Prop :=
  ∀ {S Plan : Type} (step : S → Event → S × List (Effect Plan)) {m : Type → Type} [Monad m]
    [LawfulMonad m] {World : Type}
    (execute : S → World → (eff : Effect Plan) → m (World × Reply eff)) (r : Result S World)
    (events : List Event), D.run step execute r events = spec step execute r events

end Linger.Session.Driver

namespace Linger.Session.Checkpoint

/-- What a checkpoint holds, given the terminal type: the terminal, the working directory and
the fields of the session's record. It derives no `Inhabited`: a default terminal is a choice, not a state the
emulator reaches. -/
structure Ckpt (V : Type) where
  /-- The terminal state; its parser state is not saved. -/
  vt : V
  /-- The directory the restored session's child starts in. -/
  cwd : String
  /-- The fields of the session's record, as key/value pairs whose keys are `recordField`s. -/
  fields : List (String × String)

/-- `v` is the terminal of a checkpoint `load` returns for some bytes: a terminal a resumed
session can start from. -/
@[expose]
def Decoded {V : Type} (load : ByteArray → Option (Ckpt V)) (v : V) : Prop :=
  ∃ bytes c, load bytes = some c ∧ c.vt = v

/-- The description a tmux import gives a session whose fields are `labels`: the window's name,
which tmux shows, from the field `tmux.window-title` when it is not empty, and none otherwise. A
record an older linger wrote without a description reads with this one. -/
@[expose]
def importDescription (labels : List (String × String)) : List (String × String) :=
  match labels.lookup "tmux.window-title" with
  | some title => if title.isEmpty then [] else [("description", title)]
  | none => []

/-- **What linger keeps of a session on disk**, given the terminal type: how a checkpoint is
written (`save`) and read (`load`), and the terminals whose checkpoints it keeps (`within`), and
how a name's end record is written (`writeRecord`), the file at its path read (`readRecord`), and
what a summary reads from it of what the session's daemon saw (`published`). -/
structure Store (V : Type) where
  /-- The bytes a checkpoint is saved as. -/
  save : Ckpt V → ByteArray
  /-- The checkpoint these bytes hold, or `none` for bytes that hold none. -/
  load : ByteArray → Option (Ckpt V)
  /-- Whether a terminal is within the bounds the store keeps a checkpoint in, its resource
  policy: the reader refuses a checkpoint of a terminal outside them before it holds the terminal
  in memory. -/
  within : V → Bool
  /-- The bytes a name's end record is written as. -/
  writeRecord : Record → List UInt8
  /-- What a reader holding the name learns from the file at its end record's path: with no file,
  `none`. -/
  readRecord : Option (List UInt8) → Option Ending
  /-- What a summary reads from an end record's bytes of what the session's daemon saw, which it
  would otherwise ask the daemon: `none` for a record that publishes nothing, or bytes that are no
  record, so that the summary asks. -/
  published : List UInt8 → Option Seen

/-- The format of the checkpoints this version writes. -/
@[expose]
def version : Nat := 9

/-- The formats of the checkpoints this version reads: every format from the first to the one it
writes. -/
@[expose]
def formats : List Nat := List.range' 1 version

/-- The first bytes of a checkpoint of format `v`: `"LNGR"`, then the format's number, one byte. -/
@[expose]
def header (v : Nat) : List UInt8 := [0x4C, 0x4E, 0x47, 0x52, UInt8.ofNat v]

/-- Whether `bytes` begin with the header of format `v`, as a checkpoint of that format does. -/
@[expose]
def headed (v : Nat) (bytes : List UInt8) : Bool := bytes.take (header v).length == header v

/-- **A checkpoint an older linger wrote**, frozen: the format its header names, its bytes, and
the bytes this version's store saves of the checkpoint they load as. -/
structure Reference where
  /-- The format its header names. -/
  format : Nat
  /-- Its bytes, as a linger of that format wrote them (`Linger.Session.Frozen`). -/
  bytes : List UInt8
  /-- The bytes this version's store saves of the checkpoint they load as. -/
  saved : List UInt8

/-- **A checkpoint of each format**, from the first to this version's, as a linger that writes it
wrote it, and the bytes this version's store saves of the checkpoint each loads as: what the
linger that wrote it held, as its own decoder reads the bytes, with what a later format added at
what a checkpoint without it loads as. The checkpoint of format 4, 5, 6, 7, 8 or 9 is of the
session whose handoff of format 4, 5, 8, 9, 10 or 11 is frozen too, and saves as that handoff's
snapshot does. A second of format 8, which build 535 wrote of characters build 537 widened
(`Frozen.checkpoint535`), saves laid out at these widths, each row that holds one printed anew
(`Frozen.saved535`). -/
@[expose]
def references : List Reference :=
  [{ format := 1, bytes := Frozen.checkpoint1, saved := Frozen.saved1 },
    { format := 2, bytes := Frozen.checkpoint2, saved := Frozen.saved2 },
    { format := 3, bytes := Frozen.checkpoint3, saved := Frozen.saved3 },
    { format := 4, bytes := Frozen.checkpoint4, saved := Frozen.snapshot4 },
    { format := 5, bytes := Frozen.checkpoint5, saved := Frozen.snapshot5 },
    { format := 6, bytes := Frozen.checkpoint6, saved := Frozen.snapshot8 },
    { format := 7, bytes := Frozen.checkpoint7, saved := Frozen.snapshot9 },
    { format := 8, bytes := Frozen.checkpoint8, saved := Frozen.snapshot10 },
    { format := 9, bytes := Frozen.checkpoint9, saved := Frozen.snapshot11 },
    { format := 8, bytes := Frozen.checkpoint535, saved := Frozen.saved535 }]

end Linger.Session.Checkpoint

namespace Linger.Session.Handoff

/-- One connection a daemon hands its new image, by descriptor number: the bytes it still owes
the connection, its framing included, and, for one the session already closed, the time by the
monotonic clock until which it may still finish them. -/
structure Conn where
  /-- The connection's descriptor, which is its identifier in the session. -/
  fd : Nat
  /-- The bytes the daemon still owes it, in order. -/
  owed : List UInt8
  /-- When it must have finished them, for a connection the session closed; `none` for one it
  still serves. -/
  closeBy : Option Nat
  deriving DecidableEq, Repr

/-- What a daemon hands its new image beside the session's state: the descriptors it keeps open
across the exec, by number, its program's id, what it still owes its program and its
connections, and who asked. -/
structure World where
  /-- The listening socket at the session's path. -/
  listenFd : Nat
  /-- The pty master of the session's terminal. -/
  ptyFd : Nat
  /-- The session's program: the daemon's child, or, with `programFd`, the program of a session a
  takeover took, whose parent ended (`Takeover.next`). -/
  childPid : Nat
  /-- The pidfd of the session's program when it is not the daemon's child, as a takeover leaves
  it: the daemon hears its end and signals it through this descriptor. A handoff of a format
  before 8 holds none. -/
  programFd : Option Nat := none
  /-- The signal pipe's read end and write end. -/
  signals : Nat × Nat
  /-- The descriptors that hold the session's locks. -/
  locks : List Nat
  /-- Every connection the daemon owns, in admission order. -/
  conns : List Conn
  /-- The bytes the daemon still owes its program, in order. -/
  ptyIn : List UInt8
  /-- Whether the session's program is its login shell: it started with no command. -/
  login : Bool
  /-- The connection that asked for the upgrade, which the new image answers. -/
  asker : Nat
  deriving DecidableEq, Repr

/-- Every descriptor a handoff names, which its new image reads from: the listening socket, the
pty, both ends of the signal pipe, the locks, every connection and the program's pidfd, if any. -/
@[expose]
def World.fds (w : World) : List Nat :=
  [w.listenFd, w.ptyFd, w.signals.1, w.signals.2] ++ w.locks ++ w.conns.map (·.fd) ++
    w.programFd.toList

/-- What begins every handoff: `"LNGH"`, then its format's number, one byte. -/
@[expose]
def magic : List UInt8 := [0x4C, 0x4E, 0x47, 0x48]

/-- The format of the handoffs this version writes. -/
@[expose]
def version : Nat := 11

/-- The formats of the handoffs this version reads: every format from the first to the one it
writes, so that a newer version reads every older format, and a daemon hands its session only to
a binary that lists the format it writes. -/
@[expose]
def formats : List Nat := List.range' 1 version

/-- The first bytes of a handoff of format `v`. -/
@[expose]
def header (v : Nat) : List UInt8 := magic ++ [UInt8.ofNat v]

/-- Whether `bytes` begin with the header of format `v`, as a handoff of that format does. -/
@[expose]
def headed (v : Nat) (bytes : List UInt8) : Bool := bytes.take (header v).length == header v

/-- What a session machine shows of a state a handoff's bytes loaded, and of the world they loaded
with (`Machine.loaded`): its connections, as the protocol shows them, its snapshot, as the store
saves it, its scanner, its status, what its owners told it, the tick it asks for, its record but
the fields the build that answers gives of itself (`Info.built`), and its metadata; the text its
`info` answers carry is its record's (`CountsDrops`). -/
structure Loaded where
  /-- The connections, as the protocol shows them, in admission order. -/
  peers : List Peer
  /-- The bytes the store saves of the snapshot: the terminal, the directory the session started
  in and its own record fields. -/
  snapshot : List UInt8
  /-- The scanner of the program's output. -/
  scan : Terminal.Mediation.Scan
  /-- What the daemon last saw of its program. -/
  status : Seen
  /-- What the session's owners told it. -/
  owned : Owned
  /-- The tick the state asks for, by the monotonic clock, if any. -/
  wake : Option Nat
  /-- The fields of the session's record, but those the build that answers gives of itself. -/
  record : List (String × String)
  /-- The metadata the state holds. -/
  metadata : List (String × String)
  /-- What the old image kept for the new one. -/
  world : World
  deriving DecidableEq

/-- **A handoff an older linger wrote**, frozen: the format its header names, its bytes, and what
a session machine shows of the state they load. -/
structure Reference where
  /-- The format its header names. -/
  format : Nat
  /-- Its bytes, as a linger of that format wrote them (`Linger.Session.Frozen`). -/
  bytes : List UInt8
  /-- What a session machine shows of the state they load, and of the world they load with. -/
  loaded : Loaded

/-- **A handoff of each format**, from the first to this version's, as a linger that writes it
wrote it, and what a session machine shows of the state each loads: what the linger that wrote it
held, as its own decoder reads the bytes, with what a later format added at what a handoff without
it loads as. -/
@[expose]
def references : List Reference :=
  [{ format := 1, bytes := Frozen.handoff1,
     loaded :=
       {
         peers :=
           [{ id := 17, cols := 11, rows := 3, attached := true, mode := .writable, seq := 0,
              waiting := false, dropped := 0 },
             { id := 18, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
               waiting := false, dropped := 0 }],
         snapshot := Frozen.snapshot1, scan := .ground,
         status :=
           { progress := none, running := false, unseen := false, asks := false, askedAt := none },
         owned :=
           { title := "t198", asks := false, notice := none,
             commands := { running := none, finished := none },
             observed :=
               some
                 { nowMs := 2425369095, wallS := 1797283545, login := false,
                   foreground :=
                     some { pid := 165740, argv := ["sleep", "7171"], dir := "/usr/bin" },
                   echo := none },
             ready := false, status := none, progress := none },
         wake := none,
         record :=
           [("name", "r198"), ("pid", "165740"), ("created", "1797283456"),
             ("cmd",
               "sh -c stty -echo; read x; printf 'one198\\r\\ntwo\\r\\nthree\\r\\nfour\\r\\n\
               five\\033]2;t198\\033\\\\\\033[1;32m\\033[1;4H'; exec sleep 7171"),
             ("start_dir", "/usr/bin"), ("clients", "1"), ("unseen", "false"), ("running", "false"),
             ("asks", "false"), ("behind", "0"), ("progress", "none"), ("cols", "11"),
             ("rows", "3"), ("cursorx", "3"), ("cursory", "0"), ("alt", "false"), ("outseq", "1"),
             ("title", "t198"), ("idle", "14"), ("lastout", "1797283531"), ("fg", "sleep 7171"),
             ("fgpid", "165740"), ("fgdir", "/usr/bin"), ("ready", "false")],
         metadata :=
           [("name", "r198"), ("pid", "165740"), ("created", "1797283456"),
             ("cmd",
               "sh -c stty -echo; read x; printf 'one198\\r\\ntwo\\r\\nthree\\r\\nfour\\r\\n\
               five\\033]2;t198\\033\\\\\\033[1;32m\\033[1;4H'; exec sleep 7171"),
             ("start_dir", "/usr/bin")],
         world :=
           { listenFd := 13, ptyFd := 16, childPid := 165740, programFd := none,
             signals := (14, 15), locks := [11, 12],
             conns :=
               [{ fd := 17, owed := [], closeBy := none },
                 { fd := 18, owed := [], closeBy := none }],
             ptyIn := [], login := false, asker := 18 } } },
    { format := 2, bytes := Frozen.handoff2,
      loaded :=
        {
          peers :=
            [{ id := 17, cols := 7, rows := 3, attached := true, mode := .writable, seq := 0,
               waiting := false, dropped := 0 },
              { id := 18, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
                waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot2, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t206", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 2420071400, wallS := 1797283060, login := false,
                    foreground := some { pid := 120610, argv := ["sleep", "7171"], dir := "/srv" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := none,
          record :=
            [("name", "r206"), ("pid", "120610"), ("created", "1797283010"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'u206\\r\\nv\\r\\nw\\r\\nx\\r\\n\
               y206\\033]2;t206\\033\\\\\\033[3;33m\\033[1;5H'; exec sleep 7171"),
              ("start_dir", "/srv"), ("clients", "1"), ("unseen", "false"), ("running", "false"),
              ("asks", "false"), ("behind", "0"), ("progress", "none"), ("cols", "7"),
              ("rows", "3"), ("cursorx", "4"), ("cursory", "0"), ("alt", "false"), ("outseq", "1"),
              ("title", "t206"), ("idle", "61"), ("lastout", "1797282999"), ("fg", "sleep 7171"),
              ("fgpid", "120610"), ("fgdir", "/srv"), ("echo", "false"), ("ready", "false")],
          metadata :=
            [("name", "r206"), ("pid", "120610"), ("created", "1797283010"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'u206\\r\\nv\\r\\nw\\r\\nx\\r\\n\
               y206\\033]2;t206\\033\\\\\\033[3;33m\\033[1;5H'; exec sleep 7171"),
              ("start_dir", "/srv")],
          world :=
            { listenFd := 13, ptyFd := 16, childPid := 120610, programFd := none,
              signals := (14, 15), locks := [11, 12],
              conns :=
                [{ fd := 17, owed := [], closeBy := none },
                  { fd := 18, owed := [], closeBy := none }],
              ptyIn := [], login := false, asker := 18 } } },
    { format := 3, bytes := Frozen.handoff3,
      loaded :=
        {
          peers :=
            [{ id := 18, cols := 12, rows := 3, attached := true, mode := .writable, seq := 0,
               waiting := false, dropped := 0 },
              { id := 19, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
                waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot3, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t214", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 2425673781, wallS := 1797283849, login := false,
                    foreground :=
                      some { pid := 120938, argv := ["sleep", "7171"], dir := "/usr/lib" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := none,
          record :=
            [("name", "r214"), ("pid", "120938"), ("created", "1797283757"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'uno214\\r\\ndos\\r\\ntres\\r\\n\
               cuatro\\r\\ncinco\\033]2;t214\\033\\\\\\033[1;33m\\033[2;2H'; exec sleep 7171"),
              ("start_dir", "/usr/lib"), ("clients", "1"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "0"), ("progress", "none"),
              ("cols", "12"), ("rows", "3"), ("cursorx", "1"), ("cursory", "1"), ("alt", "false"),
              ("outseq", "1"), ("title", "t214"), ("idle", "17"), ("lastout", "1797283832"),
              ("fg", "sleep 7171"), ("fgpid", "120938"), ("fgdir", "/usr/lib"), ("echo", "false"),
              ("ready", "false")],
          metadata :=
            [("name", "r214"), ("pid", "120938"), ("created", "1797283757"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'uno214\\r\\ndos\\r\\ntres\\r\\n\
               cuatro\\r\\ncinco\\033]2;t214\\033\\\\\\033[1;33m\\033[2;2H'; exec sleep 7171"),
              ("start_dir", "/usr/lib")],
          world :=
            { listenFd := 13, ptyFd := 17, childPid := 120938, programFd := none,
              signals := (15, 16), locks := [11, 12],
              conns :=
                [{ fd := 18, owed := [], closeBy := none },
                  { fd := 19, owed := [], closeBy := none }],
              ptyIn := [], login := false, asker := 19 } } },
    { format := 4, bytes := Frozen.handoff4,
      loaded :=
        {
          peers :=
            [{ id := 18, cols := 9, rows := 4, attached := true, mode := .writable, seq := 0,
               waiting := false, dropped := 0 },
              { id := 19, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
                waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot4, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t241", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 2425917761, wallS := 1797284093, login := false,
                    foreground :=
                      some { pid := 116566, argv := ["sleep", "7171"], dir := "/usr/share" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := none,
          record :=
            [("name", "r241"), ("pid", "116566"), ("created", "1797283941"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'un241\\r\\ndeux\\r\\ntrois\\r\\n\
               quatre\\r\\ncinq\\r\\nsix\\033]2;t241\\033\\\\\\033[1;34m\\033[3;2H'; exec sleep \
               7171"),
              ("start_dir", "/usr/share"), ("clients", "1"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "0"), ("progress", "none"),
              ("cols", "9"), ("rows", "4"), ("cursorx", "1"), ("cursory", "2"), ("alt", "false"),
              ("outseq", "2"), ("title", "t241"), ("idle", "72"), ("lastout", "1797284021"),
              ("fg", "sleep 7171"), ("fgpid", "116566"), ("fgdir", "/usr/share"), ("echo", "false"),
              ("ready", "false")],
          metadata :=
            [("name", "r241"), ("pid", "116566"), ("created", "1797283941"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'un241\\r\\ndeux\\r\\ntrois\\r\\n\
               quatre\\r\\ncinq\\r\\nsix\\033]2;t241\\033\\\\\\033[1;34m\\033[3;2H'; exec sleep \
               7171"),
              ("start_dir", "/usr/share")],
          world :=
            { listenFd := 13, ptyFd := 17, childPid := 116566, programFd := none,
              signals := (15, 16), locks := [11, 12],
              conns :=
                [{ fd := 18, owed := [], closeBy := none },
                  { fd := 19, owed := [], closeBy := none }],
              ptyIn := [], login := false, asker := 19 } } },
    { format := 5, bytes := Frozen.handoff5,
      loaded :=
        {
          peers :=
            [{ id := 19, cols := 10, rows := 4, attached := true, mode := .writable, seq := 0,
               waiting := false, dropped := 0 },
              { id := 20, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
                waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot5, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t439", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 2426192011, wallS := 1797284368, login := false,
                    foreground := some { pid := 2327, argv := ["sleep", "7171"], dir := "/etc" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := none,
          record :=
            [("name", "r439"), ("pid", "2327"), ("created", "1797284236"),
              ("cmd",
                "sh -c stty -echo; printf '\\a'; read x; printf 'eins439\\r\\nzwei\\r\\n\
               drei\\r\\nvier\\r\\nfuenf\\r\\nsechs\\033]2;t439\\033\\\\\\033[1;35m\\033[2;5H'; \
               exec sleep 7171"),
              ("start_dir", "/etc"), ("clients", "1"), ("unseen", "false"), ("running", "false"),
              ("asks", "false"), ("behind", "0"), ("progress", "none"), ("cols", "10"),
              ("rows", "4"), ("cursorx", "4"), ("cursory", "1"), ("alt", "false"), ("outseq", "3"),
              ("title", "t439"), ("idle", "25"), ("lastout", "1797284343"), ("fg", "sleep 7171"),
              ("fgpid", "2327"), ("fgdir", "/etc"), ("echo", "false"), ("ready", "false"),
              ("started_by", "cli")],
          metadata :=
            [("name", "r439"), ("pid", "2327"), ("created", "1797284236"),
              ("cmd",
                "sh -c stty -echo; printf '\\a'; read x; printf 'eins439\\r\\nzwei\\r\\n\
               drei\\r\\nvier\\r\\nfuenf\\r\\nsechs\\033]2;t439\\033\\\\\\033[1;35m\\033[2;5H'; \
               exec sleep 7171"),
              ("start_dir", "/etc")],
          world :=
            { listenFd := 13, ptyFd := 18, childPid := 2327, programFd := none, signals := (16, 17),
              locks := [3, 12, 14],
              conns :=
                [{ fd := 19, owed := [], closeBy := none },
                  { fd := 20, owed := [], closeBy := none }],
              ptyIn := [], login := false, asker := 20 } } },
    { format := 6, bytes := Frozen.handoff6,
      loaded :=
        {
          peers :=
            [{ id := 19, cols := 11, rows := 4, attached := true, mode := .writable, seq := 0,
               waiting := false, dropped := 0 },
              { id := 20, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
                waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot6, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t452", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 2426485839, wallS := 1797284661, login := false,
                    foreground := some { pid := 72506, argv := ["sleep", "7171"], dir := "/var" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := none,
          record :=
            [("name", "r452"), ("pid", "72506"), ("created", "1797284528"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'uno452\\r\\ndue\\r\\ntre\\r\\n\
               quattro\\r\\ncinque\\r\\nsei\\033]2;t452\\033\\\\\\033[1;36m\\033[3;4H'; exec \
               sleep 7171"),
              ("start_dir", "/var"), ("clients", "1"), ("unseen", "false"), ("running", "false"),
              ("asks", "false"), ("behind", "0"), ("progress", "none"), ("cols", "11"),
              ("rows", "4"), ("cursorx", "3"), ("cursory", "2"), ("alt", "false"), ("outseq", "1"),
              ("title", "t452"), ("idle", "54"), ("lastout", "1797284607"), ("fg", "sleep 7171"),
              ("fgpid", "72506"), ("fgdir", "/var"), ("echo", "false"), ("ready", "false"),
              ("started_by", "cli")],
          metadata :=
            [("name", "r452"), ("pid", "72506"), ("created", "1797284528"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'uno452\\r\\ndue\\r\\ntre\\r\\n\
               quattro\\r\\ncinque\\r\\nsei\\033]2;t452\\033\\\\\\033[1;36m\\033[3;4H'; exec \
               sleep 7171"),
              ("start_dir", "/var")],
          world :=
            { listenFd := 13, ptyFd := 18, childPid := 72506, programFd := none,
              signals := (16, 17), locks := [3, 12, 14],
              conns :=
                [{ fd := 19, owed := [], closeBy := none },
                  { fd := 20, owed := [], closeBy := none }],
              ptyIn := [], login := false, asker := 20 } } },
    { format := 7, bytes := Frozen.handoff7,
      loaded :=
        {
          peers :=
            [{ id := 19, cols := 12, rows := 4, attached := true, mode := .writable, seq := 0,
               waiting := false, dropped := 0 },
              { id := 20, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
                waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot7, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t454", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 2426718806, wallS := 1797284894, login := false,
                    foreground :=
                      some { pid := 191297, argv := ["sleep", "7171"], dir := "/usr/sbin" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := none,
          record :=
            [("name", "r454"), ("pid", "191297"), ("created", "1797284756"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'een454\\r\\ntwee\\r\\ndrie\\r\\nvier\\r\\n\
               vijf\\r\\nzes\\033]2;t454\\033\\\\\\033[4;31m\\033[1;6H'; exec sleep 7171"),
              ("start_dir", "/usr/sbin"), ("clients", "1"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "0"), ("progress", "none"),
              ("cols", "12"), ("rows", "4"), ("cursorx", "5"), ("cursory", "0"), ("alt", "false"),
              ("outseq", "2"), ("title", "t454"), ("idle", "65"), ("lastout", "1797284829"),
              ("fg", "sleep 7171"), ("fgpid", "191297"), ("fgdir", "/usr/sbin"), ("echo", "false"),
              ("ready", "false"), ("started_by", "cli")],
          metadata :=
            [("name", "r454"), ("pid", "191297"), ("created", "1797284756"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'een454\\r\\ntwee\\r\\ndrie\\r\\nvier\\r\\n\
               vijf\\r\\nzes\\033]2;t454\\033\\\\\\033[4;31m\\033[1;6H'; exec sleep 7171"),
              ("start_dir", "/usr/sbin")],
          world :=
            { listenFd := 13, ptyFd := 18, childPid := 191297, programFd := none,
              signals := (16, 17), locks := [3, 12, 14],
              conns :=
                [{ fd := 19, owed := [], closeBy := none },
                  { fd := 20, owed := [], closeBy := none }],
              ptyIn := [], login := false, asker := 20 } } },
    { format := 8, bytes := Frozen.handoff8,
      loaded :=
        {
          peers :=
            [{ id := 19, cols := 8, rows := 4, attached := true, mode := .writable, seq := 0,
               waiting := false, dropped := 0 },
              { id := 20, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
                waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot8, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t455", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 2426981191, wallS := 1797285157, login := false,
                    foreground :=
                      some { pid := 125944, argv := ["sleep", "7171"], dir := "/usr/local" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := none,
          record :=
            [("name", "r455"), ("pid", "125944"), ("created", "1797285022"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'jed455\\r\\ndwa\\r\\ntrzy\\r\\n\
               cztery\\r\\npiec\\r\\nszesc\\033]2;t455\\033\\\\\\033[7;32m\\033[4;2H'; exec sleep \
               7171"),
              ("start_dir", "/usr/local"), ("clients", "1"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "0"), ("progress", "none"),
              ("cols", "8"), ("rows", "4"), ("cursorx", "1"), ("cursory", "3"), ("alt", "false"),
              ("outseq", "1"), ("title", "t455"), ("idle", "53"), ("lastout", "1797285104"),
              ("fg", "sleep 7171"), ("fgpid", "125944"), ("fgdir", "/usr/local"), ("echo", "false"),
              ("ready", "false"), ("started_by", "cli")],
          metadata :=
            [("name", "r455"), ("pid", "125944"), ("created", "1797285022"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'jed455\\r\\ndwa\\r\\ntrzy\\r\\n\
               cztery\\r\\npiec\\r\\nszesc\\033]2;t455\\033\\\\\\033[7;32m\\033[4;2H'; exec sleep \
               7171"),
              ("start_dir", "/usr/local")],
          world :=
            { listenFd := 13, ptyFd := 18, childPid := 125944, programFd := none,
              signals := (16, 17), locks := [3, 12, 14],
              conns :=
                [{ fd := 19, owed := [], closeBy := none },
                  { fd := 20, owed := [], closeBy := none }],
              ptyIn := [], login := false, asker := 20 } } },
    { format := 9, bytes := Frozen.handoff9,
      loaded :=
        {
          peers :=
            [{ id := 19, cols := 7, rows := 4, attached := true, mode := .writable, seq := 0,
               waiting := false, dropped := 0 },
              { id := 20, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
                waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot9, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t512", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 2614047258, wallS := 1797472223, login := false,
                    foreground :=
                      some { pid := 69774, argv := ["sleep", "7171"], dir := "/usr/libexec" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := some 2614104623,
          record :=
            [("name", "r512"), ("pid", "69774"), ("created", "1797472220"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'uno512\\r\\ndos\\r\\ntres\\r\\ncuatro\\r\\ncinco\
               \\033]2;t512\\033\\\\\\033[3;35m\\033[?1h\\033[?1002h\\033[?1;1002s\\033[?1l\
               \\033[?1002l\\033[?1015h\\033[?12h\\033[?5h\\033[?1034h\\033[2;3H'; exec sleep \
               7171"),
              ("start_dir", "/usr/libexec"), ("clients", "1"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "0"), ("progress", "none"),
              ("cols", "7"), ("rows", "4"), ("cursorx", "2"), ("cursory", "1"), ("alt", "false"),
              ("outseq", "1"), ("title", "t512"), ("idle", "1"), ("lastout", "1797472222"),
              ("fg", "sleep 7171"), ("fgpid", "69774"), ("fgdir", "/usr/libexec"),
              ("echo", "false"), ("ready", "false"), ("started_by", "cli")],
          metadata :=
            [("name", "r512"), ("pid", "69774"), ("created", "1797472220"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'uno512\\r\\ndos\\r\\ntres\\r\\ncuatro\\r\\ncinco\
               \\033]2;t512\\033\\\\\\033[3;35m\\033[?1h\\033[?1002h\\033[?1;1002s\\033[?1l\
               \\033[?1002l\\033[?1015h\\033[?12h\\033[?5h\\033[?1034h\\033[2;3H'; exec sleep \
               7171"),
              ("start_dir", "/usr/libexec")],
          world :=
            { listenFd := 13, ptyFd := 18, childPid := 69774, programFd := none,
              signals := (16, 17), locks := [3, 12, 14],
              conns :=
                [{ fd := 19, owed := [], closeBy := none },
                  { fd := 20, owed := [], closeBy := none }],
              ptyIn := [], login := false, asker := 20 } } },
    { format := 10, bytes := Frozen.handoff10,
      loaded :=
        {
          peers :=
            [{ id := 19, cols := 9, rows := 5, attached := true, mode := .writable, seq := 0,
               waiting := false, dropped := 0 },
              { id := 20, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
                waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot10, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t533", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 2697104361, wallS := 1797555280, login := false,
                    foreground :=
                      some { pid := 81555, argv := ["sleep", "7171"], dir := "/usr/include" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := some 2697156593,
          record :=
            [("name", "r533"), ("pid", "81555"), ("created", "1797555272"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'eins533\\r\\nzwei\\r\\ndrei\\r\\nvier\\r\\nfuenf\
               \\r\\nsechs\\033]2;t533\\033\\\\\\033[1;34m\\033[?47h\\033[4mALT\\0337\\033[?47l\
               \\033[2;3H'; exec sleep 7171"),
              ("start_dir", "/usr/include"), ("clients", "1"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "0"), ("progress", "none"),
              ("cols", "9"), ("rows", "5"), ("cursorx", "2"), ("cursory", "1"), ("alt", "false"),
              ("outseq", "1"), ("title", "t533"), ("idle", "3"), ("lastout", "1797555277"),
              ("fg", "sleep 7171"), ("fgpid", "81555"), ("fgdir", "/usr/include"),
              ("echo", "false"), ("ready", "false"), ("started_by", "cli")],
          metadata :=
            [("name", "r533"), ("pid", "81555"), ("created", "1797555272"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'eins533\\r\\nzwei\\r\\ndrei\\r\\nvier\\r\\nfuenf\
               \\r\\nsechs\\033]2;t533\\033\\\\\\033[1;34m\\033[?47h\\033[4mALT\\0337\\033[?47l\
               \\033[2;3H'; exec sleep 7171"),
              ("start_dir", "/usr/include")],
          world :=
            { listenFd := 13, ptyFd := 18, childPid := 81555, programFd := none,
              signals := (16, 17), locks := [3, 12, 14],
              conns :=
                [{ fd := 19, owed := [], closeBy := none },
                  { fd := 20, owed := [], closeBy := none }],
              ptyIn := [], login := false, asker := 20 } } },
    { format := 11, bytes := Frozen.handoff11,
      loaded :=
        {
          peers :=
            [{ id := 20, cols := 8, rows := 5, attached := true, mode := .writable, seq := 0,
               waiting := false, dropped := 0 },
              { id := 19, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
                waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot11, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t538", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 2775042573, wallS := 1797633218, login := false,
                    foreground :=
                      some { pid := 40037, argv := ["sleep", "7171"], dir := "/usr/src" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := none,
          record :=
            [("name", "r538"), ("pid", "40037"), ("created", "1797632533"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'yksi538xyz\\r\\nkaksi12\\344\\270\\255\
               \\r\\nkolme\\r\\nnelja\\r\\nviisi6789\\r\\nkuusi77\\344\\270\\255\\033]2;t538\
               \\033\\\\\\033[2;36m\\033[?47h\\033[4mALTERNATE\\0337\\033[?47l\\033[2;3H'; exec \
               sleep 7171"),
              ("start_dir", "/usr/src"), ("clients", "1"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "0"), ("progress", "none"),
              ("cols", "8"), ("rows", "5"), ("cursorx", "2"), ("cursory", "1"), ("alt", "false"),
              ("outseq", "2"), ("title", "t538"), ("idle", "671"), ("lastout", "1797632547"),
              ("fg", "sleep 7171"), ("fgpid", "40037"), ("fgdir", "/usr/src"), ("echo", "false"),
              ("ready", "false"), ("started_by", "cli")],
          metadata :=
            [("name", "r538"), ("pid", "40037"), ("created", "1797632533"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'yksi538xyz\\r\\nkaksi12\\344\\270\\255\
               \\r\\nkolme\\r\\nnelja\\r\\nviisi6789\\r\\nkuusi77\\344\\270\\255\\033]2;t538\
               \\033\\\\\\033[2;36m\\033[?47h\\033[4mALTERNATE\\0337\\033[?47l\\033[2;3H'; exec \
               sleep 7171"),
              ("start_dir", "/usr/src")],
          world :=
            { listenFd := 13, ptyFd := 18, childPid := 40037, programFd := none,
              signals := (16, 17), locks := [3, 12, 14],
              conns :=
                [{ fd := 20, owed := [], closeBy := none },
                  { fd := 19, owed := [], closeBy := none }],
              ptyIn := [], login := false, asker := 19 } } }]

end Linger.Session.Handoff

namespace Linger.Session.Upgrade

/-! ## What an upgrade's probes print and how a daemon reads them

Before a daemon replaces its image with the binary an upgrade names, it runs that binary as
`__handoff-formats`, which prints the formats it reads, and as `__handoff-takes PATH`, which prints
whether it takes the handoff written for it, and reads what each printed, holding no more of it than
the cap. -/

/-- What a binary's probe prints: the formats it reads, in order, separated by spaces. -/
@[expose]
def formatsText : String := " ".intercalate (Handoff.formats.map toString)

/-- The text a daemon reads in what a probe printed, `bytes`: their UTF-8, or the empty text, which
neither reader takes, for bytes that are no UTF-8. -/
@[expose]
def answerText (bytes : ByteArray) : String := (String.fromUTF8? bytes).getD ""

/-- The formats a probe printed, `bytes`: the words of its text (`answerText`), each a number, or
`none` for an answer with no word or another word. -/
@[expose]
def readFormats (bytes : ByteArray) : Option (List Nat) :=
  let text := answerText bytes
  let words := (text.split Char.isWhitespace).toStringList.filter (!·.isEmpty)
  if words.isEmpty then none else words.mapM String.toNat?

/-- What a binary asked whether it takes a handoff prints for its answer `took`: the line `yes`
or the line `no`. -/
@[expose]
def takesLine (took : Bool) : String := if took then "yes\n" else "no\n"

/-- The answer a binary asked whether it takes a handoff printed, `bytes`: `some true` for exactly
the line `yes`, `some false` for exactly the line `no`, and `none` for any other text
(`answerText`, `readTakes_takesLine`). -/
@[expose]
def readTakes (bytes : ByteArray) : Option Bool :=
  let text := answerText bytes
  if text = takesLine true then some true else if text = takesLine false then some false else none

/-- The most bytes a probe's answer holds. Every answer a build has given fits: the longest, the
formats `1 2 3 4 5 6 7 8 9` and a newline, takes eighteen bytes, and a list of formats fits until it
names a thousand of three digits. A daemon refuses a binary whose probe prints more, and kills it
and its process group as soon as its output passes the cap. -/
@[expose]
def answerCap : Nat := 4096

/-- How many bytes a daemon reads next of a probe's answer, having gathered `held`: what the cap
leaves room for and a byte more, which an answer that passes the cap fills, so that a read asks
for at least a byte and the daemon holds at most a byte past the cap (`room_add`). -/
@[expose]
def room (held : ByteArray) : Nat := answerCap + 1 - held.size

/-- What a daemon holds of a probe's answer once it has read `chunk` after `held`: the two joined,
while they fit the cap, or `none` once they pass it, when the daemon refuses the binary
(`gather_eq_some`), so that it holds no more of an answer than the cap (`gather_size`). -/
@[expose]
def gather (held chunk : ByteArray) : Option ByteArray :=
  if held.size + chunk.size ≤ answerCap then some (held ++ chunk) else none

end Linger.Session.Upgrade

namespace Linger.Session

/-! ## What every format linger writes reads back -/

/-- **A name's end record reads back as its answer**, given how linger writes a record
(`encode`) and reads the file at a record's path (`answer`), where `afterSave` is what a reader
finds once linger saved a record, as `Record.Kept` speaks of it: an ended program's record reads
as its outcome, a saved session's as the signal that stopped its daemon, and a running session's
as an ending linger did not see; and a file reads as some answer exactly when there is one. -/
@[expose, reducible]
def Record.ReadsBack (encode : Record → List UInt8) (answer : Option (List UInt8) → Option Ending)
    (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  ∀ (o : Outcome) (n : UInt8) (seen : Option Seen) (file : Option (List UInt8)),
    answer (afterSave (encode (.ended o))) = some (.program o) ∧
      answer (afterSave (encode (.saved n))) = some (.saved n) ∧
      answer (afterSave (encode (.running seen))) = some (.program .unknown) ∧
      (answer file).isSome = file.isSome

/-- **Every format linger writes reads back to what it wrote, and names its version**, given a codec
(`codec`): how a session's messages are framed (`encode`) and read from a stream (`feed`), how typed
bytes are framed (`inputFrames`), which protocol levels an attach admits (`admits`) and how the
fields of an older daemon's `info` answer read (`named`); how a session boots, loads a handoff and
steps, and the fields its `info` answer lists (`infoFields`); how a state's handoff is saved
(`handoffSave`); what linger keeps on disk (`store`): how a checkpoint is written (`save`) and read
(`load`) and the terminals whose checkpoints it keeps (`within`), given the terminal's operations,
how a terminal's cells read as the emulator holds them (`fit`), and the states its decoder's door
admits (`decodable`), and how a name's end record is written and read, where `afterSave` is what a
reader finds once linger saved one. Messages that fit
their frames read back exactly, however the stream is cut into chunks, from a decoder that read
nothing (`start`), which has not failed (`failed`), and leave it as it started; a decoder that read
any chunks is the one that read only what a decoder holds of their bytes (`Wire.held`), so that it
keeps nothing of a frame it read; typed bytes go as
`input` messages that fit, carrying them exactly and in order; an attach admits exactly this
version's protocol; an older daemon's fields read under this version's names, its `protocol` as
`wire` and every other field as it was; at every state a daemon runs, its `info` answer lists the
wire's protocol and a handoff it saves begins with this version's header, and a handoff of a format
this version does not read loads as nothing; a checkpoint whose terminal is within the store's
bounds and, fitted, is one a session can hold reads back as that terminal with its parser state
forgotten, and one whose terminal is outside them loads as nothing; every checkpoint that loads
holds a terminal the door admits, and saves and loads again exactly; a record of format 3 or 4, the
older layouts, reads as it meant then: its labels with no starter, and, for format 3 with no
description, the description a tmux import gives; a record of format 5, 6, 7 or 8, whose layout
format 9 extends, reads as the record of format 9 does; and a name's end record reads back as its
answer (`Record.ReadsBack`). -/
@[expose, reducible]
def FormatsRoundTrip {V S W Plan : Type} (codec : Wire.Codec)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (infoFields : S → List (String × String)) (handoffSave : S → W → Option (List UInt8))
    (store : Checkpoint.Store V) (init : Nat → Nat → V) (vtFeed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V) (quiesce fit : V → V) (decodable : V → Prop)
    (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  ((∀ (ms : List Wire.Msg),
        (∀ m ∈ ms, m.Fits) →
          ∀ (chunks : List (List UInt8)),
            chunks.flatten = ms.flatMap codec.encode →
              Wire.feedAll codec.feed codec.start chunks = (codec.start, ms) ∧
                codec.failed codec.start = false) ∧
      ∀ (chunks : List (List UInt8)),
        (Wire.feedAll codec.feed codec.start chunks).1 =
          (codec.feed codec.start (Wire.held chunks.flatten)).1) ∧
    (∀ (bytes : List UInt8),
      ∃ chunks : List (List UInt8),
        codec.inputFrames bytes = chunks.map Wire.Msg.input ∧
          chunks.flatten = bytes ∧ ∀ m ∈ codec.inputFrames bytes, m.Fits) ∧
    (∀ (level : Option Nat), codec.admits level = true ↔ level = some Wire.protocol) ∧
    (∀ (fields : List (String × String)),
      (codec.named fields).lookup "protocol" = none ∧
        (codec.named fields).lookup "wire" = (fields.lookup "wire").or (fields.lookup "protocol") ∧
        ∀ key,
          key ≠ "wire" → key ≠ "protocol" → (codec.named fields).lookup key = fields.lookup key) ∧
    (∀ (o : Origin V) (pre : List Event) (s : S),
      reach boot load step o pre = some s →
        ("wire", toString Wire.protocol) ∈ infoFields s ∧
          ∀ (w : W), (handoffSave s w).all (Handoff.headed Handoff.version) = true) ∧
    (∀ (v : Nat) (rest : List UInt8),
      v ∉ Handoff.formats → v < 256 → load (Handoff.header v ++ rest) = none) ∧
    (∀ (c : Checkpoint.Ckpt V),
      (store.within c.vt = true →
          Terminal.Vt.Live init vtFeed resize quiesce decodable (fit c.vt) →
          store.load (store.save c) = some { c with vt := quiesce (fit c.vt) }) ∧
        (store.within c.vt = false → store.load (store.save c) = none)) ∧
    (∀ (b : ByteArray) (c : Checkpoint.Ckpt V),
      store.load b = some c → decodable c.vt ∧ store.load (store.save c) = some c) ∧
    (∀ (c : Checkpoint.Ckpt V),
      Terminal.Vt.Live init vtFeed resize quiesce decodable c.vt →
        c.fields.lookup "description" = none →
        ∀ (old : ByteArray),
          old.data.toList = [0x4C, 0x4E, 0x47, 0x52, 3] ++ (store.save c).data.toList.drop 5 →
            store.load old =
              some
                { c with
                  vt := quiesce c.vt,
                  fields :=
                    c.fields.filter (·.1 != "started_by") ++
                      Checkpoint.importDescription c.fields }) ∧
    (∀ (c : Checkpoint.Ckpt V),
      Terminal.Vt.Live init vtFeed resize quiesce decodable c.vt →
        ∀ (old : ByteArray),
          old.data.toList = [0x4C, 0x4E, 0x47, 0x52, 4] ++ (store.save c).data.toList.drop 5 →
            store.load old =
              some
                { c with
                  vt := quiesce c.vt, fields := c.fields.filter (·.1 != "started_by") }) ∧
    (∀ (c : Checkpoint.Ckpt V),
      Terminal.Vt.Live init vtFeed resize quiesce decodable c.vt →
        ∀ (old : ByteArray),
          old.data.toList = [0x4C, 0x4E, 0x47, 0x52, 5] ++ (store.save c).data.toList.drop 5 →
            store.load old = some { c with vt := quiesce c.vt }) ∧
    (∀ (c : Checkpoint.Ckpt V),
      Terminal.Vt.Live init vtFeed resize quiesce decodable c.vt →
        ∀ (old : ByteArray),
          old.data.toList = [0x4C, 0x4E, 0x47, 0x52, 6] ++ (store.save c).data.toList.drop 5 →
            store.load old = some { c with vt := quiesce c.vt }) ∧
    (∀ (c : Checkpoint.Ckpt V),
      Terminal.Vt.Live init vtFeed resize quiesce decodable c.vt →
        ∀ (old : ByteArray),
          old.data.toList = [0x4C, 0x4E, 0x47, 0x52, 7] ++ (store.save c).data.toList.drop 5 →
            store.load old = some { c with vt := quiesce c.vt }) ∧
    (∀ (c : Checkpoint.Ckpt V),
      Terminal.Vt.Live init vtFeed resize quiesce decodable c.vt →
        ∀ (old : ByteArray),
          old.data.toList = [0x4C, 0x4E, 0x47, 0x52, 8] ++ (store.save c).data.toList.drop 5 →
            store.load old = some { c with vt := quiesce c.vt }) ∧
    Record.ReadsBack store.writeRecord store.readRecord afterSave

/-- **Every format an older linger wrote reads as it meant then**, given a codec (`codec`), what a
session machine shows of the state a handoff's bytes load (`loaded`, `Machine.loaded`) and what
linger keeps on disk (`store`): the frames of the requests a linger sends an older daemon are
those every linger that has them sends (`Wire.frozen`); every format of a handoff, from the first
to this version's, has a frozen handoff (`Handoff.references`), and each loads as what its
reference states; every format of a checkpoint, from the first to this version's, has a frozen
checkpoint (`Checkpoint.references`), each loads as the checkpoint its reference saves as, and
every checkpoint this version saves names this version's format; every format of an end record,
from the first to the newest this version writes, has a frozen record (`Record.references`), each
reads as its reference answers and publishes what its reference says its daemon saw, every record
this version writes names one of them, and each publishes what it says its daemon saw
(`Record.seenOf`); and every file at a name's end record reads as `Record.answer` answers it, and
any bytes publish what the record `Record.decode` reads in them says its daemon saw, nothing of
bytes that hold none, so that the bytes of a format no reference holds read as it meant too. A
checkpoint's bytes are held to the references alone: this version's format is what its save and
load agree on, as the round trip states (`FormatsRoundTrip`), and a later version's reference of it
is taken from this version, so a save that differs from linger's away from the references changes
no output. An end record's are held wherever they are read, since lingers of different builds read
each other's records while their daemons run. A format added later adds its reference and raises
its kind's `version`, and changes nothing here. -/
@[expose, reducible]
def FormatsFrozen {V : Type} (codec : Wire.Codec) (loaded : List UInt8 → Option Handoff.Loaded)
    (store : Checkpoint.Store V) : Prop :=
  (∀ (m : Wire.Msg) (bytes : List UInt8),
      m.Fits → Wire.frozen m = some bytes → codec.encode m = bytes) ∧
    (∀ v ∈ Handoff.formats,
      ∃ r ∈ Handoff.references, r.format = v ∧ Handoff.headed v r.bytes = true) ∧
    (∀ r ∈ Handoff.references, loaded r.bytes = some r.loaded) ∧
    (∀ v ∈ Checkpoint.formats,
      ∃ r ∈ Checkpoint.references, r.format = v ∧ Checkpoint.headed v r.bytes = true) ∧
    (∀ r ∈ Checkpoint.references,
      (store.load ⟨r.bytes.toArray⟩).map (fun c => (store.save c).data.toList) = some r.saved) ∧
    (∀ (c : Checkpoint.Ckpt V),
      Checkpoint.headed Checkpoint.version (store.save c).data.toList = true) ∧
    (∀ v ∈ Record.formats, ∃ r ∈ Record.references, r.format = v ∧ Record.headed v r.bytes = true) ∧
    (∀ r ∈ Record.references,
      store.readRecord (some r.bytes) = some r.answer ∧ store.published r.bytes = r.seen) ∧
    (∀ (record : Record), ∃ v ∈ Record.formats, Record.headed v (store.writeRecord record) = true) ∧
    (∀ (record : Record), store.published (store.writeRecord record) = Record.seenOf record) ∧
    (∀ (file : Option (List UInt8)), store.readRecord file = Record.answer file) ∧
    ∀ (bytes : List UInt8), store.published bytes = (Record.decode bytes).bind Record.seenOf

end Linger.Session

/-! ## A connection's framing

The daemon reads each connection's bytes into a framing of its own, which holds the messages they
carry until the session steps them, a round at a time, and at the session's ending gives it the
fences it holds. -/

namespace Linger.Session

/-- Whether an event is a fence of the connection `id`: its `info` request, which `send` writes
after its frames, so that the answer says the daemon stepped every frame before it. -/
@[expose]
def Event.fenceOf (id : Nat) : Event → Bool
  | .msg i .info => i == id
  | _ => false

/-- **A connection's framing**, between its socket and the session: what it holds of the bytes the
connection sent (`F`), from a connection that sent nothing (`start`), a read's bytes taken in
(`take`), one round's release for the connection `id`, which gives the session events, in order
(`release`), the events it holds, in the order its releases give them (`pending`), whether it holds
any (`holds`), and what it gives the session at the session's ending, of the reads the connection's
socket would give (`fences`): the daemon reads nothing from a connection while its framing holds
an event, and its poll does not wait. -/
structure Framing where
  /-- What a framing holds of the bytes a connection sent. -/
  F : Type
  /-- The framing of a connection that sent nothing. -/
  start : F
  /-- The framing once it took a read's bytes. -/
  take : F → List UInt8 → F
  /-- One round's release for the connection `id`: the framing after it, and the events it gives
  the session, in order. -/
  release : F → Nat → F × List Event
  /-- The events a framing holds for the connection `id`, in the order its releases give them. -/
  pending : F → Nat → List Event
  /-- Whether a framing holds an event to release. -/
  holds : F → Bool
  /-- The session's ending, for the connection `id`, of a framing whose connection's socket would
  give the reads `reads`: the framing after it, and the fences it releases, in order, which the
  session answers before it ends. -/
  fences : F → Nat → List (List UInt8) → F × List Event

namespace Framing

/-- A run of the framing `P` from `f`, for the connection `id`: each `some chunk` a read of
`chunk`, each `none` a release; the framing after them, and the events the releases gave, in
order. -/
@[expose]
def run (P : Framing) (id : Nat) : P.F → List (Option (List UInt8)) → P.F × List Event
  | f, [] => (f, [])
  | f, some chunk :: ops => run P id (P.take f chunk) ops
  | f, none :: ops =>
    ((run P id (P.release f id).1 ops).1, (P.release f id).2 ++ (run P id (P.release f id).1 ops).2)

/-- A run of the framing `P` from `f` that reads only while the framing holds nothing, each read
at most `perRead` bytes, as the daemon reads a connection, at most 65,536 bytes a read. -/
@[expose]
def Paced (P : Framing) (id perRead : Nat) : P.F → List (Option (List UInt8)) → Prop
  | _, [] => True
  | f, some chunk :: ops =>
    P.holds f = false ∧ chunk.length ≤ perRead ∧ Paced P id perRead (P.take f chunk) ops
  | f, none :: ops => Paced P id perRead (P.release f id).1 ops

end Framing

/-- **The session hears a connection's messages as its bytes carry them, a request a round**
(`framing_exact`), of a framing (`P`) and the codec whose frames the bytes carry (`codec`): over any
reads and releases of a new framing, what the releases gave, then what the framing still holds, is
the messages the codec reads from every byte the reads took, in order, each a `msg` from the
connection, then `malformed` when those bytes do not decode, so that no message is lost, comes
twice or comes ahead of one before it, and the bytes alone decide it, however the system splits
them into reads; the framing such a run leaves is the one a new framing leaves that read only the
bytes past the frames whose events the releases gave (`Wire.after`), then released `malformed`
when they gave it, so that it keeps nothing of a frame whose event it gave; a release gives input
and at most one other event, so that a round steps at most one request of a connection, after all
the input before it; what a release gives, then what the framing it leaves holds, is what the
framing held; a framing says that it holds an event exactly when it holds one, and a release gives
one while it does, so that the daemon, which reads nothing from a connection while its framing
holds an event and does not wait in its poll, steps every one; over any run that reads only while
the framing holds nothing, each read at most `perRead` bytes, five times the events the framing
holds is at most `perRead + 9`: a read completes at most a fifth of its bytes in messages, rounded
up, since 5 bytes, a header with no payload, is the smallest frame and the first a read completes
may begin in the bytes the framing held before it, and `malformed` comes once; at the session's
ending, the framing takes the first of the reads its connection's socket would give, and no other,
so that a client that keeps writing does not keep the ending reading, and releases exactly the
fences it then holds ahead of any other event: the connection's `info` requests before its first
event of another kind, so that the session answers every fence ahead of that event and none behind
it, neither behind input the session did not step, which its program, ended, would never read, nor
behind a resize or any other request it did not step; what it releases, then what the framing it
leaves holds, is what it held after that read; and over any
paced run, then the ending with a first read of at most `perRead` bytes, five times the fences the
ending releases is at most `2 * perRead + 8`, a fifth of the bytes of what the framing held and
of the one more read, each rounded up. -/
@[expose, reducible]
def FramingExact (P : Framing) (codec : Wire.Codec) : Prop :=
  (∀ (id : Nat) (ops : List (Option (List UInt8))),
      ((P.run id P.start ops).2 ++ P.pending (P.run id P.start ops).1 id =
          (codec.feed codec.start (ops.filterMap fun op => op).flatten).2.map (Event.msg id) ++
            if codec.failed (codec.feed codec.start (ops.filterMap fun op => op).flatten).1 then
              [Event.malformed id]
            else []) ∧
        (P.run id P.start ops).1 =
          (P.run id P.start
              (some
                  (Wire.after (P.run id P.start ops).2.length
                    (ops.filterMap fun op => op).flatten) ::
                if
                    (Wire.frames (ops.filterMap fun op => op).flatten).1.length <
                      (P.run id P.start ops).2.length then
                  [none]
                else [])).1) ∧
    (∀ (f : P.F) (id : Nat),
      ∃ typed : List (List UInt8),
        ∃ last : Option Event,
          (P.release f id).2 = typed.map (fun b => Event.msg id (.input b)) ++ last.toList) ∧
    (∀ (f : P.F) (id : Nat),
      (P.release f id).2 ++ P.pending (P.release f id).1 id = P.pending f id) ∧
    (∀ (f : P.F) (id : Nat), P.holds f = true ↔ P.pending f id ≠ []) ∧
    (∀ (f : P.F) (id : Nat), P.holds f = true → (P.release f id).2 ≠ []) ∧
    (∀ (id perRead : Nat) (ops : List (Option (List UInt8))),
      P.Paced id perRead P.start ops →
        (P.pending (P.run id P.start ops).1 id).length * 5 ≤ perRead + 9) ∧
    (∀ (f : P.F) (id : Nat) (reads : List (List UInt8)),
      (P.fences f id reads).2 =
        (P.pending (P.take f (reads.headD [])) id).takeWhile (Event.fenceOf id)) ∧
    (∀ (f : P.F) (id : Nat) (reads : List (List UInt8)),
      (P.fences f id reads).2 ++ P.pending (P.fences f id reads).1 id =
        P.pending (P.take f (reads.headD [])) id) ∧
    ∀ (id perRead : Nat) (ops : List (Option (List UInt8))) (reads : List (List UInt8)),
      P.Paced id perRead P.start ops →
        (reads.headD []).length ≤ perRead →
        (P.fences (P.run id P.start ops).1 id reads).2.length * 5 ≤ 2 * perRead + 8

end Linger.Session

/-! ## The daemon's byte queues

A queue starts empty and moves only through the given operations, so each predicate covers
every queue a plain importer can hold when the queue type is sealed. -/

namespace Linger.Session.Buf

/-- The pty-input queue's reachable states: it starts `empty` and moves only through capped
`offer`s and flush `advance`s. -/
inductive InputReach {B : Type} (empty : B) (offer : Nat → B → ByteArray → B × Bool)
    (advance : B → Nat → B) (cap : Nat) : B → Prop where
  /-- The queue every session starts with. -/
  | empty : InputReach empty offer advance cap empty
  /-- A capped offer, whether it queued the frame or dropped it. -/
  |
  offer (b : B) (more : ByteArray) :
    InputReach empty offer advance cap b → InputReach empty offer advance cap (offer cap b more).1
  /-- A flush that removes the bytes written. -/
  |
  advance (b : B) (n : Nat) :
    InputReach empty offer advance cap b → InputReach empty offer advance cap (advance b n)

/-- The client-output queue's **retained** states: it starts `empty`, and an `enqueue` that
reports "cut" gets the client dropped from the roster — so a queue the daemon keeps holds only
enqueues that reported `false`, plus flush advances. The not-cut hypothesis on the constructor
IS the append-then-cut discipline. -/
inductive OutputReach {B : Type} (empty : B) (enqueue : Nat → B → ByteArray → B × Bool)
    (advance : B → Nat → B) (cap : Nat) : B → Prop where
  /-- The queue every connection starts with. -/
  | empty : OutputReach empty enqueue advance cap empty
  /-- An append that left the client connected. -/
  |
  enqueue (b : B) (more : ByteArray) :
    OutputReach empty enqueue advance cap b →
      (enqueue cap b more).2 = false → OutputReach empty enqueue advance cap (enqueue cap b more).1
  /-- A flush that removes the bytes written. -/
  |
  advance (b : B) (n : Nat) :
    OutputReach empty enqueue advance cap b → OutputReach empty enqueue advance cap (advance b n)

/-- One operation on a byte queue: an offer of a frame, or a flush of `n` bytes. -/
inductive Op where
  /-- An offer of a frame, which a capped queue may refuse. -/
  | offer (frame : ByteArray)
  /-- A flush that hands the kernel the first `n` bytes the queue holds. -/
  | flush (n : Nat)

/-- **The pty-input queue's history after operations** `ops`, from `empty`, under the cap `cap`:
the queue, the input it accepted and the bytes it handed the kernel. An offer moves the queue as
`offer` does, and its frame joins the accepted input unless the queue refused it; a flush of `n`
bytes hands the kernel the first `n` bytes the queue holds (`pending`), then drops them
(`advance`). -/
@[expose]
def run {B : Type} (empty : B) (offer : Nat → B → ByteArray → B × Bool) (advance : B → Nat → B)
    (pending : B → ByteArray) (cap : Nat) (ops : List Op) : B × ByteArray × ByteArray :=
  ops.foldl
    (fun h op =>
      match op with
      | .offer frame =>
        ((offer cap h.1 frame).1, bif (offer cap h.1 frame).2 then h.2.1 else h.2.1 ++ frame, h.2.2)
      | .flush n => (advance h.1 n, h.2.1, h.2.2 ++ (pending h.1).extract 0 n))
    (empty, .empty, .empty)

/-- **A client's output queue after operations** `ops`, from `empty`, under the cap `cap`, while
the daemon keeps it: an offer appends its frame as `enqueue` does, and one that reports the cap
passed cuts the client, whose queue the daemon drops (none); a flush drops the bytes written
(`advance`). -/
@[expose]
def kept {B : Type} (empty : B) (enqueue : Nat → B → ByteArray → B × Bool) (advance : B → Nat → B)
    (cap : Nat) (ops : List Op) : Option B :=
  ops.foldl
    (fun q op =>
      q.bind fun b =>
        match op with
        | .offer frame => bif (enqueue cap b frame).2 then none else some (enqueue cap b frame).1
        | .flush n => some (advance b n))
    (some empty)

/-- **A byte queue**, as the daemon keeps a session's input to its program and each client's
output: its states (`B`) and the empty one (`empty`), a capped offer (`offer`) and an append
(`enqueue`) of a frame, each of which says whether the cap passed, a flush of the bytes written
(`advance`), and the bytes it owes (`owed`) and holds (`pending`). -/
structure Queue where
  /-- The queue's states. -/
  B : Type
  /-- The empty queue. -/
  empty : B
  /-- The queue once a frame is offered under the cap, and whether it refused the frame. -/
  offer : Nat → B → ByteArray → B × Bool
  /-- The queue once a frame is appended under the cap, and whether it passed the cap. -/
  enqueue : Nat → B → ByteArray → B × Bool
  /-- The queue once the given number of bytes written are dropped. -/
  advance : B → Nat → B
  /-- How many bytes the queue owes. -/
  owed : B → Nat
  /-- The bytes the queue holds. -/
  pending : B → ByteArray

/-- **The program reads exactly the input its queue accepted** (`queue_exact`), of a queue (`Q`)
that a session's input and a client's output are kept in, which starts `empty`, takes capped
offers (`offer`) and appends (`enqueue`), flushes (`advance`), and owes (`owed`) and holds
(`pending`) bytes, to a program that reads the bytes it is written as `reads` delivers them: after
any operations under any cap, the bytes the queue handed the kernel, as a raw program reads them,
followed by those it holds, are the input it accepted (`run`), so it accepts or refuses each frame
whole; it refuses a frame exactly when holding it would pass the cap; it owes what it holds, never
more than the cap; an output queue the daemon keeps (`kept`) owes at most the cap; and an append to
such a queue holds the frame after what the queue held, and cuts its client exactly when holding
the frame would pass the cap, so that a client is sent every frame the daemon sends it, in order,
until its backlog would pass the cap. -/
@[expose, reducible]
def QueueExact (Q : Queue) (reads : Pty.Mode → ByteArray → ByteArray) : Prop :=
  ∀ (cap : Nat) (ops : List Op) (frame : ByteArray),
    reads .raw (run Q.empty Q.offer Q.advance Q.pending cap ops).2.2 ++
          Q.pending (run Q.empty Q.offer Q.advance Q.pending cap ops).1 =
        (run Q.empty Q.offer Q.advance Q.pending cap ops).2.1 ∧
      ((Q.offer cap (run Q.empty Q.offer Q.advance Q.pending cap ops).1 frame).2 = true ↔
        cap < Q.owed (run Q.empty Q.offer Q.advance Q.pending cap ops).1 + frame.size) ∧
      Q.owed (run Q.empty Q.offer Q.advance Q.pending cap ops).1 =
        (Q.pending (run Q.empty Q.offer Q.advance Q.pending cap ops).1).size ∧
      Q.owed (run Q.empty Q.offer Q.advance Q.pending cap ops).1 ≤ cap ∧
      (kept Q.empty Q.enqueue Q.advance cap ops).all (Q.owed · ≤ cap) = true ∧
      ∀ b,
        kept Q.empty Q.enqueue Q.advance cap ops = some b →
          Q.pending (Q.enqueue cap b frame).1 = Q.pending b ++ frame ∧
            ((Q.enqueue cap b frame).2 = true ↔ cap < Q.owed b + frame.size)

end Linger.Session.Buf

/-! ## Claiming a session's resources

A resource identifies a stable lock inode, not a pathname string. The operating system decides which
attempts to take a lock succeed (`grant`), and the world claim `Exclusive`
(`Linger.Session.WorldSpec`) says that it grants only a free lock. A failed attempt leaves the state
unchanged, so a starting daemon that retries a held lock for a short time takes only `unchanged`
steps until it acquires. A daemon or offline reader enters when linger's decision `enters`, given
which of the lease's two locks it holds, lets it, and releases a lock only after leaving and
completing its cleanup.

The model permits acquisition, release and later reuse by different processes. The runtime
takes each lock with `flock` and asks the decision before it acts; that correspondence is tested
and source-gated, not proved. -/

namespace Linger.Session.Claim

/-- The socket and checkpoint resources a daemon or offline reader claims together. -/
structure Lease where
  /-- The socket's lock inode. -/
  socket : Nat
  /-- The checkpoint's lock inode. -/
  checkpoint : Nat
  deriving DecidableEq

/-- `resource` is the lease's socket or checkpoint resource. -/
@[expose]
def Lease.Uses (lease : Lease) (resource : Nat) : Prop :=
  resource = lease.socket ∨ resource = lease.checkpoint

/-- `locks` maps each resource to the actor holding its lock; `active` maps each actor to
the lease it has entered. -/
structure State where
  /-- The actor holding each resource's lock. -/
  locks : Nat → Option Nat
  /-- The lease each actor has entered. -/
  active : Nat → Option Lease

/-- No lock is held and no actor has entered. -/
@[expose]
def initial : State := ⟨fun _ => none, fun _ => none⟩

/-- `map` updated at `key` to `value`. -/
@[expose]
def put {α : Type} (map : Nat → α) (key : Nat) (value : α) : Nat → α := fun index =>
  if index = key then value else map index

/-- Whether a process that holds a session's socket lock (`socket`) and its checkpoint lock
(`checkpoint`) acts as its owner: exactly when it holds both. -/
@[expose]
def entersOf (socket checkpoint : Bool) : Bool := socket && checkpoint

/-- One step of any process, given which lock attempts the operating system grants (`grant`) and
linger's decision to enter a lease from whether the process holds its socket and its checkpoint
lock (`enters`). `enter` covers both daemon ownership and an offline reader's critical section.
`leave` means all resource access and cleanup have finished. -/
inductive Step (grant : State → Nat → Nat → Bool) (enters : Bool → Bool → Bool) :
    State → State → Prop where
  /-- The operating system grants an actor a resource's lock. -/
  |
  acquire (s : State) (actor resource : Nat) (granted : grant s actor resource = true) :
    Step grant enters s { s with locks := put s.locks resource (some actor) }
  /-- An idle actor enters a lease when linger decides it may. -/
  |
  enter (s : State) (actor : Nat) (lease : Lease) (idle : s.active actor = none)
    (decided :
      enters (s.locks lease.socket == some actor) (s.locks lease.checkpoint == some actor) = true) :
    Step grant enters s { s with active := put s.active actor (some lease) }
  /-- An actor leaves its lease after finishing all access and cleanup. -/
  |
  leave (s : State) (actor : Nat) : Step grant enters s { s with active := put s.active actor none }
  /-- An idle actor releases a lock it holds. -/
  |
  release (s : State) (actor resource : Nat) (owned : s.locks resource = some actor)
    (idle : s.active actor = none) :
    Step grant enters s { s with locks := put s.locks resource none }
  /-- A failed acquisition, or any step that changes nothing. -/
  | unchanged (s : State) : Step grant enters s s

/-- The states reached from `initial` by finitely many `Step`s. -/
inductive Reachable (grant : State → Nat → Nat → Bool) (enters : Bool → Bool → Bool) :
    State → Prop where
  /-- The start: nothing held, nobody active. -/
  | initial : Reachable grant enters initial
  /-- One more step from a reachable state. -/
  |
  next {before after} (reached : Reachable grant enters before)
    (step : Step grant enters before after) : Reachable grant enters after

/-- Who holds a session's lock that an attempt found held: a daemon that answers for the name, on
its socket in its runtime directory and to every runtime directory that shares its state
directory, which holds the name's locks for its life; or any other process, which holds them only
for a while: an offline reader while it reads, or a daemon before it answers and once it has
stopped answering. -/
inductive Holder where
  /-- A daemon that answers for the name. -/
  | daemon
  /-- A process that holds the lock only for a while. -/
  | transient
  deriving DecidableEq, Repr

/-- What a process does about a session's lock it tried to take. -/
inductive Move where
  /-- It took the lock: act on the name. -/
  | proceed
  /-- Try the lock again. -/
  | wait
  /-- Give the lock up and answer as for a name a live session holds: a listing lists it live,
  with its status unknown, and a command says that another process owns it. -/
  | live
  deriving DecidableEq, Repr

/-- What a process does about a session's lock, from who holds it, `none` when its attempt took
it, and whether the deadline of the read that waits for it has passed: it acts on a lock it took;
it gives a lock a daemon holds up at once, since the daemon holds it for its life and no wait
would end; and it tries a lock another process holds again until the deadline, since that holder
lets it go once it has read, and gives it up then. -/
@[expose]
def moveOf : Option Holder → Bool → Move
  | none, _ => .proceed
  | some .daemon, _ => .live
  | some .transient, false => .wait
  | some .transient, true => .live

end Linger.Session.Claim

namespace Linger.Session.Names

/-! ## Names and IDs

A session's ID is fixed when the session is created: it keys the session's socket, checkpoint,
end record and locks, and it is the `LINGER_SESSION` its program sees. Its name is a handle that
leads to its ID, which `rename` changes. A session created under a name that is no session's ID
takes that name for its ID, as every session did before names could change, so the files an
older linger keyed by name keep the meaning they had; a name whose ID a renamed session holds
gets a fresh ID, a dot and hexadecimal digits, which no name can be. The names table holds an
entry for each session whose name is not its ID: the name, and the ID it leads to. Any other
valid name leads to the ID that is that name, unless an entry leads to that ID, which a rename
then gave another name. -/

/-- The names table: each entry a name and the ID it leads to. -/
abbrev Table : Type := List (String × String)

/-- A lowercase hexadecimal digit. -/
@[expose]
def hexDigit (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- A fresh ID: a dot, then one or more lowercase hexadecimal digits. No name begins with a dot
(`Target.Name.Valid`), so no fresh ID is a name. -/
@[expose]
def Fresh (id : String) : Prop :=
  ∃ digits : List Char, id.toList = '.' :: digits ∧ digits ≠ [] ∧ ∀ c ∈ digits, hexDigit c = true

/-- Whether `id` is a fresh ID (`Fresh`): a dot, then one or more lowercase hexadecimal digits. -/
@[expose]
def isFresh (id : String) : Bool :=
  match id.toList with
  | '.' :: digits => !digits.isEmpty && digits.all hexDigit
  | _ => false

/-- Whether `key` may key a session's files: a valid name (`Target.Name.Valid`), or a fresh ID
(`isFresh`). -/
@[expose]
def validKey (key : String) : Bool := decide (Target.Name.Valid key) || isFresh key

/-- The characters of `cs` without the spaces, tabs, carriage returns and line feeds at either end
(`Char.isWhitespace`), as `String.trimAscii` leaves a text. -/
@[expose]
def trimmed (cs : List Char) : List Char :=
  ((cs.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- **The ID an entry's bytes hold**: their text when it is UTF-8 and a valid key (`validKey`),
else that text without the spaces, tabs, carriage returns and line feeds at its ends (`trimmed`)
when that is one, so that an entry a person wrote with a newline after its ID reads too, and
`none` for any other bytes. -/
@[expose]
def idOf (bytes : List UInt8) : Option String :=
  (String.fromUTF8? (ByteArray.mk bytes.toArray)).bind fun text =>
    if validKey text then some text
    else
      let bare := String.ofList (trimmed text.toList)
      if validKey bare then some bare else none

/-- A table the names directory can hold, and linger keeps: each name at most once, as a
directory holds it, and each ID at most once. -/
@[expose]
def Wf (t : Table) : Prop := (t.map (·.1)).Nodup ∧ (t.map (·.2)).Nodup

/-- What places a name in the names directory: a start that must give a session a fresh ID
creates its entry, as a rename of a session whose name is its ID does (`create`), and a rename of
a session with an entry moves that entry (`move`). -/
inductive Op where
  /-- Create an entry, from a temporary file that holds the ID. -/
  | create
  /-- Move an entry to the new name. -/
  | move
  deriving DecidableEq, Repr

/-- How a name is placed on disk: a link (`Os.Shell.linkNew`), a rename that may not replace
(`Os.Shell.renameNew`), or a rename that replaces, as rename(2) does. -/
inductive Call where
  /-- link(2), which never replaces a name. -/
  | link
  /-- A rename that may not replace a name. -/
  | renameNew
  /-- rename(2), which replaces whatever the new name named. -/
  | replace
  deriving DecidableEq, Repr

/-- What a call leaves of the names of a directory, which named `names`, when the operating
system places names as `placed` says (`Os.Place.NoReplace`); `none` when it fails. A rename that
replaces makes `dst` name `src`'s file whatever `dst` named. -/
@[expose]
def Call.run
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)) :
    Call → (String → Option Nat) → String → String → Option (String → Option Nat)
  | .link, names, src, dst => placed false names src dst
  | .renameNew, names, src, dst => placed true names src dst
  | .replace, names, src, dst =>
    some fun p => if p = dst then names src else if p = src then none else names p

end Linger.Session.Names

namespace Linger.Session.Names.Rename

/-- Why `rename` refuses. -/
inductive Refusal where
  /-- The new name is not a valid name. -/
  | invalid
  /-- No live or saved session has the old name. -/
  | missing
  /-- A live or saved session has the new name, an ended one still listed included. -/
  | taken
  /-- The session's daemon was started by a linger whose wire this one does not speak, which
  keeps no name but its ID. -/
  | older
  deriving DecidableEq, Repr

/-- What `rename` does with a name. -/
inductive Plan where
  /-- Refuse, saying why, and change nothing. -/
  | refuse (why : Refusal)
  /-- Give the session the new name. -/
  | move
  deriving DecidableEq, Repr

/-- What `rename` does, from whether the new name is valid, whether a live or saved session has
the old name, whether its daemon was started by a linger whose wire this one does not speak, and
whether a live or saved session has the new name: it refuses an invalid new name, a missing old
one, a new one taken and a daemon that keeps no name but its ID, in that order, and otherwise
moves the name. -/
@[expose]
def planOf (valid oldHeld older newHeld : Bool) : Plan :=
  if !valid then .refuse .invalid
  else
    if !oldHeld then .refuse .missing
    else if newHeld then .refuse .taken else if older then .refuse .older else .move

end Linger.Session.Names.Rename

namespace Linger.Session.Names

/-! ## Names that hold a bidirectional control

No new name holds a bidirectional control (`Target.Name.bidiControl`), and every session an older
linger named with one is renamed as a command loads the names table, each such character replaced
with `_`. Keys have always been made of `okChar`s, and since linger build 198 every other name has
led to a fresh ID through an entry, so a session's name holds one only in its entry, which the load
moves. -/

/-- Whether a name holds a bidirectional control (`Target.Name.bidiControl`). -/
@[expose]
def holdsBidi (name : String) : Bool := name.toList.any Target.Name.bidiControl

/-- The longest start of `cs` whose UTF-8 takes at most `room` bytes. -/
@[expose]
def fitBytes : Nat → List Char → List Char
  | _, [] => []
  | room, c :: rest => if c.utf8Size ≤ room then c :: fitBytes (room - c.utf8Size) rest else []

/-- **The `k`th name a migrated session may take**, of the name it had: for `k` below 2, the name
as a title shows it (`Target.Name.shown`), each bidirectional control as `_`, which a person can
type; else that name, cut at a character to leave room within `Target.Name.maxBytes` for `-` and
the decimal digits of `k`, then `-` and those digits: `"a_b"`, then `"a_b-2"`, `"a_b-3"` and so
on. -/
@[expose]
def candidate (name : String) (k : Nat) : String :=
  if k < 2 then Target.Name.shown name
  else
    String.ofList
        (fitBytes (Target.Name.maxBytes - 1 - (toString k).length)
          (Target.Name.shown name).toList) ++
      "-" ++
      toString k

/-- **Whether a name is in use** in a table, of the IDs some session's files have (`ids`): an entry
has it, or it is a key no entry leads to, which leads to the ID it is (`Names.resolve`), and some
session's files have that ID. -/
@[expose]
def inUse (ids : List String) (t : Table) (name : String) : Bool :=
  (t.lookup name).isSome ||
    (decide (Target.Name.Valid name) && !t.any (·.2 == name) && ids.contains name)

/-- The migration's walk through the entries `rest`, of the IDs some session's files have and the
entries it has walked, `done`, as they now are: an entry whose name holds a bidirectional control
(`holdsBidi`) keeps its place and its ID and takes the first of its candidates (`candidate`) not in
use in the table as the entries before it left it, itself still under its old name (`inUse`), of as
many candidates as the table has entries and the files have IDs, and one more; every other entry
stays as it is. -/
@[expose]
def migrateFrom (ids : List String) (done : Table) : Table → Table
  | [] => done
  | e :: rest =>
    if holdsBidi e.1 then
      migrateFrom ids
        (done ++
          [((((List.range ((done ++ e :: rest).length + ids.length + 1)).map fun i =>
                        candidate e.1 (i + 1)).find?
                    fun c => !inUse ids (done ++ e :: rest) c).getD
                (Target.Name.shown e.1),
              e.2)])
        rest
    else migrateFrom ids (done ++ [e]) rest

/-- **The names table a command's load leaves**, of the IDs some session's files have (`ids`) and
the table the names directory holds (`t`): each entry whose name holds a bidirectional control
moves to the first of its candidates no entry and no session's files hold, in the table's order,
keeping its place and its ID, so that the session it leads to keeps everything but its name, and
every other entry stays as it is (`migrateFrom`). -/
@[expose]
def migrate (ids : List String) (t : Table) : Table := migrateFrom ids [] t

/-- How long a rename waits for the names lock another rename holds before it refuses: the hang
bound, past which it takes the holder as hung. `patient` holds a names directory's `lockWaitMs`
to it. -/
@[expose]
def lockWaitMs : Nat := Os.hangMs

/-- **What a names directory is made of**: which ID a name leads to and which name an ID shows as,
what a start's claim of a name and a rename leave of the table, what a rename does, how each
operation places a name on disk, the file a name's entry is in and the name a file holds, whether a
process that holds a session's locks may act as its owner, what a process leaves of the lock
files as it lets a name's locks go, what a process does about a session's lock it tried, from
who holds it, how long a rename waits for the names lock, and what a command's load leaves of the
table, each name that holds a bidirectional control moved. -/
structure Directory where
  /-- The ID a name leads to in a table, if any. -/
  resolve : Table → String → Option String
  /-- The name the session with an ID shows in a table, if any. -/
  nameOf : Table → String → Option String
  /-- The table once a start gave a name, which leads nowhere, a fresh ID. -/
  claim : Table → String → String → Table
  /-- The table once the session with an ID, which the old name leads to, is renamed the new one. -/
  rename : Table → String → String → String → Table
  /-- What a rename does, from whether the new name is valid, whether a live or saved session has
  the old name, whether its daemon was started by a linger whose wire this one does not speak, and
  whether a live or saved session has the new name. -/
  renamePlan : Bool → Bool → Bool → Bool → Rename.Plan
  /-- How each operation places a name on disk. -/
  call : Op → Call
  /-- The file a name's entry is in. -/
  entryFile : String → String
  /-- The name an entry's file holds, if any. -/
  entryName : String → Option String
  /-- The bytes an entry's file holds of the ID it leads to. -/
  entryBytes : String → List UInt8
  /-- The ID an entry's bytes hold, if any. -/
  idOf : List UInt8 → Option String
  /-- Whether a process that holds a session's socket lock and its checkpoint lock may act as its
  owner. -/
  enters : Bool → Bool → Bool
  /-- What a process that held a name's locks leaves of the lock files as it lets them go. -/
  release : Records → String → Records
  /-- What a process does about a session's lock it tried, from who holds it, `none` when its
  attempt took it, and whether the deadline of the read that waits for it has passed. -/
  onLock : Option Claim.Holder → Bool → Claim.Move
  /-- How long, in milliseconds, a rename waits for the names lock another rename holds before
  it refuses. -/
  lockWaitMs : Nat
  /-- The names table a command's load leaves of the one the directory holds, of the IDs some
  session's files have: each name that holds a bidirectional control moved to one a person can
  type. -/
  migrate : List String → Table → Table

/-- **The names table a names directory reads as**, of a names directory `N`, from each file in
it, its name and then its bytes, in the directory's order: each file whose name holds a name
(`entryName`) and whose bytes an ID (`idOf`) leads that name to that ID, and every other file,
such as the names lock or a temporary file, leads nowhere. -/
@[expose]
def readOf (N : Directory) (files : List (String × List UInt8)) : Table :=
  files.filterMap fun file => (N.entryName file.1).bind fun name => (N.idOf file.2).map (name, ·)

/-- **A names directory an older linger left**, frozen: each file in it, its name and then its
bytes, as that linger's daemons wrote them, and the names table its sessions had. -/
structure Reference where
  /-- Each file in the directory, its name and then its bytes. -/
  files : List (String × List UInt8)
  /-- Each name the directory's sessions had and the ID it led to, in the order of their files. -/
  table : Table

/-- **The names directories older lingers left**, as the daemons of linger builds 189, the first
that kept one, 198, the first that spelled a name that is no key in hexadecimal, 243 and 439 left
them (`Frozen.names189` to `Frozen.names439Dash`), each with the table its sessions had: the name
each session had and its ID, as its program was told it (`LINGER_SESSION`). -/
@[expose]
def references : List Reference :=
  [{ files := Frozen.names189, table := [("p189", ".af4edbb00493577f"), ("q189", "p189")] },
    { files := Frozen.names198,
      table :=
        [("p198", ".27953e0bf13d84cd"), ("q198", "p198"), ("r 198 ✓", ".b57c447749c3c76d")] },
    { files := Frozen.names243,
      table :=
        [("p243", ".50baad41a794e823"), ("q243", "p243"), ("r 243 ✓", ".e77d04b6c97f9f42")] },
    { files := Frozen.names243Dash, table := [("-s243", ".3ca06a45ec2e10f7"), ("t243", "-s243")] },
    { files := Frozen.names439,
      table :=
        [("p439", ".b6e7f287e8cb47b0"), ("q439", "p439"), ("r 439 ✓", ".1ad258f6a13c0176")] },
    { files := Frozen.names439Dash, table := [("-s439", ".6e4b85ddb17dbf0c"), ("t439", "-s439")] }]

end Linger.Session.Names

namespace Linger.Session.Takeover

/-! ## How a daemon takes a session over from one that hands nothing over

The daemon of a linger that hands its session to no later one, as every linger before handoffs,
holds the master of its program's pseudo-terminal. A daemon of this linger takes such a session
over: it proves that the process `D` it was told of is the session's daemon, stops it, takes its
terminal's master, its socket and its locks, and ends it, and the program `C` goes on under the
new daemon. -/

/-- A step of a takeover of the daemon `D` of a session whose program is `C`, as the daemon that
takes the session over runs it. -/
inductive Step where
  /-- Every user ID of `D` is this user's. -/
  | user
  /-- `D` holds the session's socket, the one that listens at its path. -/
  | listener
  /-- `C`, the program `D`'s `info` answer reports, is `D`'s child. -/
  | parent
  /-- `D` holds the master of `C`'s controlling terminal. -/
  | terminal
  /-- No thread of `D` is stopped, by a signal or a tracer, or ending, so that the takeover
  continues no process another stopped. -/
  | state
  /-- SIGSTOP stops every thread of `D`, which then neither reads its master nor reaps `C`. -/
  | stop
  /-- A pidfd of `C` pins its ID, which its stopped parent cannot reap. -/
  | pin
  /-- Each check before the stop holds again, of the stopped `D`. -/
  | recheck
  /-- The daemon takes `D`'s master, socket and locks, by pidfd_getfd(2). -/
  | take
  /-- The master taken is that of `C`'s terminal, and the socket taken the session's. -/
  | «match»
  /-- The daemon holds all it serves the session with: the name's daemon lock, which it takes as
  it listens on the socket it took, the screen `D` last saved and the session's name, so that once
  `D` ends nothing it has yet to read can fail and leave `C` with no daemon. -/
  | ready
  /-- SIGKILL ends `D`, which no longer holds the master alone, so that `C` goes on. -/
  | kill
  deriving DecidableEq, Repr

/-- **The steps of linger's takeover, in the order it runs them**: it proves that the process is
the session's daemon before it stops it, pins the program while its stopped parent cannot reap
it, proves it all again, takes the daemon's descriptors while it is stopped, and ends it only once
it holds them and all it serves the session with. -/
@[expose]
def order : List Step :=
  [.user, .listener, .parent, .terminal, .state, .stop, .pin, .recheck, .take, .match, .ready,
    .kill]

/-- What a takeover does next. -/
inductive Next where
  /-- Run this step. -/
  | run (step : Step)
  /-- Give the daemon SIGCONT, close what it took and give up: a step from the stop on failed. -/
  | resume
  /-- Give up, the daemon untouched: a step before the stop failed. -/
  | quit
  /-- Serve the session: every step passed. -/
  | serve
  deriving DecidableEq, Repr

/-- What a takeover that runs the steps `steps` in order does next, of whether each step it ran
passed, in order: after a failed step, continue the daemon it stopped, or give up untouched one
it did not stop; otherwise run the next step, or serve once none is left. -/
@[expose]
def nextIn (steps : List Step) (passed : List Bool) : Next :=
  match passed.findIdx? (· == false) with
  | some i => if i < steps.idxOf .stop then .quit else .resume
  | none =>
    match steps[passed.length]? with
    | some step => .run step
    | none => .serve

/-- **What linger's takeover does next**, of whether each step it ran passed, in `order`: it never
stops a process it has not proved to be the session's daemon, never takes a descriptor of a
daemon that runs, never ends one before it holds what it took and all it serves the session with,
never continues a process it did not stop and never leaves one stopped. -/
@[expose]
def next (passed : List Bool) : Next := nextIn order passed

end Linger.Session.Takeover

namespace Linger.Session

/-- What the daemon of the session with ID `id` listens on or is bound to in the directory `dir`:
its socket, `<id>.sock`, a stream socket that takes its clients' connections, and the socket its
program's notifications come to, `<id>.notify`, a datagram socket: two Unix sockets in `dir`, and
nothing else. -/
@[expose]
def listensOf (dir id : String) : List Os.Listen.Endpoint :=
  [.unix (dir ++ "/" ++ id ++ ".sock") true, .unix (dir ++ "/" ++ id ++ ".notify") false]

/-- The signals that stop a daemon as the system stops linger at logout or shutdown, by number,
the same on Linux and macOS: SIGHUP, SIGINT, SIGQUIT and SIGTERM. -/
@[expose]
def stopSignals : List UInt8 := [1, 2, 3, 15]

/-- What a daemon makes of the bytes its signal pipe carried in one poll round, in the order they
came, each stop signal as its number and each child's end as 0: the first stop signal, if any, and
whether it came before every child's end, so that it ends the session even when the program also
ended in the round. -/
@[expose]
def stopOf (bytes : List UInt8) : Option (UInt8 × Bool) :=
  (bytes.find? stopSignals.contains).map fun signal =>
    (signal, !(bytes.takeWhile (!stopSignals.contains ·)).contains 0)

/-- What a daemon does at the end of a poll round with what it heard there, of the stop its signal
pipe's bytes came to (`stopOf`) and the events of its program's end in the round, its last output
and how it ended (`ended`): whether it first reads each open connection once more, for the fences
the session answers before it ends, which it does when the round ends the session, by a stop or by
the program's end; and the events it then gives the session, the stop signal ahead of the
program's end when it came first and behind it otherwise. -/
@[expose]
def endOfRound (stop : Option (UInt8 × Bool)) (ended : List Event) : Bool × List Event :=
  (!ended.isEmpty || stop.isSome,
    match stop with
    | some (signal, true) => .signal signal :: ended
    | some (signal, false) => ended ++ [.signal signal]
    | none => ended)

/-- What one poll round told a daemon of its program: whether the daemon has a signal pipe, to which
a child's end writes (`piped`); whether the pipe polled readable in the round (`carried`); whether
the round read the end of the program's terminal, which its master reads once no process holds the
terminal (`closed`); and whether the pidfd of a program the daemon took over, which is not its
child and whose end no signal tells, polled readable in the round (`taken`). -/
structure Told where
  /-- Whether the daemon has a signal pipe. -/
  piped : Bool
  /-- Whether the daemon's signal pipe polled readable in the round. -/
  carried : Bool
  /-- Whether the round read the end of the program's terminal. -/
  closed : Bool
  /-- Whether the pidfd of a program the daemon took over polled readable in the round. -/
  taken : Bool

/-- Whether a poll round asks after the program's end, of what the round told the daemon: every
round of a daemon with no signal pipe, and of one with a pipe, a round in which the pipe polled
readable, as a child's end makes it, the round that read the end of the program's terminal, as the
end of a program that alone held its terminal makes it, and a round in which the pidfd of a program
the daemon took over polled readable. -/
@[expose]
def asksOf (t : Told) : Bool := !t.piped || t.carried || t.closed || t.taken

/-- How long a starting daemon waits for its name's locks, which an offline reader holds only
while it loads and prints a checkpoint: the hang bound, past which it takes the holder as hung and
gives up its start. `patient` holds a process's `claimWaitMs` to it. -/
@[expose]
def claimWaitMs : Nat := Os.hangMs

/-- How long a daemon waits for each probe of the binary an upgrade names to answer, and then for
one it killed to end: the hang bound. `patient` holds a process's `probeMs` to it. -/
@[expose]
def probeMs : Nat := Os.hangMs

/-- How long a command waits in silence for a daemon's reply, its `info` answer or a request's,
before it takes the daemon as hung: the hang bound. A daemon that renders a long history on a
loaded host is silent while it works. `patient` holds a process's `replyMs` to it. -/
@[expose]
def replyMs : Nat := Os.hangMs

/-- How long a daemon waits for each part of the environment the command that begins it hands it:
the hang bound, past which it takes the command as stopped, as one SIGSTOP stopped is, and starts
nothing. `patient` holds a process's `handedWaitMs` to it. -/
@[expose]
def handedWaitMs : Nat := Os.hangMs

/-- How long a daemon lets a connection finish the bytes it owes once it closes it, and every
connection once the session has ended: the hang bound, for both, past which it takes a client that
reads nothing as hung, since a loaded host slows a client's reads and never changes them.
`patient` holds a process's `drainTimeoutMs` to it. -/
@[expose]
def drainTimeoutMs : Nat := Os.hangMs

/-- How a session's daemon runs its program and itself, apart from its state machine: the signals
its ending sends and how long it drains its connections, how long its poll waits, what it makes of
the signals its signal pipe carried, when a poll round asks after its program's end and what it
does at the end of a poll round, and how it decides its off-loop writes; what a start of a name
comes to, how a request's ticket decides whether its program runs and what the command that asked
answers; the program, environment, reset, metadata and record fields a start gives and the status
of a program that could not start; how a command hands its environment to the daemon it begins and
how much of it the daemon reads, and how, and how long it waits for each part; the descriptors an
upgrade's exec keeps, whether a binary takes a handoff and whether an upgrade proceeds, what a
binary's probes print and how a daemon reads them, and how much of a probe's answer it reads and
holds; what a session's daemon listens on; and what a daemon that takes a session over from one
that hands nothing over does next. -/
structure Process where
  /-- The signals a session's ending sends its processes, in order, each to the program alone or
  to its whole group and with the time it then waits for them to end. -/
  ending : List Stop.Send
  /-- How long, in milliseconds, a daemon lets a connection finish the bytes it owes once it
  closes it, and every connection once the session has ended. -/
  drainTimeoutMs : Nat
  /-- How long a daemon's poll waits, in milliseconds, from the time now and the deadlines the
  daemon holds, `-1` for an event however long that takes. -/
  pollTimeout : Nat → List Nat → Int32
  /-- What a daemon makes of the bytes its signal pipe carried in one poll round, in the order they
  came, each stop signal as its number and each child's end as 0: the stop signal that stops it,
  if any, and whether it came before every child's end. -/
  stopOf : List UInt8 → Option (UInt8 × Bool)
  /-- Whether a daemon's poll round asks after its program's end, of what the round told it. -/
  asks : Told → Bool
  /-- What a daemon does at the end of a poll round, of the stop its signal pipe's bytes came to
  and the events of its program's end in the round: whether it first reads each open connection
  once more, for the fences the session answers before it ends, and the events it then gives the
  session. -/
  endOfRound : Option (UInt8 × Bool) → List Event → Bool × List Event
  /-- What a daemon does with a write of one kind it asks for off its loop: whether the write
  waits, or which write starts now. -/
  ask : {R W : Type} → Offloop R W → W → Offloop R W × Option W
  /-- What a daemon does once its running off-loop write ends: which write starts now, if any. -/
  done : {R W : Type} → Offloop R W → Offloop R W × Option W
  /-- What a start of a name comes to, from whether a live session and a saved one hold it and how
  its program's start went, `none` when it started. -/
  result : Bool → Bool → Option Spawn.Failure → Start.Result
  /-- The program a daemon starts, and its arguments, from the session's shell and the words the
  start was given. -/
  programOf : String → List String → String × Array String
  /-- The daemon's decision at its commit point, whether it runs a request's program, from whether
  it took the request's ticket. -/
  runs : Bool → Bool
  /-- The daemon's decision before its session's program starts, whether it starts it, from
  whether a save on disk holds the session: its first, for a new session, or the checkpoint a
  resume loads. -/
  begins : Bool → Bool
  /-- What the command that asked for a program answers once its request is decided, or once its
  waits for the daemon that took the ticket run out, from whether the command took the ticket and
  what it knows of whether the program runs, `none` when that daemon did not say. -/
  answer : Bool → Option Bool → Start.Answer
  /-- The environment a start gives its program, each entry's bytes, of the session's ID, the
  socket its daemon reads the program's notifications at and the entries of the environment of the
  command that asked for the session. -/
  programEnv : String → String → List (List UInt8) → List (List UInt8)
  /-- The bytes in which a command hands its environment's entries to the daemon it begins. -/
  handEnvironment : List (List UInt8) → ByteArray
  /-- The environment's entries a daemon reads in the bytes a command handed it, in order, `none`
  for bytes that hold none. -/
  takeEnvironment : ByteArray → Option (List (List UInt8))
  /-- What a daemon reads of a variable that names a path, SHELL or HOME, of the entries its
  command handed it and the variable's name. -/
  varOf : List (List UInt8) → String → Os.Env.PathRead
  /-- The most bytes a daemon reads of the environment a command handed it. -/
  handedCap : Nat
  /-- What a daemon's reader of the environment a command handed it does after one wait for more
  of it, from the bytes it holds and what the wait gave, `none` for a wait that passed with
  nothing read. -/
  handedStep : ByteArray → Option ByteArray → Start.Handed
  /-- How long, in milliseconds, each wait of a daemon for more of the environment a command hands
  it lasts, before it takes the command as stopped. -/
  handedWaitMs : Nat
  /-- What a program's start resets of the process state it would otherwise inherit. -/
  reset : Spawn.Reset
  /-- The status `start` returns for a program that could not start, from why. -/
  failureStatus : Spawn.Failure → UInt8
  /-- What a session's `info` reports of its start, of its name, its program's pid, when it
  started, its command, the directory its program runs in and a resume's saved directory. -/
  metadata : String → String → String → String → String → Option String → List (String × String)
  /-- The fields of its record a session started new holds from its start, of the name of the
  client whose request started it. -/
  started : String → List (String × String)
  /-- The descriptors an upgrade's exec keeps open for the new image, of what the daemon hands
  it. -/
  kept : Handoff.World → List Nat
  /-- Whether this binary takes a handoff's bytes over, as it answers a daemon that asks it before
  the exec. -/
  takes : List UInt8 → Bool
  /-- Whether a daemon hands its session to a binary whose probes answered the formats it reads
  and whether it takes the handoff written for it, each `none` when it gave no such answer. -/
  proceeds : Option (List Nat) → Option Bool → Bool
  /-- What this binary prints when a daemon asks which handoff formats it reads. -/
  formatsText : String
  /-- The formats a daemon reads in what a binary printed when asked which it reads, `none` for an
  answer that names none. -/
  readFormats : ByteArray → Option (List Nat)
  /-- What this binary prints when a daemon asks whether it takes a handoff, of its answer. -/
  takesLine : Bool → String
  /-- The answer a daemon reads in what a binary printed when asked whether it takes a handoff,
  `none` for any other text. -/
  readTakes : ByteArray → Option Bool
  /-- The most bytes a daemon holds of what a probe printed. -/
  answerCap : Nat
  /-- How many bytes a daemon reads next of what a probe printed, of what it holds of it. -/
  room : ByteArray → Nat
  /-- What a daemon holds of what a probe printed once it has read a chunk after what it held,
  `none` once that passes the cap. -/
  gather : ByteArray → ByteArray → Option ByteArray
  /-- What the daemon of the session of an ID listens on or is bound to in a directory. -/
  listens : String → String → List Os.Listen.Endpoint
  /-- How long, in milliseconds, a starting daemon waits for its name's locks, which another
  process holds, as an offline reader does while it loads a checkpoint, before it gives up its
  start. -/
  claimWaitMs : Nat
  /-- How long, in milliseconds, a daemon waits for each probe of the binary an upgrade names to
  answer, before it refuses the upgrade, and then for one it killed to end. -/
  probeMs : Nat
  /-- How long, in milliseconds, a command waits in silence for a daemon's reply, its `info`
  answer or a request's, before it takes the daemon as hung. -/
  replyMs : Nat
  /-- What a daemon that takes a session over from one that hands nothing over does next, of
  whether each step it ran passed, in order (`Takeover.next`). -/
  takeover : List Bool → Takeover.Next

end Linger.Session

namespace Linger.Session.Start

/-- **A start runs what was asked** (`runs_what_was_asked`), given the session's process
(`Process`), which tells the program and words a start asks the operating system for, what it
resets, the metadata its `info` reports, the fields its record holds from its start, and how a
command hands its environment to the daemon it begins and the daemon reads it: the program is the
command's first word and its words the rest, verbatim and with no shell between, or without a
command the shell, alone; the start resets as `cleanReset` does; the metadata is `metadataOf`'s;
the record's fields name who started the session, and nothing else; a command hands its
environment to the daemon it begins as `handEnvironment` writes it, and the daemon reads it as
`takeEnvironment` does; and so the daemon reads exactly the entries the command handed, each byte
for byte, and nothing from bytes that are no handoff of them. -/
@[expose, reducible]
def RunsWhatWasAsked (P : Process) : Prop :=
  (∀ shell argv, P.programOf shell argv = (argv.headD shell, (argv.drop 1).toArray)) ∧
    P.reset = cleanReset ∧
    (∀ name pid created cmd dir saved,
      P.metadata name pid created cmd dir saved = metadataOf name pid created cmd dir saved) ∧
    (∀ who, P.started who = [("started_by", who)]) ∧
    P.handEnvironment = handEnvironment ∧
    P.takeEnvironment = takeEnvironment ∧
    (∀ entries, Handable entries → P.takeEnvironment (P.handEnvironment entries) = some entries) ∧
    ∀ bytes entries, P.takeEnvironment bytes = some entries → P.handEnvironment entries = bytes

/-- **A session's program starts with exactly the environment asked for** (`environment_exact`),
given, of a linger of version `version`, what a program lists of its environment from the entries
its exec was given (`listed`, `Os.Env.Lists`) and the session's process (`Process`), which tells
the environment a start gives its program and how a command hands its environment to the daemon
it begins and the daemon reads it: a start gives its program each of the command's entries but
linger's own and those of the variables the session sets, in order and byte for byte, and then the
session's variables (`programEnv`); a program so started, for a command whose entries an exec takes
as they are (`Handable`), of a session whose ID and socket hold no NUL, lists exactly that, an
entry with no `=`, one with nothing before it and one that is not UTF-8 among them; and so does
the program a daemon starts for a command that handed it its environment. -/
@[expose, reducible]
def EnvironmentExact (version : String) (listed : List (List UInt8) → List (List UInt8))
    (P : Process) : Prop :=
  P.programEnv = programEnv version ∧
    (∀ id notify entries,
      Handable entries →
        0 ∉ id.toUTF8.data.toList →
        0 ∉ notify.toUTF8.data.toList →
        listed (P.programEnv id notify entries) = programEnv version id notify entries) ∧
    ∀ id notify entries,
      Handable entries →
        0 ∉ id.toUTF8.data.toList →
        0 ∉ notify.toUTF8.data.toList →
        (P.takeEnvironment (P.handEnvironment entries)).map
            (fun taken => listed (P.programEnv id notify taken)) =
          some (programEnv version id notify entries)

end Linger.Session.Start

namespace Linger.Session

/-! ## The session machine -/

/-- **A session machine**: what a session's daemon runs, over a terminal of type `V` whose repaints
it plans as `Plan`. Its states; how it boots and loads a handoff, and its transition; what the
protocol shows of its connections; what a checkpoint of it saves, its snapshot; its scanner, its
status, what its owners told it and the tick it asks for; what its `info` answer lists, the metadata
that begins it, and the text it carries; the record fields a program's outcome and a session's
ending give; the terminal a boot starts from; and how a state's handoff is saved. -/
structure Machine (V Plan : Type) where
  /-- The states the session runs. -/
  State : Type
  /-- The state a boot starts from, of the terminal, the record fields and the metadata the
  session starts with. -/
  boot : V → List (String × String) → List (String × String) → State
  /-- The state a handoff's bytes load into, with what the old image kept for it; none for bytes
  the new image refuses. -/
  load : List UInt8 → Option (State × Handoff.World)
  /-- The transition: the state an event leaves and the effects it asks for, in order. -/
  step : State → Event → State × List (Effect Plan)
  /-- The connections a state holds as the protocol shows them, in admission order. -/
  peers : State → List Peer
  /-- What a checkpoint of a state saves, and a program's end leaves as its final screen: the
  session's terminal, the directory it started in and its own record fields. -/
  snapshot : State → Checkpoint.Ckpt V
  /-- The scanner of the program's output, whose answers the program hears. -/
  scan : State → Terminal.Mediation.Scan
  /-- What a daemon last saw of its program, which it publishes to the end record. -/
  status : State → Seen
  /-- What the session's owners told it. -/
  owned : State → Owned
  /-- The tick a state asks for, by the monotonic clock, if any. -/
  wake : State → Option Nat
  /-- The fields an `info` answer lists: the session's record. -/
  record : State → List (String × String)
  /-- The metadata a state holds, the start's: its record begins with it, and the checkpoint saver
  finds the program's process through it. -/
  metadata : State → List (String × String)
  /-- The text an `info` answer carries. -/
  infoText : State → List UInt8
  /-- The record fields a program's outcome gives. -/
  outcomeFields : Outcome → List (String × String)
  /-- The record fields a session's ending gives. -/
  endingFields : Ending → List (String × String)
  /-- The terminal a boot starts from: a resume's loaded one, or a fresh one. -/
  bootVt : Option V → V
  /-- The handoff a state saves, with what the old image keeps for it; none for a state a
  handoff would lose part of. -/
  save : State → Handoff.World → Option (List UInt8)

namespace Machine

/-- The state the machine `M` reaches from an origin after a trace of events (`Session.reach`):
none from a handoff it refuses. -/
@[expose, reducible]
def reach {V Plan : Type} (M : Machine V Plan) (o : Origin V) (pre : List Event) :
    Option M.State := Session.reach M.boot M.load M.step o pre

/-- The state the machine `M` starts from at an origin (`Origin.start`): none from a handoff it
refuses. -/
@[expose, reducible]
def start {V Plan : Type} (M : Machine V Plan) (o : Origin V) : Option M.State :=
  o.start M.boot M.load

/-- The terminal of a state of the machine `M`, as its snapshot holds it: the session's screen. -/
@[expose, reducible]
def screen {V Plan : Type} (M : Machine V Plan) (s : M.State) : V := (M.snapshot s).vt

/-- The session's own record fields at a state of the machine `M`, as its snapshot holds them. -/
@[expose, reducible]
def own {V Plan : Type} (M : Machine V Plan) (s : M.State) : List (String × String) :=
  (M.snapshot s).fields

/-- The directory a checkpoint of a state of the machine `M` saves, as its snapshot holds it: the
one a resumed session's program starts in. -/
@[expose, reducible]
def cwd {V Plan : Type} (M : Machine V Plan) (s : M.State) : String := (M.snapshot s).cwd

/-- The connection a state of the machine `M` holds of an identifier, as the protocol shows it:
the first of its peers with that identifier, if any. -/
@[expose, reducible]
def client? {V Plan : Type} (M : Machine V Plan) (s : M.State) (id : Nat) : Option Peer :=
  (M.peers s).find? (·.id == id)

/-- What the machine `M` shows of the state a handoff's bytes load, and of the world they load
with (`Handoff.Loaded`), given what linger keeps on disk (`store`): its connections, its snapshot
as the store saves it, its scanner, its status, what its owners told it, the tick it asks for, its
record but the fields the build that answers gives of itself (`Info.built`), its metadata and the
world; none for bytes it refuses. -/
@[expose, reducible]
def loaded {V Plan : Type} (M : Machine V Plan) (store : Checkpoint.Store V) (bytes : List UInt8) :
    Option Handoff.Loaded :=
  (M.load bytes).map fun r =>
    { peers := M.peers r.1, snapshot := (store.save (M.snapshot r.1)).data.toList,
      scan := M.scan r.1, status := M.status r.1, owned := M.owned r.1, wake := M.wake r.1,
      record := (M.record r.1).filter fun field => !Info.built.contains field.1,
      metadata := M.metadata r.1, world := r.2 }

end Machine

/-- **The screen is the program's output** (`ScreenIsOutput`), of a session machine `M`: its
screen is its snapshot's terminal and its scanner its `scan`. -/
@[expose, reducible]
def ScreenIsOutput.of {V Plan : Type} (M : Machine V Plan) (feed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V) : Prop :=
  ScreenIsOutput M.boot M.load M.step M.screen M.scan feed resize mediate

/-- **The program hears exactly its input, its focus reports and its answers** (`HearsExactly`),
of a session machine `M`: its connections, its screen, the terminal its snapshot holds, and its
scanner. -/
@[expose, reducible]
def HearsExactly.of {V Plan : Type} (M : Machine V Plan) (modes : V → Terminal.Vt.Modes)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V) : Prop :=
  HearsExactly M.boot M.load M.step M.client? M.peers M.screen M.scan modes mediate

/-- **A connection's `info` tells how much of its input the daemon dropped, and carries the
session's record** (`CountsDrops`), of a session machine `M`: its records of connections, its
record, which its `info` answer lists, and the text its `info` answers carry. -/
@[expose, reducible]
def CountsDrops.of {V Plan : Type} (M : Machine V Plan) : Prop :=
  CountsDrops M.boot M.load M.step M.client? M.record M.infoText

/-- **Clients see the screen** (`ClientsSeeScreen`), of a session machine `M`: its connections, its
screen, the terminal its snapshot holds, and its scanner. -/
@[expose, reducible]
def ClientsSeeScreen.of {V Plan : Type} (M : Machine V Plan) (cols rows : V → Nat)
    (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan) (start : V → Plan)
    (screenText historyText : V → List UInt8) : Prop :=
  ClientsSeeScreen M.boot M.load M.step M.client? M.peers M.screen M.scan cols rows resize mediate
    finish start screenText historyText

/-- **Every format linger writes reads back to what it wrote, and names its version, and every
format an older linger wrote reads as it meant then** (`FormatsRoundTrip`, `FormatsFrozen`), of a
session machine `M`: its record, which its `info` answer lists, how it saves a state's handoff,
and what it shows of the state a handoff loads (`Machine.loaded`). -/
@[expose, reducible]
def FormatsRoundTrip.of {V Plan : Type} (codec : Wire.Codec) (M : Machine V Plan)
    (store : Checkpoint.Store V) (init : Nat → Nat → V) (vtFeed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V) (quiesce fit : V → V) (decodable : V → Prop)
    (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  FormatsRoundTrip codec M.boot M.load M.step M.record M.save store init vtFeed resize quiesce fit
      decodable afterSave ∧
    FormatsFrozen codec (M.loaded store) store

/-- **What a connection may do** (`WritersOnly`), of a session machine `M` whose terminal has `cols`
columns and `rows` rows: the record an identifier finds among its connections, its connections, its
screen and the screen's size. -/
@[expose, reducible]
def WritersOnly.of {V Plan : Type} [DecidableEq Plan] (M : Machine V Plan) (cols rows : V → Nat) :
    Prop :=
  WritersOnly M.boot M.load M.step M.client? M.peers M.screen fun s =>
    (cols (M.screen s), rows (M.screen s))

/-- **Typed input is never recorded** (`InputUnrecorded`), of a session machine `M`: how it boots,
loads a handoff and steps. -/
@[expose, reducible]
def InputUnrecorded.of {V Plan : Type} (M : Machine V Plan) : Prop :=
  InputUnrecorded M.boot M.load M.step

/-- **The ending protocol** (`EndingProtocol`), of a session machine `M`: its connections and its
screen. -/
@[expose, reducible]
def EndingProtocol.of {V Plan : Type} (M : Machine V Plan) : Prop :=
  EndingProtocol M.boot M.load M.step M.peers M.screen

/-- **The stop's discipline** (`StopsExactly`), of a session machine `M` and the process `P` that
runs its program: the record an identifier finds among its connections, its screen and the signals
its ending sends. -/
@[expose, reducible]
def StopsExactly.of {V Plan : Type} (M : Machine V Plan) (P : Process) (o : Origin V)
    (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg) (gone : UInt32 → Nat → Nat → Bool)
    (member reaches : Nat → Nat → Bool) : Prop :=
  StopsExactly M.boot M.load M.step M.client? M.screen P.ending o pre ev id m gone member reaches

end Linger.Session
