module

public import Input.CoreSpec
public import Linger.Os.CoreSpec
public import Os.CoreSpec
public import Terminal.CoreSpec

public section

/-! # The values a session exchanges

How a session's program ended and what a command answers for each way a session ends, what its
daemon last saw of its program, what it hears of its shell's commands, what a connection may do
and what linger keeps of its sessions; a start's answer, as its request moves on; how a session's
processes end; the wire: its protocol level, its messages and their frames; and the bytes of a
name's end record. `Linger.Session.CoreSpec`, which imports this module, states the session's
headlines over them. Bodies are exposed: each definition here is its own specification. -/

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

/-- Whether a program that ended this way leaves its session to resume: a signal ended it, as the
system's stop at shutdown, the OOM killer, a crash or Ctrl-C at its terminal ends it, or linger did
not see how it ended, as of a program it took over; an exit status is the program's own word, and
its session ended. linger's kill ends its session however its program ends (`Event.ends`). -/
@[expose]
def Outcome.interrupts : Outcome → Bool
  | .exited _ => false
  | .signaled _ | .unknown => true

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
  /-- The program of the session that last held the name ended this way: with a checkpoint
  beside it, the session's result, which an attach shows, or, when a signal ended it or linger did
  not see how (`Outcome.interrupts`), a session that an attach and `resume` run again; a kill leaves
  no checkpoint. -/
  | ended (outcome : Outcome)
  /-- The daemon of the session that last held the name was stopped by this signal, as the system
  stops it at logout or shutdown, and saved the session first, as it stood when the signal came:
  its program did not end by itself, and `resume` runs it again from that screen. -/
  | saved (signal : UInt8)
  /-- A kill discarded what the name kept, a saved session, how a program ended or the saved tmux
  pane of this name, which linger only read: nothing of it is left for a command to show or run. -/
  | dismissed
  deriving Repr, DecidableEq

/-- How a session ended, as linger tells whoever asks: its program ended, or its daemon was
stopped by a signal first and saved it. A saved session's program has no outcome to report: its
daemon ended it, and `resume` runs it again. -/
inductive Ending where
  /-- The program ended this way, by itself, by a signal or once a kill stopped it; `unknown` when
  linger did not see how. One a signal ended, or whose end linger did not see, leaves its session to
  resume, unless a kill stopped it (`Event.ends`). -/
  | program (outcome : Outcome)
  /-- The daemon was stopped by this signal, and saved the session. -/
  | saved (signal : UInt8)
  /-- Nothing is kept of the name: a kill discarded it, a saved session, how a program ended or
  the saved tmux pane of this name, which linger never ran. -/
  | dismissed
  deriving Repr, DecidableEq

/-- The end record a session that ended this way leaves its name. -/
@[expose]
def Ending.record : Ending → Record
  | .program outcome => .ended outcome
  | .saved signal => .saved signal
  | .dismissed => .dismissed

/-- The fields a listing adds to the row of a saved session whose end record says `record`, given
those a program's outcome gives (`outcomeFields`) and those a session's ending gives
(`endingFields`): how its program ended, of a record that says it ended; the signal that stopped
its daemon, of one that says a signal saved the session; and none of no record, of bytes that are
no record, and of one that says its program had not ended or that a kill discarded what it kept. -/
@[expose]
def Record.listedFields (outcomeFields : Outcome → List (String × String))
    (endingFields : Ending → List (String × String)) : Option Record → List (String × String)
  | some (.ended outcome) => outcomeFields outcome
  | some (.saved signal) => endingFields (.saved signal)
  | _ => []

/-- The answer that tells how a session ended: its program's, as `Outcome.answer` gives it, or,
for a session a signal to its daemon saved, `saved` with that signal, whose status says which
signal, as a shell reports a job that signal stopped, and never a status of its program, which
did not end by itself and runs again on `resume`; and, of a name a kill discarded, that no
session has it, `notFound`, as for a name no session ever took: nothing of it is kept, so no
signal and no status of a program is told of it. -/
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
  /-- A session that ended holds the name, its daemon only until its last writes are over, which
  would otherwise land on a new session's files: refuse, and say so, never that it runs. -/
  | ending
  deriving Repr, DecidableEq

/-- What `resume` does with the name it is given. -/
inductive Resumption where
  /-- A live session holds the name: its program already runs, and nothing changes. -/
  | running
  /-- A saved session holds the name, an ended one included: its program runs again, in its
  saved directory and on its last screen. -/
  | resume
  /-- No session holds the name, and none starts. -/
  | missing
  /-- A session that ended holds the name, its daemon only until its last writes are over, which
  would otherwise land on the resumed session's files: none starts, and the command says so. -/
  | ending
  deriving Repr, DecidableEq

/-- What a command that would begin a daemon for a name, or the daemon it begins, heard of the
daemon that answers for the name. -/
inductive Heard where
  /-- No daemon answers for the name. -/
  | nobody
  /-- A daemon answers for the name and says that its session ended: it holds the name only until
  its last writes are over (`Disk.Fence.release`). -/
  | ended
  /-- A daemon answers for the name's live session. -/
  | live
  deriving Repr, DecidableEq

/-- What one ask of the daemon of a name for its `info` came to. -/
inductive Look where
  /-- No daemon took the connection: none listens on the name's socket, nothing is there, or what is
  there takes no connection. -/
  | absent
  /-- A process listens on the name's socket, but its queue of connections was full, as a stopped
  daemon's fills, so it took none. -/
  | busy
  /-- The connection was lost before an answer completed. -/
  | lost
  /-- No answer completed within the ask's wait. -/
  | silent
  /-- The daemon told how its session ended before its answer completed. -/
  | ending
  /-- The daemon answered, with these fields. -/
  | answered (fields : List (String × String))
  /-- The daemon refused the ask, or answered with what is no answer. -/
  | refused
  deriving Repr, DecidableEq

/-- What one ask of a daemon's `info` tells of the daemon that answers for the name, `none` when it
tells nothing: that none answers, when no daemon took the connection (`absent`); that its session
ended, when the daemon told how, or answered with the fields of an ending, a program's `exit` or a
saved session's `saved`; that its session is live, when it answered otherwise or refused; and
nothing of a connection lost, or silent through the wait, since a daemon whose session ended stops
answering before it lets the name go, nor of a socket whose queue of connections was full (`busy`),
whose listener lives, so that the claim of the name's locks decides. -/
@[expose]
def heardOf : Look → Option Heard
  | .absent => some .nobody
  | .busy => none
  | .lost => none
  | .silent => none
  | .ending => some .ended
  | .answered fields =>
    some (if (fields.lookup "exit").isSome || (fields.lookup "saved").isSome then .ended else .live)
  | .refused => some .live

/-- What a look at a name's socket comes to when the connect fails, of how it failed
(`Os.Connect.Failure`): `busy` for a socket whose queue of connections was full, whose listener
lives, and `absent` for one no process listens on, a path where nothing is and any other failure,
which no daemon accepted. -/
@[expose]
def unreachedOf : Os.Connect.Failure → Look
  | .busy => .busy
  | .refused => .absent
  | .missing => .absent
  | .failed => .absent

/-- What a command that asks a daemon does after one connect to the daemon's socket failed. A
command sends a daemon nothing before the daemon's queue has taken one of its connections. -/
inductive Dial where
  /-- Connect again: a process listens on the socket, and its queue of connections was full. -/
  | again
  /-- Give up on the daemon: its queue of connections stayed full for as long as a command
  connects again, as the queue of a daemon that takes no connection stays, stopped, stuck or
  holding as many clients as it takes, so that the command sent it nothing and answers that it did
  not answer in time. -/
  | late
  /-- Go on as with a name no daemon answers for: no process listens on the socket, nothing is
  there, or what is there takes no connection. -/
  | absent
  deriving Repr, DecidableEq

/-- **What a command does after a connect to its daemon's socket failed** as `failure` at `now`,
having first tried at `since`, both on the monotonic clock, of how long it connects again,
`waitMs`: again while a full queue has not been full for `waitMs` since the first try, and then it
gives up on the daemon; any other failure is a socket no daemon listens on, as a look reads it
(`unreachedOf`). XNU refuses a connection to a full queue as it refuses one to a socket nothing
listens on (`Os.Connect.Failure.refused`), so that there a full queue reads as no daemon, and a
command finds the name held by its daemon. -/
@[expose]
def dialOf (waitMs since now : Nat) : Os.Connect.Failure → Dial
  | .busy => if since + waitMs ≤ now then .late else .again
  | .refused => .absent
  | .missing => .absent
  | .failed => .absent

/-! ### A request's answer

A command that asks a daemon for a program, as `start` and `resume` do, waits a bounded time for the
daemon's report. When that wait runs out, the two race for the request's ticket: the daemon takes it
at its commit point, once the session's first writes are over and before the session is visible, and
the command takes it when it stops waiting; and a command that goes while it waits, as one a person
stops does, takes it as it goes, so that nothing starts for nobody. Whoever takes it decides whether
the program runs, so the command's answer cannot contradict what happens, however long the disk
takes. A daemon that took it runs the program whether or not a save on disk holds the session yet: a
start waits for no save, the session's first save follows it, and a session that a crash ends before
that save is one no resume finds, as its record tells until a save lands. A command whose daemon
took the ticket waits a bounded time more for it to say; past that, the command says that it cannot
tell whether the program runs, which that daemon alone decides, rather than an answer the daemon
could make false. -/

/-- Who took a request's ticket. -/
inductive Taker where
  /-- The daemon, at its commit point: it runs the program, or reports why it could not. -/
  | daemon
  /-- The command, when its wait ran out or as it went: the daemon runs nothing. -/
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
  /-- Whether a save on disk held the session when the daemon decided: the checkpoint a resume
  loads, and none for a new session, whose first save follows its start. -/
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
  the ticket and decides to, when it decides to begin it, from whether a save on disk holds the
  session (`saved`), and when the program could start (`ok`). -/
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
  /-- The command goes before its wait ends, as one a person stops or a signal kills does, and
  answers nothing: it takes the ticket as it goes. -/
  |
  commandGoes (r : Request) (free : r.taker = none) (unanswered : r.answer = none) :
    Step proceeds begins answer r { r with taker := some .command }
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
reads as a message it does not know, and a connection that never typed never hears; level 6 also
carries a client's key events (`Msg.keys`, tag 23), which the daemon encodes under its terminal's
modes as it writes them, and which an older daemon reads as a message it does not know; level 7
never cuts a client that falls behind: it drops the output it would owe past its cap, repaints the
session's terminal as it then stands, and tells the client first how many rows entered the
history meanwhile and how many of them the repaint holds (`Msg.missed`, tag 24), and it refuses a
capture from an attached connection, whose output frames are then the session's alone; level 8
also tells a client, right before each repaint, the size of the terminal it shows (`Msg.sized`,
tag 25), and restarts each client with no size of its own as that size changes, so that such a
client, as a watch is, follows the session's terminal at its size; level 9 also tells each attached
client whether the session's last save failed and whether the one that runs is late, as it attaches
and as either changes (`Msg.saving`, tag 26), so that its title tells them, which an older client
reads as a message it does not know. A daemon that reports no level predates the
field and drops an unknown message silently. An attach refuses a daemon of any earlier level, as
one that reports none. -/
@[expose]
def protocol : Nat := 9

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

/-- The most bytes of a paste's text a daemon holds of a connection's pieces of it before it writes
the paste, 1 MiB, as many as the longest line `serve` reads. -/
@[expose]
def pasteCap : Nat := 1048576

/-- What a `keys` message carries of a client's events: an event, or a piece of the text of a paste
longer than a frame carries, which the daemon holds until the paste's last piece. -/
inductive Key where
  /-- An event. -/
  | event (e : Input.Event)
  /-- A piece of a paste's text, before the rest of it. -/
  | piece (text : String)
  deriving Repr, DecidableEq, Inhabited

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
  /-- client → daemon: key events for the pty, which the daemon encodes under the modes its terminal
  holds (`Input.Event.bytes`) and writes in one write, and pieces of a paste's text, which it holds
  until the paste's end and writes with it as one paste. -/
  | keys (keys : List Key)
  /-- daemon → client: the repaint that follows shows the session's terminal as it stands, in place
  of the output the daemon dropped since the terminal the connection was shown, which it fell behind
  on or which followed a change of the terminal's size: since that terminal, `entered` rows entered
  its history, and the repaint's history holds the newest `kept` of them. -/
  | missed (entered kept : Nat)
  /-- daemon → client: the next repaint shows the session's terminal `cols` wide and `rows` high,
  unless another size comes before that repaint: sent right before each repaint, an attach's and a
  restart's, so that a client with no size of its own lays each repaint out at the size it shows. A
  restart that takes the place of an attach's repaint the client was not yet written follows that
  attach's size with its own. -/
  | sized (cols rows : UInt32)
  /-- daemon → client: whether the session's last save failed and whether the one that runs is
  late, as its record tells them (`Saves.flags`): sent to a client as it attaches, after its
  repaint, and to each attached client as either changes, so that an attached client holds what
  its session tells of its saves from its attach on. -/
  | saving (failed late : Bool)
  /-- any tag this version does not know: skipped, never fatal. -/
  | unknown (tag : UInt8) (payload : List UInt8)
  deriving Repr, DecidableEq, Inhabited

/-- The bytes of a frame's payload a key event may take: 16, and a paste's text in UTF-8, and a
mouse event's column and row, and its position in pixels when it has one, in decimal digits. -/
@[expose]
def weight : Input.Event → Nat
  | .key _ _ => 16
  | .paste text => 16 + text.utf8ByteSize
  | .mouse e =>
    16 + (Nat.toDigits 10 e.column).length + (Nat.toDigits 10 e.row).length +
      e.pixels.elim 0 fun p => (Nat.toDigits 10 p.1).length + (Nat.toDigits 10 p.2).length

/-- Whether a key is a piece of a paste's text. -/
@[expose]
def Key.isPiece : Key → Bool
  | .piece _ => true
  | .event _ => false

/-- The bytes of a frame's payload a key of a `keys` message may take: its event's (`weight`), or
16 and a piece's text in UTF-8. -/
@[expose]
def Key.weight : Key → Nat
  | .event e => Wire.weight e
  | .piece text => 16 + text.utf8ByteSize

/-- The events keys mean, after the text `held` of a paste's pieces before them: a piece adds its
text to the text held, a paste comes with the text held before its own, and any other event comes
after the text held, as a paste of its own when any was held; text held at their end means nothing
until its paste ends. -/
@[expose]
def Key.joinFrom : String → List Key → List Input.Event
  | _, [] => []
  | held, .piece text :: rest => Key.joinFrom (held ++ text) rest
  | held, .event (.paste text) :: rest => .paste (held ++ text) :: Key.joinFrom "" rest
  | held, .event e :: rest =>
    (if held.isEmpty then [] else [Input.Event.paste held]) ++ e :: Key.joinFrom "" rest

/-- A message the encoder may send: its bytes fit one frame's payload, the keys of a `keys` message
weigh at most a payload (`Key.weight`), the counts of a `missed` message take at most a payload in
decimal digits, and an `unknown` message carries a tag this version leaves unassigned, 3, the
attach of levels 1 and 2, 11 to 13, the label requests of versions before the session record had
fields of its own, 21, the description request of versions before a session's name said what it
is, or one above 26, so that it cannot read back as a known one. -/
@[expose]
def Msg.Fits : Msg → Prop
  | .input bytes | .output bytes | .infoReply bytes | .err bytes | .upgrade bytes =>
    bytes.length ≤ maxPayload
  | .keys ks => (ks.map Key.weight).sum ≤ maxPayload
  | .missed entered kept =>
    (Nat.toDigits 10 entered).length + (Nat.toDigits 10 kept).length ≤ maxPayload
  | .unknown tag payload =>
    payload.length ≤ maxPayload ∧
      (tag = 3 ∨ (11 ≤ tag.toNat ∧ tag.toNat ≤ 13) ∨ tag.toNat = 21 ∨ 27 ≤ tag.toNat)
  | _ => True

/-- A request that looks at the session: an attach, which shows its screen, or a capture of
it. -/
@[expose]
def Msg.Looks : Msg → Prop
  | .attach _ _ _ | .screen => True
  | _ => False

/-- A key with the event it carries left out, and a piece of a paste with its text left out but
for its length in bytes. -/
@[expose]
def Key.blind : Key → Key
  | .event _ => .event (.paste "")
  | .piece text => .piece (String.ofList (List.replicate text.utf8ByteSize ' '))

/-- A message with the bytes an `input` carries and what the keys of a `keys` carry left out
(`Key.blind`). -/
@[expose]
def Msg.blind : Msg → Msg
  | .input _ => .input []
  | .keys ks => .keys (ks.map Key.blind)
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
the bytes a person types travel to a session's program (`inputFrames`), how the key events a
client sends do (`keyFrames`), which protocol levels an attach admits (`admits`), and how the
fields of a daemon's `info` answer read under this version's names (`named`). -/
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
  /-- The `keys` messages that carry key events to a session's program, in order. -/
  keyFrames : List Input.Event → List Msg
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

/-- **An end record an older linger wrote**, frozen: the format its header names, its bytes, the
record they decode as, and what a summary reads from them of what the session's daemon saw. -/
structure Reference where
  /-- The format its header names. -/
  format : Nat
  /-- Its bytes, as a linger of that format wrote them. -/
  bytes : List UInt8
  /-- The record they decode as (`decode`), `none` for bytes this version decodes as no record,
  which every reader reads as a file whose session's ending it did not see. -/
  record : Option Record
  /-- What a summary reads from them of what the session's daemon saw, which it would otherwise
  ask the daemon: `none` for a record that publishes nothing, so that the summary asks. -/
  seen : Option Seen

/-- **An end record of each format**, from the first to the newest this version writes, as a
daemon of a linger that writes it wrote it, or its encoder, compiled from its sources: the record
each decodes as, and what a summary reads from each of what the session's daemon saw. Of format 1,
the record of a program SIGHUP ended, as the daemon of linger build 161 wrote it at a kill, which
publishes nothing; of formats 2, 3 and 4, the records of running sessions, whose ending a reader
does not learn, as the daemons of linger builds 198, 241 and 439 wrote them: format 2's decodes as
no record and publishes nothing, so that a summary asks the daemon, as every reader since format 3
has; format 3's publishes that its daemon saw nothing; and format 4's an ask, the bell the session
rang, with the start its daemon gave it; and of format 3 again, the record of a running session
whose program declared progress under way, as the encoder of linger build 215, compiled from its
sources, wrote it of what its own machine saw: that build wrote 1 for a program working, as every
later build writes it for a command running, so it publishes a command running and no progress, as
a reader of every later build reads it. -/
@[expose]
def references : List Reference :=
  [{ format := 1, bytes := [0x4C, 0x4E, 0x47, 0x45, 1, 1, 1, 1],
     record := some (.ended (.signaled 1)), seen := none },
    { format := 2, bytes := [0x4C, 0x4E, 0x47, 0x45, 2, 0, 1], record := none, seen := none },
    { format := 3, bytes := [0x4C, 0x4E, 0x47, 0x45, 3, 0, 0],
      record :=
        some
          (.running (some { progress := none, running := false, unseen := false, asks := false })),
      seen := some { progress := none, running := false, unseen := false, asks := false } },
    { format := 4, bytes := [0x4C, 0x4E, 0x47, 0x45, 4, 0, 4, 144, 154, 189, 242],
      record :=
        some
          (.running
            (some
              { progress := none, running := false, unseen := false, asks := true,
                askedAt := some 2426060274 })),
      seen :=
        some
          { progress := none, running := false, unseen := false, asks := true,
            askedAt := some 2426060274 } },
    { format := 3, bytes := [0x4C, 0x4E, 0x47, 0x45, 3, 0, 1],
      record :=
        some
          (.running (some { progress := none, running := true, unseen := false, asks := false })),
      seen := some { progress := none, running := true, unseen := false, asks := false } }]

end Linger.Session.Record
