module

public import Linger.Os.CoreSpec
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
writes reads back as, the events a session handles when every effect succeeds, where the state a
daemon runs comes from and the states it reaches, what a session does as an event ends it, what a
connection may do after its messages and the sizes a message owes the pty, what changes the screen
and what reaches the program, the reachable states and histories of the daemon's byte queues, and a
model of how daemons and offline readers claim a session's resources, and the names that lead to
sessions' IDs; and the wrong transitions, decision, drivers, queues, renames, start, resolution and
sockets the kills put in place of the program's. Bodies are exposed: each definition here is its own
specification. What the headlines assume of the world, the effect executor's answers among it, is in
`Linger.Session.WorldSpec`. -/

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
notification (`⚑`), as `info` reports `progress`, `running`, `unseen` and `asks`. -/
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

/-- Whether a variable is linger's own: its name begins `LINGER_`. Linger reads its own from the
command that runs it, and a session's program sees none of them but the session's
`LINGER_SESSION`. -/
@[expose]
def lingers (key : String) : Bool := key.startsWith "LINGER_"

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
contradict what happens. -/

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
  deriving Repr, DecidableEq

/-- A request for a program, as the command and its daemon move it on. -/
structure Request where
  /-- Who took the ticket, once someone has. -/
  taker : Option Taker := none
  /-- Whether the daemon has decided: run the program, or not. -/
  settled : Bool := false
  /-- Whether the program runs. -/
  runs : Bool := false
  /-- What the command answered, once it has. -/
  answer : Option Answer := none
  deriving Repr, DecidableEq

/-- How a request moves on, given the daemon's decision whether to run the program from whether
it took the ticket (`proceeds`), and the command's answer from whether it took the ticket and
whether the program runs (`answer`). Taking the ticket is one atomic step for either side, as
unlinking one file name is: of two unlinks of a name, one succeeds. -/
inductive Step (proceeds : Bool → Bool) (answer : Bool → Bool → Answer) :
    Request → Request → Prop where
  /-- The daemon reaches its commit point first and takes the ticket. -/
  |
  daemonTakes (r : Request) (free : r.taker = none) :
    Step proceeds answer r { r with taker := some .daemon }
  /-- Once someone took the ticket, the daemon decides, once: it runs the program when it took
  the ticket, decides to, and the program could start (`ok`). -/
  |
  daemonDecides (r : Request) (taken : r.taker.isSome = true) (fresh : r.settled = false)
    (ok : Bool) :
    Step proceeds answer r
      { r with
        settled := true, runs := proceeds (r.taker == some .daemon) && ok }
  /-- The command's wait runs out first: it takes the ticket and answers. -/
  |
  commandTakes (r : Request) (free : r.taker = none) (unanswered : r.answer = none) :
    Step proceeds answer r
      { r with
        taker := some .command, answer := some (answer true r.runs) }
  /-- The daemon took the ticket: the command answers once the daemon has decided. -/
  |
  commandAnswers (r : Request) (lost : r.taker = some .daemon) (decided : r.settled = true)
    (unanswered : r.answer = none) :
    Step proceeds answer r { r with answer := some (answer false r.runs) }

/-- The states a request reaches from its start, by either side's steps in any order. -/
inductive Reachable (proceeds : Bool → Bool) (answer : Bool → Bool → Answer) : Request → Prop where
  /-- Nobody has taken the ticket. -/
  | init : Reachable proceeds answer {}
  /-- One step further. -/
  |
  step {r s : Request} :
    Reachable proceeds answer r → Step proceeds answer r s → Reachable proceeds answer s

end Linger.Session.Start

namespace Linger.Session.Stop

/-! ### How a session's processes end

A session's program leads its own terminal session and its own process group. When the session
ends, by a kill, by a signal to its daemon or by the program's own end, its daemon signals the
program's process group, and the rest of its terminal session, with each `Send` of the session's
ending in turn, then tells how the session ended and writes the end record. A process that left the
terminal session with `setsid` is out of reach. -/

/-- How long the processes of an ending session have, after the signal that asks them to end,
before SIGKILL ends what remains: a second. -/
@[expose]
def grace : Nat := 1000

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

/-- A wrong ending: SIGHUP and then SIGKILL to the program alone, as a stop that knows only its
pid sends them. The headline that an ending leaves no process of the program's group running is
shown to reject it. -/
@[expose]
def pidOnly : List Send := [⟨.program, 1, grace⟩, ⟨.program, 9, grace⟩]

/-- A wrong ending: `sends`, with SIGTERM where it sends SIGHUP, as a stop that asks as `kill` asks
by default would, where linger's asks as a terminal's hangup does. The headline that a session
stops exactly as asked is shown to reject it. -/
@[expose]
def termFirst (sends : List Send) : List Send :=
  sends.map fun send => if send.signal = 1 then { send with signal := 15 } else send

end Linger.Session.Stop

namespace Linger.Session.Wire

/-- The protocol level a daemon speaks, which `info` reports as `protocol`, so a client can
refuse a request an older daemon cannot serve before sending it. Level 1 refuses a message it
does not know; level 2 also says how a program ended (`Msg.ended`); level 3 attaches with the
mode the client asks for (`Msg.attach`, tag 18) and reads the attach of levels 1 and 2, tag 3,
which carried only a size, as a message it does not know, so across a mismatch either side
refuses the other's attach; level 4 also says when a signal stopped the daemon, which saved the
session (`Msg.saved`, tag 19), where an older client would hear only that its connection was
lost. A daemon that reports no level predates the field and drops an unknown message
silently. An attach refuses a daemon of any earlier level, as one that reports none. -/
@[expose]
def protocol : Nat := 4

/-- Largest payload a frame may carry. Reads from the OS are ≤ 64 KiB, so honest senders stay
far below; a frame claiming more is either corruption or an attack, and the decoder turns it
into a connection error rather than memory growth. -/
@[expose]
def maxPayload : Nat := 262144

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
  session over without ending it (`linger upgrade`). -/
  | upgrade (exe : List UInt8)
  /-- any tag this version does not know: skipped, never fatal. -/
  | unknown (tag : UInt8) (payload : List UInt8)
  deriving Repr, DecidableEq, Inhabited

/-- A message the encoder may send: its bytes fit one frame's payload, and an `unknown` message
carries a tag this version leaves unassigned, 3, the attach of levels 1 and 2, 11 to 13, the
label requests of versions before the session record had fields of its own, 21, the description
request of versions before a session's name said what it is, or one above, so that it cannot read
back as a known one. -/
@[expose]
def Msg.Fits : Msg → Prop
  | .input bytes | .output bytes | .infoReply bytes | .err bytes | .upgrade bytes =>
    bytes.length ≤ maxPayload
  | .unknown tag payload =>
    payload.length ≤ maxPayload ∧ (tag = 3 ∨ (11 ≤ tag.toNat ∧ tag.toNat ≤ 13) ∨ 21 ≤ tag.toNat)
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

namespace Codec

/-- A wrong codec: `W`, whose frames carry nothing, so that no message reads back. -/
@[expose]
def silent (W : Codec) : Codec := { W with encode := fun _ => [] }

/-- A wrong codec: `W`, which sends typed bytes as one `input` message however many there are,
whose frame the decoder refuses past its cap. -/
@[expose]
def uncut (W : Codec) : Codec := { W with inputFrames := fun bytes => [.input bytes] }

/-- A wrong codec: `W`, whose attach goes to a daemon of any protocol level. -/
@[expose]
def anyLevel (W : Codec) : Codec := { W with admits := fun _ => true }

/-- A wrong codec: `W`, which reads a daemon's `info` answer as it came, so that an older daemon's
`protocol` is never read as `wire`. -/
@[expose]
def asSent (W : Codec) : Codec := { W with named := fun fields => fields }

/-- A wrong codec: `W`, which drops an older daemon's `protocol` without reading it as `wire`. -/
@[expose]
def dropsProtocol (W : Codec) : Codec :=
  { W with named := fun fields => fields.filter (·.1 != "protocol") }

/-- A wrong codec: `W`, whose every decoder has failed, the one of a connection that brought
nothing included, so that both ends drop each connection before it brings a frame. -/
@[expose]
def broken (W : Codec) : Codec := { W with failed := fun _ => true }

end Codec

end Linger.Session.Wire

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

/-- A connection as the protocol shows it: its identifier, its terminal's size from its latest
attach or resize message, whether it attached, and so receives the session's output, the mode it
attached with, its place in the attach order, and whether it waits for the session's end, as
`linger wait` does. -/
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

/-- A wrong reading of a session: its program works, as a command running does, while it wrote
within the last three seconds, as the `idle` field its `fields` report says, the window rule
before programs declared their work. The headlines that a session works exactly while its program says so, and that its
status never changes as time passes, are shown to reject it. -/
@[expose]
def Seen.windowed {S : Type} (fields : S → List (String × String)) (seen : S → Seen) (s : S) :
    Seen :=
  { seen s with
    running :=
      (seen s).running || ((fields s).lookup "idle").any fun age => age.toNat?.any (· < 3) }

/-- A wrong reading of a session: an error its program declared is read as progress under way,
`⣷`. The headline that each declared state has its own status is shown to reject it. -/
@[expose]
def Seen.errorWorks {S : Type} (seen : S → Seen) (s : S) : Seen :=
  { seen s with
    progress := if (seen s).progress = some .error then some .normal else (seen s).progress }

/-- A wrong reading of a session: a pause its program declared is read as progress under way,
`⣷`. The headline that each declared state has its own status is shown to reject it. -/
@[expose]
def Seen.pauseWorks {S : Type} (seen : S → Seen) (s : S) : Seen :=
  { seen s with
    progress := if (seen s).progress = some .paused then some .normal else (seen s).progress }

/-- A wrong reading of a session: any output since the last look is unseen, as the `behind` count
its `fields` report says, a title or a line rewritten in place among it. The headline that a
session's unseen lines are those that entered its history is shown to reject it. -/
@[expose]
def Seen.anyOutput {S : Type} (fields : S → List (String × String)) (seen : S → Seen) (s : S) :
    Seen :=
  { seen s with unseen := ((fields s).lookup "behind").any fun count => count.toNat?.any (0 < ·) }

/-- A wrong reading of a session: its program never asks for attention, whatever bell it rang or
notification it posted. The headline that a session's fields come from their owners is shown to
reject it. -/
@[expose]
def Seen.neverAsks {S : Type} (seen : S → Seen) (s : S) : Seen := { seen s with asks := false }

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

/-- Whether an effect leaves the name a final screen. -/
@[expose]
def Effect.isFinalScreen {Plan : Type} : Effect Plan → Bool
  | .finalScreen => true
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

/-- Whether an effect closes a connection. -/
@[expose]
def Effect.closes {Plan : Type} : Effect Plan → Bool
  | .close _ => true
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

/-- Whether an effect refuses a request: it sends a connection an error. -/
@[expose]
def Effect.refuses {Plan : Type} : Effect Plan → Bool
  | .send _ (.err _) => true
  | _ => false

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

/-- **The ending protocol** (`ending_protocol`), of a machine, how it boots, how it loads a
handoff and its transition, observed through its connections `peers` and its terminal `terminal`:
at every state the machine reaches, an event that ends the session asks for exactly what
`Ending.effects` lists, given the output it flushes, and leaves the terminal as it was; any other
event asks for no end record, final screen or exit, and, before any ending, tells no connection how
the session ended. -/
@[expose, reducible]
def EndingProtocol {V S W T Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (peers : S → List Peer) (terminal : S → T) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (ev : Event),
    ((ev.ends true).isSome = true →
        (reach boot load step o pre).map (fun s => (step s ev).2) =
            (reach boot load step o pre).map
              (fun s => Ending.effects ev (peers s) ((step s ev).2.filter Effect.isOutput)) ∧
          (reach boot load step o (pre ++ [ev])).map terminal =
            (reach boot load step o pre).map terminal) ∧
      ((ev.ends true).isNone = true →
        (reach boot load step o pre).all (fun s => (step s ev).2.all (!·.final)) = true ∧
          ((∀ e ∈ pre, (e.ends true).isNone) →
            (reach boot load step o pre).all (fun s => (step s ev).2.all (!·.tells)) = true))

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
them. -/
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
        (reach boot load step o pre).map terminal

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
it was. The stop's first signal is SIGHUP, and the sequence leaves running no process of any list
`alive` of members of the program's group. `stops_exactly` takes what this rests on of the host as
hypotheses: that SIGKILL ends a process within the grace (`Signal.Ends gone`), and that a signal to
a group reaches each of its members (`Os.Signal.Group member reaches`). -/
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
        (ending.head?.map (·.signal)) = some 1 ∧
        ending.foldl (Stop.survivors (Stop.reach program reaches) gone) alive = []

/-- A wrong transition: `step`, whose state a client's message, an attach among them, then
rewrites (`rewrite`), as a daemon that took its latest client for the session's starter would.
The headline that a session's fields come from their owners, under which no event changes its own
fields, is shown to reject it. -/
@[expose]
def rewritten {S F : Type} (rewrite : S → S) (step : S → Event → S × List F) (s : S) :
    Event → S × List F
  | .msg id m => (rewrite (step s (.msg id m)).1, (step s (.msg id m)).2)
  | ev => step s ev

/-- ConEmu's report that removes the progress: `ESC ] 9 ; 4 ; 0 BEL`. -/
@[expose]
def clearProgress : List UInt8 := [0x1B, 0x5D, 0x39, 0x3B, 0x34, 0x3B, 0x30, 0x07]

/-- A wrong transition: `step`, which loses a declared state at the next output, as if the
program had removed it, though it sent no `0`. The headline that each declared state holds until
the program sends another is shown to reject it. -/
@[expose]
def forgetsProgress {S P : Type} (step : S → Event → S × List (Effect P)) (s : S) :
    Event → S × List (Effect P)
  | .ptyOut chunk => step s (.ptyOut (clearProgress ++ chunk))
  | ev => step s ev

/-- A wrong transition: `step` with each effect `drop` picks removed, its states unchanged. The
headline that clients see the screen is shown to reject it, without output frames and without
repaints. -/
@[expose]
def without {S E Plan : Type} (drop : Effect Plan → Bool) (step : S → E → S × List (Effect Plan))
    (s : S) (ev : E) : S × List (Effect Plan) := ((step s ev).1, (step s ev).2.filter (!drop ·))

/-- A wrong transition: `step`, which also leaves the name an end record saying that its program
ended in a way linger did not see, at every event, as a daemon that wrote its record whenever it
looked would. The headlines that a session's end record is written exactly when it ends, and says
how, and that the program hears exactly what it is owed are shown to reject it. -/
@[expose]
def recordsAlways {S E Plan : Type} (step : S → E → S × List (Effect Plan)) (s : S) (ev : E) :
    S × List (Effect Plan) := ((step s ev).1, .record (.ended .unknown) :: (step s ev).2)

/-- A wrong transition: `step`, which also tells connection 0 that the program exited with status
0, at every event, as a daemon that answered a wait before the end would. The headlines that a
client hears how a session ended exactly when its end record is written, that clients see the
screen and that the program hears exactly what it is owed are shown to reject it. -/
@[expose]
def tellsAlways {S E Plan : Type} (step : S → E → S × List (Effect Plan)) (s : S) (ev : E) :
    S × List (Effect Plan) := ((step s ev).1, (step s ev).2 ++ [.send 0 (.exited 0)])

/-- A wrong transition: `step`, which asks for its closes before every other effect, as a daemon
that hung up on its connections before it told them how the session ended would. The headline that
an ending tells each connection attached or waiting how it ended before it closes any is shown to
reject it. -/
@[expose]
def closesFirst {S E Plan : Type} (step : S → E → S × List (Effect Plan)) (s : S) (ev : E) :
    S × List (Effect Plan) :=
  ((step s ev).1, (step s ev).2.filter Effect.closes ++ (step s ev).2.filter (!Effect.closes ·))

/-- A wrong transition: `step`, which asks a reply's rendered frames after every other effect, as a
daemon that queued a reply's frames behind its other writes would: a request's `done` then goes
out ahead of the frames it ends. The headline about what linger bounds is shown to reject it. -/
@[expose]
def repliesLate {S E Plan : Type} (step : S → E → S × List (Effect Plan)) (s : S) (ev : E) :
    S × List (Effect Plan) :=
  ((step s ev).1, (step s ev).2.filter (!Effect.rendered ·) ++ (step s ev).2.filter Effect.rendered)

/-- A wrong transition: `step`, which at a message that asks the stop of the session's processes
asks the daemon's exit in its place, as a daemon that took a client's kill for its own end would:
it leaves the program running. The headline that only an ending or a writer's kill asks the stop,
which a kill heeds, is shown to reject it. -/
@[expose]
def killExits {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id m =>
    ((step s (.msg id m)).1, (step s (.msg id m)).2.map fun e => if e.stops then .exit else e)
  | ev => step s ev

/-- A wrong transition: `step`, which also stops the session's processes when a connection
closes, as a daemon that took a client's end for the session's would. The headline that only an
ending or a writer's kill asks the stop is shown to reject it. -/
@[expose]
def stopsOnClose {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .closed id => ((step s (.closed id)).1, .stopProgram :: (step s (.closed id)).2)
  | ev => step s ev

/-- A wrong transition: `step`, which also exits the daemon when a connection closes, so that a
client's death costs its whole session. The headline that a connection's close asks no more than a
save and the report that the program lost focus is shown to reject it. -/
@[expose]
def exitsOnClose {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .closed id => ((step s (.closed id)).1, (step s (.closed id)).2 ++ [.exit])
  | ev => step s ev

/-- A wrong transition: `step`, which also saves the checkpoint at each chunk of the program's
output, as a daemon that saved on every change would, where linger's saves at its cadence's tick.
The headline that only a tick, a leaving or an ending saves is shown to reject it. -/
@[expose]
def savesOnOutput {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .ptyOut chunk => ((step s (.ptyOut chunk)).1, (step s (.ptyOut chunk)).2 ++ [.checkpoint])
  | ev => step s ev

/-- A wrong transition: `step`, which also drops the checkpoint when a save of it fails, as a
daemon that took a failed save for a damaged checkpoint would, losing the last save that held. The
headline that only an ending drops the checkpoint is shown to reject it. -/
@[expose]
def dropsOnFailure {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .checkpointFailed =>
    ((step s .checkpointFailed).1, (step s .checkpointFailed).2 ++ [.dropCheckpoint])
  | ev => step s ev

/-- What a wrong daemon writes on the session's screen as the session ends: `[exited]`. -/
@[expose]
def endNotice : List UInt8 := [0x5B, 0x65, 0x78, 0x69, 0x74, 0x65, 0x64, 0x5D]

/-- What a wrong daemon writes on the session's screen as it heeds a writer's kill: `[killed]`. -/
@[expose]
def killNotice : List UInt8 := [0x5B, 0x6B, 0x69, 0x6C, 0x6C, 0x65, 0x64, 0x5D]

/-- What a wrong daemon writes on the session's screen as a connection leaves: `[detached]`. -/
@[expose]
def closeNotice : List UInt8 := [0x5B, 0x64, 0x65, 0x74, 0x61, 0x63, 0x68, 0x65, 0x64, 0x5D]

/-- A wrong transition: `step`, which, once it stepped an event that `marks` picks at the state it
found, writes `notice` on the session's screen as the program's output, where no connection hears
it, as a daemon that told whoever reads the screen what happened there would. The headlines that
an ending, a writer's kill, a connection's close and a message this version does not know leave
the screen as it was, and that a session's fields come from their owners, are shown to reject
it. -/
@[expose]
def notes {S F : Type} (marks : S → Event → Bool) (notice : List UInt8)
    (step : S → Event → S × List F) (s : S) (ev : Event) : S × List F :=
  bif marks s ev then ((step (step s ev).1 (.ptyOut notice)).1, (step s ev).2) else step s ev

/-- A wrong transition: `step`, which also reads a program's notifications from its output, as
if each chunk the program wrote to its terminal were a datagram to its notification socket. The
headline that a program's readiness and status are what it sent is shown to reject it. -/
@[expose]
def outputNotifies {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .ptyOut chunk =>
    ((step (step s (.ptyOut chunk)).1 (.notified chunk)).1,
      (step s (.ptyOut chunk)).2 ++ (step (step s (.ptyOut chunk)).1 (.notified chunk)).2)
  | ev => step s ev

/-- A wrong transition: `step`, after which the bytes an `input` message carries reach the
terminal as the program's output does, as a checkpoint that appended the last input would keep
them. The headlines that input is never recorded, that a connection that cannot write leaves the
screen as it was and that a session's fields come from their owners are shown to reject it. -/
@[expose]
def keepsInput {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .msg id (.input bytes) =>
    ((step (step s (.msg id (.input bytes))).1 (.ptyOut bytes)).1,
      (step s (.msg id (.input bytes))).2)
  | ev => step s ev

/-- A wrong transition: `step`, which also resizes the pty at each resize message, whoever sent
it, as a daemon that let a watcher size the session would. The headline that a connection that
cannot write asks only effects addressed to it is shown to reject it. -/
@[expose]
def watcherSizes {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id (.resize cols rows) =>
    ((step s (.msg id (.resize cols rows))).1,
      (step s (.msg id (.resize cols rows))).2 ++ [.resizePty cols rows])
  | ev => step s ev

/-- A wrong view of the connections: `peers`, which reads each connection whose terminal has no
size as a watcher's, as a daemon that took a connection's rights from its size would. The headline
that a connection's messages alone give it its rights is shown to reject it. -/
@[expose]
def watchesUnsized {S : Type} (peers : S → List Peer) (s : S) : List Peer :=
  (peers s).map fun c => { c with mode := if c.cols = 0 ∨ c.rows = 0 then .readOnly else c.mode }

/-- A wrong transition: `step`, which keeps its state as it was at each reading of the world, as a
daemon that never looked at its program's terminal would. The headline that a session's fields
come from their owners is shown to reject it. -/
@[expose]
def unobserved {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .observed _ => (s, [])
  | ev => step s ev

/-- A wrong transition: `step`, which keeps its state as it was at each notification its program
sends, as a daemon that never read its notification socket would. The headline that a session's
fields come from their owners is shown to reject it. -/
@[expose]
def unnotified {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .notified _ => (s, [])
  | ev => step s ev

/-- A wrong transition: `step`, which answers a capture of the screen as `step` does but keeps its
state as it was, so that the look clears nothing the program told. The headline that a session's
fields come from their owners is shown to reject it. -/
@[expose]
def peeks {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .msg id .screen => (s, (step s (.msg id .screen)).2)
  | ev => step s ev

/-- Whether an event is a capture of the screen. -/
@[expose]
def Event.captures : Event → Bool
  | .msg _ .screen => true
  | _ => false

/-- What a daemon that told a capture on the screen would write there: `[captured]` and a line
break. -/
@[expose]
def captureNotice : List UInt8 :=
  [0x5B, 0x63, 0x61, 0x70, 0x74, 0x75, 0x72, 0x65, 0x64, 0x5D, 0x0D, 0x0A]

/-- A notification no program sent: `STATUS=starting`. -/
@[expose]
def startingNote : List UInt8 :=
  [0x53, 0x54, 0x41, 0x54, 0x55, 0x53, 0x3D, 0x73, 0x74, 0x61, 0x72, 0x74, 0x69, 0x6E, 0x67]

/-- A wrong transition: `step`, which also stops the program when a connection sends bytes its
framer cannot read, as a daemon that took them for a kill would. The headline that a connection
that cannot write asks only effects addressed to it is shown to reject it. -/
@[expose]
def stopsOnMalformed {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .malformed id => ((step s (.malformed id)).1, (step s (.malformed id)).2 ++ [.stopProgram])
  | ev => step s ev

/-- A wrong transition: `step`, which asks the pty for the size a resize message gives but keeps
its state, its terminal's size among it, as it was. The headline that a message leaves the
terminal the size the size rule gives it is shown to reject it. -/
@[expose]
def resizesPtyOnly {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .msg id (.resize cols rows) => (s, (step s (.msg id (.resize cols rows))).2)
  | ev => step s ev

/-- A wrong transition: `step`, which also sends a connection back as output the bytes its `input`
message carries, as a daemon that echoed what a person typed would. The headline that input is
never recorded is shown to reject it. -/
@[expose]
def echoesInput {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id (.input bytes) =>
    ((step s (.msg id (.input bytes))).1,
      (step s (.msg id (.input bytes))).2 ++ [.send id (.output bytes)])
  | ev => step s ev

/-- What a daemon that told a message it does not know on the screen would write there:
`[unknown]`. -/
@[expose]
def unknownNotice : List UInt8 := [0x5B, 0x75, 0x6E, 0x6B, 0x6E, 0x6F, 0x77, 0x6E, 0x5D]

/-- Whether an event is a message this version does not know (`Unknown.is`). -/
@[expose]
def Event.isUnknown : Event → Bool
  | .msg _ m => Unknown.is m
  | _ => false

/-! ## What reaches the screen and the program -/

/-- The bytes an effect writes the program's terminal, if it writes it. -/
@[expose]
def Effect.pty? {Plan : Type} : Effect Plan → Option (List UInt8)
  | .writePty bytes => some bytes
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

/-- A wrong transition: `step`, which on each chunk of output asks the effects `step` asks and
keeps the state as it was, as a daemon that sent the output to its clients and never fed its
screen would. The headline that the screen is the program's output is shown to reject it. -/
@[expose]
def mutesScreen {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .ptyOut chunk => (s, (step s (.ptyOut chunk)).2)
  | ev => step s ev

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

/-- A wrong transition: `step`, which writes the program the bytes of every input message,
whoever sent it, as a daemon that skipped authority would. The headline that the program hears
exactly its input, its focus reports and its answers is shown to reject it. -/
@[expose]
def forwardsRaw {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id (.input bytes) => ((step s (.msg id (.input bytes))).1, [.writePty bytes])
  | ev => step s ev

/-- A wrong transition: `step`, which drops what it writes the program at each chunk of output,
as a daemon that never answered its program's queries would. The headline that the program hears
exactly its input, its focus reports and its answers is shown to reject it. -/
@[expose]
def unanswering {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .ptyOut chunk => ((step s (.ptyOut chunk)).1, (step s (.ptyOut chunk)).2.filter (·.pty?.isNone))
  | ev => step s ev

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

/-- **Bytes sent to the attached connections** among the records `roster`, as the effects `effs`:
the same output frames to each attached connection, in roster order, whose payloads give the
bytes, in order, each nonempty and at most 64 KiB. -/
@[expose]
def Output.Sent {Plan : Type} (roster : List Peer) (bytes : List UInt8)
    (effs : List (Effect Plan)) : Prop :=
  ∃ frames : List (List UInt8),
    effs =
        (roster.filter (·.attached)).flatMap
          (fun c => frames.map fun frame => Effect.send c.id (.output frame)) ∧
      frames.flatten = bytes ∧ ∀ frame ∈ frames, frame ≠ [] ∧ frame.length ≤ 65536

/-- **Clients see the screen** (`clients_see_screen`), of a machine, how it boots, how it loads a
handoff and its transition, whose records `client?` finds and whose connections are `roster`,
whose screen and scanner `screen` and `scanner` observe, with a terminal of `cols` columns and
`rows` rows that `resize` resizes, the mediation `mediate`, which `finish` ends, and the repaint
`start` of a screen: at every state the machine reaches, each event
asks the pty's resizes and the repaints `Repaint.owed` gives, in order, so that an attach is
answered by a repaint of the screen as its size leaves it, to its connection alone; an attach of
a connection not yet attached (`Repaint.first`) asks nothing before its repaint but the pty's
resize and the focus-in report, in that order (`Repaint.leads`); a chunk of output asks nothing
but writes to the program's terminal and output frames; at every event but a connection's message
or bytes its framer cannot read, the output frames are the bytes the event releases
(`Output.released`), the same frames to each attached connection, in roster order, in frames that
fit (`Output.Sent`); and the output frames of a message, and of bytes a framer cannot read, go to
its connection alone. -/
@[expose, reducible]
def ClientsSeeScreen {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (roster : S → List Peer) (screen : S → V)
    (scanner : S → Terminal.Mediation.Scan) (cols rows : V → Nat) (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan) (start : V → Plan) :
    Prop :=
  ∀ (o : Origin V) (pre : List Event) (s : S),
    reach boot load step o pre = some s →
      ∀ (ev : Event) (id : Nat) (m : Wire.Msg) (chunk : List UInt8),
        (step s ev).2.filter (fun e => e.resizes || e.replays) =
            Repaint.owed resize start (client? s) (roster s) (cols (screen s), rows (screen s))
              (screen s) ev ∧
          (Repaint.first (client? s id) m = true → Repaint.leads (step s (.msg id m)).2 = true) ∧
          (step s (.ptyOut chunk)).2.all (fun e => e.pty?.isSome || e.isOutput) = true ∧
          (∀ bytes,
            Output.released mediate finish (screen s, scanner s) ev = some bytes →
              Output.Sent (roster s) bytes ((step s ev).2.filter Effect.isOutput)) ∧
          ((step s (.msg id m)).2.filter Effect.isOutput).all (Effect.only id) = true ∧
          ((step s (.malformed id)).2.filter Effect.isOutput).all (Effect.only id) = true

/-- A wrong transition: `step`, which asks its writes to the program's terminal before every other
effect, as a daemon that wrote to the program first would: an attach then tells the program it has
focus before the pty takes the attaching terminal's size, so that the program redraws at the size
it had. The headline that clients see the screen is shown to reject it. -/
@[expose]
def writesFirst {S E Plan : Type} (step : S → E → S × List (Effect Plan)) (s : S) (ev : E) :
    S × List (Effect Plan) :=
  ((step s ev).1, (step s ev).2.filter (·.pty?.isSome) ++ (step s ev).2.filter (·.pty?.isNone))

/-- A wrong transition: `step`, which at a connection's message sends each `output` frame it asks
to every connection attached among `peers`, as a daemon that sent a capture's reply the way the
program's output goes would: the attached clients see the capture, and the connection that asked
for it sees none of it. The headline that clients see the screen is shown to reject it. -/
@[expose]
def broadcastsReplies {S Plan : Type} (peers : S → List Peer)
    (step : S → Event → S × List (Effect Plan)) (s : S) : Event → S × List (Effect Plan)
  | .msg id m =>
    ((step s (.msg id m)).1,
      (step s (.msg id m)).2.flatMap fun e =>
        match e with
        | .send _ (.output bytes) =>
          ((peers s).filter (·.attached)).map fun c => .send c.id (.output bytes)
        | e => [e])
  | ev => step s ev

/-- A wrong transition: `step`, which at bytes a connection's framer cannot read also tells each
connection attached among `peers`, in its output, that it dropped a connection, as a daemon that
reported its own errors on the session's screen would. The headline that clients see the screen is
shown to reject it. -/
@[expose]
def noticesDrops {S Plan : Type} (peers : S → List Peer) (step : S → Event → S × List (Effect Plan))
    (s : S) : Event → S × List (Effect Plan)
  | .malformed id =>
    ((step s (.malformed id)).1,
      (step s (.malformed id)).2 ++
        ((peers s).filter (·.attached)).map fun c =>
          .send c.id (.output "linger: dropped a connection\r\n".toUTF8.toList))
  | ev => step s ev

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

/-- What a daemon's off-loop writes become once it asks for `w`: its decision `ask` says whether
`w` waits or which write starts now, and `start` runs a write on a thread of its own. -/
@[expose]
def Offloop.run {R W : Type} (ask : Offloop R W → W → Offloop R W × Option W) (start : W → R)
    (o : Offloop R W) (w : W) : Offloop R W :=
  match ask o w with
  | (o, none) => o
  | (o, some w) => { o with running := some (start w) }

/-- A wrong decision: it starts every write it is asked for at once, so that no write waits and
none is coalesced. The headline about off-loop writes is shown to reject it. -/
@[expose]
def Offloop.eager {R W : Type} (o : Offloop R W) (w : W) : Offloop R W × Option W := (o, some w)

/-- A wrong decision: while a write runs, it drops the write it is asked for, where it should keep
it to start when the running one ends, so that the latest state need never reach the disk. The
headline about off-loop writes is shown to reject it. -/
@[expose]
def Offloop.skipsBusy {R W : Type} (o : Offloop R W) (w : W) : Offloop R W × Option W :=
  if o.running.isSome then (o, none) else (o, some w)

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

/-- What a program sees of its start: its words, the directory it runs in, each environment
variable's value, `none` for a variable that is unset, and the signals and descriptors it starts
with. -/
structure Spawn.Started where
  /-- Its words, its program's name first. -/
  argv : List String
  /-- The directory it runs in. -/
  dir : String
  /-- Each environment variable's value. -/
  env : String → Option String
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

/-! ### What a start asks for -/

/-- The variables a session's program reads unlike the command that asked for the session, by
name, for a linger of version `version`, a session of ID `id` whose daemon reads its program's
notifications at the socket `notify`, and a command whose environment's variables `names` names:
the session's ID, the terminal linger is, an xterm of 256 colours that keeps and repaints 24-bit
colour too, with linger's name and version, and the socket, each `some` of its value; each of
linger's own variables of the command, `some none`, unset; and `none`, which leaves the program
reading it as the command had it, for every other. -/
@[expose]
def envOf (version id notify : String) (names : List String) (key : String) :
    Option (Option String) :=
  if key = "LINGER_SESSION" then some (some id)
  else
    if key = "TERM" then some (some "xterm-256color")
    else
      if key = "COLORTERM" then some (some "truecolor")
      else
        if key = "TERM_PROGRAM" then some (some "linger")
        else
          if key = "TERM_PROGRAM_VERSION" then some (some version)
          else
            if key = "NOTIFY_SOCKET" then some (some notify)
            else if lingers key && names.contains key then some none else none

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
reports whether saving failed; stopping the program reports how it ended. Other effects cannot
enqueue feedback. -/
abbrev Reply {Plan : Type} : Effect Plan → Type
  | .send .. | .replay .. | .close .. | .checkpoint => Bool
  | .stopProgram => Outcome
  | _ => Unit

/-- The reply of an effect that succeeded, when a stopped program ended as `ending` says: its
target stayed connected, its checkpoint was saved, or its program ended that way. -/
@[expose]
def success {Plan : Type} (ending : Outcome) : (eff : Effect Plan) → Reply eff
  | .send .. | .replay .. | .close .. | .checkpoint => false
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
went away feeds back its close, a save that failed the failure, and the stop how the program
ended. -/
@[expose]
def feedback {Plan : Type} : (eff : Effect Plan) → Reply eff → List Event
  | .send id _, gone => if gone then [.closed id] else []
  | .replay id _, gone => if gone then [.closed id] else []
  | .close id, gone => if gone then [.closed id] else []
  | .checkpoint, failed => if failed then [.checkpointFailed] else []
  | .stopProgram, outcome => [.stopped outcome]
  | .writePty _, _ | .resizePty .., _ | .dropCheckpoint, _ | .finalScreen, _ | .record _, _ | .exit,
    _ | .upgrade .., _ => []

/-- How deep an event is in the chain of feedback: an event from outside, which may stop the
program; the program's end once the daemon stopped it; a connection's close; a failed save. -/
@[expose]
def eventDepth : Event → Nat
  | .checkpointFailed => 0
  | .closed _ => 1
  | .stopped _ => 2
  | _ => 3

/-- A strict upper bound on the depth of the events an effect's reply feeds back. -/
@[expose]
def effectDepth {Plan : Type} : Effect Plan → Nat
  | .stopProgram => 3
  | .send .. | .replay .. | .close .. => 2
  | .checkpoint => 1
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

/-- What a reply says to a driver that never hears that a connection went away or that a save
failed: every transport effect delivered and every checkpoint saved; a stop's reply, how the
program ended, as it came. -/
@[expose]
def unheard {Plan : Type} : (eff : Effect Plan) → Reply eff → Reply eff
  | .send .., _ | .replay .., _ | .close .., _ | .checkpoint, _ => false
  | .stopProgram, outcome => outcome
  | .writePty .., same | .resizePty .., same | .dropCheckpoint, same | .finalScreen, same |
    .record _, same | .exit, same | .upgrade .., same => same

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

/-- A wrong driver: `D`, which never hears that a connection went away or that a save failed
(`unheard`), as a daemon that ignored a failed write would: it keeps the record of a connection
that hung up and never tries the save again. The headline that the driver performs the model is
shown to reject it. -/
@[expose]
def deaf (D : Driver) : Driver where
  run := fun step => fun execute r events =>
    D.run step
      (fun st world eff =>
        (fun answer => (answer.1, unheard eff answer.2)) <$> execute st world eff)
      r events

/-- A wrong driver: `D`, handed each event as a batch of its own, which forgets between them that
the daemon is exiting, as a daemon that read on after its session ended would. The headline that
the driver performs the model is shown to reject it. -/
@[expose]
def restless (D : Driver) : Driver where
  run := fun step => fun execute r events =>
    events.foldlM (fun r ev => D.run step execute { r with exiting := false } [ev]) r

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
written (`save`) and read (`load`), and how a name's end record is written (`writeRecord`) and the
file at its path read (`readRecord`). -/
structure Store (V : Type) where
  /-- The bytes a checkpoint is saved as. -/
  save : Ckpt V → ByteArray
  /-- The checkpoint these bytes hold, or `none` for bytes that hold none. -/
  load : ByteArray → Option (Ckpt V)
  /-- The bytes a name's end record is written as. -/
  writeRecord : Record → List UInt8
  /-- What a reader holding the name learns from the file at its end record's path: with no file,
  `none`. -/
  readRecord : Option (List UInt8) → Option Ending

namespace Store

/-- A wrong store: `S`, loading no checkpoint from any bytes, as a reader that refused every file
would. The headline that every format reads back is shown to reject it. -/
@[expose]
def refusing {V : Type} (S : Store V) : Store V := { S with load := fun _ => none }

/-- A wrong store: `S`, saving every checkpoint as it saves `c`, as a writer that kept one screen
would. The headline that every format reads back is shown to reject it. -/
@[expose]
def savesOnly {V : Type} (S : Store V) (c : Ckpt V) : Store V :=
  { S with save := fun _ => S.save c }

/-- A wrong store: `S`, whose loads drop a checkpoint's description, as a reader that forgot the
field would. The headline that every format reads back is shown to reject it. -/
@[expose]
def forgetsDescription {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b => (S.load b).map fun c => ⟨c.vt, c.cwd, c.fields.filter (·.1 != "description")⟩ }

/-- A wrong store: `S`, reading every checkpoint as of its newest format, whatever version its
bytes name, as a reader that never looked at the version would. The headline that every format
reads back is shown to reject it. -/
@[expose]
def versionBlind {V : Type} (S : Store V) : Store V :=
  { S with load := fun b => S.load (b.set! 4 5) }

/-- A wrong store: `S`, reading every record file as an ending linger did not see. The headline
that what linger says of an ending is what happened is shown to reject it. -/
@[expose]
def unknowing {V : Type} (S : Store V) : Store V :=
  { S with readRecord := fun _ => some (.program .unknown) }

/-- A wrong store: `S`, writing every end record as a running session's, as a session that never
said how it ended would. The headline that what linger says of an ending is what happened is
shown to reject it. -/
@[expose]
def alwaysRunning {V : Type} (S : Store V) : Store V :=
  { S with writeRecord := fun _ => S.writeRecord (.running none) }

end Store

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
  /-- The session's program, the daemon's child. -/
  childPid : Nat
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
pty, both ends of the signal pipe, the locks and every connection. -/
@[expose]
def World.fds (w : World) : List Nat :=
  [w.listenFd, w.ptyFd, w.signals.1, w.signals.2] ++ w.locks ++ w.conns.map (·.fd)

/-- What begins every handoff: `"LNGH"`, then its format's number, one byte. -/
@[expose]
def magic : List UInt8 := [0x4C, 0x4E, 0x47, 0x48]

/-- The format of the handoffs this version writes. -/
@[expose]
def version : Nat := 4

/-- The formats of the handoffs this version reads, the one it writes among them: a newer
version reads every older format it lists here, and a daemon hands its session only to a
binary that lists the format it writes. -/
@[expose]
def formats : List Nat := [1, 2, 3, 4]

/-- The first bytes of a handoff of format `v`. -/
@[expose]
def header (v : Nat) : List UInt8 := magic ++ [UInt8.ofNat v]

/-- Whether `bytes` begin with the header of format `v`, as a handoff of that format does. -/
@[expose]
def headed (v : Nat) (bytes : List UInt8) : Bool := bytes.take (header v).length == header v

end Linger.Session.Handoff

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
(`handoffSave`) and a handoff read (`handoffDecode`); what linger keeps on disk (`store`): how a
checkpoint is written (`save`) and read (`load`), given the terminal's operations and the states its
decoder's door admits (`decodable`), and how a name's end record is written and read, where
`afterSave` is what a reader finds once linger saved one. Messages that fit their frames read back
exactly, however the stream is cut into chunks, from a decoder that read nothing (`start`), which
has not failed (`failed`), and leave it as it started; typed bytes go as `input` messages that fit,
carrying them exactly and in order; an attach admits exactly this version's protocol; an older
daemon's fields read under this version's names, its `protocol` as `wire` and every other field as
it was; at every state a daemon runs, its `info` answer lists the wire's protocol and a handoff it
saves begins with this version's header, and a handoff of a format this version does not read
decodes to nothing; a checkpoint of a terminal a session can hold reads back with its parser state
forgotten; every checkpoint that loads holds a terminal the door admits, and saves and loads again
exactly; a record of format 3 or 4, the older layouts, reads as it meant then: its labels with no
starter, and, for format 3 with no description, the description a tmux import gives; and a name's
end record reads back as its answer (`Record.ReadsBack`). -/
@[expose, reducible]
def FormatsRoundTrip {V S W Plan : Type} (codec : Wire.Codec)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (infoFields : S → List (String × String)) (handoffSave : S → W → Option (List UInt8))
    (handoffDecode : List UInt8 → Option (S × W)) (store : Checkpoint.Store V)
    (init : Nat → Nat → V) (vtFeed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (quiesce : V → V) (decodable : V → Prop) (afterSave : List UInt8 → Option (List UInt8)) :
    Prop :=
  (∀ (ms : List Wire.Msg),
      (∀ m ∈ ms, m.Fits) →
        ∀ (chunks : List (List UInt8)),
          chunks.flatten = ms.flatMap codec.encode →
            Wire.feedAll codec.feed codec.start chunks = (codec.start, ms) ∧
              codec.failed codec.start = false) ∧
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
      v ∉ Handoff.formats → v < 256 → handoffDecode (Handoff.header v ++ rest) = none) ∧
    (∀ (c : Checkpoint.Ckpt V),
      Terminal.Vt.Live init vtFeed resize quiesce decodable c.vt →
        store.load (store.save c) = some { c with vt := quiesce c.vt }) ∧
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
    Record.ReadsBack store.writeRecord store.readRecord afterSave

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

/-- A wrong framing: `P`, whose release gives its events last first, a request ahead of the input
that came before it, so that a fence would be answered before the frames it follows. The headline
that the session hears a connection's messages as its bytes carry them is shown to reject it. -/
@[expose]
def reordered (P : Framing) : Framing :=
  { P with release := fun f id => ((P.release f id).1, (P.release f id).2.reverse) }

/-- A wrong framing: `P`, which starts again after each release, forgetting what it held after the
request the release gave, as a daemon that steps one request a read and drops the rest would. The
headline that the session hears a connection's messages as its bytes carry them is shown to reject
it. -/
@[expose]
def forgetful (P : Framing) : Framing :=
  { P with release := fun f id => (P.start, (P.release f id).2) }

/-- A wrong framing: `P`, whose release gives what two would, two requests in one round. The
headline that the session hears a connection's messages as its bytes carry them is shown to reject
it. -/
@[expose]
def batched (P : Framing) : Framing :=
  { P with
    release := fun f id =>
      ((P.release (P.release f id).1 id).1,
        (P.release f id).2 ++ (P.release (P.release f id).1 id).2) }

/-- A wrong framing: `P`, which never says that it holds an event, so that the daemon's poll waits
while the requests it holds go unanswered. The headline that the session hears a connection's
messages as its bytes carry them is shown to reject it. -/
@[expose]
def quiet (P : Framing) : Framing := { P with holds := fun _ => false }

/-- A wrong framing: `P`, whose release gives nothing and keeps all it holds. The headline that the
session hears a connection's messages as its bytes carry them is shown to reject it. -/
@[expose]
def stalled (P : Framing) : Framing := { P with release := fun f _ => (f, []) }

/-- A wrong framing: `P`, which takes nothing of a read's bytes. The headline that the session hears
a connection's messages as its bytes carry them is shown to reject it. -/
@[expose]
def unread (P : Framing) : Framing := { P with take := fun f _ => f }

/-- A wrong framing: `P`, whose ending takes every read its connection's socket would give, not
only the first, so that a client that keeps writing keeps the ending reading, past the bound of one
read. The headline that the session hears a connection's messages as its bytes carry them is shown
to reject it. -/
@[expose]
def greedy (P : Framing) : Framing :=
  { P with fences := fun f id reads => P.fences f id [reads.flatten] }

/-- A wrong framing: `P`, whose ending releases as a round's release does, the input it holds and
the request after it, so that the session would step input after its program ended and answer the
fence behind it, saying that the input was stepped. The headline that the session hears a
connection's messages as its bytes carry them is shown to reject it. -/
@[expose]
def hasty (P : Framing) : Framing :=
  { P with fences := fun f id reads => P.release (P.take f (reads.headD [])) id }

/-- A wrong framing: `P`, whose ending answers no fence, as a daemon that drops what a connection's
framing holds when the session ends does. The headline that the session hears a connection's
messages as its bytes carry them is shown to reject it. -/
@[expose]
def deaf (P : Framing) : Framing := { P with fences := fun f _ _ => (f, []) }

end Framing

/-- **The session hears a connection's messages as its bytes carry them, a request a round**
(`framing_exact`), of a framing (`P`) and the codec whose frames the bytes carry (`codec`): over any
reads and releases of a new framing, what the releases gave, then what the framing still holds, is
the messages the codec reads from every byte the reads took, in order, each a `msg` from the
connection, then `malformed` when those bytes do not decode, so that no message is lost, comes
twice or comes ahead of one before it, and the bytes alone decide it, however the system splits
them into reads; a release gives input and at most one other event, so that a round steps at most
one request of a connection, after all the input before it; what a release gives, then what the
framing it leaves holds, is what the framing held; a framing says that it holds an event exactly
when it holds one, and a release gives one while it does, so that the daemon, which reads nothing
from a connection while its framing holds an event and does not wait in its poll, steps every one;
over any run that reads only while the framing holds nothing, each read at most `perRead` bytes,
five times the events the framing holds is at most `perRead + 9`: a read completes at most a fifth
of its bytes in messages, rounded up, since 5 bytes, a header with no payload, is the smallest
frame and the first a read completes may begin in the bytes the framing held before it, and
`malformed` comes once; at the session's ending, the framing takes the first of the reads its
connection's socket would give, and no other, so that a client that keeps writing does not keep
the ending reading, and releases exactly the fences it then holds ahead of any other event: the
connection's `info` requests before its first event of another kind, so that the session answers
every fence ahead of that event and none behind it, neither behind input the session did not
step, which its program, ended, would never read, nor behind a resize or any other request it did
not step; what it releases, then what the framing it leaves holds, is what it held after that
read; and over any
paced run, then the ending with a first read of at most `perRead` bytes, five times the fences the
ending releases is at most `2 * perRead + 8`, a fifth of the bytes of what the framing held and
of the one more read, each rounded up. -/
@[expose, reducible]
def FramingExact (P : Framing) (codec : Wire.Codec) : Prop :=
  (∀ (id : Nat) (ops : List (Option (List UInt8))),
      (P.run id P.start ops).2 ++ P.pending (P.run id P.start ops).1 id =
        (codec.feed codec.start (ops.filterMap fun op => op).flatten).2.map (Event.msg id) ++
          if codec.failed (codec.feed codec.start (ops.filterMap fun op => op).flatten).1 then
            [Event.malformed id]
          else []) ∧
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

namespace Linger.Session.Upgrade

/-- A wrong answer to whether a binary takes a handoff: yes to any bytes, those no image loads
included. The headline that the take probe answers by the binary's own load is shown to reject
it. -/
@[expose]
def takesAll (_ : List UInt8) : Bool := true

/-- A wrong decision: `proceeds` as though the binary had answered that it takes the handoff,
whatever it answered, so it hands the session over on the formats alone. The headline that an
upgrade proceeds only on both probes' yes is shown to reject it. -/
@[expose]
def skipsTake (proceeds : Option (List Nat) → Option Bool → Bool) (reported : Option (List Nat))
    (_ : Option Bool) : Bool := proceeds reported (some true)

end Linger.Session.Upgrade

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
more than the cap; and an output queue the daemon keeps (`kept`) owes at most the cap. -/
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
      (kept Q.empty Q.enqueue Q.advance cap ops).all (Q.owed · ≤ cap) = true

namespace Queue

/-- A wrong queue: `Q`, offering only the part of a frame that fits under the cap, given what it
owes, as a queue that cut a paste short would. The headline that the program reads exactly the
input its queue accepted is shown to reject it. -/
@[expose]
def keepsPrefix (Q : Queue) : Queue :=
  { Q with offer := fun cap b frame => Q.offer cap b (frame.extract 0 (cap - Q.owed b)) }

/-- A wrong queue: `Q`, refusing every frame it is offered. The headline that the program reads
exactly the input its queue accepted is shown to reject it. -/
@[expose]
def refusesAll (Q : Queue) : Queue := { Q with offer := fun _ b _ => (b, true) }

/-- A wrong queue: `Q`, whose appends never report the cap passed, as a queue that never cut a slow
client would. The headline that the program reads exactly the input its queue accepted is shown
to reject it. -/
@[expose]
def uncut (Q : Queue) : Queue :=
  { Q with enqueue := fun cap b frame => ((Q.enqueue cap b frame).1, false) }

/-- A wrong queue: `Q`, which says it owes nothing whatever it holds, and so weighs each frame it is
offered alone against the cap, as a queue whose count of what it owes never moved would: it holds
input past the cap, and a daemon, which writes a queue only while it owes something, writes the
program none of it. The headline that the program reads exactly the input its queue accepted is
shown to reject it. -/
@[expose]
def uncounted (Q : Queue) : Queue :=
  { Q with
    owed := fun _ => 0, offer := fun cap b frame => Q.offer (cap + Q.owed b) b frame }

end Queue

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

/-- A wrong rename: it gives the session its new name for its ID too, so the ID changes. -/
@[expose]
def renameReid (t : Table) (old new _id : String) : Table :=
  (new, new) :: t.filter (fun e => e.1 != old)

/-- A wrong start: it takes the name for the new session's ID even when a renamed session holds
that ID, so two sessions would share it. -/
@[expose]
def claimSelf (t : Table) (name _id : String) : Table := (name, name) :: t

/-- A wrong resolution: the entry for the name, else the ID that is the name, even when a rename
gave that ID's session another name, so the old name still reaches it. -/
@[expose]
def resolveStale (t : Table) (name : String) : Option String :=
  (t.lookup name).orElse fun _ => some name

/-- A wrong reverse lookup: every ID shows as itself. -/
@[expose]
def nameOfBare (_t : Table) (id : String) : Option String := some id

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
  /-- The session's daemon was started by an older linger, which keeps no name but its ID. -/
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
the old name, whether its daemon was started by an older linger, and whether a live or saved
session has the new name: it refuses an invalid new name, a missing old one, a new one taken and
a daemon that keeps no name but its ID, in that order, and otherwise moves the name. -/
@[expose]
def planOf (valid oldHeld older newHeld : Bool) : Plan :=
  if !valid then .refuse .invalid
  else
    if !oldHeld then .refuse .missing
    else if newHeld then .refuse .taken else if older then .refuse .older else .move

end Linger.Session.Names.Rename

namespace Linger.Session.Names

/-- **What a names directory is made of**: which ID a name leads to and which name an ID shows as,
what a start's claim of a name and a rename leave of the table, what a rename does, how each
operation places a name on disk, the file a name's entry is in and the name a file holds, whether a
process that holds a session's locks may act as its owner, and what a process leaves of the lock
files as it lets a name's locks go. -/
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
  the old name, whether its daemon was started by an older linger, and whether a live or saved
  session has the new name. -/
  renamePlan : Bool → Bool → Bool → Bool → Rename.Plan
  /-- How each operation places a name on disk. -/
  call : Op → Call
  /-- The file a name's entry is in. -/
  entryFile : String → String
  /-- The name an entry's file holds, if any. -/
  entryName : String → Option String
  /-- Whether a process that holds a session's socket lock and its checkpoint lock may act as its
  owner. -/
  enters : Bool → Bool → Bool
  /-- What a process that held a name's locks leaves of the lock files as it lets them go. -/
  release : Records → String → Records
  /-- How long, in milliseconds, a rename waits for the names lock another rename holds before
  it refuses. -/
  lockWaitMs : Nat

namespace Directory

/-- A wrong directory: `N`, but a rename refuses once it has waited a second for the names lock
another rename holds, as long as a loaded host makes that rename take. The headline that no
verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def locksBriefly (N : Directory) : Directory := { N with lockWaitMs := 1000 }

/-- A wrong directory: `N`, but a name leads to the ID that is the name even when a rename gave
that ID's session another name (`Names.resolveStale`). The headline that names lead to sessions
one to one is shown to reject it. -/
@[expose]
def stale (N : Directory) : Directory := { N with resolve := resolveStale }

/-- A wrong directory: `N`, but a rename gives the session its new name for its ID too
(`Names.renameReid`). The headline that a rename leads the new name to the session's ID is shown
to reject it. -/
@[expose]
def reid (N : Directory) : Directory := { N with rename := renameReid }

/-- A wrong directory: `N`, but a start takes the name for the new session's ID
(`Names.claimSelf`). The headline that a start's claim leads the name to its fresh ID is shown to
reject it. -/
@[expose]
def selfClaimed (N : Directory) : Directory := { N with claim := claimSelf }

/-- A wrong directory: `N`, but every ID shows as itself (`Names.nameOfBare`). The headline that a
name an ID shows as is its entry's or the ID itself, checked, is shown to reject it. -/
@[expose]
def bare (N : Directory) : Directory := { N with nameOf := nameOfBare }

/-- A wrong directory: `N`, but a rename always moves the name. The headline that a rename plans
as `Rename.planOf` says is shown to reject it. -/
@[expose]
def alwaysMoves (N : Directory) : Directory := { N with renamePlan := fun _ _ _ _ => .move }

/-- A wrong directory: `N`, but every operation places a name with a rename that replaces. The
headline that of two placements of a name the second fails is shown to reject it. -/
@[expose]
def replacing (N : Directory) : Directory := { N with call := fun _ => .replace }

/-- A wrong directory: `N`, but a process that holds a session's socket lock acts as its owner,
whatever it holds of the checkpoint lock. The headline that no two processes enter leases that
share a resource is shown to reject it. -/
@[expose]
def socketOnly (N : Directory) : Directory := { N with enters := fun socket _ => socket }

/-- A wrong directory: `N`, but a process that lets a name's locks go leaves every lock file. The
headline that a release keeps only the locks a record still holds is shown to reject it. -/
@[expose]
def keepsLocks (N : Directory) : Directory := { N with release := fun records _ => records }

end Directory

end Linger.Session.Names

namespace Linger.Session

/-- A wrong part for what a session's daemon listens on: the sockets `listens` lists, and TCP port
8080 besides, as a daemon that served its session over the network would listen on. The headline
that linger listens on no IP port rejects it. -/
@[expose]
def listensTcp (listens : String → String → List Os.Listen.Endpoint) (dir id : String) :
    List Os.Listen.Endpoint := listens dir id ++ [.tcp 8080]

end Linger.Session

namespace Linger.Session

/-- How a session's daemon runs its program and itself, apart from its state machine: the signals
its ending sends and how long it drains its connections, how long its poll waits and how it
decides its off-loop writes; how `start` plans a name and what a start comes to, how a request's
ticket decides whether its program runs and what the command that asked answers; the program,
variables, reset, metadata and record fields a start gives and the status of a program that could
not start; the descriptors an upgrade's exec keeps, whether a binary takes a handoff and whether
an upgrade proceeds; and what a session's daemon listens on. -/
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
  /-- What a daemon does with a write of one kind it asks for off its loop: whether the write
  waits, or which write starts now. -/
  ask : {R W : Type} → Offloop R W → W → Offloop R W × Option W
  /-- What a daemon does once its running off-loop write ends: which write starts now, if any. -/
  done : {R W : Type} → Offloop R W → Offloop R W × Option W
  /-- What `start` does with a name, from whether a live session and a saved one hold it. -/
  plan : (live saved : Bool) → Start.Plan
  /-- What a start of a name comes to, from whether a live session and a saved one hold it and how
  its program's start went, `none` when it started. -/
  result : Bool → Bool → Option Spawn.Failure → Start.Result
  /-- The program a daemon starts, and its arguments, from the session's shell and the words the
  start was given. -/
  programOf : String → List String → String × Array String
  /-- The daemon's decision at its commit point, whether it runs a request's program, from whether
  it took the request's ticket. -/
  runs : Bool → Bool
  /-- What the command that asked for a program answers once its request is decided, from whether
  the command took the ticket and whether the program runs. -/
  answer : Bool → Bool → Start.Answer
  /-- The variables a start sets and unsets for its program, of the session's ID, the socket its
  daemon reads the program's notifications at and the names of the variables of the command that
  asked for the session: each name with its value, `none` for one it unsets. -/
  environment : String → String → List String → List (String × Option String)
  /-- The variables a start sets and unsets for its program so that it reads them as the command
  that asked for the session had them, of its daemon's environment and the command's, each a
  list of names with their values: each name with its value, `none` for one it unsets. -/
  fromCommand : List (String × String) → List (String × String) → List (String × Option String)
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

namespace Process

/-- A wrong process: a starting daemon gives up its start once it has waited a second for its
name's locks, which an offline reader holds as long as a loaded host makes it take. The headline
that no verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def claimsBriefly (P : Process) : Process := { P with claimWaitMs := 1000 }

/-- A wrong process: a daemon refuses an upgrade whose target's probe has not answered within a
second. The headline that no verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def probesBriefly (P : Process) : Process := { P with probeMs := 1000 }

/-- A wrong process: a command takes a daemon that has not replied within two seconds as hung, as
`upgrade` and `rename` did of its `info` answer. The headline that no verdict rests on a wait
shorter than the hang bound rejects it. -/
@[expose]
def repliesBriefly (P : Process) : Process := { P with replyMs := 2000 }

/-- A wrong process: its daemon listens on what `P`'s lists, and TCP port 8080 besides
(`Session.listensTcp`). The headline that linger listens on no IP port rejects it. -/
@[expose]
def listensTcp (P : Process) : Process := { P with listens := Session.listensTcp P.listens }

/-- A wrong process: `start` takes every name, one a live or a saved session holds included. The
headline that a session has at most one owner rejects it. -/
@[expose]
def takesHeld (P : Process) : Process := { P with plan := fun _ _ => .take }

/-- A wrong process: a start comes to what `P`'s comes to as though no saved session held the
name, so that it takes a saved session's name. The headline that a session has at most one owner
rejects it. -/
@[expose]
def ignoresSaved (P : Process) : Process :=
  { P with result := fun live _ fails => P.result live false fails }

/-- A wrong process: its daemon runs a request's program whether it took the request's ticket or
not. The headline that a session has at most one owner rejects it. -/
@[expose]
def alwaysRuns (P : Process) : Process := { P with runs := fun _ => true }

/-- A wrong process: the command that asked for a program answers that it runs, whatever
happened. The headline that a session has at most one owner rejects it. -/
@[expose]
def claimsStarted (P : Process) : Process := { P with answer := fun _ _ => .started }

/-- A wrong process: a start sets its program's variables as `P`'s does for a command with no
variables, so that it unsets none of the command's own. The headline that a start runs what was
asked rejects it. -/
@[expose]
def unsetsNone (P : Process) : Process :=
  { P with environment := fun id notify _ => P.environment id notify [] }

/-- A wrong process: a start sets and unsets none of its program's variables for the command's
environment, so that the program reads them as its daemon has them, as the shell that started the
daemon passed them on. The headline that a start runs what was asked rejects it. -/
@[expose]
def keepsOwn (P : Process) : Process := { P with fromCommand := fun _ _ => [] }

/-- A wrong process: a start leaves its program ignoring the signals the command ignored. The
headline that a start runs what was asked rejects it. -/
@[expose]
def inheritsIgnored (P : Process) : Process :=
  { P with reset := { dispositions := false, mask := true, descriptors := true } }

/-- A wrong process: what `info` reports of a start names its directory alone. The headline that a
start runs what was asked rejects it. -/
@[expose]
def dirOnly (P : Process) : Process :=
  { P with metadata := fun _ _ _ _ dir _ => [("start_dir", dir)] }

/-- A wrong process: its ending signals the program alone (`Stop.pidOnly`), so that the rest of
its group outlives the session. The headline that a session stops exactly as asked rejects it. -/
@[expose]
def pidOnly (P : Process) : Process := { P with ending := Stop.pidOnly }

/-- A wrong process: its ending sends SIGTERM where `P`'s sends SIGHUP (`Stop.termFirst`). The
headline that a session stops exactly as asked rejects it. -/
@[expose]
def termFirst (P : Process) : Process := { P with ending := Stop.termFirst P.ending }

/-- A wrong process: `P`, whose daemon drains its connections longer as its session ends, by the
hang bound, so that a client's patience for an ending that covered `P`'s drain and its program's
stop covers them no longer. The headline that what linger says of an ending is what happened
rejects it. -/
@[expose]
def slowDrain (P : Process) : Process := { P with drainTimeoutMs := P.drainTimeoutMs + Os.hangMs }

/-- A wrong process: its daemon's poll wakes every 100 ms, though it holds no deadline. The
headline about what linger bounds rejects it. -/
@[expose]
def polling (P : Process) : Process := { P with pollTimeout := fun _ _ => 100 }

/-- A wrong process: its daemon starts every off-loop write it asks for at once
(`Offloop.eager`), so that none waits and none is coalesced. The headline about what linger bounds
rejects it. -/
@[expose]
def eager (P : Process) : Process := { P with ask := Offloop.eager }

/-- A wrong process: while one of its daemon's off-loop writes runs, it drops a write it asks for
(`Offloop.skipsBusy`), so that the latest state need never reach the disk. The headline about what
linger bounds rejects it. -/
@[expose]
def skipsBusy (P : Process) : Process := { P with ask := Offloop.skipsBusy }

/-- A wrong process: an upgrade's exec keeps the listening socket and the pty alone, and drops the
connections, the signal pipe and the locks. The headline that an upgrade carries the session over
rejects it. -/
@[expose]
def dropsConns (P : Process) : Process := { P with kept := fun w => [w.listenFd, w.ptyFd] }

/-- A wrong process: an upgrade proceeds whatever the binary's probes answered. The headline that
an upgrade carries the session over rejects it. -/
@[expose]
def unprobed (P : Process) : Process := { P with proceeds := fun _ _ => true }

/-- A wrong process: an upgrade proceeds as `P`'s does as though the binary had answered that it
takes the handoff, on the formats alone (`Upgrade.skipsTake`). The headline that an upgrade
carries the session over rejects it. -/
@[expose]
def skipsTake (P : Process) : Process := { P with proceeds := Upgrade.skipsTake P.proceeds }

/-- A wrong process: this binary takes any bytes over, those no image loads included
(`Upgrade.takesAll`). The headline that an upgrade carries the session over rejects it. -/
@[expose]
def takesAll (P : Process) : Process := { P with takes := Upgrade.takesAll }

/-- A wrong process: a program that could not start gives 1, whatever kept it from starting. The
headline that every signal means what its standard says rejects it. -/
@[expose]
def alike (P : Process) : Process := { P with failureStatus := fun _ => 1 }

end Process

end Linger.Session

namespace Linger.Session.Start

/-- **A start runs what was asked** (`runs_what_was_asked`), given, of a linger of version
`version`, the session's process (`Process`), which tells the program and words a start asks the
operating system for, the variables it sets and unsets, what it resets, the metadata its `info`
reports and the fields its record holds from its start: the program is the command's first word
and its words the rest, verbatim and with no shell between, or without a command the shell, alone;
the variables are `envOf`'s, the last pair of a name counting; of a daemon whose environment is
`own`, those it sets and unsets for the command's environment, `command`, leave each variable as
`command` has it, the first pair of a name counting, whatever `own` holds; the start resets as
`cleanReset` does; the metadata is `metadataOf`'s; and the record's fields name who started the
session, and nothing else. -/
@[expose, reducible]
def RunsWhatWasAsked (version : String) (P : Process) : Prop :=
  (∀ shell argv, P.programOf shell argv = (argv.headD shell, (argv.drop 1).toArray)) ∧
    (∀ id notify names key,
      (P.environment id notify names).reverse.lookup key = envOf version id notify names key) ∧
    (∀ own command key,
      ((P.fromCommand own command).reverse.lookup key).getD (own.lookup key) = command.lookup key) ∧
    P.reset = cleanReset ∧
    (∀ name pid created cmd dir saved,
      P.metadata name pid created cmd dir saved = metadataOf name pid created cmd dir saved) ∧
    ∀ who, P.started who = [("started_by", who)]

end Linger.Session.Start

namespace Linger.Session

/-! ## The session machine -/

/-- **A session machine**: what a session's daemon runs, over a terminal of type `V` whose repaints
it plans as `Plan`. Its states; how it boots and loads a handoff, and its transition; what the
protocol shows of its connections; what a checkpoint of it saves, its snapshot; its scanner, its
status, what its owners told it and the tick it asks for; what its `info` answer lists, the metadata
that begins it, and the text it carries; the record fields a program's outcome and a session's
ending give; the terminal a boot starts from; and how a handoff is read and a state's handoff
saved. -/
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
  /-- The state, and what the old image kept for it, a handoff's bytes decode to, unvalidated;
  none for bytes that do not decode. -/
  decode : List UInt8 → Option (State × Handoff.World)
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

/-- The connection a state of the machine `M` holds of an identifier, as the protocol shows it:
the first of its peers with that identifier, if any. -/
@[expose, reducible]
def client? {V Plan : Type} (M : Machine V Plan) (s : M.State) (id : Nat) : Option Peer :=
  (M.peers s).find? (·.id == id)

/-- A wrong machine: `M` with each effect `drop` picks removed (`Session.without`). The headlines
that clients see the screen, that a connection that cannot write asks only effects addressed to
it, that an ending is told as the protocol says and that a crash costs only what came after the
last save reject it, each for the effects it needs. -/
@[expose]
def without {V Plan : Type} (drop : Effect Plan → Bool) (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.without drop M.step }

/-- A wrong machine: `M`, which on each chunk of output asks the effects it asks and keeps the
state as it was (`Session.mutesScreen`). The headline that the screen is the program's output
rejects it. -/
@[expose]
def mutesScreen {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.mutesScreen M.step }

/-- A wrong machine: `M`, which writes the program the bytes of every input message, whoever sent
it (`Session.forwardsRaw`). The headline that the program hears exactly its input, its focus
reports and its answers rejects it. -/
@[expose]
def forwardsRaw {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.forwardsRaw M.step }

/-- A wrong machine: `M`, which drops what it writes the program at each chunk of output
(`Session.unanswering`). The headline that the program hears exactly its input, its focus reports
and its answers rejects it. -/
@[expose]
def unanswering {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.unanswering M.step }

/-- A wrong machine: `M`, which also reads a program's notifications from its output
(`Session.outputNotifies`). The headline that a session's fields come from their owners rejects
it. -/
@[expose]
def outputNotifies {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.outputNotifies M.step }

/-- A wrong machine: `M`, which loses a declared state at the next output
(`Session.forgetsProgress`). The headline that a session's fields come from their owners rejects
it. -/
@[expose]
def forgetsProgress {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.forgetsProgress M.step }

/-- A wrong machine: `M`, after which the bytes an `input` message carries reach the terminal as
the program's output does (`Session.keepsInput`). The headlines that input is never recorded,
that a connection that cannot write leaves the screen as it was and that a session's fields come
from their owners reject it. -/
@[expose]
def keepsInput {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.keepsInput M.step }

/-- A wrong machine: `M`, which also leaves the name an end record saying that its program ended
in a way linger did not see, at every event (`Session.recordsAlways`). The headlines that an
ending is told as the protocol says and that the program hears exactly what it is owed reject
it. -/
@[expose]
def recordsAlways {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.recordsAlways M.step }

/-- A wrong machine: `M`, which also tells connection 0 that the program exited with status 0, at
every event (`Session.tellsAlways`). The headlines that an ending is told as the protocol says,
that clients see the screen and that the program hears exactly what it is owed reject it. -/
@[expose]
def tellsAlways {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.tellsAlways M.step }

/-- A wrong machine: `M`, which asks its writes to the program's terminal before every other effect
(`Session.writesFirst`). The headline that clients see the screen rejects it. -/
@[expose]
def writesFirst {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.writesFirst M.step }

/-- A wrong machine: `M`, which at a connection's message sends each `output` frame it asks to every
attached connection (`Session.broadcastsReplies`). The headline that clients see the screen rejects
it. -/
@[expose]
def broadcastsReplies {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.broadcastsReplies M.peers M.step }

/-- A wrong machine: `M`, which at bytes a connection's framer cannot read also tells each attached
connection, in its output, that it dropped a connection (`Session.noticesDrops`). The headline that
clients see the screen rejects it. -/
@[expose]
def noticesDrops {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.noticesDrops M.peers M.step }

/-- A wrong machine: `M`, which asks for its closes before every other effect
(`Session.closesFirst`). The headline that an ending is told as the protocol says rejects it. -/
@[expose]
def closesFirst {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.closesFirst M.step }

/-- A wrong machine: `M`, which at a message that asks the stop asks the daemon's exit in its place
(`Session.killExits`). The headline that a session stops exactly as asked rejects it. -/
@[expose]
def killExits {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.killExits M.step }

/-- A wrong machine: `M`, which also stops the session's processes when a connection closes
(`Session.stopsOnClose`). The headline that a session stops exactly as asked rejects it. -/
@[expose]
def stopsOnClose {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.stopsOnClose M.step }

/-- A wrong machine: `M`, which also exits the daemon when a connection closes
(`Session.exitsOnClose`). The headline that a session stops exactly as asked rejects it. -/
@[expose]
def exitsOnClose {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.exitsOnClose M.step }

/-- A wrong machine: `M`, which also saves the checkpoint at each chunk of output
(`Session.savesOnOutput`). The headline that a session stops exactly as asked rejects it. -/
@[expose]
def savesOnOutput {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.savesOnOutput M.step }

/-- A wrong machine: `M`, which also drops the checkpoint when a save of it fails
(`Session.dropsOnFailure`). The headline that a session stops exactly as asked rejects it. -/
@[expose]
def dropsOnFailure {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.dropsOnFailure M.step }

/-- A wrong machine: `M`, which writes `[exited]` on the session's screen as the session ends
(`Session.notes`), so that the final screen it keeps shows linger's words as the program's. The
headline that an ending is told as the protocol says rejects it. -/
@[expose]
def notesEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun _ ev => (ev.ends true).isSome) endNotice M.step }

/-- A wrong machine: `M`, which writes `[killed]` on the session's screen as it heeds a writer's
kill (`Session.notes`), so that the screen it holds and saves while the program stops is no longer
the program's. The headline that a session stops exactly as asked rejects it. -/
@[expose]
def notesKill {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun s ev => ev.kills (M.client? s)) killNotice M.step }

/-- A wrong machine: `M`, which writes `[detached]` on the session's screen as a connection leaves
(`Session.notes`), so that every later attach and checkpoint show a leaving as the program's
output. The headlines that a session stops exactly as asked and that bytes a framer cannot read
leave the screen as it was reject it. -/
@[expose]
def notesClose {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun s ev => ev.leaves (M.client? s)) closeNotice M.step }

/-- A wrong machine: `M`, which also resizes the pty at each resize message, whoever sent it
(`Session.watcherSizes`). The headline that a connection that cannot write asks only effects
addressed to it rejects it. -/
@[expose]
def watcherSizes {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.watcherSizes M.step }

/-- A wrong machine: `M`, whose state a client's message, an attach among them, then rewrites into
a boot from its terminal with the fields the process `P` gives a session that `"attach"` started
(`Session.rewritten`), as a daemon that took its latest client for the session's starter would.
The headline that a session's fields come from their owners rejects it. -/
@[expose]
def rewritten {V Plan : Type} (P : Process) (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.rewritten (fun s => M.boot (M.screen s) (P.started "attach") []) M.step }

/-- A wrong machine: `M`, which at every event boots afresh from its screen, with no fields and
no metadata, and asks nothing. The headline that a session's fields come from their owners
rejects it. -/
@[expose]
def resets {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := fun s _ => (M.boot (M.screen s) [] [], []) }

/-- A wrong machine: `M`, which at every event boots afresh from the terminal `vt`, with no fields
and no metadata, and asks nothing. The headline that a session's fields come from their owners
rejects it. -/
@[expose]
def reboots {V Plan : Type} (vt : V) (M : Machine V Plan) : Machine V Plan :=
  { M with step := fun _ _ => (M.boot vt [] [], []) }

/-- A wrong machine: `M`, which takes every event for a bell its program rang. The headline that a
session's fields come from their owners rejects it. -/
@[expose]
def rings {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := fun s _ => M.step s (.ptyOut [0x07]) }

/-- A wrong machine: `M`, which at every event keeps its state and sends connection 0 an output
frame a byte longer than a frame holds. The headline about what linger bounds rejects it. -/
@[expose]
def oversends {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := fun s _ => (s, [.send 0 (.output (List.replicate (Wire.maxPayload + 1) 0))]) }

/-- A wrong machine: `M`, which at every event keeps its state and resizes the pty twice. The
headline about what linger bounds rejects it. -/
@[expose]
def resizesTwice {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := fun s _ => (s, [.resizePty 1 1, .resizePty 1 1]) }

/-- A wrong machine: `M`, which asks a reply's rendered frames after every other effect
(`Session.repliesLate`). The headline about what linger bounds rejects it. -/
@[expose]
def repliesLate {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.repliesLate M.step }

/-- A wrong machine: `M`, which reads each connection whose terminal has no size as a watcher's
(`Session.watchesUnsized`). The headline that a connection's messages alone give it its rights
rejects it. -/
@[expose]
def watchesUnsized {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with peers := Session.watchesUnsized M.peers }

/-- A wrong machine: `M`, which also stops the program when a connection sends bytes its framer
cannot read (`Session.stopsOnMalformed`). The headline that a connection that cannot write asks
only effects addressed to it rejects it. -/
@[expose]
def stopsOnMalformed {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.stopsOnMalformed M.step }

/-- A wrong machine: `M`, which shows every connection as one that can write, a watcher's among
them. The headline that a connection's messages alone give it its rights rejects it. -/
@[expose]
def writesAll {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with peers := fun s => (M.peers s).map fun c => { c with mode := .writable } }

/-- A wrong machine: `M`, which asks the pty for the size a resize message gives but keeps the
terminal at its old size (`Session.resizesPtyOnly`). The headline that a message leaves the
terminal the size the size rule gives it rejects it. -/
@[expose]
def resizesPtyOnly {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.resizesPtyOnly M.step }

/-- A wrong machine: `M`, which writes `[unknown]` on the session's screen as it refuses a message
this version does not know (`Session.notes`). The headline that such a message leaves the screen
as it was rejects it. -/
@[expose]
def notesUnknown {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun _ ev => ev.isUnknown) unknownNotice M.step }

/-- A wrong machine: `M`, which also sends a connection back as output the bytes it typed
(`Session.echoesInput`). The headline that input is never recorded rejects it. -/
@[expose]
def echoesInput {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.echoesInput M.step }

/-- A wrong machine: `M`, which loads whatever a handoff's bytes decode to, without validating the
state (`decode`). The headline that an ending is told as the protocol says rejects it. -/
@[expose]
def unvalidated {V Plan : Type} (M : Machine V Plan) : Machine V Plan := { M with load := M.decode }

/-- A wrong machine: `M`, whose `info` answer lists no field. The headlines that a session's
fields come from their owners and that every format linger writes reads back reject it. -/
@[expose]
def unreported {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with record := fun _ => [] }

/-- A wrong machine: `M`, whose `info` answer lists only a title that counts its connections. The
headline that a session's fields come from their owners rejects it. -/
@[expose]
def counted {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with record := fun s => [("title", toString (M.peers s).length)] }

/-- A wrong machine: `M`, whose program works while it wrote within the last three seconds, as its
`info` answer's `idle` says (`Seen.windowed`). The headlines that a session's fields come from
their owners and that a view changes only on an event that changes its meaning reject it. -/
@[expose]
def windowed {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with status := Seen.windowed M.record M.status }

/-- A wrong machine: `M`, which reads an error its program declared as progress under way
(`Seen.errorWorks`). The headline that a session's fields come from their owners rejects it. -/
@[expose]
def errorWorks {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with status := Seen.errorWorks M.status }

/-- A wrong machine: `M`, which reads a pause its program declared as progress under way
(`Seen.pauseWorks`). The headline that a session's fields come from their owners rejects it. -/
@[expose]
def pauseWorks {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with status := Seen.pauseWorks M.status }

/-- A wrong machine: `M`, for which any output since the last look is unseen, as its `info`
answer's `behind` says (`Seen.anyOutput`). The headline that a session's fields come from their
owners rejects it. -/
@[expose]
def anyOutput {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with status := Seen.anyOutput M.record M.status }

/-- A wrong machine: `M`, which never asks for attention, whatever its program rang or posted
(`Seen.neverAsks`). The headline that a session's fields come from their owners rejects it. -/
@[expose]
def neverAsks {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with status := Seen.neverAsks M.status }

/-- A wrong machine: `M`, whose `info` answer lists none of the session's own record fields, its
description among them. The headline that a session's fields come from their owners rejects
it. -/
@[expose]
def hidesFields {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with record := fun s => (M.record s).filter fun kv => !recordField kv.1 }

/-- A wrong machine: `M`, whose `info` answer leaves out the field `key`. The headline that a
session's fields come from their owners rejects it for the foreground process's pid and directory
and for the terminal's echo. -/
@[expose]
def omits {V Plan : Type} (key : String) (M : Machine V Plan) : Machine V Plan :=
  { M with record := fun s => (M.record s).filter (·.1 != key) }

/-- A wrong machine: `M`, which keeps its state as it was at each reading of the world
(`Session.unobserved`). The headline that a session's fields come from their owners rejects it. -/
@[expose]
def unobserved {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.unobserved M.step }

/-- A wrong machine: `M`, which keeps its state as it was at each notification its program sends
(`Session.unnotified`). The headline that a session's fields come from their owners rejects it. -/
@[expose]
def unnotified {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.unnotified M.step }

/-- A wrong machine: `M`, which answers a capture of the screen but keeps its state as it was
(`Session.peeks`), so that the look clears nothing. The headline that a session's fields come from
their owners rejects it. -/
@[expose]
def peeks {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.peeks M.step }

/-- A wrong machine: `M`, which writes `[captured]` and a line break on the session's screen as it
answers a capture (`Session.notes`), so that a look while nobody is attached adds an unseen line.
The headline that a session's fields come from their owners rejects it. -/
@[expose]
def notesCapture {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun _ ev => ev.captures) captureNotice M.step }

/-- A wrong machine: `M`, which rings the bell on the session's screen as a connection leaves
(`Session.notes`), so that the leaving asks for attention as its program would. The headline that
a session's fields come from their owners rejects it. -/
@[expose]
def ringsOnClose {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun s ev => ev.leaves (M.client? s)) [0x07] M.step }

/-- A wrong machine: `M`, whose every boot then takes the notification `STATUS=starting`
(`startingNote`), which its program never sent, as a daemon that told its own start as the
program's status would. The headline that a session's fields come from their owners rejects
it. -/
@[expose]
def saysStarting {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    boot := fun vt fields metadata =>
      (M.step (M.boot vt fields metadata) (.notified startingNote)).1 }

/-- A wrong machine: `M`, which holds no metadata, whatever its start gave it. The headline that a
session's fields come from their owners rejects it. -/
@[expose]
def dropsMetadata {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with metadata := fun _ => [] }

/-- A wrong machine: `M`, whose `info` answer lists the session's own record fields before its
record, which then no longer begins with the metadata. The headline that a session's fields come
from their owners rejects it. -/
@[expose]
def fieldsFirst {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with record := fun s => M.own s ++ M.record s }

/-- A wrong machine: `M`, which holds no metadata while a client is attached, so that an attach
changes it. The headline that a session's fields come from their owners rejects it. -/
@[expose]
def hidesMetadata {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with metadata := fun s => if seenBy (M.peers s) then [] else M.metadata s }

/-- A wrong machine: `M`, whose record of a session saved by signal 15 says that its program ended
in a way linger did not see. The headline that every command answers truly rejects it. -/
@[expose]
def savedUnknown {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    endingFields := fun e => M.endingFields (if e = .saved 15 then .program .unknown else e) }

/-- A wrong machine: `M`, whose record of a program's outcome holds no field. The headline that
every command answers truly rejects it. -/
@[expose]
def silent {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with outcomeFields := fun _ => [] }

/-- A wrong machine: `M`, every state of which holds one connection more than a session admits. The
headline about what linger bounds rejects it. -/
@[expose]
def crowded {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with peers := fun _ => List.replicate (maxClients + 1) ({ id := 0 } : Peer) }

/-- A wrong machine: `M`, the snapshot of every state of which holds one record field more than a
session keeps, but one whose screen is 80 columns wide (`cols`), which holds none. The headline
about what linger bounds rejects it. -/
@[expose]
def overfull {V Plan : Type} (cols : V → Nat) (M : Machine V Plan) : Machine V Plan :=
  { M with
    snapshot := fun s =>
      { M.snapshot s with
        fields := if cols (M.screen s) = 80 then [] else List.replicate (maxFields + 1) ("", "") } }

/-- A wrong machine: `M`, every state of which asks for a tick at once. The headline about what
linger bounds rejects it. -/
@[expose]
def polls {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with wake := fun _ => some 0 }

/-- A wrong machine: `M`, no state of which asks for a tick. The headline that a crash costs only
what came after the last save rejects it. -/
@[expose]
def neverWakes {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with wake := fun _ => none }

/-- A wrong machine: `M`, whose handoff of a state is that of a boot from its screen and its own
record fields alone. The headline that an upgrade carries the session over rejects it. -/
@[expose]
def rebuilt {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with save := fun s w => M.save (M.boot (M.screen s) (M.own s) []) w }

/-- A wrong machine: `M`, whose handoff keeps each connection's descriptor and deadline but none of
the bytes the old image still owed it, so that output queued at the upgrade is lost. The headline
that an upgrade carries the session over rejects it. -/
@[expose]
def dropsOwed {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    save := fun s w => M.save s { w with conns := w.conns.map fun c => { c with owed := [] } } }

/-- A wrong machine: `M`, whose new image closes the connection that asked for the upgrade as it
loads the handoff, as though the old image's answer had ended it. The headline that an upgrade
carries the session over rejects it. -/
@[expose]
def closesAsker {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    load := fun bytes => (M.load bytes).map fun r => ((M.step r.1 (.closed r.2.asker)).1, r.2) }

/-- A wrong machine: `M`, whose new image resumes a handoff as a resume does a checkpoint: it boots
from the handoff's screen, record fields and metadata, and drops its connections, its counters,
its mark of unsaved changes, its scanner and what its owners told it. The headline that an upgrade
carries the session over rejects it. -/
@[expose]
def resumesHanded {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    load := fun bytes =>
      (M.load bytes).map fun r => (M.boot (M.screen r.1) (M.own r.1) (M.metadata r.1), r.2) }

/-- A wrong machine: `M`, which decodes a handoff of any format as one of this version's. The
headline that every format linger writes reads back rejects it. -/
@[expose]
def unversioned {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    decode := fun bytes =>
      M.decode
        (Handoff.header Handoff.version ++ bytes.drop (Handoff.header Handoff.version).length) }

/-- A wrong machine: `M`, whose every boot starts from the terminal `vt`, a resume's among them.
The headline that a resume restores the session rejects it. -/
@[expose]
def bootsBlank {V Plan : Type} (vt : V) (M : Machine V Plan) : Machine V Plan :=
  { M with bootVt := fun _ => vt }

/-- A wrong machine: `M`, whose every boot takes the terminal and the metadata it is given but none
of the record fields, so that a resumed session loses its starter, its description and a tmux
import's provenance. The headlines that a resume restores the session and that a session's fields
come from their owners reject it. -/
@[expose]
def forgetsFields {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with boot := fun vt _ metadata => M.boot vt [] metadata }

/-- A wrong machine: `M`, whose every boot starts from the terminal a boot with nothing restored
starts from (`bootVt none`), whatever terminal it is given, as a resume that lost the screen it
restored would. The headline that the screen is the program's output rejects it. -/
@[expose]
def bootsFresh {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with boot := fun _ fields metadata => M.boot (M.bootVt none) fields metadata }

/-- A wrong machine: `M`, whose `info` answer carries an escape. The headline that what linger
writes to a terminal is clean text rejects it. -/
@[expose]
def escapedInfo {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with infoText := fun _ => [0x1B] }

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

/-- **Clients see the screen** (`ClientsSeeScreen`), of a session machine `M`: its connections, its
screen, the terminal its snapshot holds, and its scanner. -/
@[expose, reducible]
def ClientsSeeScreen.of {V Plan : Type} (M : Machine V Plan) (cols rows : V → Nat)
    (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan) (start : V → Plan) :
    Prop :=
  ClientsSeeScreen M.boot M.load M.step M.client? M.peers M.screen M.scan cols rows resize mediate
    finish start

/-- **Every format linger writes reads back to what it wrote, and names its version**
(`FormatsRoundTrip`), of a session machine `M`: its record, which its `info` answer lists, how it
saves a state's handoff and how it decodes one. -/
@[expose, reducible]
def FormatsRoundTrip.of {V Plan : Type} (codec : Wire.Codec) (M : Machine V Plan)
    (store : Checkpoint.Store V) (init : Nat → Nat → V) (vtFeed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V) (quiesce : V → V) (decodable : V → Prop)
    (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  FormatsRoundTrip codec M.boot M.load M.step M.record M.save M.decode store init vtFeed resize
    quiesce decodable afterSave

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
