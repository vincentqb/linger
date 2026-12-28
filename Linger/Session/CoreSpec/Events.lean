module

public import Input.CoreSpec
public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec.Values
public import Os.CoreSpec
public import Terminal.CoreSpec

public section

/-! # A session's events and effects

The client records, events and effects a session exchanges with its clients and its runtime, the
caps its state keeps and how long its changes may go unsaved, the time its events tell it, and
predicates over the session's operations, which its headlines take as parameters: where the state
a daemon runs comes from and the states it reaches, what a session does as an event ends it, and
what a connection may do after its messages and the sizes a message owes the pty.
`Linger.Session.CoreSpec`, which imports this module, states the session's headlines over them.
Bodies are exposed: each definition here is its own specification. -/

namespace Linger.Session

open Linger.Session.Wire (Msg)

/-- Most connections a daemon holds; one more waits in its socket's queue until one of them leaves
(`Process.admits`). -/
@[expose]
def maxClients : Nat := 64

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
stopped the daemon, which saved the session; nothing for a dismissal, which a kill leaves with no
daemon to tell it. -/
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
attached with, its place in the activity order, whether it waits for the session's end, as
`linger wait` does, how many bytes of its input the daemon dropped, whether it attached while the
scanner passed a string to the connections attached before it, and the text of a paste the daemon
holds of it. -/
structure Peer where
  /-- The connection's identifier, as in `Event.connected`. -/
  id : Nat
  /-- Terminal width from the attach and the latest resize while attached, 0 for a terminal with no
  size. -/
  cols : UInt32 := 80
  /-- Terminal height from the attach and the latest resize while attached, 0 for a terminal with
  no size. -/
  rows : UInt32 := 24
  /-- The connection attached and receives the session's output. -/
  attached : Bool := false
  /-- What the connection may do: the mode it attached with, and `writable` before it attaches.
  Its rights come from this alone, never from its size. -/
  mode : Mode := .writable
  /-- Activity order, which the connection's attach, its resizes while attached, and as a writer
  its input and the keys that take the size (`Size.takes`) raise above every other's: of the
  attached writable connections whose terminals have a size, the one ranked highest sizes the
  session. -/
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
  /-- The text of a paste's pieces the daemon holds of the connection until the paste's end
  (`Wire.Key.piece`), at most `Wire.pasteCap` bytes. -/
  held : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- A connection's record with no text of a paste held. -/
@[expose]
def Peer.unheld (c : Peer) : Peer := { c with held := "" }

/-- Whether a connection follows the session's terminal at its size: it attached, with a terminal
that has no size of its own, 0 in either, as a watch has, and as a terminal has before it says its
size, of either mode. -/
@[expose]
def Peer.follows (c : Peer) : Bool := c.attached && (c.cols == 0 || c.rows == 0)

/-- Whether a connection only looks: it attached read-only, or it waits for the session's end and
never attached. -/
@[expose]
def Peer.looks (c : Peer) : Bool := if c.attached then c.mode == .readOnly else c.waiting

/-- **The connections a daemon lets go of**, of those its session holds, in the order they came: of
those that only look (`Peer.looks`) it keeps half of what it holds at most (`maxClients`), the
attached ones first, and each kind in the order it came, and lets the others go, so that however
many look, one that acts finds a place. A `wait` let go asks again. -/
@[expose]
def Peer.excess (peers : List Peer) : List Nat :=
  (((peers.filter fun c => c.looks && c.attached) ++
            peers.filter fun c => c.looks && !c.attached).drop
        (maxClients / 2)).map
    (·.id)

/-- Whether a message from a connection with the record `c` is a request that expects a reply: an
attach, a kill, an `info`, as `ls` and `rename` ask, a capture (`screen`, `history`), a `wait`, an
upgrade and a tag this version does not know; and keys, key events and a size from a connection
not attached, as `resize` and an older linger's `send` open. Keys, key events and a size from an
attached connection, which the session's output answers, `detachAll`, which its closes answer, and
daemon-to-client vocabulary expect none. -/
@[expose]
def Wire.Msg.asks (c : Peer) : Wire.Msg → Bool
  | .attach .. | .kill | .info | .history | .screen | .wait | .upgrade _ | .unknown .. => true
  | .input _ | .keys _ | .resize .. => !c.attached
  | _ => false

/-- Whether a message is an attach. -/
@[expose]
def Wire.Msg.isAttach : Wire.Msg → Bool
  | .attach .. => true
  | _ => false

/-- Whether a message would drive the program's terminal: keys or key events to type into it, or a
size to give it. -/
@[expose]
def Wire.Msg.drives : Wire.Msg → Bool
  | .input _ | .keys _ | .resize .. => true
  | _ => false

/-- Whether a message asks to replace the daemon's image. -/
@[expose]
def Wire.Msg.isUpgrade : Wire.Msg → Bool
  | .upgrade _ => true
  | _ => false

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
  /-- The session's program ended this way, no kill having asked it to. The runtime reports it as
  soon as it sees the program end, whether or not anything else still holds the pty: what the
  program leaves running is no part of the session, and nobody waits for it or signals it. -/
  | childExited (outcome : Outcome)
  /-- The session's program ended this way after a kill asked it to (`Effect.stopProgram`),
  however long that took it. -/
  | stopped (outcome : Outcome)
  /-- The daemon heard this terminating signal, SIGHUP, SIGINT, SIGQUIT or SIGTERM, as the system
  sends at logout or shutdown: the environment stopping linger, not the program ending. -/
  | signal (signal : UInt8)
  /-- A poll round ended; `nowMs` is the monotonic clock in milliseconds. -/
  | tick (nowMs : Nat)
  /-- The daemon read the world, as it does before it answers a request: what `info` then
  reports of the session's present. -/
  | observed (observation : Observation)
  /-- A save of the session's checkpoint failed. The runtime hears it from the disk's writer once
  the save ended, as it hears a save land, and of a save it could not hand to the writer in the
  round that follows. -/
  | checkpointFailed
  /-- A save of the session's checkpoint landed: the one asked at `wallS`, by the real-time clock
  in seconds since the epoch, the moment whose state it holds. The runtime hears it once the save
  is on disk, as it hears a save fail. -/
  | checkpointSaved (wallS : Nat)
  /-- The save of the session's checkpoint that runs has not landed `Disk.lateMs` after it was
  asked: the runtime tells it once, and goes on waiting for the save's end. -/
  | checkpointLate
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
  /-- Restart the connection `id`, which follows the session's terminal at its size, as that size
  changes: after the output the connection was sent, the outbox repaints the terminal as it then
  stands, after what the connection missed of its history since the counts `since` of the
  terminal as that output leaves it, the rows that entered the history and those that left it back
  to the screen, and the terminal's size (`Outbox.restarted`). -/
  | restart (id : Nat) (since : Nat × Nat)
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
  /-- Ask the session's program to end, as a kill does: the first kill's hangs it up, and a later
  one's ends it by force (`Stop.askOf`). The runtime asks and waits for nothing: the program's end
  is an event of its own, whenever it comes (`Event.stopped`). A program that has ended hears
  nothing. -/
  | stopProgram
  /-- Hang the session's program up (`Stop.Ask.hangUp`), as a signal that stops the daemon does. The
  runtime waits for nothing here: once it has told how the session ended, the daemon holds the name
  until the program ends. -/
  | hangUp
  /-- Save a checkpoint of the session. -/
  | checkpoint
  /-- Delete the session's checkpoint. -/
  | dropCheckpoint
  /-- Save the session's terminal, its screen and its scrollback, as the name's final screen: what
  a capture of the name shows once the session has ended, until the next session takes the name
  or a kill discards it. -/
  | finalScreen
  /-- Delete the name's final screen, as a kill of a session that ended discards it, as one with
  no daemon does. -/
  | dropFinalScreen
  /-- Leave this as the name's end record, which the daemon writes before it gives the name
  up. -/
  | record (record : Record)
  /-- Stop the daemon once the fence that gives its name up releases it (`Disk.Fence.release`): the
  driver handles no later event of its batch, and the daemon handles every event it hears from then
  on, as a session that ended answers it (`EndedAnswers`), until its last write is over. -/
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

/-- How an event ends the session, if it does, when `seen` says whether its ending is seen as it
happens (`seenBy`): how the session ended, and whether its last screen stays saved. A program that
ended by itself, with an exit status, leaves the session as its result exactly while nobody has
seen it: seen as it happens, it is discarded as a kill discards it, and with nobody attached its
last screen is saved until a typist's attach shows it (`Linger.App.Recovery.visit`). A program
that a signal ended, which linger did not send, as the system's stop at shutdown, the OOM killer or
a crash sends it, or whose end linger did not see (`Outcome.interrupts`), leaves its session saved
to resume, seen or not, and so does a terminating signal to the daemon, which is no ending of its
program; a kill discards the session however its program ends. -/
@[expose]
def Event.ends (seen : Bool) : Event → Option (Ending × Bool)
  | .childExited outcome => some (.program outcome, !seen || outcome.interrupts)
  | .stopped outcome => some (.program outcome, false)
  | .signal number => some (.saved number, true)
  | _ => none

/-- The event that tells a session its program ended this way, of whether a kill had asked the
program to end: the end the kill asked for, which discards the session, and otherwise the program's
own. -/
@[expose]
def Event.programEnd (killed : Bool) (outcome : Outcome) : Event :=
  if killed then .stopped outcome else .childExited outcome

/-- Whether an event is a signal that stops the daemon. -/
@[expose]
def Event.stopsDaemon : Event → Bool
  | .signal _ => true
  | _ => false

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

/-- Whether an effect restarts a connection. -/
@[expose]
def Effect.restarts {Plan : Type} : Effect Plan → Bool
  | .restart .. => true
  | _ => false

/-- Whether an effect tells a connection the size of the terminal the repaint after it shows. -/
@[expose]
def Effect.sizes {Plan : Type} : Effect Plan → Bool
  | .send _ (.sized ..) => true
  | _ => false

/-- Whether an effect asks the session's program to end as a kill does, by force when a kill had
asked it before. -/
@[expose]
def Effect.stops {Plan : Type} : Effect Plan → Bool
  | .stopProgram => true
  | _ => false

/-- Whether an effect hangs the session's program up. -/
@[expose]
def Effect.hangsUp {Plan : Type} : Effect Plan → Bool
  | .hangUp => true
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

/-- What an event that ends the session asks first: at the program's own end, that the name keep the
program's final screen (`Effect.finalScreen`); at a signal to the daemon, which ends the session
before its program, that the program hang up (`Effect.hangUp`); and nothing at the end a kill asked
for. -/
@[expose]
def Event.endsWith {Plan : Type} : Event → List (Effect Plan)
  | .childExited _ => [.finalScreen]
  | .signal _ => [.hangUp]
  | _ => []

/-- **What a session does as an event ends it** (`Event.ends`), at a state whose connections the
protocol shows as `peers`, seen as it happens when one of them is attached (`seenBy`), given the
output it flushes, the last of the program's output that its attached connections are owed: in
order, it keeps the final screen, at its program's own end, or hangs the program up, at a signal to
its daemon (`Event.endsWith`); flushes that output; tells each connection attached or waiting, in
the order of `peers`, how the session ended (`Ending.told`); closes every connection; leaves the
ending's end record; keeps its checkpoint, or drops it, as the ending says; and exits, last.
Nothing for an event that does not end the session. -/
@[expose]
def Ending.effects {Plan : Type} (ev : Event) (peers : List Peer) (flush : List (Effect Plan)) :
    List (Effect Plan) :=
  match ev.ends (peers.any (·.attached)) with
  | none => []
  | some (ending, keep) =>
    ev.endsWith ++ flush ++
      (peers.filter fun p => p.attached || p.waiting).flatMap
        (fun p => ending.told.map (Effect.send p.id)) ++
      peers.map (fun p => Effect.close p.id) ++
      [.record ending.record, if keep then .checkpoint else .dropCheckpoint, .exit]

/-- Whether an effect drops the session's checkpoint. -/
@[expose]
def Effect.drops {Plan : Type} : Effect Plan → Bool
  | .dropCheckpoint => true
  | _ => false

/-- **What the effects a daemon asked for, in order, leave of its session on disk once it ended**:
the end record the last of them to write one wrote, and whether its checkpoint is kept, as the last
of them to keep or drop one since says; none while none wrote an end record, as while the session's
program runs. -/
@[expose]
def Effect.leaves {Plan : Type} (effs : List (Effect Plan)) : Option (Record × Bool) :=
  effs.foldl
    (fun left eff =>
      match eff with
      | .record ending => some (ending, false)
      | .checkpoint => left.map fun l => (l.1, true)
      | .dropCheckpoint => left.map fun l => (l.1, false)
      | _ => left)
    none

/-- The keys of the fields an `info` answer tells a session's ending by: how it ended, and whether
its checkpoint is kept, `kept`. -/
@[expose]
def Ending.keys : List String := ["saved", "signal", "outcome", "exit", "kept"]

/-- Whether an effect asks the daemon to exit. -/
@[expose]
def Effect.exits {Plan : Type} : Effect Plan → Bool
  | .exit => true
  | _ => false

/-- Whether an effect is one a session may still ask once it has ended, while its daemon holds the
name until its last write lands and its program has ended: one that answers a connection, a message,
a repaint or a close, and what a kill asks, the discards of the checkpoint and the final screen and
the stop of a program that a signal to the daemon left still ending. Nothing writes to, types into
or resizes the program's terminal, and nothing saves, hangs up, ends, exits or replaces the daemon's
image. -/
@[expose]
def Effect.afterEnd {Plan : Type} : Effect Plan → Bool
  | .send .. | .replay .. | .close _ | .dropCheckpoint | .dropFinalScreen | .stopProgram => true
  | _ => false

/-- Whether an effect sends a message to the connection `id`. -/
@[expose]
def Effect.sendsTo {Plan : Type} (id : Nat) : Effect Plan → Bool
  | .send to _ => to == id
  | _ => false

/-- Whether an effect streams a repaint to the connection `id`. -/
@[expose]
def Effect.replaysTo {Plan : Type} (id : Nat) : Effect Plan → Bool
  | .replay to _ => to == id
  | _ => false

/-- xterm's report that the terminal lost focus: `CSI O`. -/
@[expose]
def focusOut : List UInt8 := [0x1B, 0x5B, 0x4F]

/-- xterm's report that the terminal gained focus: `CSI I`. -/
@[expose]
def focusIn : List UInt8 := [0x1B, 0x5B, 0x49]

/-- Whether an effect is one a connection's close may ask: a save of the checkpoint, the report
that the terminal lost focus (`focusOut`), owed to a program that asked for focus reports once the
last connection that could type is gone, or the pty's resize, owed when the connection owned the
session's size (`Size.heir`), and the restarts that resize owes the connections that follow the
session's size (`Peer.follows`). -/
@[expose]
def Effect.closeOnly {Plan : Type} : Effect Plan → Bool
  | .checkpoint => true
  | .writePty bytes => bytes == focusOut
  | .resizePty _ _ => true
  | .restart .. => true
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

/-- Whether effects are exactly the stop of the session's program and then the close of the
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

/-- The connection an event adds: a connection's, as it connects, and none at any other event. -/
@[expose]
def Event.joins : Event → List Nat
  | .connected id => [id]
  | _ => []

/-- Whether an event is a connection's leaving: its close, or bytes from a connection, which
`client?` finds, that its framer cannot read, which the session closes. -/
@[expose]
def Event.leaves (client? : Nat → Option Peer) : Event → Bool
  | .closed _ => true
  | .malformed id => (client? id).isSome
  | _ => false

/-- Whether an event is a writer's `detachAll`, which detaches every connection at once: the
message from a connection, which `client?` finds, that may write. -/
@[expose]
def Event.detachesAll (client? : Nat → Option Peer) : Event → Bool
  | .msg id .detachAll => (client? id).any (·.mode == .writable)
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

/-- The bytes an effect writes the program's terminal, if it writes it. -/
@[expose]
def Effect.pty? {Plan : Type} : Effect Plan → Option (List UInt8)
  | .writePty bytes | .typePty _ bytes => some bytes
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
watcher ends what its messages do; a `detachAll` from an attached one detaches it and ends what its
messages do; no other message changes them. -/
@[expose]
def Rights.read : Rights → List Wire.Msg → Rights
  | r, [] => r
  | r, .attach asked _ _ :: rest =>
    if r.attached then Rights.read r rest else Rights.read ⟨true, asked⟩ rest
  | r, .kill :: rest => if r.mode == .readOnly then Rights.read r rest else r
  | r, .detachAll :: rest =>
    if r.mode == .readOnly || !r.attached then Rights.read r rest else ⟨false, r.mode⟩
  | r, _ :: rest => Rights.read r rest

/-- **The rights of the connection `id` after an event**, at a state whose records `client?` finds:
a connection the session holds no record of gains a writer's rights, unattached, when it connects,
however many others the session holds; a message from it gives it the rights `Rights.read` gives
that message from its record's; a writer's `detachAll` from another connection detaches it; bytes
its framer cannot read leave it none; its close ends its rights; and no other event changes them. -/
@[expose]
def Rights.after (client? : Nat → Option Peer) (ev : Event) (id : Nat) : Option Rights :=
  match ev with
  | .connected i =>
    if i == id && (client? id).isNone then some ⟨false, .writable⟩ else (client? id).map Rights.of
  | .msg i m =>
    if i == id then (client? id).map fun c => Rights.read (Rights.of c) [m]
    else
      match m with
      | .detachAll =>
        if (client? i).any (·.mode == .writable) then (client? id).map fun c => ⟨false, c.mode⟩
        else (client? id).map Rights.of
      | _ => (client? id).map Rights.of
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

/-- The modes of the terminal `m` that decide the bytes of a key event (`Input.Event.bytes`): its
cursor keys' (DECCKM), bracketed paste, and the mouse tracking and coding its program set, none of
them for a tracking mode it does not know. -/
@[expose]
def keyModes (m : Terminal.Vt.Modes) : Input.Modes where
  appCursor := m.appCursor
  bracketedPaste := m.bracketedPaste
  tracking :=
    if m.mouse = 9 then .x10
    else
      if m.mouse = 1000 then .normal
      else if m.mouse = 1002 then .button else if m.mouse = 1003 then .any else .off
  coding :=
    match m.mouseEncoding with
    | .none => .x10
    | .utf8 => .utf8
    | .sgr => .sgr
    | .urxvt => .urxvt
    | .pixels => .pixels

/-- An event as a terminal whose size is `size` reports it: a mouse event in a cell at most its
last column and its last row, and any other event as it is. -/
@[expose]
def Hears.onScreen (size : Nat × Nat) : Input.Event → Input.Event
  | .mouse e =>
    .mouse
      { e with
        column := min e.column (size.1 - 1), row := min e.row (size.2 - 1) }
  | e => e

/-- The bytes the program reads of a key event, from a terminal that holds the modes `modes` and
whose size is `size`: the event as the terminal reports it (`Hears.onScreen`), under the modes that
decide its bytes (`keyModes`, `Input.Event.bytes`). -/
@[expose]
def Hears.enc (modes : Terminal.Vt.Modes) (size : Nat × Nat) (e : Input.Event) : List UInt8 :=
  Input.Event.bytes (keyModes modes) (Hears.onScreen size e)

/-- The bytes keys write the program, each event's from `enc`, after the text `held` of a paste's
pieces before them: a piece adds its text to the text held while the two take at most
`Wire.pasteCap` bytes, and else writes them as one paste; a paste writes the text held and its own
as one paste; and any other event writes the text held, as a paste of its own when any was held,
then its own bytes. -/
@[expose]
def Hears.keys (enc : Input.Event → List UInt8) : String → List Wire.Key → List UInt8
  | _, [] => []
  | held, .piece text :: rest =>
    if held.utf8ByteSize + text.utf8ByteSize ≤ Wire.pasteCap then Hears.keys enc (held ++ text) rest
    else enc (.paste (held ++ text)) ++ Hears.keys enc "" rest
  | held, .event (.paste text) :: rest => enc (.paste (held ++ text)) ++ Hears.keys enc "" rest
  | held, .event e :: rest =>
    (if held.isEmpty then [] else enc (.paste held)) ++ enc e ++ Hears.keys enc "" rest

/-- Whether keys write the program anything, after the text `held` of a paste's pieces before them:
whether the bytes `Hears.keys` writes of them, each event's from `enc`, are any. -/
@[expose]
def Hears.writes (enc : Input.Event → List UInt8) (held : String) (keys : List Wire.Key) : Bool :=
  !(Hears.keys enc held keys).isEmpty

/-- Whether a connection's record sizes the session: attached, writable, and with a terminal that
has a size. A watcher never does, nor does a terminal with no size yet. -/
@[expose]
def Size.sizes (c : Peer) : Bool := c.attached && c.mode == .writable && c.cols != 0 && c.rows != 0

/-- The record that owns the session's size among the records `roster`: of those that size the
session (`Size.sizes`), the one whose connection attached, typed or resized last (`Peer.seq`), the
later in the roster on a tie. -/
@[expose]
def Size.owner (roster : List Peer) : Option Peer :=
  roster.foldl (fun best c => if Size.sizes c && best.all (·.seq ≤ c.seq) then some c else best)
    none

/-- The records `roster` with the record `c` in place of each that has its identifier. -/
@[expose]
def Size.placed (roster : List Peer) (c : Peer) : List Peer :=
  roster.map fun b => if b.id == c.id then c else b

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

/-- Whether keys from the connection whose record is `c` take the session's size, to a terminal that
holds the modes `modes` and whose size is `size`: they hold a piece of a paste (`Wire.Key.isPiece`),
or they write the program anything (`Hears.writes`) at the record's size, the size the terminal
takes of the record when it sizes the session (`Size.sizes`, `Size.next`). They are judged at the
record's size, not at the size the program then reads them at: an X10 report at column 250 from a
record 300 columns wide, which X10 cannot carry, takes nothing, though a terminal 200 columns wide,
which keeps its size, then writes it at column 199. -/
@[expose]
def Size.takes (modes : Terminal.Vt.Modes) (c : Peer) (size : Nat × Nat) (keys : List Wire.Key) :
    Bool :=
  keys.any Wire.Key.isPiece ||
    Hears.writes
      (Hears.enc modes ((if Size.sizes c then Size.next size c.cols c.rows else none).getD size))
      c.held keys

/-- What the input a message carries decides of what the session does with it, at a terminal that
holds the modes `modes` and whose size is `size`, after the text `held` of a paste's pieces:
whether it writes the program anything, and whether it takes the session's size from a writer.
Keys write as `Hears.writes` says and take the size when they write or hold a piece
(`Size.takes`); an input always writes, even nothing, and takes the size; and any other message
carries no input, and does neither. -/
@[expose]
def Typed.acts (modes : Terminal.Vt.Modes) (size : Nat × Nat) (held : String) :
    Wire.Msg → Bool × Bool
  | .keys keys =>
    (Hears.writes (Hears.enc modes size) held keys,
      keys.any Wire.Key.isPiece || Hears.writes (Hears.enc modes size) held keys)
  | .input _ => (true, true)
  | _ => (false, false)

/-- Two traces of events that differ at most in the input clients type: event by event, the same
event, or two messages from one connection, each of which fits a frame, the same but for the bytes
an `input` message carries, or the events a `keys` message carries and the text of each piece of a
paste it carries, of the same length in bytes (`Wire.Msg.blind`), and alike in whether they write
the program anything and take the session's size, at every terminal and every text held
(`Typed.acts`). -/
inductive Typed : List Event → List Event → Prop where
  /-- No events. -/
  | nil : Typed [] []
  /-- The same event, then traces that differ at most in input. -/
  |
  same (ev : Event) {evs evs' : List Event} (rest : Typed evs evs') : Typed (ev :: evs) (ev :: evs')
  /-- Two messages from one connection that fit a frame and differ in the input they carry alone,
  alike in what it decides (`Typed.acts`), then traces that differ at most in input. -/
  |
  msg (id : Nat) (m m' : Wire.Msg) (fits : m.Fits) (fits' : m'.Fits) (blind : m.blind = m'.blind)
    (acts : ∀ modes size held, Typed.acts modes size held m = Typed.acts modes size held m')
    {evs evs' : List Event} (rest : Typed evs evs') : Typed (.msg id m :: evs) (.msg id m' :: evs')

/-- **The size rule**, at one message, from the connection whose record reads as `c`, among the
records `roster` the session held before the messages at hand, with `fresh` whether the connection
attached, typed or resized in them, and `modes` and `size` the terminal's modes and size: the size
the message gives the pty, if any, and the record and `fresh` after it; none when the message ends
what the connection does, as a kill from a connection that is no watcher does, or a `detachAll`
from one that is attached. An attach of a connection not yet attached, a resize from an attached
one, input from an attached writer and keys from one that take the size (`Size.takes`) each make
the connection the one active last and apply its size when its record sizes the session
(`Size.sizes`); a resize from a connection not attached keeps its record and applies its size, when
it has no zero, while no record sizes the session. -/
@[expose]
def Size.ask (modes : Terminal.Vt.Modes) (roster : List Peer) (c : Peer) (fresh : Bool)
    (size : Nat × Nat) : Wire.Msg → Option (Option (Nat × Nat) × Peer × Bool)
  | .attach mode cols rows =>
    if c.attached then some (none, c, fresh)
    else
      some
        (if
              Size.sizes
                { c with
                  attached := true, mode, cols, rows } then
            Size.next size cols rows
          else none,
          { c with
            attached := true, mode, cols, rows },
          true)
  | .resize cols rows =>
    if c.attached then
      some
        (if
              Size.sizes
                { c with
                  cols, rows } then
            Size.next size cols rows
          else none,
          { c with
            cols, rows },
          true)
    else
      some
        (if (Size.owner (Size.placed roster c)).isNone && cols != 0 && rows != 0 then
            Size.next size cols rows
          else none,
          c, fresh)
  | .input _ =>
    if c.attached && c.mode == .writable then
      some (if Size.sizes c then Size.next size c.cols c.rows else none, c, true)
    else some (none, c, fresh)
  | .keys ks =>
    if c.attached && c.mode == .writable && Size.takes modes c size ks then
      some (if Size.sizes c then Size.next size c.cols c.rows else none, c, true)
    else some (none, c, fresh)
  | .kill => if c.mode == .readOnly then some (none, c, fresh) else none
  | .detachAll => if c.mode == .readOnly || !c.attached then some (none, c, fresh) else none
  | _ => some (none, c, fresh)

/-- The sizes the size rule gives the pty at messages, in order (`Size.ask`), to a terminal that
holds the modes `modes`, each from the terminal's size the sizes before it leave. -/
@[expose]
def Size.asks (modes : Terminal.Vt.Modes) (roster : List Peer) :
    Peer → Bool → Nat × Nat → List Wire.Msg → List (Nat × Nat)
  | _, _, _, [] => []
  | c, fresh, size, m :: rest =>
    match Size.ask modes roster c fresh size m with
    | none => []
    | some (next, c', fresh') =>
      next.toList ++ Size.asks modes roster c' fresh' (next.getD size) rest

/-- **The size the pty is owed as the connection `id` leaves**, among the records `roster`, with a
terminal whose size is `size`: when its record owns the session's size (`Size.owner`), the size of
the record that owns it among those left, as a request of that size gives it (`Size.next`); none
when it owns none, or when none of those left sizes the session. -/
@[expose]
def Size.heir (roster : List Peer) (id : Nat) (size : Nat × Nat) : List (Nat × Nat) :=
  if (Size.owner roster).any (·.id == id) then
    ((Size.owner (roster.filter (·.id != id))).bind fun c => Size.next size c.cols c.rows).toList
  else []

/-- **The sizes the pty is owed at an event**, at a state whose records `client?` finds and whose
connections are `roster`, with a terminal that holds the modes `modes` and whose size is `size`: at
a message from a connection the state holds a record of, the size the size rule gives that message,
from its record and never from what the session asks; as a connection leaves, closed or for bytes
its framer cannot read, the size its leaving owes (`Size.heir`); none at any other event. -/
@[expose]
def Size.owed (modes : Terminal.Vt.Modes) (client? : Nat → Option Peer) (roster : List Peer)
    (size : Nat × Nat) : Event → List (Nat × Nat)
  | .msg id m =>
    match client? id with
    | none => []
    | some c => Size.asks modes roster c false size [m]
  | .malformed id | .closed id => Size.heir roster id size
  | _ => []

/-- **The terminal's size after an event**, as the size rule gives it, at a state whose records
`client?` finds and whose connections are `roster`, with a terminal that holds the modes `modes`
and whose size is `size`: the last size the pty is owed at the event (`Size.owed`), and `size` when
it is owed none. -/
@[expose]
def Size.after (modes : Terminal.Vt.Modes) (client? : Nat → Option Peer) (roster : List Peer)
    (size : Nat × Nat) (ev : Event) : Nat × Nat :=
  (Size.owed modes client? roster size ev).getLast?.getD size

/-- Whether a message from the connection whose record is `c`, among the records `roster`, to a
terminal that holds the modes `modes` and whose size is `size`, makes the connection the one active
last (`Size.ask`). -/
@[expose]
def Size.freshens (modes : Terminal.Vt.Modes) (roster : List Peer) (c : Peer) (size : Nat × Nat)
    (m : Wire.Msg) : Bool := (Size.ask modes roster c false size m).any (·.2.2)

/-- Whether the record `c'` keeps the size and the place in the activity order (`Peer.seq`) of the
record `c`. -/
@[expose]
def Size.keeps (c c' : Peer) : Bool := c'.cols == c.cols && c'.rows == c.rows && c'.seq == c.seq

/-- **The records after an event**, as the size rule leaves them, at a state whose records
`client?` finds and whose connections are `roster`, with a terminal that holds the modes `modes`
and whose size is `size`, among the records `after` the event leaves: a message's connection's
record has the size of the record the size rule gives it (`Size.ask`), or its own when the message
ends what the connection does, and ranks above every other record when the message makes its
connection the one active last (`Size.freshens`), and keeps its place else; and every other record
the state held keeps its size and its place (`Size.keeps`). -/
@[expose]
def Size.records (modes : Terminal.Vt.Modes) (client? : Nat → Option Peer) (roster : List Peer)
    (size : Nat × Nat) (after : List Peer) : Event → Bool
  | .msg id m =>
    after.all fun c' =>
      if c'.id == id then
        (client? id).all fun c =>
          ((Size.ask modes roster c false size m).elim c (·.2.1)).cols == c'.cols &&
            ((Size.ask modes roster c false size m).elim c (·.2.1)).rows == c'.rows &&
            (if Size.freshens modes roster c size m then
              after.all fun b => b.id == id || b.seq < c'.seq
            else c.seq == c'.seq)
      else (client? c'.id).all fun c => Size.keeps c c'
  | _ => after.all fun c' => (client? c'.id).all fun c => Size.keeps c c'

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

/-- **What a writer's `detachAll` asks**, from the connection `id`, at a state whose connections
are `roster`, after what it writes the program, where `unsaved` says whether the state holds a
change no save holds: a save when it detaches an attached connection from such a state, as the last
attached connection's leaving asks one; then to tell every attached connection, in roster order,
that it is detached, and to close it, its own among them when it is attached, so that no client
takes that close for its worker's end and comes back; and then `done` to it. -/
@[expose]
def DetachAll.effects {Plan : Type} (roster : List Peer) (unsaved : Bool) (id : Nat) :
    List (Effect Plan) :=
  (if unsaved && roster.any (·.attached) then [.checkpoint] else []) ++
    (roster.filter (·.attached)).flatMap (fun p => [Effect.send p.id .detached, .close p.id]) ++
    [.send id .done]

/-- **The ending protocol** (`ending_protocol`), of a machine, how it boots, how it loads a
handoff and its transition, observed through its connections `peers` and its terminal `terminal`:
at every state the machine reaches, an event that ends the session asks for exactly what
`Ending.effects` lists, given the output it flushes, when no event before it ended the session
(`Trace.unended`), and leaves the terminal as it was; any other event asks for no end record,
final screen or exit, and, before any ending, tells no connection how the session ended; and,
before any ending, a `wait` from a connection the protocol shows leaves that connection waiting,
so that the ending, which tells each connection attached or waiting, tells it. What an ended
session asks is in `EndedAnswers`. -/
@[expose, reducible]
def EndingProtocol {V S W T Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (peers : S → List Peer) (terminal : S → T) : Prop :=
  (∀ (o : Origin V) (pre : List Event) (ev : Event),
      ((ev.ends true).isSome = true →
          (Trace.unended pre = true →
              (reach boot load step o pre).map (fun s => (step s ev).2) =
                (reach boot load step o pre).map
                  (fun s => Ending.effects ev (peers s) ((step s ev).2.filter Effect.isOutput))) ∧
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
connections (`roster`), its terminal, the terminal's size (`size`), the modes it holds (`modes`) and
the tick it asks for (`wake`): at every state the machine reaches, a message from a connection that
cannot write (`Rights.inert`), and bytes from it its framer cannot read, ask only effects addressed
to it and saves (`Effect.only`); a message this version does not know (`Unknown.is`), from a
connection the state holds a record of, asks exactly its refusal; every event leaves a connection
the rights `Rights.after` gives it, keeps the records in the order their connections connected, a
new connection's last (`Event.joins`), and asks the pty exactly the sizes the size rule owes it
(`Size.owed`), read from the messages and never from the effects; an event leaves the terminal the
size the rule gives it (`Size.after`), from an origin whose terminal a live session can hold
(`live`), and, before the session ended, the records the rule reads, their sizes and their order
(`Size.records`); once an event ended the session (`Trace.unended`), no event asks the pty a size or
changes the terminal's; a message of either kind leaves the terminal as it was; and so do bytes a
framer cannot read, whoever sent them, but for the size their connection's leaving gives the pty;
and a writer's `detachAll` asks, after what it writes the program, the save its state's tick would
ask when it falls due, if it detaches an attached connection, as the last attached connection's
leaving asks it, then exactly to tell every attached connection that it is detached and to close it,
and then `done` (`DetachAll.effects`), and its `upgrade`, from a connection not attached, asks
exactly the upgrade it names before the session ended. -/
@[expose, reducible]
def WritersOnly {V S W T Plan : Type} [DecidableEq Plan]
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (roster : S → List Peer) (terminal : S → T)
    (size : S → Nat × Nat) (modes : S → Terminal.Vt.Modes) (wake : S → Option Nat)
    (live : V → Prop) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg),
    (reach boot load step o pre).all
          (fun s =>
            (!Rights.inert (client? s id) ||
                (step s (.msg id m)).2.all (Effect.only id) &&
                  (step s (.malformed id)).2.all (Effect.only id)) &&
              (client? s id).all
                (fun _ => !Unknown.is m || (step s (.msg id m)).2 == [Unknown.refusal id]) &&
              (client? (step s ev).1 id).map Rights.of == Rights.after (client? s) ev id &&
              ((roster (step s ev).1).map (·.id)).isSublist ((roster s).map (·.id) ++ ev.joins) &&
              (step s ev).2.filterMap Effect.ptySize ==
                (bif Trace.unended pre then Size.owed (modes s) (client? s) (roster s) (size s) ev
                else []) &&
              (!Trace.unended pre ||
                Size.records (modes s) (client? s) (roster s) (size s) (roster (step s ev).1) ev)) =
        true ∧
      (o.holds live →
        (reach boot load step o pre).all
            (fun s =>
              size (step s ev).1 ==
                bif Trace.unended pre then Size.after (modes s) (client? s) (roster s) (size s) ev
                else size s) =
          true) ∧
      (reach boot load step o (pre ++ [.msg id m])).map terminal =
        (reach boot load step o pre).map
          (fun s =>
            bif Rights.inert (client? s id) || Unknown.is m then terminal s
            else terminal (step s (.msg id m)).1) ∧
      (reach boot load step o (pre ++ [.malformed id])).map terminal =
        (reach boot load step o pre).map
          (fun s =>
            bif (step s (.malformed id)).2.any (·.resizes) then terminal (step s (.malformed id)).1
            else terminal s) ∧
      ∀ s,
        reach boot load step o pre = some s →
          ∀ c,
            client? s id = some c →
              c.mode = .writable →
              (step s (.msg id .detachAll)).2.dropWhile (·.pty?.isSome) =
                  DetachAll.effects (roster s)
                    ((wake s).any fun w => (step s (.tick w)).2.any Effect.saves) id ∧
                (c.attached = false →
                  Trace.unended pre = true →
                  ∀ exe, (step s (.msg id (.upgrade exe))).2 = [.upgrade id exe])

/-- **Typed input is never recorded** (`input_unrecorded`), of a machine, how it boots, how it
loads a handoff and its transition, observed through its connections (`peers`), with `unheld` the
state with no text of a paste held: `unheld` blanks the text each record holds, leaves a state
that holds none as it is and forgets nothing else, two states it makes one holding the same texts
being one; and from every origin, two traces that differ only in the input their messages carry
(`Typed`) reach the same state but for the text of a paste held, and ask the same effects but for
what they write the program (`Effect.blind`). -/
@[expose, reducible]
def InputUnrecorded {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (peers : S → List Peer) (unheld : S → S) : Prop :=
  (∀ s,
      peers (unheld s) = (peers s).map Peer.unheld ∧
        ((peers s).all (·.held.isEmpty) = true → unheld s = s)) ∧
    (∀ s s', unheld s = unheld s' → (peers s).map (·.held) = (peers s').map (·.held) → s = s') ∧
    ∀ (o : Origin V) (evs evs' : List Event),
      Typed evs evs' →
        (reach boot load step o evs).map unheld = (reach boot load step o evs').map unheld ∧
          (o.start boot load).map (fun s => (trace step s evs).2.map Effect.blind) =
            (o.start boot load).map (fun s => (trace step s evs').2.map Effect.blind)

/-- **Linger ends no program by itself** (`stops_exactly`), of a machine, how it boots, how it loads
a handoff and its transition, observed through the record an identifier finds (`client?`) and its
terminal, with what a kill asks of the session's program (`stop`) and how the program's end is told
(`ended`), each of whether a kill had asked the program to end before, from the origin `o` after the
trace `pre`, at the event `ev` and at the message `m` of the connection `id`, on a host where
`gone sig ms pid` says whether the process `pid` has ended `ms` milliseconds after the signal `sig`
reached it, and `member pgid pid` and `reaches pgid pid` whether `pid` is in the process group
`pgid` and whether a signal to that group reaches it.

At every state the machine reaches, only a writer's kill asks the program to end as a kill does, and
only a signal that stops the daemon hangs it up: its own end, a tick of the clock, a client that
leaves and a write that fails ask neither. Only a tick, a connection's leaving, a writer's
`detachAll` (`Event.detachesAll`) and an ending ask a save; before the session ended
(`Trace.unended`), only an ending deletes the checkpoint, and a writer's kill (`Event.kills` at
`.msg`) asks exactly the stop and the close of its connection (`Kill.only`), what a kill of an ended
session asks being in `EndedAnswers`; a writer's kill leaves the terminal as it was; and a
connection's close asks at most a save, the report that the program lost focus, the pty's resize and
the restarts it owes (`Effect.closeOnly`), and leaves the terminal as it was, but for that resize.

The first kill hangs the program's process group up, and only a later one ends it by force
(`Stop.askOf`), a decision no clock enters. The program's end, whenever it comes, is then told as
the end a kill asked for, and as the program's own when none did (`Event.programEnd`). A forced kill
leaves running no process of any list `alive` of members of the program's group, which
`stops_exactly` takes two hypotheses on the host for: that SIGKILL ends a process within the hang
bound (`Signal.Ends gone`), and that a signal to a group reaches each of its members
(`Os.Signal.Group member reaches`). -/
@[expose, reducible]
def StopsExactly {V S W T Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (terminal : S → T) (stop : Bool → Stop.Ask)
    (ended : Bool → Outcome → Event) (o : Origin V) (pre : List Event) (ev : Event) (id : Nat)
    (m : Wire.Msg) (gone : UInt32 → Nat → Nat → Bool) (member reaches : Nat → Nat → Bool) : Prop :=
  ∀ (program : Nat) (alive : List Nat),
    alive.all (member program) = true →
      (reach boot load step o pre).all
            (fun s =>
              (!((step s ev).2.any Effect.stops) || ev.kills (client? s)) &&
                (!((step s ev).2.any Effect.hangsUp) || ev.stopsDaemon)) =
          true ∧
        (reach boot load step o pre).all
            (fun s =>
              (!((step s ev).2.any Effect.saves) ||
                  (ev.isTick || ev.leaves (client? s) || ev.detachesAll (client? s) ||
                    (ev.ends true).isSome)) &&
                (!Trace.unended pre || !((step s ev).2.any Effect.drops) ||
                  (ev.ends true).isSome)) =
          true ∧
        (reach boot load step o pre).all
            (fun s =>
              !Trace.unended pre || !(Event.msg id m).kills (client? s) ||
                Kill.only id (step s (.msg id m)).2) =
          true ∧
        (reach boot load step o (pre ++ [.msg id m])).map terminal =
          (reach boot load step o pre).map
            (fun s =>
              bif (Event.msg id m).kills (client? s) then terminal s
              else terminal (step s (.msg id m)).1) ∧
        (reach boot load step o pre).all (fun s => (step s (.closed id)).2.all Effect.closeOnly) =
          true ∧
        (reach boot load step o (pre ++ [.closed id])).map terminal =
          (reach boot load step o pre).map
            (fun s =>
              bif (step s (.closed id)).2.any (·.resizes) then terminal (step s (.closed id)).1
              else terminal s) ∧
        (∀ killed, stop killed = Stop.askOf killed) ∧
        (∀ killed outcome, ended killed outcome = Event.programEnd killed outcome) ∧
        Stop.survivors (reaches program) gone Os.hangMs alive (stop true) = []

/-- **An ended session answers every request and touches nothing** (`ended_answers`), of a
machine, how it boots, how it loads a handoff and its transition, read through the record an
identifier finds (`client?`): at every state the machine reaches after an event ended its session,
as its daemon holds the name until its last write lands and its program has ended, each event asks
only effects that answer a connection and what a kill asks (`Effect.afterEnd`): nothing writes to,
types into or resizes the program's terminal, and no end record, final screen, save, hang-up, exit
or upgrade, so nothing ends the session a second time, saves it again or replaces its image while a
write of it is in flight. And there, of the ending (`e`), a message from a connection the state
holds a record of (`c`): a request that expects a reply (`Wire.Msg.asks`) gets one, so none is
dropped in silence; every answer that says what became of the session tells the ending, as
`Ending.told` does, and never in other words: a `wait` is told it at once, and nothing else; keys
and a size from a connection not attached, as `resize` and older lingers' `send` open, are told it,
and typed and sized nowhere, and from an attached one ask nothing; a writer's upgrade, from a
connection not attached, is told it and replaces nothing; a writer's kill discards the checkpoint
and the final screen, as a kill with no daemon does, is told the ending and its connection closes,
and, of a session that a signal to its daemon ended before its program (`Ending.outlived`), it first
asks the program to end as any kill does, so that a person can still end by force one that ignores
the hang-up;
and an attach shows a screen, after the size it shows (`Effect.sizes`), is told the ending and
nothing else, and discards nothing: the daemon cannot tell a person's attach from a program's, nor
an interrupted session from one a kill ended, and once the name is free a visit does with what the
ending kept what its viewer may (`Linger.App.Recovery.visit`). -/
@[expose, reducible]
def EndedAnswers {V S W Plan : Type} [DecidableEq Plan]
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) : Prop :=
  (∀ (o : Origin V) (pre : List Event) (ev : Event),
      Trace.unended pre = false →
        (reach boot load step o pre).all (fun s => (step s ev).2.all Effect.afterEnd) = true) ∧
    ∀ (o : Origin V) (pre post : List Event) (ev : Event) (e : Ending) (id : Nat) (m : Wire.Msg),
      Trace.unended pre = true →
        (ev.ends true).map Prod.fst = some e →
        (reach boot load step o (pre ++ ev :: post)).all
            (fun s =>
              (client? s id).all fun c =>
                (!Wire.Msg.asks c m || (step s (.msg id m)).2.any (Effect.sendsTo id)) &&
                  (m != .wait || (step s (.msg id m)).2 == e.told.map (Effect.send id)) &&
                  (!m.drives ||
                    (step s (.msg id m)).2 ==
                      (if c.attached then [] else e.told.map (Effect.send id))) &&
                  (!m.isUpgrade || c.attached || c.mode != .writable ||
                    (step s (.msg id m)).2 == e.told.map (Effect.send id)) &&
                  (m != .kill || !(Event.msg id m).kills (client? s) ||
                    (step s (.msg id m)).2 ==
                      (if e.outlived then [Effect.stopProgram] else []) ++
                        [Effect.dropCheckpoint, Effect.dropFinalScreen] ++
                        e.told.map (Effect.send id) ++
                        [Effect.close id]) &&
                  (!m.isAttach || c.attached ||
                    (step s (.msg id m)).2.any (Effect.replaysTo id) &&
                      (step s (.msg id m)).2.filter (fun f => f.sendsTo id && !f.sizes) ==
                        e.told.map (Effect.send id) &&
                      !(step s (.msg id m)).2.contains Effect.dropCheckpoint)) =
          true

end Linger.Session
