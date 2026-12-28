module

public import Linger.Session.CoreSpec

public section

/-! # The session's wrong parts

The wrong parts the kills put in place of the program's: endings, codecs, readings of a session,
transitions and the machines that take them, off-loop decisions, drivers, checkpoint stores,
framings, upgrades, queues, renames and names directories, sockets and processes, each with what
it gets wrong, and the parts they are built from, over the session's spec,
`Linger.Session.CoreSpec`. `Challenge.lean` imports this module for its kills. Bodies are exposed:
each definition here is its own specification. -/

namespace Linger.Session.Wire

namespace Codec

/-- A wrong codec: `W`, whose frames carry nothing, so that no message reads back. -/
@[expose]
def silent (W : Codec) : Codec := { W with encode := fun _ => [] }

/-- A wrong codec: `W`, which sends typed bytes as one `input` message however many there are,
whose frame the decoder refuses past its cap. -/
@[expose]
def uncut (W : Codec) : Codec := { W with inputFrames := fun bytes => [.input bytes] }

/-- A wrong codec: `W`, which sends key events as one `keys` message however many there are, whose
frame the decoder refuses past its cap. -/
@[expose]
def keysUncut (W : Codec) : Codec :=
  { W with keyFrames := fun events => [.keys (events.map .event)] }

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

/-- A wrong codec: `W`, which reads of an older daemon's `info` answer only its protocol level,
`wire`, and drops every other field, its `pid` among them. -/
@[expose]
def levelOnly (W : Codec) : Codec :=
  { W with named := fun fields => (W.named fields).filter (·.1 == "wire") }

/-- The byte 6 as 250 and 250 as 6, every other byte as itself. -/
@[expose]
def swapSix (b : UInt8) : UInt8 := if b = 6 then 250 else if b = 250 then 6 else b

/-- A wrong codec: `W`, which writes every byte 6 as 250 and 250 as 6 and reads them back, so
that its frames read back but its `info` goes with a tag no older daemon knows. The headline that
every format linger writes reads back rejects it. -/
@[expose]
def renumbersInfo (W : Codec) : Codec :=
  { W with
    encode := fun m => (W.encode m).map swapSix
    feed := fun d chunk => W.feed d (chunk.map swapSix) }

/-- A wrong codec: `W`, whose decoder keeps beside `W`'s every byte its chunks brought since they
last ended between frames, the whole frames among them, as a decoder that drops a frame's bytes
only once a chunk ends with the frame would. The headline that every format linger writes reads
back rejects it. -/
@[expose]
def hoarding (W : Codec) : Codec :=
  { W with
    D := W.D × List UInt8, start := (W.start, []), failed := fun d => W.failed d.1,
    feed := fun d chunk =>
      (((W.feed d.1 chunk).1, if held (d.2 ++ chunk) = [] then [] else d.2 ++ chunk),
        (W.feed d.1 chunk).2) }

end Codec

end Linger.Session.Wire

namespace Linger.Session

open Linger.Session.Wire (Msg)

/-- A wrong reading of a session: its program works, as a command running does, while it wrote
within the last three seconds, as the `idle` field its `fields` report says, the window rule before
programs declared their work. The headlines that a session works exactly while its program says so,
and that its status never changes as time passes, are shown to reject it. -/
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

/-- Whether an effect leaves the name a final screen. -/
@[expose]
def Effect.isFinalScreen {Plan : Type} : Effect Plan → Bool
  | .finalScreen => true
  | _ => false

/-- Whether an effect closes a connection. -/
@[expose]
def Effect.closes {Plan : Type} : Effect Plan → Bool
  | .close _ => true
  | _ => false

/-- Whether an effect refuses a request: it sends a connection an error. -/
@[expose]
def Effect.refuses {Plan : Type} : Effect Plan → Bool
  | .send _ (.err _) => true
  | _ => false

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

/-- A wrong transition: `step`, which at a message that asks the program to end asks the daemon's
exit in its place, as a daemon that took a client's kill for its own end would: it leaves the
program running. The headline that linger ends no program by itself, but heeds a kill, is shown to
reject it. -/
@[expose]
def killExits {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id m =>
    ((step s (.msg id m)).1, (step s (.msg id m)).2.map fun e => if e.stops then .exit else e)
  | ev => step s ev

/-- A wrong transition: `step`, which also asks the program to end when a connection closes, as a
daemon that took a client's end for the session's would. The headline that linger ends no program by
itself is shown to reject it. -/
@[expose]
def stopsOnClose {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .closed id => ((step s (.closed id)).1, .stopProgram :: (step s (.closed id)).2)
  | ev => step s ev

/-- A wrong transition: `step`, which at the program's own end also ends what it left running, as
linger did through step 602, so that a job a person started with `nohup` ends with its shell. The
headline that linger ends no program by itself is shown to reject it. -/
@[expose]
def stopsAtEnd {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .childExited o => ((step s (.childExited o)).1, .stopProgram :: (step s (.childExited o)).2)
  | ev => step s ev

/-- A wrong transition: `step`, every tick of whose clock also asks the program to end, as a daemon
that gave its program so long and no longer would. The headline that linger ends no program by
itself is shown to reject it. -/
@[expose]
def stopsOnTick {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .tick now => ((step s (.tick now)).1, .stopProgram :: (step s (.tick now)).2)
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

/-- A wrong transition: `step`, which asks the pty no size at an `input` or `keys` message, as a
daemon whose typing gave no connection the session's size would. The headline that every event asks
the pty exactly the sizes the size rule owes it is shown to reject it. -/
@[expose]
def typingUnsized {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id (.input bytes) =>
    ((step s (.msg id (.input bytes))).1, (step s (.msg id (.input bytes))).2.filter (!·.resizes))
  | .msg id (.keys keys) =>
    ((step s (.msg id (.keys keys))).1, (step s (.msg id (.keys keys))).2.filter (!·.resizes))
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

/-- A wrong transition: `step`, which on each chunk of output asks the effects `step` asks and
keeps the state as it was, as a daemon that sent the output to its clients and never fed its
screen would. The headline that the screen is the program's output is shown to reject it. -/
@[expose]
def mutesScreen {S F : Type} (step : S → Event → S × List F) (s : S) : Event → S × List F
  | .ptyOut chunk => (s, (step s (.ptyOut chunk)).2)
  | ev => step s ev

/-- A wrong transition: `step`, which writes the program the bytes of every input message,
whoever sent it, as a daemon that skipped authority would. The headline that the program hears
exactly its input, its focus reports and its answers is shown to reject it. -/
@[expose]
def forwardsRaw {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id (.input bytes) => ((step s (.msg id (.input bytes))).1, [.typePty id bytes])
  | ev => step s ev

/-- A wrong transition: `step`, which writes the program the bytes of a `keys` message's events
under the modes a terminal starts with, whatever modes its program set, as a client that encoded
its keys without the terminal's modes would. The headline that the program hears exactly its
input, its focus reports and its answers is shown to reject it. -/
@[expose]
def keysUnmoded {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id (.keys keys) =>
    ((step s (.msg id (.keys keys))).1,
      (step s (.msg id (.keys keys))).2.map fun
        | .typePty i _ => .typePty i ((Wire.Key.joinFrom "" keys).flatMap (Input.Event.bytes {}))
        | e => e)
  | ev => step s ev

/-- A wrong transition: `step`, which takes no note of a frame of input the daemon dropped, as a
daemon that never counted what it dropped would. The headline that a connection's `info` tells how
much of its input the daemon dropped is shown to reject it. -/
@[expose]
def dropBlind {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .dropped .. => (s, [])
  | ev => step s ev

/-- A wrong transition: `step`, which answers a capture of the screen with nothing, though it still
takes the capture as a look, as a daemon whose captures were always empty would. The headline that
clients see the screen is shown to reject it. -/
@[expose]
def screenBare {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .screen => ((step s (.msg id .screen)).1, [])
  | ev => step s ev

/-- A wrong transition: `step`, which keeps no frame of the record from its answer to an `info`,
only the count of dropped input and `done`, as a daemon that answered every `info` with an empty
record would. The headline that a connection's `info` carries the session's record is shown to
reject it. -/
@[expose]
def infoBare {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .info => ((step s (.msg id .info)).1, (step s (.msg id .info)).2.filter (!·.rendered))
  | ev => step s ev

/-- A wrong transition: `step`, which answers an `info` whose text, as `infoText` gives it, is
longer than `Wire.infoCap` bytes with its first `Wire.infoCap` bytes in a record frame and `done`
in place of the answer's last message, its refusal, as a daemon that cut a long record short would.
The headline that a connection's `info` carries the session's record is shown to reject it. -/
@[expose]
def infoCut {S Plan : Type} (infoText : S → List UInt8) (step : S → Event → S × List (Effect Plan))
    (s : S) : Event → S × List (Effect Plan)
  | .msg id .info =>
    if Wire.infoCap < (infoText s).length then
      ((step s (.msg id .info)).1,
        (step s (.msg id .info)).2.dropLast ++
          [.send id (.infoReply ((infoText s).take Wire.infoCap)), .send id .done])
    else step s (.msg id .info)
  | ev => step s ev

/-- A wrong transition: `step`, which answers an `info` with `done` ahead of the first frame of its
record (`Effect.infoPayload`), its frames and its own `done` after it, as a daemon that ended its
answer before its record would: a client reads an answer up to its first `done`, so it reads no
field. The headline that a connection's `info` carries the session's record is shown to reject
it. -/
@[expose]
def infoDoneFirst {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .info =>
    ((step s (.msg id .info)).1,
      (step s (.msg id .info)).2.takeWhile (·.infoPayload.isNone) ++
        .send id .done :: (step s (.msg id .info)).2.dropWhile (·.infoPayload.isNone))
  | ev => step s ev

/-- An effect as it is, except that a frame of an `info` answer's record goes to the connection
`to` instead. -/
@[expose]
def recordTo {Plan : Type} (to : Nat) : Effect Plan → Effect Plan
  | .send _ (.infoReply bytes) => .send to (.infoReply bytes)
  | e => e

/-- A wrong transition: `step`, which sends the frames of the record its answer to an `info`
carries to the connection after the one that asked (`recordTo`), as a daemon that mixed its
connections up would: the connection that asked reads no field, and another reads a record it did
not ask for. The headline that a connection's `info` carries the session's record is shown to
reject it. -/
@[expose]
def infoElsewhere {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .info =>
    ((step s (.msg id .info)).1, (step s (.msg id .info)).2.map (recordTo (id + 1)))
  | ev => step s ev

/-- `STATUS=`: a notification that sets its program's status text empty. -/
@[expose]
def clearStatus : List UInt8 := Notify.statusKey ++ [0x3D]

/-- A wrong transition: `step`, which answers an `info` as it would at the state `f` gives, though
it steps to the state it would. The headline that a session's fields come from their owners is
shown to reject it. -/
@[expose]
def infoAt {S Plan : Type} (f : S → S) (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .info => ((step s (.msg id .info)).1, (step (f s) (.msg id .info)).2)
  | ev => step s ev

/-- A wrong transition: `step`, which answers a capture of the history with nothing, as a daemon
whose `capture --history` printed nothing would. The headline that clients see the screen is
shown to reject it. -/
@[expose]
def historyBare {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .history => ((step s (.msg id .history)).1, [])
  | ev => step s ev

/-- A wrong transition: `step`, which answers a `detachAll` with nothing, closing no connection,
as a daemon that `linger detach` could not empty would. The headline about what a connection may
do is shown to reject it. -/
@[expose]
def detachDeaf {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id .detachAll => ((step s (.msg id .detachAll)).1, [])
  | ev => step s ev

/-- A wrong transition: `step`, which answers an `upgrade` with nothing, asking for no upgrade, as
a daemon that no command could ever hand over would. The headline about what a connection may do
is shown to reject it. -/
@[expose]
def upgradeDeaf {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg id (.upgrade exe) => ((step s (.msg id (.upgrade exe))).1, [])
  | ev => step s ev

/-- A wrong transition: `step`, which takes no note of a `wait`, leaving the state as it was and
asking nothing, so that the ending tells a connection that only waits nothing, as a daemon whose
`linger wait` heard its ending only from the end record would. The ending protocol is shown to
reject it. -/
@[expose]
def waitDeaf {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .msg _ .wait => (s, [])
  | ev => step s ev

/-- A wrong transition: `step`, which takes no note of a save that failed, leaving the state as
clean as the save left it, so that no later tick retries the save, as a daemon whose quiet session
was not saved again after a failed save until it changed would. The headline that a crash costs a
session back to its last save is shown to reject it. -/
@[expose]
def failDeaf {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .checkpointFailed => (s, [])
  | ev => step s ev

/-- A wrong hearing of a session's saves: as `Saves.hear`, but a save that failed leaves what the
session tells as it was, as a daemon that said a save failed only in its log would. The headline
that a session tells its saves as they went is shown to reject it. -/
@[expose]
def Saves.deaf {Plan : Type} (v : Saves) (ev : Event) (_ : List (Effect Plan)) : Saves :=
  match ev with
  | .checkpointFailed => v
  | ev => v.hear ev

/-- A wrong hearing of a session's saves: as `Saves.hear`, but a save that landed leaves a failure
told, as a daemon that told a failed save until it restarted would. The headline that a session
tells its saves as they went is shown to reject it. -/
@[expose]
def Saves.sticky {Plan : Type} (v : Saves) (ev : Event) (_ : List (Effect Plan)) : Saves :=
  match ev with
  | .checkpointSaved wallS =>
    { v with
      late := false, landed := some wallS }
  | ev => v.hear ev

/-- A wrong hearing of a session's saves: as `Saves.hear`, but a save that landed leaves a late
save told late. The headline that a session tells its saves as they went is shown to reject it. -/
@[expose]
def Saves.keepsLate {Plan : Type} (v : Saves) (ev : Event) (_ : List (Effect Plan)) : Saves :=
  match ev with
  | .checkpointSaved wallS =>
    { v with
      failed := false, landed := some wallS }
  | ev => v.hear ev

/-- A wrong hearing of a session's saves: as `Saves.hear`, but every tick tells the save that runs
late, before any deadline passed, as a daemon that took each save in flight at a tick for a late
one would. The headline that a session tells its saves as they went is shown to reject it. -/
@[expose]
def Saves.ticksLate {Plan : Type} (v : Saves) (ev : Event) (_ : List (Effect Plan)) : Saves :=
  match ev with
  | .tick _ => { v with late := true }
  | ev => v.hear ev

/-- A wrong hearing of a session's saves: as `Saves.hear`, but each reading of the world, which
comes before a request is answered, dates the last save at the moment it read, as a daemon that
told the time of its answer for its save's would. The headline that a session tells its saves as
they went is shown to reject it. -/
@[expose]
def Saves.sampled {Plan : Type} (v : Saves) (ev : Event) (_ : List (Effect Plan)) : Saves :=
  match ev with
  | .observed observation => { v with landed := some observation.wallS }
  | ev => v.hear ev

/-- A wrong hearing of a session's saves: as `Saves.hear`, but each `info` request clears a
failure, as a daemon that told a failed save only until the next look would. The headline that a
session tells its saves as they went is shown to reject it. -/
@[expose]
def Saves.refreshed {Plan : Type} (v : Saves) (ev : Event) (_ : List (Effect Plan)) : Saves :=
  match ev with
  | .msg _ .info => { v with failed := false }
  | ev => v.hear ev

/-- A wrong hearing of a session's saves: as `Saves.hear`, but an event whose effects ask a save
dates that save as landed at once, before it lands, at the time a tick that asks it read and at
the epoch for any other event, as a daemon that took a save it asked for one on disk would. The
headline that a session tells its saves as they went is shown to reject it. -/
@[expose]
def Saves.datesAsks {Plan : Type} (v : Saves) (ev : Event) (effects : List (Effect Plan)) : Saves :=
  if effects.any Effect.saves then
    { v with
      failed := false, landed := some (clock [ev] / 1000) }
  else v.hear ev

/-- A wrong transition: `step`, which drops what it writes the program at each chunk of output,
as a daemon that never answered its program's queries would. The headline that the program hears
exactly its input, its focus reports and its answers is shown to reject it. -/
@[expose]
def unanswering {S Plan : Type} (step : S → Event → S × List (Effect Plan)) (s : S) :
    Event → S × List (Effect Plan)
  | .ptyOut chunk => ((step s (.ptyOut chunk)).1, (step s (.ptyOut chunk)).2.filter (·.pty?.isNone))
  | ev => step s ev

/-- A wrong transition: `step`, which asks its writes to the program's terminal before every other
effect, as a daemon that wrote to the program first would: an attach then tells the program it has
focus, and typing reaches it, before the pty takes the size they give it. The headlines that
clients see the screen and that the program hears exactly its input, its focus reports and its
answers are shown to reject it. -/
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

/-- `bytes` cut every 64 KiB, the last piece shorter, wherever the cuts fall. -/
@[expose]
def evenly (bytes : List UInt8) : List (List UInt8) :=
  (List.range ((bytes.length + 65535) / 65536)).map fun i => (bytes.drop (i * 65536)).take 65536

/-- A wrong transition: `step`, which at a chunk of output sends each connection attached among
`peers` the bytes `step` sends it, cut every 64 KiB (`evenly`), as a daemon that cut its frames by
size alone would: a cut may fall within a UTF-8 character or a whole OSC, and a client that leaves
between the two frames leaves its terminal inside it. The headline that clients see the screen is
shown to reject it. -/
@[expose]
def cutsEvenly {S Plan : Type} (peers : S → List Peer) (step : S → Event → S × List (Effect Plan))
    (s : S) : Event → S × List (Effect Plan)
  | .ptyOut chunk =>
    ((step s (.ptyOut chunk)).1,
      (step s (.ptyOut chunk)).2.filter (!·.isOutput) ++
        ((peers s).filter (·.attached)).flatMap fun c =>
          (evenly
                (((step s (.ptyOut chunk)).2.filter (Effect.only c.id)).filterMap
                    Effect.outputPayload).flatten).map
            fun frame => .send c.id (.output frame))
  | ev => step s ev

/-- The connection whose output frames a wrong transition sends the connection `c` among `peers`:
the first attached one that did not attach while the scanner passed a string, when `c` did
(`Peer.joined`) and there is one, and `c` itself otherwise. -/
@[expose]
def rawSource (peers : List Peer) (c : Peer) : Nat :=
  if c.joined then ((peers.find? fun d => d.attached && !d.joined).map (·.id)).getD c.id else c.id

/-- A wrong transition: `step`, which at a chunk of output sends each connection attached among
`peers` that attached while the scanner passed a string (`Peer.joined`) the output frames `step`
sends the first attached connection that did not (`rawSource`), as a daemon that marked its
joiners but went on sending them the string would. The headline that clients see the screen is
shown to reject it. -/
@[expose]
def joinersRaw {S Plan : Type} (peers : S → List Peer) (step : S → Event → S × List (Effect Plan))
    (s : S) : Event → S × List (Effect Plan)
  | .ptyOut chunk =>
    ((step s (.ptyOut chunk)).1,
      (step s (.ptyOut chunk)).2.filter (!·.isOutput) ++
        ((peers s).filter (·.attached)).flatMap fun c =>
          (((step s (.ptyOut chunk)).2.filter (Effect.only (rawSource (peers s) c))).filterMap
                Effect.outputPayload).map
            fun frame => .send c.id (.output frame))
  | ev => step s ev

/-- A wrong transition: `step`, which also sends a connection attached, as `client?` finds its
record, at its resize, the bytes `redraw` gives of the screen `screen` observes as the resize
leaves it, in an output frame, as a daemon that redrew a client's screen at its new size would.
The headline that clients see the screen is shown to reject it. -/
@[expose]
def redrawsResizes {S V Plan : Type} (client? : S → Nat → Option Peer) (screen : S → V)
    (redraw : V → List UInt8) (step : S → Event → S × List (Effect Plan)) (s : S) (ev : Event) :
    S × List (Effect Plan) :=
  ((step s ev).1,
    (step s ev).2 ++
      (match ev with
      | .msg id (.resize ..) =>
        if (client? s id).any (·.attached) then [.send id (.output (redraw (screen (step s ev).1)))]
        else []
      | _ => []))

/-- A wrong transition: `step`, which answers a capture of the screen from a connection attached,
as `client?` finds its record, with the bytes `capture` gives of the screen `screen` observes, in
an output frame, before what `step` answers, as a daemon that answered an attached connection's
capture as any other's would, whose output frame the connection then takes for the session's
output. The headline that clients see the screen is shown to reject it. -/
@[expose]
def capturesAttached {S V Plan : Type} (client? : S → Nat → Option Peer) (screen : S → V)
    (capture : V → List UInt8) (step : S → Event → S × List (Effect Plan)) (s : S) (ev : Event) :
    S × List (Effect Plan) :=
  ((step s ev).1,
    (match ev with
      | .msg id .screen =>
        if (client? s id).any (·.attached) then [.send id (.output (capture (screen s)))] else []
      | _ => []) ++
      (step s ev).2)

/-- A wrong load: `load`, as a new image that takes the old image's exec for its program's exit
would run it: it loads a handoff as the state that exit, of an outcome it does not know
(`.childExited .unknown`), leaves under `step`, so that it resumes a session that ended. The
headline that an ending is told as the protocol says is shown to reject it. -/
@[expose]
def endsOnLoad {S W Plan : Type} (step : S → Event → S × List (Effect Plan))
    (load : List UInt8 → Option (S × W)) (bytes : List UInt8) : Option (S × W) :=
  (load bytes).map fun r => ((step r.1 (.childExited .unknown)).1, r.2)

end Linger.Session

namespace Linger.Session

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

/-- A wrong decision: every write it is asked for waits, in place of any that waited, whether or
not one runs, so that none ever starts. The headline about off-loop writes is shown to reject
it. -/
@[expose]
def Offloop.waitsAlways {R W : Type} (o : Offloop R W) (w : W) : Offloop R W × Option W :=
  ({ o with waiting := some w }, none)

end Linger.Session

namespace Linger.Session.Driver

/-- What a reply says to a driver that never hears that a connection went away or that input was
dropped: every transport effect delivered and every input kept. -/
@[expose]
def unheard {Plan : Type} : (eff : Effect Plan) → Reply eff → Reply eff
  | .send .., _ | .replay .., _ | .close .., _ | .typePty .., _ => false
  | .writePty .., same | .resizePty .., same | .restart .., same | .stopProgram, same | .hangUp,
    same | .checkpoint, same | .dropCheckpoint, same | .finalScreen, same | .dropFinalScreen, same |
    .record _, same | .exit, same | .upgrade .., same => same

/-- A wrong driver: `D`, which never hears that a connection went away or that input was dropped
(`unheard`), as a daemon that ignored a failed write would: it keeps the record of a connection
that hung up. The headline that the driver performs the model is shown to reject it. -/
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

/-- A title cut at a character, as linger cut one through step 563, rather than between glyphs:
its longest start within `Terminal.Vt.Ref.titleCap` bytes of UTF-8, so that the first half of a
flag or a character without its VS16 may end it. -/
@[expose]
def splitTitle (t : String) : String :=
  String.ofList
    (t.toList.take
      (((List.range (t.toList.length + 1)).filter fun n =>
            decide (((t.toList.take n).map Char.utf8Size).sum ≤ Terminal.Vt.Ref.titleCap)).foldl
        max 0))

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

/-- A wrong store: `S`, saving each checkpoint with its terminal's title, as `title` reads it, cut
at a character rather than between glyphs (`splitTitle`) and set as `retitle` sets it, so that the
first half of a flag may end a title that loads. The headline that a saved title loads cut
between glyphs is shown to reject it. -/
@[expose]
def splitsTitles {V : Type} (title : V → String) (retitle : V → String → V) (S : Store V) :
    Store V :=
  { S with save := fun c => S.save { c with vt := retitle c.vt (splitTitle (title c.vt)) } }

/-- A wrong store: `S`, whose loads drop a checkpoint's description, as a reader that forgot the
field would. The headline that every format reads back is shown to reject it. -/
@[expose]
def forgetsDescription {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b =>
      (S.load b).map fun c => { c with fields := c.fields.filter (·.1 != "description") } }

/-- A wrong store: `S`, reading every checkpoint as of its newest format, whatever version its
bytes name, as a reader that never looked at the version would. The headline that every format
reads back is shown to reject it. -/
@[expose]
def versionBlind {V : Type} (S : Store V) : Store V :=
  { S with load := fun b => S.load (b.set! 4 13) }

/-- A wrong store: `S`, refusing every checkpoint of format 5, as a reader that dropped the
layout versions 6 to 11 extend, which version 12 holds after its counts, would. The headline that
every format reads back is shown to reject it. -/
@[expose]
def refusesFive {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b => if b.data.toList.take 5 = [0x4C, 0x4E, 0x47, 0x52, 5] then none else S.load b }

/-- A wrong store: `S`, refusing every checkpoint of format 6, as a reader that dropped the
layout versions 7 to 11 extend, which version 12 holds after its counts, would. The headline that
every format reads back is shown to reject it. -/
@[expose]
def refusesSix {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b => if b.data.toList.take 5 = [0x4C, 0x4E, 0x47, 0x52, 6] then none else S.load b }

/-- A wrong store: `S`, refusing every checkpoint of format 7, as a reader that dropped the
layout versions 8 to 11 extend, which version 12 holds after its counts, would. The headline that
every format reads back is shown to reject it. -/
@[expose]
def refusesSeven {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b => if b.data.toList.take 5 = [0x4C, 0x4E, 0x47, 0x52, 7] then none else S.load b }

/-- A wrong store: `S`, refusing every checkpoint of format 8, as a reader that dropped the
layout versions 9 to 11 extend, which version 12 holds after its counts, would. The headline that
every format reads back is shown to reject it. -/
@[expose]
def refusesEight {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b => if b.data.toList.take 5 = [0x4C, 0x4E, 0x47, 0x52, 8] then none else S.load b }

/-- A wrong store: `S`, refusing every checkpoint of format 9, as a reader that dropped the layout
versions 10 and 11 extend, which version 12 holds after its counts, would. The headline that every
format reads back is shown to reject it. -/
@[expose]
def refusesNine {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b => if b.data.toList.take 5 = [0x4C, 0x4E, 0x47, 0x52, 9] then none else S.load b }

/-- A wrong store: `S`, refusing every checkpoint of format 10, as a reader that dropped the layout
version 11 extends, which version 12 holds after its counts, would. The headline that every format
reads back is shown to reject it. -/
@[expose]
def refusesTen {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b =>
      if b.data.toList.take 5 = [0x4C, 0x4E, 0x47, 0x52, 10] then none else S.load b }

/-- A wrong store: `S`, refusing every checkpoint of format 11, as a reader that dropped the layout
versions 12 and 13 hold after their counts would. The headline that every format reads back is
shown to reject it. -/
@[expose]
def refusesEleven {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b =>
      if b.data.toList.take 5 = [0x4C, 0x4E, 0x47, 0x52, 11] then none else S.load b }

/-- A wrong store: `S`, refusing every checkpoint of format 1, as a reader that dropped the layout
with neither the cursor's shape nor the saved cursors' origin modes would. The headline that every
format reads back is shown to reject it. -/
@[expose]
def refusesOne {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b => if b.data.toList.take 5 = [0x4C, 0x4E, 0x47, 0x52, 1] then none else S.load b }

/-- A wrong store: `S`, refusing every checkpoint of format 2, as a reader that dropped the layout
without the cursor's shape would. The headline that every format reads back is shown to reject
it. -/
@[expose]
def refusesTwo {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b => if b.data.toList.take 5 = [0x4C, 0x4E, 0x47, 0x52, 2] then none else S.load b }

/-- The bytes a checkpoint writes of a count `n`: seven bits at a time, the least significant
first, every byte but the last with its eighth bit set. -/
@[expose]
def countBytes (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (128 + n % 128) :: countBytes (n / 128)
termination_by n
decreasing_by omega

/-- A wrong store: `S`, loading a checkpoint of an older format with the rows of its terminal's
history (`scrollback`) counted as pushed onto it, as the record of this version's format that holds
what `S` loads of it, with the history's length for its count of pushes, loads, as a reader that
took every row it loaded for a row pushed would. The headline that every format reads back is shown
to reject it. -/
@[expose]
def countsHistory {V : Type} (S : Store V) (scrollback : V → List Terminal.Vt.Row) : Store V :=
  { S with
    load := fun b =>
      if formats.any fun v => decide (v < version) && headed v b.data.toList then
        (S.load b).bind fun c =>
          S.load
            ⟨(header version ++ [0] ++ countBytes (scrollback c.vt).length ++ [0, 0] ++
                  (S.save c).data.toList.drop 9).toArray⟩
      else S.load b }

/-- A wrong store: `S`, saving each checkpoint's terminal as it is once `feed` gave it DEL, which
leaves it no character for REP to repeat, as format version 5's writer, which had no place for
it, did. The headline that every format reads back is shown to reject it. -/
@[expose]
def forgetsRepeat {V : Type} (S : Store V) (feed : V → List UInt8 → V) : Store V :=
  { S with save := fun c => S.save { c with vt := feed c.vt [0x7F] } }

/-- A wrong store: `S`, refusing every checkpoint whose bytes are not what saving what it loads
writes, as a reader that refused a record whose cells the emulator holds otherwise, one an emulator
with other widths wrote, would. The headline that every format reads back is shown to reject it. -/
@[expose]
def exacting {V : Type} (S : Store V) : Store V :=
  { S with load := fun b => (S.load b).filter fun c => (S.save c).data == b.data }

/-- A wrong store: `S`, holding every terminal within its bounds, as a store that promised to read
back a checkpoint of any shape would, one whose screen holds more rows than it has among them. The
headline that every format reads back is shown to reject it. -/
@[expose]
def unbounded {V : Type} (S : Store V) : Store V := { S with within := fun _ => true }

/-- A wrong store: `S`, holding no terminal within its bounds, as a store that promised to read
back no checkpoint would, a fresh screen's among them. The headline that every format reads back
is shown to reject it. -/
@[expose]
def outOfBounds {V : Type} (S : Store V) : Store V := { S with within := fun _ => false }

/-- A wrong store: `S`, writing every end record as a running session's, as a session that never
said how it ended would. The headline that what linger says of an ending is what happened is
shown to reject it. -/
@[expose]
def alwaysRunning {V : Type} (S : Store V) : Store V :=
  { S with writeRecord := fun _ => S.writeRecord (.running none) }

/-- A wrong store: `S`, loading `c` from any bytes it reads no checkpoint from, as a reader that
fell back to a checkpoint it kept would. The headline that every format reads back is shown to
reject it. -/
@[expose]
def fallsBack {V : Type} (S : Store V) (c : Ckpt V) : Store V :=
  { S with load := fun b => (S.load b).or (some c) }

/-- A wrong store: `S`, writing every ended program's record as an ending linger did not see, as a
daemon that never reaped its program would. The headline that every format reads back is shown to
reject it. -/
@[expose]
def unreaped {V : Type} (S : Store V) : Store V :=
  { S with
    writeRecord := fun record =>
      match record with
      | .ended _ => S.writeRecord (.ended .unknown)
      | record => S.writeRecord record }

/-- A wrong store: `S`, writing every saved session's record as a running session's, as a daemon
that wrote no record of the signal that stopped it would. The headline that every format reads
back is shown to reject it. -/
@[expose]
def leavesRunning {V : Type} (S : Store V) : Store V :=
  { S with
    writeRecord := fun record =>
      match record with
      | .saved _ => S.writeRecord (.running none)
      | record => S.writeRecord record }

/-- A wrong store: `S`, writing every running session's record as that of a program that exited 0,
as a daemon that presumed its program's success would. The headline that every format reads back
is shown to reject it. -/
@[expose]
def presumesSuccess {V : Type} (S : Store V) : Store V :=
  { S with
    writeRecord := fun record =>
      match record with
      | .running _ => S.writeRecord (.ended (.exited 0))
      | record => S.writeRecord record }

/-- A wrong store: `S`, refusing every checkpoint of format 1 or 2, as a reader that dropped the
formats before the first a handoff ever carried would. The headline that every format reads back
is shown to reject it. -/
@[expose]
def refusesFirst {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b => if headed 1 b.data.toList || headed 2 b.data.toList then none else S.load b }

/-- A wrong store: `S`, loading every checkpoint of format 1 or 2 with the terminal `blank`, as a
reader that kept an older checkpoint's directory and fields but not its screen would. The headline
that every format reads back is shown to reject it. -/
@[expose]
def blanksOld {V : Type} (S : Store V) (blank : V) : Store V :=
  { S with
    load := fun b =>
      if headed 1 b.data.toList || headed 2 b.data.toList then
        (S.load b).map fun c => { c with vt := blank }
      else S.load b }

/-- A wrong store: `S`, but an end record of format 2 publishes what its byte says read by the bits
of format 3, as a reader that took format 2's byte, which said whether output was recent and
whether any arrived unseen, for format 3's would. The headline that every format reads as it meant
then is shown to reject it. -/
@[expose]
def publishesTwo {V : Type} (S : Store V) : Store V :=
  { S with
    published := fun bytes =>
      match bytes with
      | [0x4C, 0x4E, 0x47, 0x45, 2, 0, flags] => S.published [0x4C, 0x4E, 0x47, 0x45, 3, 0, flags]
      | _ => S.published bytes }

/-- A wrong store: `S`, but no end record publishes what its daemon saw, so that a summary asks
every daemon, as a reader from before end records published would. The headline that every
format reads as it meant then is shown to reject it. -/
@[expose]
def neverPublishes {V : Type} (S : Store V) : Store V := { S with published := fun _ => none }

/-- A wrong store: `S`, but a saved session whose end record says a signal ended its program, or
that linger did not see how it ended, is listed as ended, with the status of that outcome, as a
listing that took every outcome for a result would, though an attach runs the session again. The
headline that a listing shows a saved session as an attach finds it is shown to reject it. -/
@[expose]
def listsInterruptedEnded {V : Type} (S : Store V) : Store V :=
  { S with
    savedRow := fun found head =>
      match found with
      | .found bytes =>
        match Record.decode bytes with
        | some (.ended outcome) => (.ended outcome.status.toNat, (S.savedRow found head).2)
        | _ => S.savedRow found head
      | _ => S.savedRow found head }

/-- A wrong store: `S`, but a saved session's row adds no field, so that a listing never says
how its program ended or which signal saved it. The headline that a listing shows a saved
session as an attach finds it is shown to reject it. -/
@[expose]
def listsBare {V : Type} (S : Store V) : Store V :=
  { S with savedRow := fun found head => ((S.savedRow found head).1, []) }

/-- A wrong store: `S`, but an end record whose read failed is listed as no record, resumable, as
a reader that asked whether the file exists, and took every failure of that look for no file,
would. The headline that a listing shows a saved session as an attach finds it is shown to reject
it. -/
@[expose]
def listsFailedAsMissing {V : Type} (S : Store V) : Store V :=
  { S with
    savedRow := fun found head =>
      match found with
      | .failed _ => S.savedRow .missing head
      | _ => S.savedRow found head }

/-- A wrong store: `S`, but a saved session's row never says when its daemon asked for its
checkpoint, as a listing that reads no checkpoint, or one from before checkpoints said when, would.
The headline that a listing shows a saved session as an attach finds it is shown to reject it. -/
@[expose]
def listsUndated {V : Type} (S : Store V) : Store V :=
  { S with savedRow := fun found _ => S.savedRow found [] }

/-- A wrong store: `S`, but the row of a session whose program ended by itself also says when its
daemon asked for its checkpoint, as a listing that dated every row it read a checkpoint for would,
though an attach shows that session's result and discards it. The headline that a listing shows a
saved session as an attach finds it is shown to reject it. -/
@[expose]
def listsEndedDated {V : Type} (S : Store V) : Store V :=
  { S with
    savedRow := fun found head =>
      match S.savedRow found head with
      | (.ended status, fields) =>
        (.ended status,
          fields ++ (S.asked (head.take askedSpan)).toList.map fun t => ("lastsave", toString t))
      | row => row }

/-- A wrong store: `S`, but a daemon's answer never tells that its session ended, as a listing that
took every session whose daemon answers for one that runs would, until the daemon's last writes
land. The headline that a listing shows a session that ended as an attach finds it is shown to
reject it. -/
@[expose]
def tellsRunning {V : Type} (S : Store V) : Store V := { S with told := fun _ => none }

/-- A wrong store: `S`, but every session a daemon's answer tells ended is told kept, so that a
listing would show one its viewer saw end, or a kill discarded, until its daemon's last writes land.
The headline that a listing shows a session that ended as an attach finds it is shown to reject
it. -/
@[expose]
def tellsKept {V : Type} (S : Store V) : Store V :=
  { S with told := fun fields => (S.told fields).map fun left => (left.1, true) }

/-- A wrong store: `S`, but the 1 in the byte of an end record of format 3 publishes progress
under way, as linger build 215 meant it, and no command running, as every later build means it.
The headline that every format reads as it meant then is shown to reject it. -/
@[expose]
def publishesWorking {V : Type} (S : Store V) : Store V :=
  { S with
    published := fun bytes =>
      (S.published bytes).map fun seen =>
        if Record.headed 3 bytes && seen.running then
          { seen with
            running := false, progress := some .indeterminate }
        else seen }

/-- A wrong store: `S`, but the end record of format 2 whose byte is 0, which said that no output
was recent and none arrived unseen, publishes an ask, as a reader that took a quiet session for one
waiting on its user would. The headline that every format reads as it meant then is shown to
reject it. -/
@[expose]
def asksIdleTwo {V : Type} (S : Store V) : Store V :=
  { S with
    published := fun bytes =>
      if bytes = [0x4C, 0x4E, 0x47, 0x45, 2, 0, 0] then
        some { progress := none, running := false, unseen := false, asks := true }
      else S.published bytes }

/-- A wrong store: `S`, but a saved session's end record has a byte more, a 0, as a format that
added a byte without raising its version would, so that every reader decodes it as no record
(`Record.decode`) and answers that the session's ending is unknown. The headline that every format
reads back is shown to reject it. -/
@[expose]
def padsSaved {V : Type} (S : Store V) : Store V :=
  { S with
    writeRecord := fun record =>
      match record with
      | .saved signal => S.writeRecord (.saved signal) ++ [0]
      | record => S.writeRecord record }

/-- A wrong store: `S`, refusing every checkpoint of format 12, the newest older format, as a
reader that dropped the layout version 13 holds after its time would. The headline that every
format reads back is shown to reject it. -/
@[expose]
def refusesTwelve {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b =>
      if b.data.toList.take 5 = [0x4C, 0x4E, 0x47, 0x52, 12] then none else S.load b }

/-- A wrong store: `S`, which reads no time from a checkpoint's first bytes, as a listing that
never told when the checkpoint of a session whose daemon is gone was asked would. The headline that
every format reads back is shown to reject it. -/
@[expose]
def askedBlind {V : Type} (S : Store V) : Store V := { S with asked := fun _ => none }

/-- A wrong store: `S`, saving every checkpoint undated, as a writer that kept no time of its ask
would, so that a listing of a session whose daemon is gone cannot tell how old the state its
checkpoint holds is. The headline that every format reads back is shown to reject it. -/
@[expose]
def savesUndated {V : Type} (S : Store V) : Store V :=
  { S with save := fun c => S.save { c with asked := none } }

/-- A wrong store: `S`, loading every checkpoint of an older format as asked at the epoch, as a
reader that took the time an older format lacks for 0 would. The headline that every format reads
back is shown to reject it. -/
@[expose]
def datesOlder {V : Type} (S : Store V) : Store V :=
  { S with
    load := fun b =>
      if formats.any fun v => decide (v < version) && headed v b.data.toList then
        (S.load b).map fun c => { c with asked := some 0 }
      else S.load b }

/-- A wrong store: `S`, but bytes it reads no time from, as no bytes and the record of an older
format, read as asked at the epoch, as a reader that took a time it could not read for 0 would, so
that a listing would date a session that kept no checkpoint. The headline that every format reads
back is shown to reject it. -/
@[expose]
def datesUnheaded {V : Type} (S : Store V) : Store V :=
  { S with asked := fun b => (S.asked b).orElse fun _ => some 0 }

end Store

end Linger.Session.Checkpoint

namespace Linger.Session

namespace Framing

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

/-- A wrong framing: `P`, which keeps beside `P`'s framing every byte its connection sent, the
frames whose events it gave among them, as a framing that keeps a connection's bytes until it
closes would. The headline that the session hears a connection's messages as its bytes carry them
is shown to reject it. -/
@[expose]
def hoarding (P : Framing) : Framing :=
  { P with
    F := P.F × List UInt8, start := (P.start, []),
    take := fun f chunk => (P.take f.1 chunk, f.2 ++ chunk),
    release := fun f id => (((P.release f.1 id).1, f.2), (P.release f.1 id).2),
    pending := fun f id => P.pending f.1 id, holds := fun f => P.holds f.1,
    fences := fun f id reads =>
      (((P.fences f.1 id reads).1, f.2 ++ reads.headD []), (P.fences f.1 id reads).2) }

end Framing

end Linger.Session

namespace Linger.Session.Start

/-- A wrong reader of a handed environment: `takeEnvironment` without its check of the header, so
that bytes a command cut short read as the entries before the cut. The headline that a start runs
what was asked is shown to reject it. -/
@[expose]
def headless (bytes : ByteArray) : Option (List (List UInt8)) :=
  (nulEnded [] [] bytes.data.toList).bind fun parts => parts.tail?

end Linger.Session.Start

namespace Linger.Session.Upgrade

/-- A wrong answer to whether a binary takes a handoff: yes to any bytes, those no image loads
included. The headline that the take probe answers by the binary's own load is shown to reject
it. -/
@[expose]
def takesAll (_ : List UInt8) : Bool := true

end Linger.Session.Upgrade

namespace Linger.Session.Buf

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

/-- A wrong queue: `Q`, which says it owes nothing whatever it holds, and so weighs each frame it is
offered alone against the cap, as a queue whose count of what it owes never moved would: it holds
input past the cap, and a daemon, which writes a queue only while it owes something, writes the
program none of it. The headline that the program reads exactly the input its queue accepted is
shown to reject it. -/
@[expose]
def uncounted (Q : Queue) : Queue :=
  { Q with
    owed := fun _ => 0, offer := fun cap b frame => Q.offer (cap + Q.owed b) b frame }

/-- A wrong queue: `Q`, which says that every frame fits beside what it owes, so that a session's
worker, which asks before it says a round, tells a client that input was taken which its holder's
program is then owed past the cap. The headline that the program reads exactly the input its queue
accepted is shown to reject it. -/
@[expose]
def admitsAll (Q : Queue) : Queue := { Q with admits := fun _ _ _ => true }

end Queue

end Linger.Session.Buf

namespace Linger.Session.Outbox

variable {V Plan : Type}

/-- A wrong outbox: `X`, which cuts a client as the daemon did before it repainted one that falls
behind: a send of a message that would pass the cap cuts the client. The headline that a client
that falls behind is never cut is shown to reject it. -/
@[expose]
def cutsPast (codec : Wire.Codec) (X : Outbox V Plan) : Outbox V Plan :=
  { X with
    send := fun cap o m =>
      if cap < Outbox.owed X o + (codec.encode m).length then none else X.send cap o m }

/-- A wrong outbox: `X`, which, at the end of the events at hand, drops all it holds when it owes
more than the cap, the replies and notices among it, how the session ended among them, and holds
no restart after what it committed. The headline that a client that falls behind is never cut is
shown to reject it. -/
@[expose]
def dropsHeld (X : Outbox V Plan) : Outbox V Plan :=
  { X with
    mark := fun cap o v =>
      if X.shows o && decide (cap < Outbox.owed X o) then X.owing (X.pending o) (X.shows o)
      else X.mark cap o v }

/-- A wrong outbox: `X`, which drops output that would pass the cap and nothing else, and marks
nothing at the end of the events at hand, so that it goes on with the output after what it
dropped as though its client had been written it, and never repaints. The headline that a client
that falls behind is never cut is shown to reject it. -/
@[expose]
def resumes (codec : Wire.Codec) (X : Outbox V Plan) : Outbox V Plan :=
  { X with
    send := fun cap o m =>
      if
          X.shows o && Outbox.output m &&
            decide (cap < Outbox.owed X o + (codec.encode m).length) then
        some o
      else X.send cap o m
    mark := fun _ o _ => o }

/-- A wrong outbox: `X`, which marks the end of the events at hand under a cap as large as what it
owes, so that it drops no output and what it owes a client that does not read grows without bound.
The headline that a client that falls behind is never cut is shown to reject it. -/
@[expose]
def hoards (X : Outbox V Plan) : Outbox V Plan :=
  { X with mark := fun _ o v => X.mark (Outbox.owed X o) o v }

/-- A wrong outbox: `X`, under which the daemon reads a client's requests however many replies it
holds for it, so that a client that writes requests and reads no reply has it hold replies without
bound. The headline that a client that falls behind is never cut is shown to reject it. -/
@[expose]
def readsAll (X : Outbox V Plan) : Outbox V Plan := { X with reads := fun _ _ => true }

/-- A wrong outbox: `X`, which tells a restart's client nothing of what it missed: once it commits
a restart's first frame, it drops the message that tells what the client missed of the history
(`Outbox.missed`) of the terminal's counts (`pushes`, `takes`) and its replay's history
(`history`), so that a client that mirrors the history cannot tell which rows of the repaint
entered it while the client fell behind. The headline that a client that falls behind is never cut
is shown to reject it. -/
@[expose]
def uncounted {R : Type} (codec : Wire.Codec) (pushes takes : V → Nat) (history : V → Array R)
    (X : Outbox V Plan) : Outbox V Plan :=
  { X with
    fill := fun at? step o =>
      (X.fill at? step o).map fun o' =>
        match at?, (X.held o).head? with
        | some v, some (.restart (some counts)) =>
          X.advance o' (codec.encode (Outbox.missed pushes takes history counts v)).length
        | _, _ => o' }

/-- A wrong outbox: `X`, which tells a restart's client nothing of the terminal's size: once it
commits the first frame of a restart that holds no counts, which took the place of a repaint, it
drops the message that tells its client the size (`Outbox.sized`), `cols` columns by `rows` rows,
of the terminal its repaint shows, so that a client with no size of its own lays the repaint out at
a size it does not show. The headline that a client that falls behind is never cut is shown to
reject it. -/
@[expose]
def unsized (codec : Wire.Codec) (cols rows : V → Nat) (X : Outbox V Plan) : Outbox V Plan :=
  { X with
    fill := fun at? step o =>
      (X.fill at? step o).map fun o' =>
        match at?, (X.held o).head? with
        | some v, some (.restart none) =>
          X.advance o' (codec.encode (Outbox.sized cols rows v)).length
        | _, _ => o' }

/-- A wrong outbox: `X`, which a restart of a client that follows the session's terminal at its
size leaves as it is, so that the client lays the screen out at the size it was shown, after the
terminal's size changed. The headline that a client that falls behind is never cut is shown to
reject it. -/
@[expose]
def unrestarting (X : Outbox V Plan) : Outbox V Plan := { X with restart := fun o _ => o }

/-- A wrong outbox: `X`, which a write gets somewhere whenever it owes anything, as the daemon asked
to write before it told the two apart: while a restart waits for the end of a string the program is
within, the daemon asks to write what no fill commits, and turns for nothing until the string ends.
The headline that a client that falls behind is never cut is shown to reject it. -/
@[expose]
def asksWhileOwing (X : Outbox V Plan) : Outbox V Plan := { X with ready := fun _ o => X.busy o }

/-- A wrong outbox: `X`, which a write gets somewhere only while it holds bytes it committed, so
that the daemon, once it wrote those, never asks to write what the outbox holds after them. The
headline that a client that falls behind is never cut is shown to reject it. -/
@[expose]
def asksOnlyCommitted (X : Outbox V Plan) : Outbox V Plan :=
  { X with ready := fun _ o => !(X.pending o).isEmpty }

/-- A wrong outbox: `X`, which a write gets somewhere only once it wrote all it committed, so that
the daemon never asks to write the rest of a frame the client's socket took part of. The headline
that a client that falls behind is never cut is shown to reject it. -/
@[expose]
def asksOnlyFresh (X : Outbox V Plan) : Outbox V Plan :=
  { X with ready := fun at? o => X.ready at? o && (X.pending o).isEmpty }

end Linger.Session.Outbox

namespace Linger.Session.Names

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

/-- The files a sweep removes that takes an ID for named as `named'` says, and is otherwise
`swept`: a wrong sweep's. -/
@[expose]
def sweptBy (named' : Table → String → Bool) (t : Table) (held replaced : List String)
    (files : List Migrate.File) (_ : Contents) : List Migrate.File :=
  files.filter fun f =>
    (Migrate.File.id f).any fun id => !held.contains id && (replaced.contains id || !named' t id)

/-- A sweep of the names directory `N` that removes, of what a read of the names directory and the
listings of the state directory found, what `sweep'` says of the names table and the files they
found whole, and none otherwise: a wrong sweep's, where `sweep'` is wrong. -/
@[expose]
def sweepWhole (N : Directory)
    (sweep' : Table → List String → List String → List Migrate.File → Contents → List Migrate.File)
    (read : Read) (held replaced : List String) (listing : Listing) (contents : Contents) :
    List Migrate.File :=
  ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => sweep' t held replaced files contents).getD
    []

/-- A prune of the names directory `N` that removes, of what a read of the names directory and the
listings of the state directory found, each entry `prune'` does not keep of the names table and the
files they found whole, and none otherwise: a wrong prune's, where `prune'` is wrong. -/
@[expose]
def pruneWhole (N : Directory) (prune' : Table → List String → List Migrate.File → Table)
    (read : Read) (held : List String) (listing : Listing) : Table :=
  ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => t.removeAll (prune' t held files)).getD
    []

/-- The files the listings of the state directory found, taking a listing that failed for one that
found no file, as a sweep's listing did. -/
@[expose]
def listed : Listing → List Migrate.File
  | [] => []
  | (dir, .found names) :: rest =>
    names.map (fun name => ({ dir := dir, name := name } : Migrate.File)) ++ listed rest
  | _ :: rest => listed rest

/-- The `k`th name a migrated session may take, as `candidate` gives it, but cut at a character
rather than between glyphs: the longest start of the name as a title shows it whose UTF-8 leaves
room within `Target.Name.maxBytes` for `-` and the digits of `k`, so that the first half of a flag
may end it. -/
@[expose]
def splitCandidate (name : String) (k : Nat) : String :=
  if k < 2 then Target.Name.shown name
  else
    String.ofList
        ((Target.Name.shown name).toList.take
          (((List.range ((Target.Name.shown name).toList.length + 1)).filter fun n =>
                decide
                  ((((Target.Name.shown name).toList.take n).map Char.utf8Size).sum ≤
                    Target.Name.maxBytes - 1 - (toString k).length)).foldl
            max 0)) ++
      "-" ++
      toString k

/-- `migrateFrom`, but each entry whose name holds a bidirectional control takes the first of its
candidates cut at a character (`splitCandidate`) not in use: a wrong load's walk. -/
@[expose]
def migrateSplitFrom (ids : List String) (done : Table) : Table → Table
  | [] => done
  | e :: rest =>
    if holdsBidi e.1 then
      migrateSplitFrom ids
        (done ++
          [((((List.range ((done ++ e :: rest).length + ids.length + 1)).map fun i =>
                        splitCandidate e.1 (i + 1)).find?
                    fun c => !inUse ids (done ++ e :: rest) c).getD
                (Target.Name.shown e.1),
              e.2)])
        rest
    else migrateSplitFrom ids (done ++ [e]) rest

/-- `relinkFrom`, but each orphan starts from what `base` says of what its record says and its ID,
and takes the first of the names it may take that `taken'` does not take in the table and the
entries before it: a wrong walk's, where `base` or `taken'` is wrong. -/
@[expose]
def relinkWalk (base : Carried → String → String) (taken' : Table → String → Bool)
    (ids : List String) (carried : String → Carried) (t done : Table) : List String → Table
  | [] => done
  | id :: rest =>
    relinkWalk base taken' ids carried t
      (done ++
        [((((List.range ((t ++ done).length + ids.length + 2)).map fun i =>
                      relinkCandidate (base (carried id) id) (i + 1)).find?
                  fun c => !taken' (t ++ done) c).getD
              (base (carried id) id),
            id)])
      rest

/-- The name a re-link starts from, as `relinkBase` gives it, but the digits of the ID without its
first character for every record that carries no name, a key's too, so that a key `bar` becomes
`ar`: a wrong re-link's. -/
@[expose]
def relinkBaseDigits (carried : Carried) (id : String) : String :=
  match carried with
  | .name name => name
  | _ => String.ofList (id.toList.drop 1)

/-- The name a re-link starts from, as `relinkBase` gives it, but every digit of a fresh ID, however
many it has, uncut: a wrong re-link's. -/
@[expose]
def relinkBaseUncut (carried : Carried) (id : String) : String :=
  match carried with
  | .name name => name
  | _ => if decide (Target.Name.Valid id) then id else String.ofList (id.toList.drop 1)

/-- What a sweep read of the bytes of the files whose bytes it reads, but each name record, at the
top of the state directory, whose bytes hold no name taken for one whose read failed, and every
other file as it was read: a wrong sweep's reads. -/
@[expose]
def undecodableFailed (contents : Contents) : Contents :=
  contents.map fun c =>
    (c.1,
      match c.2 with
      | .found bytes =>
        if
            c.1.dir == "" && c.1.name.endsWith ".name" &&
              Carried.of (.found bytes) == .undecodable then
          .failed ""
        else .found bytes
      | found => found)

/-- The least of the names that lead to the session with ID `id` by an entry of `entries`, if any:
the name a wrong sweep writes its record with. -/
@[expose]
def leastOf (entries : Table) (id : String) : Option String :=
  leastName (entries.filterMap fun e => if e.2 == id then some e.1 else none)

namespace Directory

/-- A wrong directory: `N`, but a rename refuses once it has waited a second for the names lock
another rename holds, as long as a loaded host makes that rename take. The headline that no
verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def locksBriefly (N : Directory) : Directory := { N with lockWaitMs := 1000 }

/-- A wrong directory: `N`, but a rename waits an hour for the names lock another rename holds
before it refuses, so that a rename behind a hung one says so an hour later. The headline that
each wait is the one linger states rejects it. -/
@[expose]
def locksForAnHour (N : Directory) : Directory := { N with lockWaitMs := 3600000 }

/-- A wrong directory: `N`, but a process takes a lock a daemon holds for one an offline reader
holds, and so waits for it until its deadline, as a wait that cannot tell a holder that lets the
lock go from one that holds it for its life does. The headline that no wait waits for a daemon
rejects it. -/
@[expose]
def waitsOutOwner (N : Directory) : Directory :=
  { N with onLock := fun holder expired => N.onLock (holder.map fun _ => .transient) expired }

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

/-- A wrong directory: `N`, but an ID that no entry holds shows as itself whenever it is a key, even
when an entry has since taken that name, as `Names.nameOf` would without its look at the entries'
names, so that two sessions show as one name. The headline that a name leads to an ID exactly when
the ID shows as that name is shown to reject it. -/
@[expose]
def unguarded (N : Directory) : Directory :=
  { N with nameOf := fun t id => ((t.find? (·.2 == id)).map (·.1)).orElse fun _ => N.nameOf [] id }

/-- A wrong directory: `N`, but a name leads only to its entry's ID and an ID shows only as its
entry's name, so that a session whose ID is its name, as a session a key names is, cannot be
reached by its name. The headline that with no entries every name leads to its check is shown to
reject it, as is the one that no record outlives every name that leads to its session. -/
@[expose]
def entriesOnly (N : Directory) : Directory :=
  { N with
    resolve := fun t name => t.lookup name
    nameOf := fun t id => (t.find? (·.2 == id)).map (·.1) }

/-- A wrong directory: `N`, but a rename writes the new name's entry and keeps the old one's, so
that the session's ID is in the table twice. The headline that a rename keeps the table one linger
keeps is shown to reject it. -/
@[expose]
def keepsOld (N : Directory) : Directory := { N with rename := fun t _ new id => (new, id) :: t }

/-- A wrong directory: `N`, but a rename drops every entry that holds the old name, as an ID too, so
that it drops the entry of the session whose ID is that name, which a rename gave another name. The
headline that a rename leaves every other name where it led is shown to reject it. -/
@[expose]
def dropsId (N : Directory) : Directory :=
  { N with rename := fun t old new id => (new, id) :: t.filter (fun e => e.1 != old && e.2 != old) }

/-- A wrong directory: `N`, but a start reserves its name under an empty ID before it has its fresh
one, and leaves the reservation behind its entry, so that the table holds the name twice. The
headline that a start's claim keeps the table one linger keeps is shown to reject it. -/
@[expose]
def reserving (N : Directory) : Directory :=
  { N with claim := fun t name id => (name, id) :: (name, "") :: t }

/-- A wrong directory: `N`, but a start that claims a name drops, as stale, the entry of the session
whose ID is that name, which a rename gave another name, so that the name it was given leads
elsewhere. The headline that a start's claim leaves every other name where it led is shown to
reject it. -/
@[expose]
def evicting (N : Directory) : Directory :=
  { N with claim := fun t name id => (name, id) :: t.filter (fun e => e.2 != name) }

/-- A wrong directory: `N`, but a name's entry is in the file of the name itself, as every entry was
before names were clean text, so that a name that is no key reads back from no entry file. The
headline that a usable name reads back from its entry file is shown to reject it. -/
@[expose]
def unspelled (N : Directory) : Directory := { N with entryFile := fun name => name }

/-- A wrong directory: `N`, but a process that holds a session's socket lock acts as its owner,
whatever it holds of the checkpoint lock. The headline that no two processes enter leases that
share a resource is shown to reject it. -/
@[expose]
def socketOnly (N : Directory) : Directory := { N with enters := fun socket _ => socket }

/-- A wrong directory: `N`, but a process that holds both of a session's locks never acts as its
owner, so that every start and every offline read fails. The headline that a process acts as a
session's owner exactly when it holds both its locks is shown to reject it. -/
@[expose]
def neverEnters (N : Directory) : Directory := { N with enters := fun _ _ => false }

/-- A wrong directory: `N`, but a process that lets a name's locks go leaves every lock file. The
headline that a release keeps only the locks a record still holds is shown to reject it. -/
@[expose]
def keepsLocks (N : Directory) : Directory := { N with release := fun records _ => records }

/-- A wrong directory: `N`, but a file whose name begins with `-` holds no entry, as a reader that
took every such word for an option would, so that a key that begins with `-`, which a client of
`serve` may give, reads back from no entry file. The headline that the names directory reads as
every linger wrote it is shown to reject it. -/
@[expose]
def dashless (N : Directory) : Directory :=
  { N with
    entryName := fun file => if file.toList.head? = some '-' then none else N.entryName file }

/-- A wrong directory: `N`, but every entry is in the file of `=` and the file `N` puts it in, and
only a file that begins with `=` holds one, so that every name reads back from the file this
directory puts its entry in, and an entry an older linger wrote in the file of a key, as every
linger has, holds none. The headline that each names directory an older linger left reads as the
table its sessions had is shown to reject it. -/
@[expose]
def prefixed (N : Directory) : Directory :=
  { N with
    entryFile := fun name => "=" ++ N.entryFile name
    entryName := fun file =>
      match file.toList with
      | '=' :: rest => N.entryName (String.ofList rest)
      | _ => none }

/-- A wrong directory: `N`, but an entry's bytes hold an ID only when it is a fresh one, so that the
entry of a session whose ID is the key it was started under, which a rename gave another name,
leads nowhere. The headline that the names directory reads as every linger wrote it is shown to
reject it. -/
@[expose]
def freshOnly (N : Directory) : Directory :=
  { N with idOf := fun bytes => (N.idOf bytes).filter fun id => id.toList.head? = some '.' }

/-- A wrong directory: `N`, but an entry's bytes end in a newline, as a line of text does, and hold
an ID only when they do, so that every ID reads back from the bytes this directory writes, and an
entry an older linger wrote, with no newline, as every linger has, leads nowhere. The headline that
each names directory an older linger left reads as the table its sessions had is shown to reject
it. -/
@[expose]
def newlined (N : Directory) : Directory :=
  { N with
    entryBytes := fun id => N.entryBytes id ++ [10]
    idOf := fun bytes => if bytes.getLast? = some 10 then N.idOf bytes.dropLast else none }

/-- A wrong directory: `N`, but an entry's bytes hold an ID only when they are its UTF-8 exactly,
so that an entry a person wrote with `echo`, which ends the ID with a newline, leads nowhere. The
headline that the names directory reads as every linger wrote it is shown to reject it. -/
@[expose]
def untrimmed (N : Directory) : Directory :=
  { N with idOf := fun bytes => (N.idOf bytes).filter fun id => id.toUTF8.data.toList == bytes }

/-- A wrong directory: `N`, but a command's load leaves the table as the directory holds it, so
that a session an older linger named with a bidirectional control keeps that name. The headline
that the names directory reads as every linger wrote it is shown to reject it. -/
@[expose]
def keepsBidi (N : Directory) : Directory := { N with migrate := fun _ t => t }

/-- A wrong directory: `N`, but a command's load drops each entry whose name holds a
bidirectional control, so that the session it led to, whose ID is fresh, has no name left. The
headline that the names directory reads as every linger wrote it is shown to reject it. -/
@[expose]
def dropsMigrated (N : Directory) : Directory :=
  { N with migrate := fun _ t => t.filter fun e => !holdsBidi e.1 }

/-- A wrong directory: `N`, but a command's load moves each entry whose name holds a bidirectional
control to that name as a title shows it (`Target.Name.shown`), whatever already has that name, so
that two entries hold one name. The headline that the names directory reads as every linger wrote
it is shown to reject it. -/
@[expose]
def takesInUse (N : Directory) : Directory :=
  { N with
    migrate := fun _ t => t.map fun e => if holdsBidi e.1 then (Target.Name.shown e.1, e.2) else e }

/-- A wrong directory: `N`, but a command's load moves each entry whose name holds a bidirectional
control to the first of its candidates not in use, each cut at a character rather than between
glyphs (`splitCandidate`), so that the first half of a flag may end the name it takes. The headline
that the names directory reads as every linger wrote it is shown to reject it. -/
@[expose]
def splitsMigrated (N : Directory) : Directory :=
  { N with migrate := fun ids t => migrateSplitFrom ids [] t }

/-- A wrong directory: `N`, but a migration takes no live process for a holder of a session's lock,
as one that tries no lock would, so that it moves the files of a session an older linger's daemon
still runs and writes. The headline that a migration moves each session ID whole is shown to
reject it. -/
@[expose]
def movesHeld (N : Directory) : Directory :=
  { N with
    relocate := fun old target => N.relocate (old.map fun g => { g with held := false }) target }

/-- A wrong directory: `N`, but a migration reads nothing of the state directory it moves to, so
that it moves a session onto the files a session there holds and gives it the names a session
there goes by. The headline that a migration moves each session ID whole is shown to reject it. -/
@[expose]
def overwrites (N : Directory) : Directory :=
  { N with relocate := fun old _ => N.relocate old { files := [], ids := [], names := [] } }

/-- A wrong directory: `N`, but a migration removes the records of a session whose files or ID the
state directory it moves to already holds, as one that takes them for a leftover copy would. The
headline that a migration moves each session ID whole is shown to reject it. -/
@[expose]
def removesRecords (N : Directory) : Directory :=
  { N with
    relocate := fun old target =>
      { N.relocate old target with
        removes :=
          (N.relocate old target).removes ++
            (old.filter fun g => !g.held && g.blocked target).flatMap (·.records) } }

/-- A wrong directory: `N`, but a migration moves only the files of the state directory itself and
leaves a session's logs, locks and names entries behind, so that the old place's table leads its
names to an ID that left. The headline that a migration moves each session ID whole is shown to
reject it. -/
@[expose]
def leavesBehind (N : Directory) : Directory :=
  { N with
    relocate := fun old target =>
      { N.relocate old target with
        moves := (N.relocate old target).moves.filter (·.dir == ""), names := [] } }

/-- A wrong directory: `N`, but a migration leaves in the old place each session that goes by a
name the target already goes by, as a name or an ID, where only an older linger run without HOME
reaches it. The headline that a migration moves each session ID whole is shown to reject it. -/
@[expose]
def strands (N : Directory) : Directory :=
  { N with
    relocate := fun old target =>
      N.relocate (old.filter fun g => !g.names.any target.taken.contains) target }

/-- A wrong directory: `N`, but a migration that gives a session the second of its name's
candidates (`candidate`) gives it that candidate cut at a character rather than between glyphs
(`splitCandidate`), so that the first half of a flag may end the name it takes. The headline that
a migration moves each session ID whole is shown to reject it. -/
@[expose]
def splitsMoved (N : Directory) : Directory :=
  { N with
    relocate := fun old target =>
      { N.relocate old target with
        names :=
          (N.relocate old target).names.map fun p =>
            (p.1, if p.2 = candidate p.1 2 then splitCandidate p.1 2 else p.2) } }

/-- A wrong directory: `N`, but a sweep removes nothing, as no command swept before, so that the
records of a session a rename replaced outlive it, and come back under a key that named them once
that key is free. The headline that no record outlives every name that leads to its session is
shown to reject it. -/
@[expose]
def sweepsNothing (N : Directory) : Directory := { N with sweep := fun _ _ _ _ _ => [] }

/-- A wrong directory: `N`, but a sweep takes no live process for a holder of a session's lock, so
that it removes the files of a session whose daemon still runs, or that a start is giving its
name. The headline that no record outlives every name that leads to its session is shown to
reject it. -/
@[expose]
def sweepsHeld (N : Directory) : Directory :=
  { N with
    sweep := sweepWhole N fun t _ replaced files contents => swept t [] replaced files contents }

/-- A wrong directory: `N`, but a sweep takes an ID for named only where an entry leads to it, so
that it removes the files of every session whose name is its ID, as a key's is. The headline that
no record outlives every name that leads to its session is shown to reject it. -/
@[expose]
def sweepsKeys (N : Directory) : Directory :=
  { N with sweep := sweepWhole N (sweptBy fun t id => t.any (·.2 == id)) }

/-- A wrong directory: `N`, but a sweep takes every key for named, one an entry has taken as its
name too, so that the log and the lock files of a session that left no record stay under a key a
start took, and come back under it when the entry moves on. The headline that no record outlives
every name that leads to its session is shown to reject it. -/
@[expose]
def keepsShadowed (N : Directory) : Directory :=
  { N with
    sweep := sweepWhole N (sweptBy fun t id => t.any (·.2 == id) || decide (Target.Name.Valid id)) }

/-- A wrong directory: `N`, but a sweep takes an ID for named only where it is a key no entry has
as its name, so that it removes the files of every session an entry leads to, a renamed one's and
a fresh ID's. The headline that no record outlives every name that leads to its session is shown
to reject it. -/
@[expose]
def sweepsEntered (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N (sweptBy fun t id => decide (Target.Name.Valid id) && !t.any (·.1 == id)) }

/-- A wrong directory: `N`, but a sweep also removes every file it cannot tell the session of, such
as one a person keeps among the logs. The headline that no record outlives every name that leads
to its session is shown to reject it. -/
@[expose]
def sweepsStrays (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files _ =>
        files.filter fun f =>
          (Migrate.File.id f).all fun id =>
            !held.contains id && (replaced.contains id || !named t id) }

/-- A wrong directory: `N`, but a sweep leaves a session's log and reports, so that its log
outlives it. The headline that no record outlives every name that leads to its session is shown
to reject it. -/
@[expose]
def keepsLogs (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files contents =>
        (swept t held replaced files contents).filter (·.dir != "logs") }

/-- A wrong directory: `N`, but a sweep takes no account of the sessions a rename replaced, so that
a rename onto the name of an ended session whose ID is a key leaves its records, which the key
leads to again once the entry is gone. The headline that no record outlives every name that leads
to its session is shown to reject it. -/
@[expose]
def keepsReplaced (N : Directory) : Directory :=
  { N with sweep := sweepWhole N fun t held _ files contents => swept t held [] files contents }

/-- A wrong directory: `N`, but a prune removes nothing, as no command pruned before, so that the
entry a start gave a fresh ID outlives the start that started nothing, and keeps that ID's lock
files with it. The headline that no name outlives its session is shown to reject it. -/
@[expose]
def prunesNothing (N : Directory) : Directory := { N with prune := fun _ _ _ => [] }

/-- A wrong directory: `N`, but a prune takes no live process for a holder of a session's lock, so
that it removes the entry of a session that a start is giving its name before its first save. The
headline that no name outlives its session is shown to reject it. -/
@[expose]
def prunesHeld (N : Directory) : Directory :=
  { N with prune := pruneWhole N fun t _ files => pruned t [] files }

/-- A wrong directory: `N`, but a prune takes no record of the state directory for a session's, so
that it removes the entry of a session that ended or was saved, and `wait` and `resume` lose its
name. The headline that no name outlives its session is shown to reject it. -/
@[expose]
def prunesRecorded (N : Directory) : Directory :=
  { N with prune := pruneWhole N fun t held _ => pruned t held [] }

/-- A wrong directory: `N`, but a prune takes a session's lock files and its log for records, as
well as its checkpoint and its end record: `<id>.lock` at the top of the state directory, as where
it holds the sockets too, `<id>.lock` and `<id>.daemon` in `.locks` and `<id>.log` in `logs`, so
that the entry of a start that started nothing stays with the files it left. The headline that no
name outlives its session is shown to reject it. -/
@[expose]
def keepsOnFiles (N : Directory) : Directory :=
  { N with
    prune :=
      pruneWhole N fun t held files =>
        t.filter fun e =>
          there held files e.2 ||
            [(⟨"", e.2 ++ ".lock"⟩ : Migrate.File), ⟨".locks", e.2 ++ ".lock"⟩,
                  ⟨".locks", e.2 ++ ".daemon"⟩, ⟨"logs", e.2 ++ ".log"⟩].any
              files.contains }

/-- A wrong directory: `N`, but a prune asks of an entry's name what it should ask of its ID, so
that it removes the entry of a renamed session that runs. The headline that no name outlives its
session is shown to reject it. -/
@[expose]
def prunesByName (N : Directory) : Directory :=
  { N with prune := pruneWhole N fun t held files => t.filter fun e => there held files e.1 }

/-- A wrong directory: `N`, but a sweep reads the names table of the entries it could read, leaving
out one it could not read or whose bytes hold no ID, and takes a names directory it could not list
for one that holds none, so that a power cut that left an entry without its ID, or a failure to read
one, takes the files of the session it led to. The headline that no record outlives every name that
leads to its session is shown to reject it. -/
@[expose]
def sweepsUnread (N : Directory) : Directory :=
  { N with
    sweep := fun read held replaced listing contents =>
      ((filesOf listing).toOption.map fun files =>
            swept (readable N read) held replaced files contents).getD
        [] }

/-- A wrong directory: `N`, but a sweep takes a listing of the state directory that failed for one
that found no file, and removes the files of the listings that did not fail. The headline that no
record outlives every name that leads to its session is shown to reject it. -/
@[expose]
def sweepsUnlisted (N : Directory) : Directory :=
  { N with
    sweep := fun read held replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.map fun t =>
            swept t held replaced (listed listing) contents).getD
        [] }

/-- A wrong directory: `N`, but a prune reads the names table of the entries it could read, leaving
out one it could not read or whose bytes hold no ID, and prunes it. The headline that no name
outlives its session is shown to reject it. -/
@[expose]
def prunesUnread (N : Directory) : Directory :=
  { N with
    prune := fun read held listing =>
      ((filesOf listing).toOption.map fun files =>
            (readable N read).filter fun e => !there held files e.2).getD
        [] }

/-- A wrong directory: `N`, but a prune takes a listing of the state directory that failed for one
that found no file, as one that read every failure of a look as no file did, so that it removes the
entry of every saved session no process holds a lock of. The headline that no name outlives its
session is shown to reject it. -/
@[expose]
def prunesUnlisted (N : Directory) : Directory :=
  { N with
    prune := fun read held listing =>
      ((wholeOf N.entryName N.idOf read).toOption.map fun t =>
            t.filter fun e => !there held (listed listing) e.2).getD
        [] }

/-- A wrong directory: `N`, but a change places an entry before its bytes reach the device, as a
start's creation did, so that a crash may leave the entry empty, leading its name nowhere. The
headline that a name outlives a crash once its change returned is shown to reject it. -/
@[expose]
def linksUnflushed (N : Directory) : Directory :=
  { N with flushes := { N.flushes with bytes := false } }

/-- A wrong directory: `N`, but a change never flushes the directory, as a rename's move and a
prune's removal did, so that a crash may take back the entry a change placed or the removal of
one. The headline that a name outlives a crash once its change returned is shown to reject it. -/
@[expose]
def dirUnflushed (N : Directory) : Directory :=
  { N with flushes := { N.flushes with directory := false } }

/-- A wrong directory: `N`, but a sweep removes the records of every ID no name leads to, an
orphan's included, as linger's sweep did, so that an entry a crash, a bug or a person lost costs
its session its checkpoint and its end record. The headline that no record outlives every name that
leads to its session, but an orphan's, is shown to reject it. -/
@[expose]
def sweepsOrphans (N : Directory) : Directory := { N with sweep := sweepWhole N (sweptBy named) }

/-- A wrong directory: `N`, but a sweep tells no orphan whose records it keeps and cannot re-link,
so that a session no name leads to whose name record a newer linger wrote, or a read could not
read, goes unseen. The headline that a sweep tells exactly the orphans whose records it keeps and
cannot re-link is shown to reject it. -/
@[expose]
def tellsNoOrphans (N : Directory) : Directory := { N with orphans := fun _ _ _ _ => [] }

/-- A wrong directory: `N`, but a read leads a name whose entry it could not read, or whose entry
holds no ID, where it leads in the entries it could read, as a command's read of the names table
did, so that a command takes a name a crash left without its ID for one that leads nowhere, or to
the key it spells, and may start a new session under it. The headline that no command takes a name
it cannot read for one that leads nowhere is shown to reject it. -/
@[expose]
def unreadAsAbsent (N : Directory) : Directory :=
  { N with lookup := fun read _ name => .leads (N.resolve (readable N read) name) }

/-- A wrong directory: `N`, but a read that could not list the names directory leads every name as
one that found no names directory does, as one that took every failure of a look for no file did.
The headline that no command takes a name it cannot read for one that leads nowhere is shown to
reject it. -/
@[expose]
def unlistedAsMissing (N : Directory) : Directory :=
  { N with
    lookup := fun read record name =>
      match read with
      | .failed _ => N.lookup .missing record name
      | read => N.lookup read record name }

/-- A wrong directory: `N`, but a listing of every session tells no entry of the names directory
its read could not read, as linger's listing did, which left such an entry out, so that a person
never learns that its name exists. The headline that no command takes a name it cannot read for
one that leads nowhere, and no listing drops it unseen, is shown to reject it. -/
@[expose]
def tellsNoUnread (N : Directory) : Directory := { N with unread := fun _ => [] }

/-- A wrong directory: `N`, but a sweep re-links no orphan, as linger's sweep did, which kept an
orphan's records and told its ID, so that a session whose entry a crash, a bug or a person lost is
reached by no name, though its records carry the one that led to it. The headline that each orphan
is re-linked to the name its records carry is shown to reject it. -/
@[expose]
def relinksNothing (N : Directory) : Directory := { N with relinks := fun _ _ _ _ => [] }

/-- A wrong directory: `N`, but a re-link gives an orphan the name its records carry even where
another session holds that name now, so that two sessions go by one name, or the one that holds it
loses it. The headline that each orphan is re-linked to the name its records carry, or to the first
of its candidates no session holds, is shown to reject it. -/
@[expose]
def relinksTaken (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              (relinkable t replaced files contents).map fun id =>
                (relinkCandidate (relinkBase (carriedIn files contents id) id) 1, id)).getD
        [] }

/-- A wrong directory: `N`, but a sweep re-links every orphan whose name record it may act on and
that holds more than a dismissed end record, one whose records are not there too, as the ID a
start claimed before it places its entry, which holds a lock file alone, so that the start's entry
and the re-link's both lead to one ID. The headline that each orphan is re-linked, but none whose
records are not there, is shown to reject it. -/
@[expose]
def relinksUnkept (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              relinkFrom (idsIn files) (carriedIn files contents) (Names.migrate (idsIn files) t) []
                (relinkOrder files contents
                  ((idsIn files).filter fun id =>
                    orphan t (carriedIn files contents) replaced id &&
                      !(carriedIn files contents id).unreadable &&
                      !dismissedOnly files contents id))).getD
        [] }

/-- A wrong directory: `N`, but a sweep keeps every file of an orphan that holds only a dismissed
end record, as linger's sweep did, so that what a kill discarded stays, under no name, until a
person removes it. The headline that no record outlives every name that leads to its session, but
an orphan's that holds more than a dismissed end record, is shown to reject it. -/
@[expose]
def keepsDismissed (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files contents =>
        files.filter fun f =>
          (Migrate.File.id f).any fun id =>
            !held.contains id &&
              (replaced.contains id || !linked t (carriedIn files contents) id) &&
              !(orphan t (carriedIn files contents) replaced id &&
                  ((carriedIn files contents id).unreadable || there [] files id)) }

/-- A wrong directory: `N`, but a sweep drops every orphan that holds an end record and no
checkpoint, whatever its end record says, so that the record and the final screen of a session
whose program exited, which an attach shows, go with its lost entry. The headline that no record
outlives every name that leads to its session, but an orphan's that holds more than a dismissed end
record, is shown to reject it. -/
@[expose]
def dropsEnded (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files contents =>
        files.filter fun f =>
          (Migrate.File.id f).any fun id =>
            !held.contains id &&
              (replaced.contains id || !linked t (carriedIn files contents) id) &&
              !(orphan t (carriedIn files contents) replaced id &&
                  ((carriedIn files contents id).unreadable ||
                    files.contains ⟨"", id ++ ".ckpt"⟩)) }

/-- A wrong directory: `N`, but a sweep writes no name record, as linger's sweep did, so that a
session an older linger started never carries its name, and one whose entry goes is reached by no
name. The headline that a sweep writes the record of every entry whose ID's record does not carry
its name is shown to reject it. -/
@[expose]
def writesNoRecords (N : Directory) : Directory := { N with records := fun _ _ _ _ => [] }

/-- A wrong directory: `N`, but a sweep takes no account of the name a session's records carry, as
linger's sweep did, so that the log, the lock files and the name record of a session whose ID is a
key a rename gave another name stay once its other records went, and the key leads to them again.
The headline that no record outlives every name that leads to its session, as its records carry
it, is shown to reject it. -/
@[expose]
def shadowsCarried (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files contents =>
        files.filter fun f =>
          (Migrate.File.id f).any fun id =>
            !held.contains id && (replaced.contains id || !named t id) &&
              !(orphan t (fun _ => .absent) replaced id && keptWhole files contents id) }

/-- A wrong directory: `N`, but a sweep takes a name record whose read failed for none, so that it
removes every file of an orphan whose checkpoint and end record are not there, its log and its name
record included, though that record may carry its name. The headline that no record outlives every
name that leads to its session, and none goes for a name its read could not see, is shown to reject
it. -/
@[expose]
def sweepsUnreadRecords (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files contents =>
        swept t held replaced files
          (contents.map fun c =>
            (c.1,
              match c.2 with
              | .failed _ => .missing
              | found => found)) }

/-- A wrong directory: `N`, but a read leads a key no entry has to the session whose ID it is,
whatever that session's name record carries, as a command's read did, so that a key a rename took
from a session reaches it again once its new name's entry broke, and a kill of the key ends the
session the person named otherwise, or a start of the key attaches to it. The headline that no
command takes a key for a session a rename named otherwise is shown to reject it. -/
@[expose]
def keysUnchecked (N : Directory) : Directory :=
  { N with lookup := fun read _ name => N.lookup read .missing name }

/-- A wrong directory: `N`, but a read takes a name record it could not read for none, so that a
key leads to the session whose ID it is though that record may carry another name. The headline
that no command takes a key for a session a rename named otherwise is shown to reject it. -/
@[expose]
def recordUnreadAsAbsent (N : Directory) : Directory :=
  { N with
    lookup := fun read record name =>
      N.lookup read
        (match record with
        | .failed _ => .missing
        | found => found)
        name }

/-- A wrong directory: `N`, but a listing shows a session by the name it shows in the table,
whatever its name record carries, as linger's listing did, so that it shows a session by a key that
leads a command elsewhere. The headline that no listing shows a session by a key a rename took from
it is shown to reject it. -/
@[expose]
def showsUnchecked (N : Directory) : Directory := { N with shows := fun t _ id => N.nameOf t id }

/-- A wrong directory: `N`, but a name record holds the name's UTF-8 alone, with no header, as a
names entry holds its ID, so that no reader can tell its format from a newer linger's, nor a
record from a file a person wrote. The headline that the names directory reads as every linger
that kept one wrote it is shown to reject it. -/
@[expose]
def recordsHeadless (N : Directory) : Directory :=
  { N with recordBytes := fun name => name.toUTF8.data.toList }

/-- A wrong directory: `N`, but a sweep takes a key whose record carries no other name for named
though an entry took the key as its name, as the statements first sent took it, so that it removes
every file of a session whose name a start took while its entry was lost, as where an older linger
renamed it away and its entry went before this one wrote its record. The headline that no record
outlives every name that leads to its session, but an orphan's, is shown to reject it. -/
@[expose]
def sweepsTakenKeys (N : Directory) : Directory :=
  { N with
    sweep :=
      sweepWhole N fun t held replaced files contents =>
        files.filter fun f =>
          (Migrate.File.id f).any fun id =>
            !held.contains id &&
              (replaced.contains id || !linked t (carriedIn files contents) id) &&
              !(!replaced.contains id &&
                  !(decide (Target.Name.Valid id) && keeps (carriedIn files contents id) id) &&
                  !t.any (·.2 == id) &&
                  keptWhole files contents id) }

/-- A wrong directory: `N`, but a re-link of a session whose record carries no name starts from the
digits of its ID without its first character, a key's too (`relinkBaseDigits`), so that a session
whose key is `bar` is re-linked as `ar`, a name it never had. The headline that each orphan is
re-linked to the name its records carry, or to its key, is shown to reject it. -/
@[expose]
def relinksDigits (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              relinkWalk relinkBaseDigits (taken (idsIn files) (carriedIn files contents))
                (idsIn files) (carriedIn files contents) (Names.migrate (idsIn files) t) []
                (relinkable t replaced files contents)).getD
        [] }

/-- A wrong directory: `N`, but a re-link takes a name for taken as a load's migration does
(`inUse`), every key whose session's files are there, one whose record carries another name and
so leads nowhere too, so that a session re-linked to such a key takes it with `-2` for no session
that holds it. The headline that each orphan is re-linked to the name its records carry, where no
session holds it, is shown to reject it. -/
@[expose]
def relinksAroundRenamed (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              relinkWalk relinkBase (inUse (idsIn files)) (idsIn files) (carriedIn files contents)
                (Names.migrate (idsIn files) t) [] (relinkable t replaced files contents)).getD
        [] }

/-- A wrong directory: `N`, but a re-link of a session whose name record holds no name re-links it
not, taking that record for one it cannot read, so that a session whose record a failing disk or a
person damaged, and whose entry went, has no way in. The
headline that each orphan is re-linked to the name its records carry, or to its key or its ID's
digits where they hold none, is shown to reject it. -/
@[expose]
def strandsUndecodable (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      N.relinks read replaced listing (undecodableFailed contents) }

/-- A wrong directory: `N`, but a sweep re-links an orphan whose name record a newer linger wrote,
or a read could not read, under its key or its ID's digits, so that the name that record may carry
is lost to a name this linger made up. The headline that each orphan is re-linked, but none whose
record it may not act on, is shown to reject it. -/
@[expose]
def relinksNewer (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              relinkFrom (idsIn files) (carriedIn files contents) (Names.migrate (idsIn files) t) []
                (relinkOrder files contents
                  ((idsIn files).filter fun id =>
                    orphan t (carriedIn files contents) replaced id &&
                      keptWhole files contents id))).getD
        [] }

/-- A wrong directory: `N`, but a sweep writes the name record of a session whose record a newer
linger wrote, or a read could not read, so that this linger overwrites a record it cannot read.
The headline that a sweep writes no record it may not act on is shown to reject it. -/
@[expose]
def recordsOverNewer (N : Directory) : Directory :=
  { N with
    records := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              (sortIds (idsIn files)).filterMap fun id =>
                (leastOf (Names.migrate (idsIn files) t ++ relinked t replaced files contents)
                      id).bind
                  fun name =>
                  if carriedIn files contents id != .name name then some (id, name) else none).getD
        [] }

/-- A wrong directory: `N`, but a sweep writes each entry's name record with the name the names
directory holds, not as a load migrates it, so that a name that holds a bidirectional control is
copied into a new record, which no reader takes. The headline that a sweep writes each record with
the name a load migrates is shown to reject it. -/
@[expose]
def recordsUnmigrated (N : Directory) : Directory :=
  { N with
    records := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              (sortIds (idsIn files)).filterMap fun id =>
                (leastOf (t ++ relinked t replaced files contents) id).bind fun name =>
                  if
                      carriedIn files contents id != .name name &&
                        !(carriedIn files contents id).unreadable then
                    some (id, name)
                  else none).getD
        [] }

/-- A wrong directory: `N`, but a sweep makes the writes of what its first look found, without the
names lock, whether or not it could take the lock, so that a read that missed an entry a rename was
moving re-links its session under its old name, leaving two entries that lead to it, and a stale
read writes back a name a rename replaced. The headline that a sweep makes only the writes of what
it read holding the names lock is shown to reject it. -/
@[expose]
def writesUnlocked (N : Directory) : Directory :=
  { N with writes := fun first _ => writesOf N first }

/-- A wrong directory: `N`, but a sweep starts each write it has left, however long it has held the
names lock, so that on a host whose writes stall a listing writes on for minutes after its rows and
a rename that waits for the lock refuses. The headline that a sweep starts no write once `sweepMs`
has passed since it took the lock is shown to reject it. -/
@[expose]
def writesPastDeadline (N : Directory) : Directory :=
  { N with nextWrite := fun _ _ left => left.head?.map fun w => (w, left.tail) }

/-- A wrong directory: `N`, but a name record is placed by a rename that may not replace, as an
entry is, so that once a session has a record no write changes it, and a rename's record keeps the
name it moved from. The headline that a name outlives a crash once its change returned, and a
record is written whole, is shown to reject it. -/
@[expose]
def recordsUnreplaced (N : Directory) : Directory := { N with recordCall := .renameNew }

/-- A wrong directory: `N`, but a read takes a name record a newer linger wrote for one that holds
no name, so that a command says a record a newer linger reads is damaged, and a person may discard
it. The headline that no command takes a key it cannot read for one that leads anywhere, and names
a newer linger's record as newer, is shown to reject it. -/
@[expose]
def newerAsDamaged (N : Directory) : Directory :=
  { N with
    lookup := fun read record name =>
      match N.lookup read record name with
      | .unread (.recordNewer id _) => .unread (.recordUndecodable id)
      | found => found }

/-- A wrong directory: `N`, but a sweep starts writes until what a rename waits for the names lock
has passed since it took the lock (`lockWaitMs`), not `sweepMs`, so that a rename that began to
wait as the sweep took the lock refuses while the sweep still writes. The headline that a sweep
starts no write once `sweepMs` has passed since it took the lock is shown to reject it. -/
@[expose]
def writesToLockWait (N : Directory) : Directory :=
  { N with nextWrite := writeWithin Names.lockWaitMs }

/-- A wrong directory: `N`, but a sweep tells the re-links of what its first look found, without
the names lock, as linger's sweep did, whether or not it placed them, so that a sweep that could
not take the lock, or whose re-link failed or gave way to a start, tells a name that leads nowhere,
or elsewhere. The headline that a sweep tells each re-link it placed, of the reads it took holding
the lock, and none it did not place, is shown to reject it. -/
@[expose]
def tellsFirstLook (N : Directory) : Directory :=
  { N with
    told := fun first held outcomes =>
      { N.told first held outcomes with
        relinked := N.relinks first.read [] first.listing first.contents } }

/-- A wrong directory: `N`, but a sweep tells no write that failed, so that a re-link, a record or
a removal a full disk or a failing one kept from being made goes unseen. The headline that each
write a sweep planned is made, gives way to a start untold, or is told once is shown to reject
it. -/
@[expose]
def tellsNoFailures (N : Directory) : Directory :=
  { N with told := fun first held outcomes => { N.told first held outcomes with failed := [] } }

/-- A wrong directory: `N`, but a sweep tells no write it did not start, as `sweepMs` had passed,
so that a write a stalled host kept back goes unseen until a later sweep makes it, if one does. The
headline that each write a sweep planned is made, gives way to a start untold, or is told once is
shown to reject it. -/
@[expose]
def tellsNoneLeft (N : Directory) : Directory :=
  { N with told := fun first held outcomes => { N.told first held outcomes with left := [] } }

/-- A wrong directory: `N`, but a sweep tells a write that gave way to a start as one that failed,
so that a start in progress, whose lock or entry a removal or a re-link met, is told as a failure.
The headline that a write that gives way to a start is not told is shown to reject it. -/
@[expose]
def tellsYielded (N : Directory) : Directory :=
  { N with
    told := fun first held outcomes =>
      N.told first held (outcomes.map fun o => if o == .yielded then .failed "" else o) }

/-- A wrong directory: `N`, but a sweep re-links orphans in the order the listings of the state
directory found their files, not in the order of re-links (`relinkOrder`), so that which of two
sessions whose records carry one name takes it rests on the order a file system lists its files
in. The headline that the order the listings found the files in changes none of a sweep's writes
is shown to reject it. -/
@[expose]
def relinksInListingOrder (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              relinkFrom (idsIn files) (carriedIn files contents) (Names.migrate (idsIn files) t) []
                ((idsIn files).filter fun id =>
                  orphan t (carriedIn files contents) replaced id &&
                    !(carriedIn files contents id).unreadable &&
                    keptWhole files contents id)).getD
        [] }

/-- A wrong directory: `N`, but a re-link of a session whose record carries no name and whose ID is
no key starts from every digit of its fresh ID (`relinkBaseUncut`), so that an ID of more digits
than a key holds leads to a name no key spells, and one longer than a name may be. The headline
that each orphan is re-linked to the name its records carry, or to its key or its ID's digits cut
to a key's length, is shown to reject it. -/
@[expose]
def relinksUncut (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              relinkWalk relinkBaseUncut (taken (idsIn files) (carriedIn files contents))
                (idsIn files) (carriedIn files contents) (Names.migrate (idsIn files) t) []
                (relinkable t replaced files contents)).getD
        [] }

/-- A wrong directory: `N`, but a sweep writes the name record of each entry's session with that
entry's name, so that of two entries that lead to one session, as a crash between a rename's steps
may leave, each sweep writes the record with the name the last sweep did not, and no sweep writes
nothing. The headline that a sweep over what a sweep's writes left writes nothing is shown to
reject it. -/
@[expose]
def recordsEachEntry (N : Directory) : Directory :=
  { N with
    records := fun read replaced listing contents =>
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files =>
              (Names.migrate (idsIn files) t ++ relinked t replaced files contents).filterMap
                fun e =>
                if
                    (idsIn files).contains e.2 && carriedIn files contents e.2 != .name e.1 &&
                      !(carriedIn files contents e.2).unreadable then
                  some (e.2, e.1)
                else none).getD
        [] }

/-- A wrong directory: `N`, but a command's load migrates the names table over the IDs of the
sessions whose checkpoint or end record the top of the state directory holds, not over the ID of
every file the listings found, as a sweep does, so that the load may move a name that holds a
bidirectional control to the key of a session that holds only its lock files, which the sweep
takes as in use, and the two disagree on where the name leads. The headline that a load and a
sweep migrate the names table over one set of IDs is shown to reject it. -/
@[expose]
def migratesOverRecords (N : Directory) : Directory :=
  { N with sessionIds := fun files => (idsIn files).filter fun id => there [] files id }

/-- A wrong directory: `N`, but a sweep re-links over a read of the names directory that failed as
over one that found no entry, so that a listing a failing disk cut short gives every session a
second name. The headline that no session gains a name or loses a file to a listing that missed
what its directory holds is shown to reject it. -/
@[expose]
def relinksUnread (N : Directory) : Directory :=
  { N with
    relinks := fun read replaced listing contents =>
      N.relinks
        (match read with
        | .failed _ => .found []
        | read => read)
        replaced listing contents }

/-- A wrong directory: `N`, but a rename that replaces a session moves the entry before it forgets
the session's end record, as linger's rename did, so that a crash between the move and the sweep
leaves the session it replaced an orphan whose end record is there, which the next sweep re-links
under its ID's digits, bringing back a session the rename replaced. The headline that a session a
rename replaced never comes back, wherever the rename stopped, is shown to reject it. -/
@[expose]
def replacesUnforgotten (N : Directory) : Directory :=
  { N with replaces := [.unname, .place, .sweep] }

/-- A wrong directory: `N`, but a rename that replaces a session forgets it and sweeps it and moves
no entry, so that the new name, its entry gone with the session, leads nowhere, and the old one
still leads to the session it was to rename. The headline that a rename that replaced a session
leaves the names table a rename leaves is shown to reject it. -/
@[expose]
def replacesUnmoved (N : Directory) : Directory := { N with replaces := [.forget, .sweep] }

end Directory

end Linger.Session.Names

namespace Linger.Session.Takeover

/-- A wrong takeover: it stops the process the socket's peer names, proving nothing of it, though
SO_PEERCRED names whichever process called listen(2), whose ID may since name another. The
headline that an upgrade carries the session over rejects it. -/
@[expose]
def trustsPid : List Bool → Next := nextIn (order.drop 4)

/-- A wrong takeover: it stops a process whatever its user. The headline that an upgrade carries
the session over rejects it. -/
@[expose]
def anyUser : List Bool → Next := nextIn (order.erase .user)

/-- A wrong takeover: it stops the daemon before it proves that the daemon holds its program's
terminal, so that it may stop a process that is not the session's daemon. The headline that an
upgrade carries the session over rejects it. -/
@[expose]
def anyTerminal : List Bool → Next := nextIn (order.erase .terminal)

/-- A wrong takeover: it takes the daemon's descriptors before it stops it, while the daemon still
reads its master and may reap its program. The headline that an upgrade carries the session over
rejects it. -/
@[expose]
def takesEarly : List Bool → Next :=
  nextIn
    [.user, .listener, .parent, .terminal, .state, .take, .stop, .pin, .recheck, .match, .ready,
      .kill]

/-- A wrong takeover: it ends the daemon before it takes its descriptors, so that the master's last
descriptor closes and the program hears SIGHUP. The headline that an upgrade carries the session
over rejects it. -/
@[expose]
def killsFirst : List Bool → Next :=
  nextIn
    [.user, .listener, .parent, .terminal, .state, .stop, .pin, .recheck, .kill, .take, .match,
      .ready]

/-- A wrong takeover: it gives up after a failed step without continuing the daemon it stopped,
which then stays stopped, its session frozen. The headline that an upgrade carries the session
over rejects it. -/
@[expose]
def leavesStopped (passed : List Bool) : Next :=
  match next passed with
  | .resume => Next.quit
  | n => n

/-- A wrong takeover: it continues the daemon after a failed step before the stop too, though it
did not stop it, so that it wakes a process another stopped. The headline that an upgrade carries
the session over rejects it. -/
@[expose]
def continuesOthers (passed : List Bool) : Next :=
  match next passed with
  | .quit => .resume
  | n => n

/-- A wrong takeover: it gives up at once, as linger did before it took a session over from a
daemon that hands nothing over, which left the session unreachable. The headline that an upgrade
carries the session over rejects it. -/
@[expose]
def givesUp : List Bool → Next := fun _ => .quit

/-- A wrong takeover: it ends the daemon before it holds all it serves the session with, reading
them once the daemon has ended, as linger did before it read them first, so that a daemon lock it
cannot take or a name it cannot read then leaves the program with no daemon, and the master's last
descriptor, closing as the takeover gives up, ends it. The headline that an upgrade carries the
session over rejects it. -/
@[expose]
def readsLate : List Bool → Next :=
  nextIn
    [.user, .listener, .parent, .terminal, .state, .stop, .pin, .recheck, .take, .match, .kill,
      .ready]

end Linger.Session.Takeover

namespace Linger.Session

/-- A wrong part for what a session's daemon listens on: the sockets `listens` lists, and TCP port
8080 besides, as a daemon that served its session over the network would listen on. The headline
that linger listens on no IP port rejects it. -/
@[expose]
def listensTcp (listens : String → String → List Os.Listen.Endpoint) (dir id : String) :
    List Os.Listen.Endpoint := listens dir id ++ [.tcp 8080]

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

/-- A wrong process: a daemon cuts a connection off once it has drained it for three seconds,
though a client a loaded host slows takes longer to read what it is owed. The headline that no
verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def drainsBriefly (P : Process) : Process := { P with drainTimeoutMs := 3000 }

/-- A wrong process: a starting daemon waits an hour for its name's locks before it gives up its
start, so that a start whose locks a hung process holds says so an hour later. The headline that
each wait is the one linger states rejects it. -/
@[expose]
def claimsForAnHour (P : Process) : Process := { P with claimWaitMs := 3600000 }

/-- A wrong process: a daemon waits an hour for each probe of the binary an upgrade names, so that
an upgrade to a binary that hangs is refused an hour later. The headline that each wait is the one
linger states rejects it. -/
@[expose]
def probesForAnHour (P : Process) : Process := { P with probeMs := 3600000 }

/-- A wrong process: a look whose answer decides whether a daemon begins waits an hour for a daemon
that answers nothing, so that a `start` of a name a hung daemon holds says so an hour later. The
headline that each wait is the one linger states rejects it. -/
@[expose]
def repliesForAnHour (P : Process) : Process := { P with replyMs := 3600000 }

/-- A wrong process: a daemon waits an hour for each part of the environment a command hands it,
so that a daemon whose command stopped as it handed it gives up an hour later. The headline that
each wait is the one linger states rejects it. -/
@[expose]
def handedForAnHour (P : Process) : Process := { P with handedWaitMs := 3600000 }

/-- A wrong process: a daemon lets a connection it closes drain for an hour, and every connection
once the session has ended, so that a client that reads nothing keeps an ended session's daemon,
and its name, an hour. The headline that each wait is the one linger states rejects it. -/
@[expose]
def drainsForAnHour (P : Process) : Process := { P with drainTimeoutMs := 3600000 }

/-- A wrong process: a command takes the loss of its connection before the daemon answered for the
daemon's answer, as linger did, so that one that comes as its session ends says that the connection
was lost, or that a session that ended is live. The headline that each wait is the one linger states
rejects it. -/
@[expose]
def losesAnswers (P : Process) : Process :=
  { P with again := fun look => P.again look && look != .lost }

/-- A wrong process: a command gives up on a daemon that answered nothing within one look, as linger
did after ten seconds, so that what it answers of a daemon a loaded host slows, or one SIGSTOP
stopped, is how slow it was. The headline that each wait is the one linger states rejects it. -/
@[expose]
def givesUpOnSilence (P : Process) : Process :=
  { P with again := fun look => P.again look && look != .silent }

/-- A wrong process: a command gives up on a daemon whose queue of connections is full, as one
nonblocking connect read alone would, so that `kill` and an attach take a live session's daemon for
none. The headline that each wait is the one linger states rejects it. -/
@[expose]
def givesUpOnQueues (P : Process) : Process :=
  { P with again := fun look => P.again look && look != .busy }

/-- A wrong process: a command asks again whatever its look heard, so that one that names a session
no daemon answers for never answers. The headlines that each wait is the one linger states and that
a kill waits for its program and for nothing else reject it. -/
@[expose]
def asksForever (P : Process) : Process := { P with again := fun _ => true }

/-- A wrong process: an attach client reads a whole read of its terminal however much it holds that
its connection has not taken, so that a daemon that reads nothing leaves it holding all a person
types, without bound. The headline that linger bounds what it holds rejects it. -/
@[expose]
def readsAhead (P : Process) : Process := { P with attachRoom := fun _ => Attach.readCap }

/-- A wrong process: its daemon takes every connection that comes, however many it holds, so that
it has no descriptor left for its saves. The headline that linger bounds what it holds rejects
it. -/
@[expose]
def admitsAll (P : Process) : Process := { P with admits := fun _ => maxClients }

/-- A wrong process: its daemon lets no connection go, so that once as many commands wait for its
session's end as it holds connections, no other command reaches the session, a kill among them. The
headline that linger bounds what it holds rejects it. -/
@[expose]
def letsNone (P : Process) : Process := { P with lets := fun _ => [] }

/-- A wrong process: its daemon lets go of the connections past half of what it holds whatever they
do, a person's attach among them. The headline that linger bounds what it holds rejects it. -/
@[expose]
def letsAny (P : Process) : Process :=
  { P with lets := fun peers => (peers.drop (maxClients / 2)).map (·.id) }

/-- A wrong process: its daemon listens on what `P`'s lists, and TCP port 8080 besides
(`Session.listensTcp`). The headline that linger listens on no IP port rejects it. -/
@[expose]
def listensTcp (P : Process) : Process := { P with listens := Session.listensTcp P.listens }

/-- A wrong process: its daemon listens on nothing and is bound to nothing, so that no client
connects to a session and nothing can be attached, listed, killed or sent to. The headline that a
session's daemon listens on its two sockets rejects it. -/
@[expose]
def listensNothing (P : Process) : Process := { P with listens := fun _ _ => [] }

/-- A wrong process: a start comes to what `P`'s comes to as though no saved session held the
name, so that it takes a saved session's name. The headline that a session has at most one owner
rejects it. -/
@[expose]
def ignoresSaved (P : Process) : Process :=
  { P with result := fun heard _ fails => P.result heard false fails }

/-- A wrong process: a start comes to what `P`'s comes to as though no daemon answered for a name
whose daemon said that its session ended, so that it takes a name that daemon holds for its last
writes, which would land on the new session's files. The headline that a session has at most one
owner rejects it. -/
@[expose]
def takesEnding (P : Process) : Process :=
  { P with
    result := fun heard saved fails =>
      P.result (if heard = .ended then .nobody else heard) saved fails }

/-- A wrong process: a start comes to what `P`'s comes to as though a daemon that said that its
session ended answered for a live one, so that it says that the ended session runs. The headline
that a session has at most one owner rejects it. -/
@[expose]
def endingRuns (P : Process) : Process :=
  { P with
    result := fun heard saved fails =>
      P.result (if heard = .ended then .live else heard) saved fails }

/-- A wrong process: an ask of a daemon's `info` whose connection was lost, or silent, before the
daemon answered tells of a live session, so that a start just after a session ended says that it
runs, where its daemon was only letting the name go. The headline that a session has at most one
owner rejects it. -/
@[expose]
def lostIsLive (P : Process) : Process :=
  { P with heard := fun look => some ((P.heard look).getD .live) }

/-- A wrong process: a look at a name's socket whose connect failed because its queue of
connections was full comes to what one no daemon took does, so that a start that holds the name's
locks takes the name from the daemon that listens there, as a stopped one's queue fills, and a
listing removes its socket. The headline that a session has at most one owner rejects it. -/
@[expose]
def busyAbsent (P : Process) : Process :=
  { P with unreached := fun failure => if failure = .busy then .absent else P.unreached failure }

/-- A wrong process: a look at a socket whose queue of connections was full tells that no daemon
answers for the name, though its listener lives. The headline that a session has at most one owner
rejects it. -/
@[expose]
def busyNobody (P : Process) : Process :=
  { P with heard := fun look => if look = .busy then some .nobody else P.heard look }

/-- A wrong process: its daemon refreshes its files' times only every three days, so that a
cleaner of XDG_RUNTIME_DIR, which takes what has aged six hours, takes a live daemon's sockets and
its socket lock. The headline that a live daemon's files outlast the cleaners rejects it. -/
@[expose]
def unrefreshed (P : Process) : Process := { P with refreshMs := 3 * 24 * 60 * 60 * 1000 }

/-- A wrong process: its daemon never refreshes its files' times. The headline that a live
daemon's files outlast the cleaners rejects it. -/
@[expose]
def neverRefreshes (P : Process) : Process := { P with refreshDue := fun _ _ => false }

/-- A wrong process: its daemon's poll waits for an event however long that takes, past the next
refresh of its files' times. The headline that a live daemon's files outlast the cleaners rejects
it. -/
@[expose]
def sleepsPastRefresh (P : Process) : Process := { P with pollTimeout := fun _ _ => -1 }

/-- A wrong process: its daemon refreshes the times of its locks and not of its sockets, which a
cleaner of XDG_RUNTIME_DIR then takes. The headline that a live daemon's files outlast the
cleaners rejects it. -/
@[expose]
def refreshesLocksOnly (P : Process) : Process :=
  { P with
    refreshed := fun sockets state id =>
      [sockets ++ "/" ++ id ++ ".lock", state ++ "/.locks/" ++ id ++ ".lock",
        state ++ "/.locks/" ++ id ++ ".daemon"] }

/-- A wrong process: a resume comes to what `P`'s comes to as though no daemon answered for a name
whose daemon said that its session ended, so that it runs the saved session's program again while
that daemon still holds the name for its last writes, which land on the resumed session's files.
The headline that a session has at most one owner rejects it. -/
@[expose]
def resumesEnding (P : Process) : Process :=
  { P with
    resumes := fun heard saved => P.resumes (if heard = .ended then .nobody else heard) saved }

/-- A wrong process: a resume comes to what `P`'s comes to as though no daemon answered for a live
session, so that it runs that session's program a second time, beside the daemon that owns it.
The headline that a session has at most one owner rejects it. -/
@[expose]
def resumesLive (P : Process) : Process :=
  { P with
    resumes := fun heard saved => P.resumes (if heard = .live then .nobody else heard) saved }

/-- A wrong process: a resume of a name no session holds comes to what `P`'s comes to as though a
saved session held it, so that it starts a fresh session where `resume` runs only a saved one again.
The headline that a session has at most one owner rejects it. -/
@[expose]
def resumesFresh (P : Process) : Process :=
  { P with resumes := fun heard saved => P.resumes heard (saved || heard = .nobody) }

/-- A wrong process: its daemon runs a request's program whether it took the request's ticket or
not. The headline that a session has at most one owner rejects it. -/
@[expose]
def alwaysRuns (P : Process) : Process := { P with runs := fun _ => true }

/-- A wrong process: its daemon never runs a request's program, whoever took the request's
ticket, so that linger starts nothing and a command that asked for a program answers that it does
not run. The headline that a session has at most one owner rejects it. -/
@[expose]
def neverRuns (P : Process) : Process := { P with runs := fun _ => false }

/-- A wrong process: its daemon starts a session's program only once a save on disk holds the
session, so that a start waits for the disk, however long a save takes, and a session whose save
fails, as one on a full disk does, starts nothing. The headline that a session has at most one
owner rejects it. -/
@[expose]
def awaitsSave (P : Process) : Process := { P with begins := fun saved => saved }

/-- A wrong process: its daemon never begins a session's program, whether a save on disk holds the
session or not, so that linger starts nothing. The headline that a session has at most one owner
rejects it. -/
@[expose]
def neverBegins (P : Process) : Process := { P with begins := fun _ => false }

/-- A wrong process: its daemon keeps nothing of a request whose program did not run, even when no
command took its report, so that nothing tells an ending no command told. The headline that every
ending is told once rejects it. -/
@[expose]
def prunesUntold (P : Process) : Process := { P with keeps := fun _ => false }

/-- A wrong process: a start reads a look at a name's checkpoint that failed as no file, as one that
took every failure of `stat` for no file did, so that a start whose look an error cut short starts
a new session over the saved one. The headline that a start never replaces a saved session rejects
it. -/
@[expose]
def unreadAsUnsaved (P : Process) : Process :=
  { P with saved := fun found => some (decide (found = .found ())) }

/-- A wrong process: its daemon places a new session's first checkpoint by a rename that replaces,
as its begin fence did, so that a checkpoint a look missed is lost to the new session's. The
headline that a start never replaces a saved session rejects it. -/
@[expose]
def firstReplaces (P : Process) : Process := { P with firstSave := .replace }

/-- A wrong process: its daemon keeps the records of a request whose program did not run even once
the command that asked took its report and told the ending, so that the name, its end record and its
log tell it again. The headline that every ending is told once rejects it. -/
@[expose]
def keepsTold (P : Process) : Process := { P with keeps := fun _ => true }

/-- A wrong process: the command that asked for a program answers that it runs, whatever
happened. The headline that a session has at most one owner rejects it. -/
@[expose]
def claimsStarted (P : Process) : Process := { P with answer := fun _ _ => .started }

/-- A wrong process: a command whose daemon took its request and did not say, within its waits,
whether the program runs answers that it does not, where that daemon may yet run it. The headline
that a session has at most one owner rejects it. -/
@[expose]
def deniesUntold (P : Process) : Process :=
  { P with answer := fun took said => if said.isNone then .notStarted else P.answer took said }

/-- A wrong process: the command that asked for a program says that it cannot tell whether the
program runs, whatever it knows. The headline that a session has at most one owner rejects it. -/
@[expose]
def neverTells (P : Process) : Process := { P with answer := fun _ _ => .unknown }

/-- A wrong process: a start gives its program the command's own `LINGER_` variables too, ahead of
the environment `P`'s gives, so that a linger the program runs reads the command's `LINGER_DIR`
and takes the command's session for its own. The headline that a session's program starts with
exactly the environment asked for rejects it. -/
@[expose]
def keepsLingers (P : Process) : Process :=
  { P with
    programEnv := fun id notify command =>
      command.filter (fun entry => "LINGER_".toUTF8.data.toList.isPrefixOf (Start.nameOf entry)) ++
        P.programEnv id notify command }

/-- A wrong process: a start gives its program the command's `TERM` too, ahead of the environment
`P`'s gives, so that the program reads the terminal the command ran in, which linger is not. The
headline that a session's program starts with exactly the environment asked for rejects it. -/
@[expose]
def keepsTerm (P : Process) : Process :=
  { P with
    programEnv := fun id notify command =>
      command.filter (fun entry => Start.nameOf entry == "TERM".toUTF8.data.toList) ++
        P.programEnv id notify command }

/-- A wrong process: a start leaves out each entry of the command's environment that holds no `=`,
as a reader of names and values does, so that its program misses an entry the command had. The
headline that a session's program starts with exactly the environment asked for rejects it. -/
@[expose]
def dropsMalformed (P : Process) : Process :=
  { P with
    programEnv := fun id notify command =>
      P.programEnv id notify (command.filter fun entry => entry.contains 61) }

/-- A wrong process: a start leaves out each entry of the command's environment that is not UTF-8,
as a reader of text does, so that its program misses a path in another encoding the command had.
The headline that a session's program starts with exactly the environment asked for rejects
it. -/
@[expose]
def dropsUnreadable (P : Process) : Process :=
  { P with
    programEnv := fun id notify command =>
      P.programEnv id notify
        (command.filter fun entry => (String.fromUTF8? entry.toByteArray).isSome) }

/-- A wrong process: a daemon reads a variable naming a path that is not UTF-8, of the entries its
command handed it, as unset, as linger's did before, so that such a SHELL starts `sh`. The headline
that every environment variable linger reads means what its standard says rejects it. -/
@[expose]
def readsUnreadableAsUnset (P : Process) : Process :=
  { P with
    varOf := fun entries name =>
      match P.varOf entries name with
      | .unreadable => .unset
      | read => read }

/-- A wrong process: a start leaves its program ignoring the signals the command ignored. The
headline that a start runs what was asked rejects it. -/
@[expose]
def inheritsIgnored (P : Process) : Process :=
  { P with
    reset := { dispositions := false, mask := true, descriptors := true, hugePages := true } }

/-- A wrong process: a start leaves its program with the opt-out of transparent huge pages its
daemon holds. The headline that a start runs what was asked rejects it. -/
@[expose]
def keepsHugePagesOff (P : Process) : Process :=
  { P with reset := { Start.cleanReset with hugePages := false } }

/-- A wrong process: what `info` reports of a start names its directory alone. The headline that a
start runs what was asked rejects it. -/
@[expose]
def dirOnly (P : Process) : Process :=
  { P with metadata := fun _ _ _ _ dir _ => [("start_dir", dir)] }

/-- A wrong process: a start runs the command through the session's shell, `-c` and its words
joined by spaces, as tmux does, so that the shell splits and expands again the words linger passes
verbatim. The headline that a start runs what was asked rejects it. -/
@[expose]
def throughShell (P : Process) : Process :=
  { P with
    programOf := fun shell argv =>
      if argv.isEmpty then (shell, #[]) else (shell, #["-c", " ".intercalate argv]) }

/-- A wrong process: the record of a session started new says that the command line started it,
whatever client's request did, as a daemon that passed the command line's name where the request's
client belongs would. The headline that a start runs what was asked rejects it. -/
@[expose]
def cliOnly (P : Process) : Process := { P with started := fun _ => [("started_by", "cli")] }

/-- A wrong process: its first kill already ends the program by force, as a kill that gave the
program no time to save its work would. The headline that linger ends no program by itself rejects
it. -/
@[expose]
def forcesFirst (P : Process) : Process := { P with stop := fun _ => .force }

/-- A wrong process: every kill hangs the program up, however many there were, so that no kill ever
ends a program that ignores SIGHUP. The headline that linger ends no program by itself rejects
it. -/
@[expose]
def neverForces (P : Process) : Process := { P with stop := fun _ => .hangUp }

/-- A wrong process: it tells the end of a program a kill asked to end as the program's own, so that
a session a person killed is kept. The headline that linger ends no program by itself rejects it. -/
@[expose]
def forgetsKill (P : Process) : Process :=
  { P with programEnd := fun _ outcome => .childExited outcome }

/-- A wrong process: it tells every end of its program as one a kill asked for, so that the result
of a program that ended by itself is discarded unseen. The headline that linger ends no program by
itself rejects it. -/
@[expose]
def killedAlways (P : Process) : Process :=
  { P with programEnd := fun _ outcome => .stopped outcome }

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

/-- A wrong process: every off-loop write its daemon asks for waits, though none runs
(`Offloop.waitsAlways`), so that no checkpoint after the boot's and no end record is ever written.
The headline about what linger bounds rejects it. -/
@[expose]
def waitsAlways (P : Process) : Process := { P with ask := Offloop.waitsAlways }

/-- A wrong process: an upgrade's exec keeps the listening socket and the pty alone, and drops the
connections, the signal pipe and the locks. The headline that an upgrade carries the session over
rejects it. -/
@[expose]
def dropsConns (P : Process) : Process := { P with kept := fun w => [w.listenFd, w.ptyFd] }

/-- A wrong process: an upgrade proceeds whatever the binary's probe answered. The headline that an
upgrade carries the session over rejects it. -/
@[expose]
def unprobed (P : Process) : Process := { P with proceeds := fun _ => true }

/-- A wrong process: an upgrade proceeds to every binary that names a handoff format, whichever, so
that it hands the session to one that cannot read it. The headline that an upgrade carries the
session over rejects it. -/
@[expose]
def anyFormat (P : Process) : Process := { P with proceeds := (·.isSome) }

/-- A wrong process: this binary takes any bytes over, those no image loads included
(`Upgrade.takesAll`). The headline that an upgrade carries the session over rejects it. -/
@[expose]
def takesAll (P : Process) : Process := { P with takes := Upgrade.takesAll }

/-- A wrong process: a program that could not start gives 1, whatever kept it from starting. The
headline that every signal means what its standard says rejects it. -/
@[expose]
def alike (P : Process) : Process := { P with failureStatus := fun _ => 1 }

/-- A wrong process: a start one of whose session's first writes failed answers that its time limit
passed, so that a failing disk reads as a slow one, which a later start may outlast. The headline
that every signal means what its standard says rejects it. -/
@[expose]
def failsLate (P : Process) : Process := { P with unsaved := .timedOut }

/-- A wrong process: its daemon takes no byte its signal pipe carried for a stop, so that SIGTERM,
as `kill` and a shutdown send it, leaves it running. The headlines that every signal means what its
standard says and that a daemon hears each stop that comes reject it. -/
@[expose]
def deaf (P : Process) : Process := { P with stopOf := fun _ => none }

/-- A wrong process: its daemon reads its signal pipe's bytes as `P`'s does, but for SIGHUP's,
which it ignores, as a program `nohup` started does, so that the hangup a logout sends leaves it
running. The headlines that every signal means what its standard says and that a daemon hears each
stop that comes reject it. -/
@[expose]
def nohup (P : Process) : Process :=
  { P with stopOf := fun bytes => P.stopOf (bytes.filter (· != 1)) }

/-- A wrong process: its daemon takes a child's end, the 0 its signal pipe carries for SIGCHLD,
for SIGTERM, so that a program's own end leaves its session saved to resume, as the system's stop
does. The headlines that every signal means what its standard says and that a daemon hears each
stop that comes reject it. -/
@[expose]
def childStops (P : Process) : Process :=
  { P with stopOf := fun bytes => P.stopOf (bytes.map fun b => if b = 0 then 15 else b) }

/-- A wrong process: its daemon asks after its program's end only when its signal pipe polled
readable, when it has no pipe or when the pidfd of a program it took over polled readable, as
linger's did until the round its terminal closes asked too, so that a program that ended while an
upgrade's exec held its SIGCHLD leaves its session running, though its end closed its terminal,
until another signal comes. The headline that a daemon hears its program's end rejects it. -/
@[expose]
def asksOnSignal (P : Process) : Process :=
  { P with asks := fun t => !t.piped || t.carried || t.taken }

/-- A wrong process: its daemon asks after its program's end only in the round its terminal
closes, so that a program whose terminal another process still holds, as a background job that
kept it does, leaves its session running as it ends, though its SIGCHLD came. The headline that a
daemon hears its program's end rejects it. -/
@[expose]
def asksOnClose (P : Process) : Process := { P with asks := fun t => t.closed }

/-- A wrong process: its daemon asks after its program's end only when a round told it something,
and not every round when it has no signal pipe, so that a daemon that could not make its pipe
misses the end of a program whose terminal another process still holds. The headline that a
daemon hears its program's end rejects it. -/
@[expose]
def asksUnpiped (P : Process) : Process :=
  { P with asks := fun t => t.carried || t.closed || t.taken }

/-- A wrong process: its daemon takes each stop signal for one that came after every child's end
of its round, so that a session whose program ended in the round the system stopped the daemon
in, as a shutdown stops both, ends as its program did and is not saved to resume. The headline
that every signal means what its standard says rejects it. -/
@[expose]
def programFirst (P : Process) : Process :=
  { P with stopOf := fun bytes => (P.stopOf bytes).map fun stop => (stop.1, false) }

/-- A wrong process: its daemon takes each stop signal for one that came before every child's end
of its round, so that a program that had ended by itself when the stop came leaves its session
saved to resume. The headline that every signal means what its standard says rejects it. -/
@[expose]
def signalFirst (P : Process) : Process :=
  { P with stopOf := fun bytes => (P.stopOf bytes).map fun stop => (stop.1, true) }

/-- A wrong process: its daemon takes the last stop signal its round heard where `P`'s takes the
first, so that a session SIGTERM stopped, then SIGHUP reached in the same round, is told as SIGHUP
stopped it. The headlines that every signal means what its standard says and that a daemon hears
each stop that comes reject it. -/
@[expose]
def lastStop (P : Process) : Process :=
  { P with
    stopOf := fun bytes =>
      (P.stopOf bytes).map fun stop =>
        ((bytes.filter stopSignals.contains).getLast?.getD stop.1, stop.2) }

/-- A wrong process: its daemon gives the session a round's stop signal ahead of the program's end
even when the program ended first, so that a program that had ended by itself when the stop came
leaves its session saved to resume. The headline that every signal means what its standard says
rejects it. -/
@[expose]
def stopLeads (P : Process) : Process :=
  { P with endOfRound := fun stop ended => P.endOfRound (stop.map fun s => (s.1, true)) ended }

/-- A wrong process: its daemon gives the session a round's stop signal behind the program's end
even when the stop came first, so that a session whose program the stop ended, as a shutdown stops
both, ends as its program did and is not saved to resume. The headlines that every signal means
what its standard says and that a daemon hears each stop that comes reject it. -/
@[expose]
def stopTrails (P : Process) : Process :=
  { P with endOfRound := fun stop ended => P.endOfRound (stop.map fun s => (s.1, false)) ended }

/-- A wrong process: its daemon reads each open connection's fences for a round's stop signal but
never gives the session the signal, so that SIGTERM, as `kill` and a shutdown send it, leaves it
running. The headlines that every signal means what its standard says and that a daemon hears each
stop that comes reject it. -/
@[expose]
def dropsStop (P : Process) : Process :=
  { P with endOfRound := fun stop ended => ((P.endOfRound stop ended).1, ended) }

/-- A wrong process: its daemon reads each open connection once more, for the fences the session
answers before it ends, at the end of every round, one that ends nothing too. The headline that
every signal means what its standard says rejects it. -/
@[expose]
def alwaysFences (P : Process) : Process :=
  { P with endOfRound := fun stop ended => (true, (P.endOfRound stop ended).2) }

/-- A wrong process: its daemon reads each open connection once more for its fences only when its
program ended in the round, so that the fences a client sent before a stop signal ended the session
go unanswered. The headlines that every signal means what its standard says and that a daemon hears
each stop that comes reject it. -/
@[expose]
def endFencesOnly (P : Process) : Process :=
  { P with endOfRound := fun stop ended => (!ended.isEmpty, (P.endOfRound stop ended).2) }

/-- A wrong process: its daemon ends no round, reading no fence and giving the session neither a
stop signal nor its program's end, so that a session outlives its program and every stop. The
headline that every signal means what its standard says rejects it. -/
@[expose]
def tellsNothing (P : Process) : Process := { P with endOfRound := fun _ _ => (false, []) }

/-- A wrong process: a command hands the daemon it begins no byte of its environment. The headlines
that a start runs what was asked and that what a command hands its daemon fits in what the daemon
reads reject it. -/
@[expose]
def handsNothing (P : Process) : Process := { P with handEnvironment := fun _ => ByteArray.empty }

/-- A wrong process: its daemon reads no environment in the bytes a command handed it, so that no
command begins one. The headlines that a start runs what was asked and that a session's program
starts with exactly the environment asked for reject it. -/
@[expose]
def refusesHanded (P : Process) : Process := { P with takeEnvironment := fun _ => none }

/-- A wrong process: its daemon reads any bytes a command handed it as an environment with no
variable, so that its program runs with none of the command's. The headline that a start runs what
was asked rejects it. -/
@[expose]
def emptiesHanded (P : Process) : Process := { P with takeEnvironment := fun _ => some [] }

/-- A wrong process: its daemon reads the entries a command handed it whatever the header says
(`Start.headless`), so that bytes cut short read as the entries before the cut. The headline that a
start runs what was asked rejects it. -/
@[expose]
def headless (P : Process) : Process := { P with takeEnvironment := Start.headless }

/-- A wrong process: its daemon reads no byte of the environment a command handed it. The headlines
of what linger bounds and that what a command hands its daemon fits in what the daemon reads reject
it. -/
@[expose]
def readsNoHanded (P : Process) : Process := { P with handedCap := 0 }

/-- A wrong process: its daemon reads no more of the environment a command handed it than an exec
takes of words and environment together (`Os.Exec.argCap`), so that a command whose environment is
all an exec takes hands more than its daemon reads, its header and NULs. The headline that what a
command hands its daemon fits in what the daemon reads rejects it. -/
@[expose]
def capsAtArgs (P : Process) : Process := { P with handedCap := Os.Exec.argCap }

/-- A wrong process: its daemon's reader of the environment a command hands it waits again after a
wait that read nothing, so that a command stopped with SIGSTOP before it handed all of it holds its
daemon's start for as long as it stays stopped. The headline of what linger bounds rejects it. -/
@[expose]
def waitsOnHanded (P : Process) : Process :=
  { P with
    handedStep := fun held seen =>
      (seen.map fun chunk => P.handedStep held (some chunk)).getD (.holds held) }

/-- A wrong process: its daemon's reader of the environment a command hands it holds every chunk it
reads, past `handedCap` too, so that a command that hands it bytes without end has it hold them
all. The headline of what linger bounds rejects it. -/
@[expose]
def takesAllHanded (P : Process) : Process :=
  { P with
    handedStep := fun held seen =>
      (seen.map fun chunk =>
            if chunk.size = 0 then Start.Handed.ends held else .holds (held ++ chunk)).getD
        .refuses }

/-- A wrong process: its daemon waits no time for each part of the environment a command hands it,
so that it refuses a command a loaded host slowed. The headline that no verdict linger gives rests
on a wait shorter than the hang bound rejects it. -/
@[expose]
def briefHanded (P : Process) : Process := { P with handedWaitMs := 0 }

/-- A wrong process: this binary prints no format when a daemon asks which it reads, so that no
daemon upgrades to it. The headline that an upgrade carries the session over rejects it. -/
@[expose]
def namesNoFormat (P : Process) : Process := { P with formatsText := "" }

/-- A wrong process: its daemon reads no format in what any probe printed, so that it refuses every
upgrade. The headline that an upgrade carries the session over rejects it. -/
@[expose]
def readsNoFormat (P : Process) : Process := { P with readFormats := fun _ => none }

/-- A wrong process: this binary prints nothing when a daemon asks whether it takes a handoff, so
that no daemon upgrades to it. The headline that an upgrade carries the session over rejects it. -/
@[expose]
def answersNothing (P : Process) : Process := { P with takesLine := fun _ => "" }

/-- A wrong process: this binary answers yes when a daemon asks whether it takes a handoff, a
handoff its load refuses included. The headline that an upgrade carries the session over rejects
it. -/
@[expose]
def saysYes (P : Process) : Process := { P with takesLine := fun _ => "yes\n" }

/-- A wrong process: its daemon holds no byte of a probe's answer, so that it refuses every
upgrade. The headline of what linger bounds rejects it. -/
@[expose]
def holdsNoAnswer (P : Process) : Process := { P with answerCap := 0 }

/-- A wrong process: its daemon asks for no byte of a probe's answer, so that its first read ends
the answer, which then names nothing. The headline of what linger bounds rejects it. -/
@[expose]
def readsNoAnswer (P : Process) : Process := { P with room := fun _ => 0 }

/-- A wrong process: its daemon keeps none of what it reads of a probe's answer. The headline of
what linger bounds rejects it. -/
@[expose]
def dropsAnswer (P : Process) : Process := { P with gather := fun held _ => some held }

/-- A wrong process: its daemon holds a probe's answer however long it grows. The headline of what
linger bounds rejects it. -/
@[expose]
def gathersAll (P : Process) : Process :=
  { P with gather := fun held chunk => some (held ++ chunk) }

/-- A wrong process: its takeover trusts the socket's peer (`Takeover.trustsPid`). The headline
that an upgrade carries the session over rejects it. -/
@[expose]
def trustsPid (P : Process) : Process := { P with takeover := Takeover.trustsPid }

/-- A wrong process: its takeover stops a process of any user (`Takeover.anyUser`). The headline
that an upgrade carries the session over rejects it. -/
@[expose]
def anyUser (P : Process) : Process := { P with takeover := Takeover.anyUser }

/-- A wrong process: its takeover stops a daemon it has not proved holds its program's terminal
(`Takeover.anyTerminal`). The headline that an upgrade carries the session over rejects it. -/
@[expose]
def anyTerminal (P : Process) : Process := { P with takeover := Takeover.anyTerminal }

/-- A wrong process: its takeover takes a running daemon's descriptors (`Takeover.takesEarly`). The
headline that an upgrade carries the session over rejects it. -/
@[expose]
def takesEarly (P : Process) : Process := { P with takeover := Takeover.takesEarly }

/-- A wrong process: its takeover ends the daemon before it takes its descriptors
(`Takeover.killsFirst`). The headline that an upgrade carries the session over rejects it. -/
@[expose]
def killsFirst (P : Process) : Process := { P with takeover := Takeover.killsFirst }

/-- A wrong process: its takeover leaves a daemon it stopped stopped (`Takeover.leavesStopped`).
The headline that an upgrade carries the session over rejects it. -/
@[expose]
def leavesStopped (P : Process) : Process := { P with takeover := Takeover.leavesStopped }

/-- A wrong process: its takeover continues a daemon it did not stop
(`Takeover.continuesOthers`). The headline that an upgrade carries the session over rejects it. -/
@[expose]
def continuesOthers (P : Process) : Process := { P with takeover := Takeover.continuesOthers }

/-- A wrong process: its takeover gives up at once (`Takeover.givesUp`). The headline that an
upgrade carries the session over rejects it. -/
@[expose]
def givesUp (P : Process) : Process := { P with takeover := Takeover.givesUp }

/-- A wrong process: its takeover ends the daemon before it holds all it serves the session with
(`Takeover.readsLate`). The headline that an upgrade carries the session over rejects it. -/
@[expose]
def readsLate (P : Process) : Process := { P with takeover := Takeover.readsLate }

/-- A wrong process: a save that never ends is told late an hour after it was asked, so that a
person types on for an hour in a session no disk holds, untold. The headline that what a clock
decides of a daemon's disk fits every client's patience rejects it. -/
@[expose]
def lateAfterAnHour (P : Process) : Process := { P with lateMs := 3600000 }

/-- A wrong process: its fences go ahead over a write in flight, so that a name is given up while a
write is on its way, which lands on the files of the next session of the name. The headline that the
last write decides a fence rejects it. -/
@[expose]
def goesAhead (P : Process) : Process :=
  { P with fenceDecides := fun f w => some ((P.fenceDecides f w).getD true) }

/-- A wrong process: its fences refuse what they guard while a write is in flight, as linger's did
once five seconds had passed, so that a disk that is only slow refuses a start. The headline that
the last write decides a fence rejects it. -/
@[expose]
def refusesSlow (P : Process) : Process :=
  { P with fenceDecides := fun f w => some ((P.fenceDecides f w).getD false) }

/-- A wrong process: its fences take a write that failed for one that landed, so that a start whose
running record could not be placed runs a program under a name that still tells its last session's
ending. The headline that the last write decides a fence rejects it. -/
@[expose]
def ignoresFailures (P : Process) : Process :=
  { P with
    fenceDecides := fun f w => P.fenceDecides f fun k => if w k = .failed then .landed else w k }

/-- A wrong process: it holds its name for good once a write its release waited for failed, though
no write is left to wait for, so that a full disk keeps every name whose session ended. The headline
that the last write decides a fence rejects it. -/
@[expose]
def holdsForGood (P : Process) : Process :=
  { P with
    fenceDecides := fun f w =>
      if f = .release ∧ Disk.anyFailed f w = true then none else P.fenceDecides f w }

/-- A wrong process: giving the name up waits for no save of the final screen, so that the save
that follows an ending's telling may be in flight when the next session takes the name. The
headline that the last write decides a fence rejects it. -/
@[expose]
def releasesBeforeFinal (P : Process) : Process :=
  { P with
    fenceDecides := fun f w =>
      P.fenceDecides f fun k => if f = .release ∧ k = .final then .landed else w k }

/-- A wrong process: giving its name up waits for the lines of its log, so that a log that stalls
holds the name up behind it. The headline that the last write decides a fence rejects it. -/
@[expose]
def releasesAfterLog (P : Process) : Process :=
  { P with
    fenceDecides := fun f w =>
      if f = .release ∧ w .log = .running then none else P.fenceDecides f w }

/-- A wrong process: the end of an image, with its process or by an upgrade's exec, waits for no
line of its log, so that the last lines its loop offered are lost with it. The headline that the
last write decides a fence rejects it. -/
@[expose]
def exitsUndrained (P : Process) : Process :=
  { P with fenceDecides := fun f w => if f = .exit then some true else P.fenceDecides f w }

/-- A wrong process: the end of an image waits for the lines of its log and for no other write, so
that an upgrade's exec stands still, and its session with it, at a save that a disk holds up. The
headline that the last write decides a fence rejects it. -/
@[expose]
def exitsOverSaves (P : Process) : Process :=
  { P with
    fenceDecides := fun f w =>
      P.fenceDecides f fun k => if f = .exit ∧ k ≠ .log then .landed else w k }

/-- A wrong process: it puts back nothing a refused step wrote, so that what a start that failed
wrote stays on disk. The headline that what a fence refused leaves nothing rejects it. -/
@[expose]
def keepsRefused (P : Process) : Process := { P with putsBack := fun _ _ _ => false }

/-- A wrong process: it puts back what a step that went ahead wrote too, so that a session that
started runs under the record its name held before. The headline that what a fence refused leaves
nothing rejects it. -/
@[expose]
def undoesAlways (P : Process) : Process := { P with putsBack := fun f _ k => P.putsBack f false k }

/-- A wrong process: a new program's start waits until the device has flushed its running record,
as linger's daemon did, so that a device slow to flush holds a start up, or refuses it. The
headline that a fence flushes where it gives something up, and only there, rejects it. -/
@[expose]
def flushesToBegin (P : Process) : Process :=
  { P with
    fenceFlushes := fun f k => if f = .begin ∧ k = .record then true else P.fenceFlushes f k }

/-- A wrong process: giving the name up flushes no save of the final screen, so that a crash after
the name is given up may leave less than the session told. The headline that a fence flushes where
it gives something up, and only there, rejects it. -/
@[expose]
def releasesUnflushed (P : Process) : Process :=
  { P with
    fenceFlushes := fun f k => if f = .release ∧ k = .final then false else P.fenceFlushes f k }

/-- A wrong process: it naps for no time after a failed round, so that a failure that repeats at
once spins the host's processor. The headline that a failed round ends no session rejects it. -/
@[expose]
def spinsOnFailure (P : Process) : Process := { P with failedNapMs := 0 }

/-- A wrong process: its naps after rounds that failed in a row double up to an hour, so that a
kill that comes as a host under pressure fails its rounds is taken up to an hour later. The
headline that a kill is told within the stop path's bound rejects it. -/
@[expose]
def napsForAnHour (P : Process) : Process := { P with failedNapCapMs := 3600000 }

/-- A wrong process: it gives its session up once its rounds have failed for half a minute in a
row, as linger's daemon did when its loop raised an error, so that the host's pressure ends a
session whose program still runs. The headline that a failed round ends no session rejects it. -/
@[expose]
def givesUpOnFailure (P : Process) : Process := { P with failedForMs := some 30000 }

/-- A wrong process: its log tells every failed round, so that a failure that persists fills the
disk with a line a round. The headline that a failed round ends no session rejects it. -/
@[expose]
def floodsLog (P : Process) : Process := { P with failedLogMs := 0 }

/-- A wrong process: its loop makes the call `c` itself, as linger's daemon made it before its
writers, so that a disk or a process that stalls holds up its answers and the output it relays.
The headline that no file system holds up a daemon's loop rejects each such process. -/
@[expose]
def callsOnLoop (c : Loop.Call) (P : Process) : Process :=
  { P with callOn := fun c' => if c' = c then none else P.callOn c' }

/-- A wrong process: its loop saves the session's checkpoint itself (`callsOnLoop`). -/
@[expose]
def savesOnLoop (P : Process) : Process := callsOnLoop (.write .checkpoint) P

/-- A wrong process: its loop writes the name's end record itself (`callsOnLoop`). -/
@[expose]
def recordsOnLoop (P : Process) : Process := callsOnLoop (.write .record) P

/-- A wrong process: its loop saves and removes the final screen itself (`callsOnLoop`). -/
@[expose]
def finalsOnLoop (P : Process) : Process := callsOnLoop (.write .final) P

/-- A wrong process: its loop writes the lines of its log itself (`callsOnLoop`). -/
@[expose]
def logsOnLoop (P : Process) : Process := callsOnLoop (.write .log) P

/-- A wrong process: its loop refreshes its files' times itself (`callsOnLoop`). -/
@[expose]
def refreshesOnLoop (P : Process) : Process := callsOnLoop .refresh P

/-- A wrong process: its loop reads the names directory itself for the name a line of its log
says (`callsOnLoop`). -/
@[expose]
def namesOnLoop (P : Process) : Process := callsOnLoop .name P

/-- A wrong process: its loop reads its program's foreground in `/proc` itself (`callsOnLoop`). -/
@[expose]
def looksOnLoop (P : Process) : Process := callsOnLoop .look P

/-- A wrong process: its loop runs an upgrade's probes itself (`callsOnLoop`). -/
@[expose]
def probesOnLoop (P : Process) : Process := callsOnLoop .probe P

/-- A wrong process: it starts no thread as its image starts, so that each call it hands off has
no thread to run it. The headline that no file system holds up a daemon's loop rejects it. -/
@[expose]
def startsNoWriters (P : Process) : Process := { P with writers := [] }

/-- A wrong process: a look at its program's foreground runs on the thread of its saves, so that a
foreground whose memory is held up holds its saves up behind it. The headline that no file system
holds up a daemon's loop rejects it. -/
@[expose]
def looksBehindSaves (P : Process) : Process :=
  { P with callOn := fun c => if c = .look then P.callOn (.write .checkpoint) else P.callOn c }

/-- A wrong process: a look at its program's foreground runs on the thread of its log, so that a
foreground whose memory is held up holds the log's lines up behind it. The headline that no file
system holds up a daemon's loop rejects it. -/
@[expose]
def looksBehindLog (P : Process) : Process :=
  { P with callOn := fun c => if c = .look then P.callOn (.write .log) else P.callOn c }

/-- A wrong process: its loop waits for the lines of its log after each, so that a log that stalls
holds up its answers. The headline that no file system holds up a daemon's loop rejects it. -/
@[expose]
def waitsOnLog (P : Process) : Process :=
  { P with awaits := fun c => if c = .write .log then .upTo Loop.lookMs else P.awaits c }

/-- A wrong process: its loop waits for the save of a checkpoint, for five seconds at most, as
linger's daemon did before it replaced its image, so that a disk that stalls holds up every answer
and all output that long. The headline that no file system holds up a daemon's loop rejects it. -/
@[expose]
def waitsOnDisk (P : Process) : Process :=
  { P with awaits := fun c => if c = .write .checkpoint then .upTo 5000 else P.awaits c }

/-- A wrong process: its loop waits for what a binary answers an upgrade's probe, as linger's daemon
did, so that a binary that hangs as it starts holds up every answer and all output for as long as a
probe may take. The headline that no file system holds up a daemon's loop rejects it. -/
@[expose]
def waitsOnProbe (P : Process) : Process :=
  { P with awaits := fun c => if c = .probe then .upTo P.probeMs else P.awaits c }

/-- A wrong process: its loop waits for a look at its program's foreground as long as the hang
bound, so that a foreground whose memory is held up holds its answers up that long. The headline
that no file system holds up a daemon's loop rejects it. -/
@[expose]
def looksLong (P : Process) : Process :=
  { P with awaits := fun c => if c = .look then .upTo Os.hangMs else P.awaits c }

/-- A wrong process: its loop tries again at once to start a thread that could not start, so that
a host at its limit of processes spins its processor on tries. The headline that no file system
holds up a daemon's loop rejects it. -/
@[expose]
def restartsAtOnce (P : Process) : Process := { P with restartAfter := fun _ => 0 }

/-- A wrong process: its loop waits twice as long before each try to start a thread that could
not start, without a cap, so that a host long at its limit of processes leaves its loop making
that thread's calls itself long after the host has room. The headline that no file system holds
up a daemon's loop rejects it. -/
@[expose]
def restartsUncapped (P : Process) : Process :=
  { P with restartAfter := fun before => before.elim Failures.napMs (2 * ·) }

/-- A wrong process: it holds every line its loop offers its log, however many, so that a log that
stalls fills its memory. The headline that a log tells each line it drops rejects it. -/
@[expose]
def hoardsLines (P : Process) : Process :=
  { P with offer := fun _ q l => { queue := q.queue ++ [(q.dropped, l)], dropped := 0 } }

/-- A wrong process: it drops a line that does not fit and counts nothing, so that its log loses
the line untold. The headline that a log tells each line it drops rejects it. -/
@[expose]
def dropsSilently (P : Process) : Process :=
  { P with
    offer := fun size q l => if q.bytes size + size l ≤ P.logCap then P.offer size q l else q }

/-- A wrong process: it counts two lines for each line it drops, so that its log tells more lost
than it lost. The headline that a log tells each line it drops rejects it. -/
@[expose]
def miscountsDrops (P : Process) : Process :=
  { P with
    offer := fun size q l =>
      if q.bytes size + size l ≤ P.logCap then P.offer size q l
      else { q with dropped := q.dropped + 2 } }

/-- A wrong process: it drops a line that fits exactly beside the lines it holds. The headline that
a log tells each line it drops rejects it. -/
@[expose]
def dropsWithRoom (P : Process) : Process :=
  { P with
    offer := fun size q l =>
      if q.bytes size + size l < P.logCap then P.offer size q l
      else { q with dropped := q.dropped + 1 } }

/-- A wrong process: a line that does not fit takes the place of the oldest line held, so that a
line that joined the queue is dropped later, and the log holds a line in place of an older one.
The headline that a log tells each line it drops rejects it. -/
@[expose]
def evictsQueued (P : Process) : Process :=
  { P with
    offer := fun size q l =>
      if q.bytes size + size l ≤ P.logCap then P.offer size q l
      else { queue := q.queue.drop 1 ++ [(q.dropped + 1, l)], dropped := 0 } }

/-- A wrong process: its log's writer writes a note of none dropped before what it writes, so that
its log notes drops where there were none. The headline that a log tells each line it drops
rejects it. -/
@[expose]
def notesNone (P : Process) : Process :=
  { P with take := fun q => (P.take q).map fun r => (Loop.Entry.dropped 0 :: r.1, r.2) }

end Process

/-- Whether an effect shows a connection its session's saves: a `saving` message sent to it. -/
@[expose]
def Effect.showsSaves {Plan : Type} : Effect Plan → Bool
  | .send _ (.saving ..) => true
  | _ => false

namespace Machine

/-- A wrong machine: `M` with each effect `drop` picks removed (`Session.without`). The headlines
that clients see the screen, that a client with no size of its own follows the session's terminal
at its size, that a connection that cannot write asks only effects addressed to it, that an ending
is told as the protocol says and that a crash costs only what came after the last save reject it,
each for the effects it needs. -/
@[expose]
def without {V Plan : Type} (drop : Effect Plan → Bool) (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.without drop M.step }

/-- A wrong machine: `M`, which, at an event that restarts a connection, restarts every attached
connection instead, those with a size of their own among them, whose terminals lay the screen out
themselves and are cleared by each repaint: in place of the restarts it asks, one for each attached
connection the event leaves, from the counts of the first, after the other effects. The headline
that a client with no size of its own follows the session's terminal at its size rejects it. -/
@[expose]
def restartsAttached {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      ((M.step s ev).1,
        (M.step s ev).2.filter (!·.restarts) ++
          match (M.step s ev).2.find? Effect.restarts with
          | some (.restart _ since) =>
            ((M.peers (M.step s ev).1).filter (·.attached)).map fun c => Effect.restart c.id since
          | _ => []) }

/-- A wrong machine: `M`, which restarts a connection from the counts of the screen an event leaves,
those of the terminal (`pushes`, `takes`) as its new size leaves it, so that a client is told it
missed none of the rows a shrink pushed into the history, which it was never shown. The headline
that a client with no size of its own follows the session's terminal at its size rejects it. -/
@[expose]
def restartsLate {V Plan : Type} (pushes takes : V → Nat) (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      ((M.step s ev).1,
        (M.step s ev).2.map fun e =>
          match e with
          | .restart id _ =>
            .restart id (pushes (M.screen (M.step s ev).1), takes (M.screen (M.step s ev).1))
          | e => e) }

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

/-- A wrong machine: `M`, which writes the program a `keys` message's events under the modes a
terminal starts with (`Session.keysUnmoded`). The headline that the program hears exactly its
input, its focus reports and its answers rejects it. -/
@[expose]
def keysUnmoded {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.keysUnmoded M.step }

/-- A wrong machine: `M`, whose terminal holds the modes `modes`, which writes the program a mouse
event a `keys` message carries in its own cell, whether or not the terminal has that cell, as a
daemon that kept no mouse event on the screen would. The headline that the program hears exactly
its input, its focus reports and its answers rejects it. -/
@[expose]
def keysUnclamped {V Plan : Type} (modes : V → Terminal.Vt.Modes) (M : Machine V Plan) :
    Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id (.keys keys) =>
        ((M.step s (.msg id (.keys keys))).1,
          (M.step s (.msg id (.keys keys))).2.map fun
            | .typePty i _ =>
              .typePty i
                (Hears.keys (Input.Event.bytes (keyModes (modes (M.screen s))))
                  ((M.client? s id).elim "" (·.held)) keys)
            | e => e)
      | ev => M.step s ev }

/-- A wrong machine: `M`, whose terminal holds the modes `modes`, which writes the program each
piece of a paste a `keys` message carries as a paste of its own, as a daemon that held no paste's
pieces until its end would. The headline that the program hears exactly its input, its focus
reports and its answers rejects it. -/
@[expose]
def piecesUnheld {V Plan : Type} (modes : V → Terminal.Vt.Modes) (M : Machine V Plan) :
    Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id (.keys keys) =>
        ((M.step s (.msg id (.keys keys))).1,
          (M.step s (.msg id (.keys keys))).2.map fun
            | .typePty i _ =>
              .typePty i
                (keys.flatMap fun
                  | .piece text => Input.Event.bytes (keyModes (modes (M.screen s))) (.paste text)
                  | .event e => Input.Event.bytes (keyModes (modes (M.screen s))) e)
            | e => e)
      | ev => M.step s ev }

/-- A wrong machine: `M`, which drops what it writes the program at each chunk of output
(`Session.unanswering`). The headline that the program hears exactly its input, its focus reports
and its answers rejects it. -/
@[expose]
def unanswering {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.unanswering M.step }

/-- A wrong machine: `M`, which takes no note of a frame of input the daemon dropped
(`Session.dropBlind`). The headline that a connection's `info` tells how much of its input the
daemon dropped is shown to reject it. -/
@[expose]
def dropBlind {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.dropBlind M.step }

/-- A wrong machine: `M`, which answers a capture of the screen with nothing
(`Session.screenBare`). The headline that clients see the screen rejects it. -/
@[expose]
def screenBare {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.screenBare M.step }

/-- A wrong machine: `M`, which answers every `info` with no frame of the record
(`Session.infoBare`). The headline that a connection's `info` carries the session's record rejects
it. -/
@[expose]
def infoBare {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.infoBare M.step }

/-- A wrong machine: `M`, which answers an `info` whose text is longer than `Wire.infoCap` bytes
with its first `Wire.infoCap` bytes and `done` in place of its refusal (`Session.infoCut`). The
headline that a connection's `info` carries the session's record rejects it. -/
@[expose]
def infoCut {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.infoCut M.infoText M.step }

/-- A wrong machine: `M`, which answers an `info` with `done` ahead of its record's frames
(`Session.infoDoneFirst`). The headline that a connection's `info` carries the session's record
rejects it. -/
@[expose]
def infoDoneFirst {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.infoDoneFirst M.step }

/-- A wrong machine: `M`, which sends the record its answer to an `info` carries to the connection
after the one that asked (`Session.infoElsewhere`). The headline that a connection's `info`
carries the session's record rejects it. -/
@[expose]
def infoElsewhere {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.infoElsewhere M.step }

/-- A wrong machine: `M`, whose record, `info` text and `info` answers are those of the state a
notification that sets the status text empty (`Session.clearStatus`) leaves, though it steps to
the state `M` would (`Session.infoAt`), as a daemon that never reported its program's status text
would. The headline that a session's fields come from their owners rejects it. -/
@[expose]
def statusUntold {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := Session.infoAt (fun s => (M.step s (.notified Session.clearStatus)).1) M.step,
    record := fun s => M.record (M.step s (.notified Session.clearStatus)).1,
    infoText := fun s => M.infoText (M.step s (.notified Session.clearStatus)).1 }

/-- A wrong machine: `M`, whose record gives each of its program's texts past its metadata
(`Owned.textKeys`) with every character scrubbed as its `info` text shows it
(`Terminal.Render.scrub`), as a daemon that scrubbed them as it read them would; its `info` text
is `M`'s. The headline that a session's fields come from their owners rejects it. -/
@[expose]
def textsScrubbed {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    record := fun s =>
      M.metadata s ++
        ((M.record s).drop (M.metadata s).length).map fun kv =>
          if Owned.textKeys.contains kv.1 then
            (kv.1, String.ofList (kv.2.toList.map Terminal.Render.scrub))
          else kv }

/-- A wrong machine: `M`, which answers a capture of the history with nothing
(`Session.historyBare`). The headline that clients see the screen rejects it. -/
@[expose]
def historyBare {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.historyBare M.step }

/-- A wrong machine: `M`, which answers a `detachAll` with nothing (`Session.detachDeaf`). The
headline about what a connection may do rejects it. -/
@[expose]
def detachDeaf {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.detachDeaf M.step }

/-- A wrong machine: `M`, which answers an `upgrade` with nothing (`Session.upgradeDeaf`). The
headline about what a connection may do rejects it. -/
@[expose]
def upgradeDeaf {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.upgradeDeaf M.step }

/-- A wrong machine: `M`, whose writer's `detachAll` asks no save and leaves it to the next tick:
a save `M` asks there is owed until a tick, which asks it when `M`'s own tick does not, and a state
that owes one asks for a tick at once. The headline about what a connection may do rejects it. -/
@[expose]
def tickSaves {V Plan : Type} (M : Machine V Plan) : Machine V Plan where
  State := M.State × Bool
  boot vt fields metaKv := (M.boot vt fields metaKv, false)
  load bytes := (M.load bytes).map fun loaded => ((loaded.1, false), loaded.2)
  step s ev :=
    match ev with
    | .msg _ .detachAll =>
      (((M.step s.1 ev).1, s.2 || (M.step s.1 ev).2.any Effect.saves),
        (M.step s.1 ev).2.filter (!·.saves))
    | .tick _ =>
      (((M.step s.1 ev).1, false),
        (M.step s.1 ev).2 ++
          if s.2 && !(M.step s.1 ev).2.any Effect.saves then [.checkpoint] else [])
    | _ => (((M.step s.1 ev).1, s.2), (M.step s.1 ev).2)
  peers s := M.peers s.1
  unheld s := (M.unheld s.1, s.2)
  snapshot s := M.snapshot s.1
  scan s := M.scan s.1
  status s := M.status s.1
  owned s := M.owned s.1
  saves s := M.saves s.1
  wake s := if s.2 then some 0 else M.wake s.1
  record s := M.record s.1
  metadata s := M.metadata s.1
  infoText s := M.infoText s.1
  outcomeFields := M.outcomeFields
  endingFields := M.endingFields
  bootVt := M.bootVt
  save s w := M.save s.1 w
  pack s w := M.pack s.1 w
  unpack bytes := (M.unpack bytes).map fun loaded => ((loaded.1, false), loaded.2)

/-- A wrong machine: `M`, which takes no note of a `wait` (`Session.waitDeaf`). The ending
protocol rejects it. -/
@[expose]
def waitDeaf {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.waitDeaf M.step }

/-- A wrong machine: `M`, which takes no note of a save that failed (`Session.failDeaf`). The
headline that a crash costs a session back to its last save rejects it. -/
@[expose]
def failDeaf {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.failDeaf M.step }

/-- A wrong machine: `M`, whose record tells nothing of its saves, as linger's did before it told
them, when a failed save went to its log alone. The headline that a session tells its saves as
they went rejects it. -/
@[expose]
def savesUntold {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with record := fun s => (M.record s).filter fun kv => !Saves.keys.contains kv.1 }

/-- A wrong machine: `M`, which tells its saves as they start from `start` and as `hear` hears each
event, with the effects `M` asks for it, in place of what `M` tells, under the keys of its saves at
the end of its record. The headline that a session tells its saves as they went rejects each such
machine that follows. -/
@[expose]
def tellsSaves {V Plan : Type} (start : Saves) (hear : Saves → Event → List (Effect Plan) → Saves)
    (M : Machine V Plan) : Machine V Plan
    where
  State := M.State × Saves
  boot vt fields metaKv := (M.boot vt fields metaKv, start)
  load bytes := (M.load bytes).map fun loaded => ((loaded.1, M.saves loaded.1), loaded.2)
  step s ev := (((M.step s.1 ev).1, hear s.2 ev (M.step s.1 ev).2), (M.step s.1 ev).2)
  peers s := M.peers s.1
  unheld s := (M.unheld s.1, s.2)
  snapshot s := M.snapshot s.1
  scan s := M.scan s.1
  status s := M.status s.1
  owned s := M.owned s.1
  saves s := s.2
  wake s := M.wake s.1
  record s := (M.record s.1).filter (fun kv => !Saves.keys.contains kv.1) ++ s.2.fields
  metadata s := M.metadata s.1
  infoText s := M.infoText s.1
  outcomeFields := M.outcomeFields
  endingFields := M.endingFields
  bootVt := M.bootVt
  save s w := M.save s.1 w
  pack s w := M.pack s.1 w
  unpack bytes := (M.unpack bytes).map fun loaded => ((loaded.1, M.saves loaded.1), loaded.2)

/-- A wrong machine: `M`, which tells no save that failed (`Saves.deaf`). The headline that a
session tells its saves as they went rejects it. -/
@[expose]
def savesDeaf {V Plan : Type} (M : Machine V Plan) : Machine V Plan := tellsSaves {} Saves.deaf M

/-- A wrong machine: `M`, which tells a failed save until a restart, whatever lands after it
(`Saves.sticky`). The headline that a session tells its saves as they went rejects it. -/
@[expose]
def savesSticky {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  tellsSaves {} Saves.sticky M

/-- A wrong machine: `M`, which tells a late save late after it landed (`Saves.keepsLate`). The
headline that a session tells its saves as they went rejects it. -/
@[expose]
def savesKeepLate {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  tellsSaves {} Saves.keepsLate M

/-- A wrong machine: `M`, which tells the save that runs late at every tick, before its deadline
passed (`Saves.ticksLate`). The headline that a session tells its saves as they went rejects
it. -/
@[expose]
def savesTickLate {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  tellsSaves {} Saves.ticksLate M

/-- A wrong machine: `M`, which dates its last save at each reading of the world
(`Saves.sampled`). The headline that a session tells its saves as they went rejects it. -/
@[expose]
def savesSampled {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  tellsSaves {} Saves.sampled M

/-- A wrong machine: `M`, which clears a failed save at each `info` request
(`Saves.refreshed`). The headline that a session tells its saves as they went rejects it. -/
@[expose]
def savesRefreshed {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  tellsSaves {} Saves.refreshed M

/-- A wrong machine: `M`, which tells a save landed once it asks it, before it lands
(`Saves.datesAsks`). The headline that a session tells its saves as they went rejects it. -/
@[expose]
def savesDatedAtAsk {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  tellsSaves {} Saves.datesAsks M

/-- A wrong machine: `M`, whose boot tells a save that landed at the epoch, before any did. The
headline that a session tells its saves as they went rejects it. -/
@[expose]
def savesAtBoot {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  tellsSaves { landed := some 0 } (fun v ev _ => v.hear ev) M

/-- A wrong machine: `M`, which shows no connection its session's saves, as linger's daemons did
before an attached client heard them, when only a listing told them. The headline that a session
shows each attached client its saves as they change rejects it. -/
@[expose]
def savesUnshown {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := fun s ev => ((M.step s ev).1, (M.step s ev).2.filter (!·.showsSaves)) }

/-- A wrong machine: `M`, which shows a client its session's saves only as they change, never as it
attaches, as a daemon that took an attach for no change would, so that a client that attaches
after a save failed shows no failure until the next save ends. The headline that a session shows
each attached client its saves as they change rejects it. -/
@[expose]
def savesUnshownAtAttach {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ (.attach ..) => ((M.step s ev).1, (M.step s ev).2.filter (!·.showsSaves))
      | ev => M.step s ev }

/-- A wrong machine: `M`, which also shows each attached connection its session's saves at every
tick, whether or not they changed, as a daemon that sampled them would. The headline that a
session shows each attached client its saves as they change rejects it. -/
@[expose]
def savesShownEachTick {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .tick _ =>
        ((M.step s ev).1,
          (M.step s ev).2 ++
            ((M.peers (M.step s ev).1).filter (·.attached)).map fun p =>
              .send p.id (.saving (M.saves (M.step s ev).1).failed (M.saves (M.step s ev).1).late))
      | ev => M.step s ev }

/-- A wrong machine: `M`, which shows every connection a change of its session's saves, attached
or not, as a daemon that told its whole roster would, so that a connection that never attached,
as `ls` and `resize` open, hears what only an attached client reads. The headline that a session
shows each attached client its saves as they change rejects it. -/
@[expose]
def savesShownToAll {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      if (M.saves (M.step s ev).1).flags ≠ (M.saves s).flags then
        ((M.step s ev).1,
          (M.step s ev).2.filter (!·.showsSaves) ++
            (M.peers (M.step s ev).1).map fun p =>
              .send p.id (.saving (M.saves (M.step s ev).1).failed (M.saves (M.step s ev).1).late))
      else M.step s ev }

/-- A wrong machine: `M`, which shows a client its session's saves as they were before the event,
as a daemon that told them before it heard how the save went would. The headline that a session
shows each attached client its saves as they change rejects it. -/
@[expose]
def savesShownStale {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      ((M.step s ev).1,
        (M.step s ev).2.map fun e =>
          match e with
          | .send to (.saving ..) => .send to (.saving (M.saves s).failed (M.saves s).late)
          | e => e) }

/-- A wrong machine: `M`, which shows each attached connection every change of its session's
saves, the session ended or not, as a daemon that went on telling an ended session's saves to the
clients it told the ending would. The headline that a session shows each attached client its saves
as they change rejects it. -/
@[expose]
def savesShownAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      if (M.saves (M.step s ev).1).flags ≠ (M.saves s).flags then
        ((M.step s ev).1,
          (M.step s ev).2.filter (!·.showsSaves) ++
            ((M.peers (M.step s ev).1).filter (·.attached)).map fun p =>
              .send p.id (.saving (M.saves (M.step s ev).1).failed (M.saves (M.step s ev).1).late))
      else M.step s ev }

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
(`Session.writesFirst`). The headlines that clients see the screen and that the program hears
exactly its input, its focus reports and its answers reject it. -/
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

/-- A wrong machine: `M`, which cuts the bytes a chunk of output sends each attached connection
every 64 KiB, wherever the cuts fall (`Session.cutsEvenly`). The headline that clients see the
screen rejects it. -/
@[expose]
def cutsEvenly {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.cutsEvenly M.peers M.step }

/-- A wrong machine: `M`, whose records never show a connection that attached while the scanner
passed a string (`Peer.joined`), as if every connection attached were inside it. The headline
that clients see the screen rejects it. -/
@[expose]
def ungated {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with peers := fun s => (M.peers s).map fun c => { c with joined := false } }

/-- A wrong machine: `M`, which marks a connection that attached while the scanner passed a string
as `M` does, but at a chunk of output sends it the output frames of the first attached connection
that did not (`Session.joinersRaw`). The headline that clients see the screen rejects it. -/
@[expose]
def joinersRaw {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.joinersRaw M.peers M.step }

/-- A wrong machine: `M`, which also sends a connection attached, at its resize, the bytes `redraw`
gives of the screen as the resize leaves it, in an output frame (`Session.redrawsResizes`). The
headline that clients see the screen rejects it. -/
@[expose]
def redrawsResizes {V Plan : Type} (redraw : V → List UInt8) (M : Machine V Plan) :
    Machine V Plan := { M with step := Session.redrawsResizes M.client? M.screen redraw M.step }

/-- A wrong machine: `M`, which also answers a capture of the screen from a connection attached
with the bytes `capture` gives of the screen, in an output frame (`Session.capturesAttached`). The
headline that clients see the screen rejects it. -/
@[expose]
def capturesAttached {V Plan : Type} (capture : V → List UInt8) (M : Machine V Plan) :
    Machine V Plan := { M with step := Session.capturesAttached M.client? M.screen capture M.step }

/-- A wrong machine: `M`, which asks for its closes before every other effect
(`Session.closesFirst`). The headline that an ending is told as the protocol says rejects it. -/
@[expose]
def closesFirst {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.closesFirst M.step }

/-- A wrong machine: `M`, which at a message that asks the stop asks the daemon's exit in its place
(`Session.killExits`). The headline that linger ends no program by itself rejects it. -/
@[expose]
def killExits {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.killExits M.step }

/-- A wrong machine: `M`, which also stops the session's processes when a connection closes
(`Session.stopsOnClose`). The headline that linger ends no program by itself rejects it. -/
@[expose]
def stopsOnClose {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.stopsOnClose M.step }

/-- A wrong machine: `M`, which at its program's own end also ends what the program left running
(`Session.stopsAtEnd`). The headline that linger ends no program by itself rejects it. -/
@[expose]
def stopsAtEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.stopsAtEnd M.step }

/-- A wrong machine: `M`, every tick of which also asks its program to end (`Session.stopsOnTick`).
The headline that linger ends no program by itself rejects it. -/
@[expose]
def stopsOnTick {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.stopsOnTick M.step }

/-- A wrong machine: `M`, which also exits the daemon when a connection closes
(`Session.exitsOnClose`). The headline that linger ends no program by itself rejects it. -/
@[expose]
def exitsOnClose {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.exitsOnClose M.step }

/-- A wrong machine: `M`, which also saves the checkpoint at each chunk of output
(`Session.savesOnOutput`). The headline that linger ends no program by itself rejects it. -/
@[expose]
def savesOnOutput {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.savesOnOutput M.step }

/-- A wrong machine: `M`, which also drops the checkpoint when a save of it fails
(`Session.dropsOnFailure`). The headline that linger ends no program by itself rejects it. -/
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
the program's. The headline that linger ends no program by itself rejects it. -/
@[expose]
def notesKill {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.notes (fun s ev => ev.kills (M.client? s)) killNotice M.step }

/-- A wrong machine: `M`, which writes `[detached]` on the session's screen as a connection leaves
(`Session.notes`), so that every later attach and checkpoint show a leaving as the program's
output. The headlines that linger ends no program by itself and that bytes a framer cannot read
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

/-- A wrong machine: `M`, which asks the pty no size at an `input` or `keys` message
(`Session.typingUnsized`), as a daemon whose typing gave no connection the session's size would.
The headline that every event asks the pty exactly the sizes the size rule owes it rejects it. -/
@[expose]
def typingUnsized {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with step := Session.typingUnsized M.step }

/-- A wrong machine: `M`, which asks the pty no size at a resize from an attached connection that
does not own the size before it (`Size.owner`), as a daemon whose resizes gave no connection the
session's size would. The headline that every event asks the pty exactly the sizes the size rule
owes it rejects it. -/
@[expose]
def resizesOwnerOnly {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id (.resize cols rows) =>
        if (M.client? s id).any (·.attached) && !(Size.owner (M.peers s)).any (·.id == id) then
          ((M.step s (.msg id (.resize cols rows))).1,
            (M.step s (.msg id (.resize cols rows))).2.filter (!·.resizes))
        else M.step s (.msg id (.resize cols rows))
      | ev => M.step s ev }

/-- A wrong machine: `M`, which asks the pty no size as a connection leaves, closed or for bytes
its framer cannot read, as a daemon that kept the size of a connection that owned it after it left
would. The headline that every event asks the pty exactly the sizes the size rule owes it rejects
it. -/
@[expose]
def sizeKept {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .closed id => ((M.step s (.closed id)).1, (M.step s (.closed id)).2.filter (!·.resizes))
      | .malformed id =>
        ((M.step s (.malformed id)).1, (M.step s (.malformed id)).2.filter (!·.resizes))
      | ev => M.step s ev }

/-- A wrong machine: `M`, whose terminal has `cols` columns and `rows` rows, which gives the
session's size, as the connection that owned it closes, to the first record that sizes the session
among those left, in the roster's order, rather than to the one active last, as a request of that
size gives it (`Size.next`). The headline that every event asks the pty exactly the sizes the size
rule owes it rejects it. -/
@[expose]
def heirFirst {V Plan : Type} (cols rows : V → Nat) (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .closed id =>
        ((M.step s (.closed id)).1,
          (M.step s (.closed id)).2.flatMap fun e =>
            if e.resizes then
              ((((M.peers s).find? fun c => c.id != id && Size.sizes c).bind fun c =>
                      Size.next (cols (M.screen s), rows (M.screen s)) c.cols c.rows).map
                  fun size => Effect.resizePty (UInt32.ofNat size.1) (UInt32.ofNat size.2)).toList
            else [e])
      | ev => M.step s ev }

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

/-- A wrong machine: `M`, whose new image takes the old image's exec for its program's exit and
resumes a session that ended (`Session.endsOnLoad`). The headline that an ending is told as the
protocol says rejects it. -/
@[expose]
def endsOnLoad {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with load := Session.endsOnLoad M.step M.load }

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

/-- A wrong machine: `M`, but it turns a connection away while it holds another, as one that counts
its connections turns a kill away once as many wait for its end as it takes. The headline that
states what a connection may do rejects it. -/
@[expose]
def turnsAway {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .connected id => if (M.peers s).isEmpty then M.step s ev else (s, [.close id])
      | _ => M.step s ev }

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

/-- A wrong machine: `M`, whose boot leaves nothing unsaved: until an event other than a tick
comes, it asks for no tick, and every tick leaves it as it was and asks for nothing; from that
event on it runs as `M`, which booted it. Nothing saves a session it boots until something other
than time reaches it. The headline that a crash costs only what came after the last save rejects
it. -/
@[expose]
def cleanBoot {V Plan : Type} (M : Machine V Plan) : Machine V Plan where
  State := M.State × Bool
  boot vt fields metaKv := (M.boot vt fields metaKv, false)
  load bytes := (M.load bytes).map fun loaded => ((loaded.1, true), loaded.2)
  step s ev :=
    match ev, s.2 with
    | .tick _, false => (s, [])
    | ev, _ => (((M.step s.1 ev).1, true), (M.step s.1 ev).2)
  peers s := M.peers s.1
  unheld s := (M.unheld s.1, s.2)
  snapshot s := M.snapshot s.1
  scan s := M.scan s.1
  status s := M.status s.1
  owned s := M.owned s.1
  saves s := M.saves s.1
  wake s := if s.2 then M.wake s.1 else none
  record s := M.record s.1
  metadata s := M.metadata s.1
  infoText s := M.infoText s.1
  outcomeFields := M.outcomeFields
  endingFields := M.endingFields
  bootVt := M.bootVt
  save s w := M.save s.1 w
  pack s w := M.pack s.1 w
  unpack bytes := (M.unpack bytes).map fun loaded => ((loaded.1, true), loaded.2)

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

/-- A wrong machine: `M`, which saves no handoff. The headline that an upgrade carries the session
over rejects it. -/
@[expose]
def neverSaves {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with save := fun _ _ => none }

/-- A wrong machine: `M`, which packs no session, so that its worker gives its holder no base and
hands its session to no newer image. The headline that every format linger writes reads back rejects
it. -/
@[expose]
def packsNone {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with pack := fun _ _ => none }

/-- A wrong machine: `M`, which unpacks no session, so that no worker takes one up. The headline
that every format linger writes reads back rejects it. -/
@[expose]
def unpacksNone {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with unpack := fun _ => none }

/-- A wrong machine: `M`, which saves a handoff only while its terminal is between sequences and
characters (`between`), so that a program that stops within one keeps its daemon from handing its
session over for as long as it likes. The headline that an upgrade carries the session over rejects
it. -/
@[expose]
def savesBetween {V Plan : Type} (between : V → Bool) (M : Machine V Plan) : Machine V Plan :=
  { M with save := fun s w => if between (M.screen s) then M.save s w else none }

/-- A wrong machine: `M`, whose new image cancels, as it loads the handoff, the sequence or
character its program had begun, so that the rest of it reads as text. The headline that an upgrade
carries the session over rejects it. -/
@[expose]
def cancelsBegun {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with load := fun bytes => (M.load bytes).map fun r => ((M.step r.1 (.ptyOut [0x18])).1, r.2) }

/-- A wrong machine: `M`, which loads a handoff of any format as one of this version's. The
headline that every format linger writes reads back rejects it. -/
@[expose]
def unversioned {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    load := fun bytes =>
      M.load
        (Handoff.header Handoff.version ++ bytes.drop (Handoff.header Handoff.version).length) }

/-- A wrong machine: `M`, which heads every handoff it saves with the header of format 3, an older
format's, rather than this version's. The headline that every format linger writes reads back
rejects it. -/
@[expose]
def staleHeader {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    save := fun s w =>
      (M.save s w).map fun bytes => Handoff.header 3 ++ bytes.drop (Handoff.header 3).length }

/-- A wrong machine: `M`, which loads only a handoff of the format this version writes, as a
reader that dropped every older format would. The headline that every format reads back rejects
it. -/
@[expose]
def newestOnly {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    load := fun bytes => if Handoff.headed Handoff.version bytes then M.load bytes else none }

/-- A wrong machine: `M`, which refuses every handoff of format 3, as a reader that skipped one
older format would. The headline that every format reads back rejects it. -/
@[expose]
def refusesThree {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with load := fun bytes => if Handoff.headed 3 bytes then none else M.load bytes }

/-- A wrong machine: `M`, which loads a handoff of an older format as a fresh boot of the session
it carries, with the descriptors and metadata it held but a blank screen and no connections, as a
takeover without a checkpoint serves it. The headline that every format reads back rejects it. -/
@[expose]
def blanksOld {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    load := fun bytes =>
      if Handoff.headed Handoff.version bytes then M.load bytes
      else (M.load bytes).map fun r => (M.boot (M.bootVt none) (M.own r.1) (M.metadata r.1), r.2) }

/-- A wrong machine: `M`, whose every boot starts from the terminal `vt`, a resume's among them.
The headline that a resume restores the session rejects it. -/
@[expose]
def bootsBlank {V Plan : Type} (vt : V) (M : Machine V Plan) : Machine V Plan :=
  { M with bootVt := fun _ => vt }

/-- A wrong machine: `M`, whose boot with nothing restored starts from the terminal `vt`, so that a
session started detached runs its program in a pty of `vt`'s size until a client sizes it. The
headline that a resume restores the session rejects it at a one-cell terminal. -/
@[expose]
def freshFrom {V Plan : Type} (vt : V) (M : Machine V Plan) : Machine V Plan :=
  { M with bootVt := fun restored => (restored.map fun v => M.bootVt (some v)).getD vt }

/-- A wrong machine: `M`, whose resume starts its program on the terminal just as the program before
it left it: on its alternate screen, with its mouse and focus reports on, which the new program then
reads as typed. The headline that a resume restores the session rejects it. -/
@[expose]
def resumesAsLeft {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with bootVt := fun restored => restored.getD (M.bootVt none) }

/-- A wrong machine: `M`, whose checkpoint saves no directory, so that a resumed session's program
starts in none of its own: in the home directory, or nowhere when there is none. The headline that
a resume restores the session rejects it. -/
@[expose]
def dirless {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with snapshot := fun s => { M.snapshot s with cwd := "" } }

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

/-- A wrong machine: `M`, whose every boot starts from the state `M`'s boot steps to once its
program writes `out`, as a boot that took in output before it started would. The headline that the
screen is the program's output rejects it at an escape (`[0x1B]`), which leaves the scanner inside
an escape sequence. -/
@[expose]
def bootsAfter {V Plan : Type} (out : List UInt8) (M : Machine V Plan) : Machine V Plan :=
  { M with boot := fun vt fields metadata => (M.step (M.boot vt fields metadata) (.ptyOut out)).1 }

/-- A wrong machine: `M`, whose `info` answer carries an escape. The headline that what linger
writes to a terminal is clean text rejects it. -/
@[expose]
def escapedInfo {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with infoText := fun _ => [0x1B] }

/-- A wrong machine: `M`, which answers every `info` with no frame of the record
(`Session.infoBare`) and whose `info` text is empty, as a daemon that told its record to nobody
would. The headline that a connection's `info` carries the session's record rejects it. -/
@[expose]
def infoNone {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := Session.infoBare M.step, infoText := fun _ => [] }

/-- A wrong machine: `M`, whose kill asks the program to end whatever the session's state, so that a
kill of a session whose program ended signals a process group that may no longer be its program's.
The headline that an ended session answers every request and touches nothing rejects it. -/
@[expose]
def stopsAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ .kill => ((M.step s ev).1, .stopProgram :: (M.step s ev).2)
      | _ => M.step s ev }

/-- A wrong machine: `M`, whose kill of a session that a signal to its daemon ended asks nothing of
the program that still runs, so that no kill ends one that ignores the hang-up, whose name its
daemon then holds for good. The headline that an ended session answers every request and touches
nothing rejects it. -/
@[expose]
def leavesRunning {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id m =>
        ((M.step s (.msg id m)).1,
          if (M.step s (.msg id m)).2.any Effect.drops then
            (M.step s (.msg id m)).2.filter (!Effect.stops ·)
          else (M.step s (.msg id m)).2)
      | _ => M.step s ev }

/-- A wrong machine: `M`, every tick of which also asks a checkpoint, so that an ended session's
checkpoint, which a kill discarded, comes back while its daemon holds the name. The headline that
an ended session answers every request and touches nothing rejects it. -/
@[expose]
def savesAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .tick _ => ((M.step s ev).1, (M.step s ev).2 ++ [.checkpoint])
      | _ => M.step s ev }

/-- A wrong machine: `M`, which never answers a `wait`, so that a wait on a held name hears
nothing. The headline that an ended session answers every request and touches nothing rejects
it. -/
@[expose]
def untoldAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ .wait => ((M.step s ev).1, [])
      | _ => M.step s ev }

/-- A wrong machine: `M`, which asks every upgrade it is asked for, whatever the session's state,
so that an ended session's daemon is replaced while its late write holds the name, and its upgrade
saves a checkpoint the ending discarded. The headline that an ended session answers every request
and touches nothing rejects it. -/
@[expose]
def upgradesAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id (.upgrade exe) => ((M.step s ev).1, [.upgrade id exe])
      | _ => M.step s ev }

/-- A wrong machine: `M`, every end of whose program also asks the daemon's exit, so that a
second end heard while a late write holds the name, as a signal's ending then hears, ends the
hold. The headline that an ended session answers every request and touches nothing rejects it. -/
@[expose]
def exitsAgain {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .childExited _ => ((M.step s ev).1, (M.step s ev).2 ++ [.exit])
      | _ => M.step s ev }

/-- A wrong machine: `M`, which types every key a connection sends into the program's terminal,
whatever the session's state, so that one that never attached types, once the session ended, into a
terminal no program reads, and hears nothing of the ending. The headline that an ended session
answers every request and touches nothing rejects it. -/
@[expose]
def typesAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id (.input bytes) => ((M.step s ev).1, [.typePty id bytes])
      | _ => M.step s ev }

/-- A wrong machine: `M`, every attach of which also tells the program's terminal that it gained
focus, whatever the session's state, so that an attach to a session that ended writes to a
terminal no program reads. The headline that an ended session answers every request and touches
nothing rejects it. -/
@[expose]
def focusesAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ (.attach ..) => ((M.step s ev).1, (M.step s ev).2 ++ [.writePty focusIn])
      | _ => M.step s ev }

/-- A wrong machine: `M`, every attach of which also sizes the program's terminal to the attaching
one, whatever the session's state, so that an attach to a session that ended resizes a terminal no
program reads. The headline that an ended session answers every request and touches nothing
rejects it. -/
@[expose]
def resizesAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ (.attach _ cols rows) => ((M.step s ev).1, .resizePty cols rows :: (M.step s ev).2)
      | _ => M.step s ev }

/-- A wrong machine: `M`, which never answers an `info`, so that `ls` and `rename` of a session
that ended hear nothing while its daemon holds the name. The headline that an ended session
answers every request and touches nothing rejects it. -/
@[expose]
def silentAfterEnd {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ .info => ((M.step s ev).1, [])
      | _ => M.step s ev }

/-- A wrong machine: `M`, whose kill is answered by its close alone, so that the client of a kill
of a session that ended is told nothing of how it ended. The headline that an ended session
answers every request and touches nothing rejects it. -/
@[expose]
def killsUntold {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id .kill => ((M.step s ev).1, (M.step s ev).2.filter (!Effect.sendsTo id ·))
      | _ => M.step s ev }

/-- A wrong machine: `M`, whose attach also drops the checkpoint, as linger's daemon did once its
program ended, so that an attach between an ending and its daemon's exit discards a session the
ending kept to resume. The headline that an ended session answers every request and touches nothing
rejects it. -/
@[expose]
def dropsAtAttach {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg _ (.attach ..) => ((M.step s ev).1, (M.step s ev).2 ++ [.dropCheckpoint])
      | _ => M.step s ev }

/-- A wrong machine: `M`, which drops the checkpoint where it keeps one as a signal ends its program
while a connection is attached, as linger's daemon did, taking an ending seen as it happens for the
program's own word, so that the system's stop at shutdown discards a session somebody watched. The
headline that an ending is told as the protocol says rejects it. -/
@[expose]
def dropsInterrupted {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .childExited (.signaled _) =>
        if (M.peers s).any (·.attached) then
          ((M.step s ev).1, (M.step s ev).2.map fun e => if e.saves then .dropCheckpoint else e)
        else M.step s ev
      | _ => M.step s ev }

/-- A wrong machine: `M`, which drops the checkpoint where it keeps one as its program ends in a way
it did not see, as of a program it took over, while a connection is attached, as linger's daemon
did, so that a session whose program's end nobody saw is discarded. The headline that an ending is
told as the protocol says rejects it. -/
@[expose]
def dropsUnknown {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .childExited .unknown =>
        if (M.peers s).any (·.attached) then
          ((M.step s ev).1, (M.step s ev).2.map fun e => if e.saves then .dropCheckpoint else e)
        else M.step s ev
      | _ => M.step s ev }

/-- A wrong machine: `M`, which refuses every size it is sent, saying that the session ended,
so that a `resize` of a session that ended hears a second word for its ending. The headline that
an ended session answers every request and touches nothing rejects it. -/
@[expose]
def refusesResize {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id (.resize ..) =>
        ((M.step s ev).1, [.send id (.err "the session ended".toUTF8.toList)])
      | _ => M.step s ev }

/-- A wrong machine: `M`, which refuses every upgrade it is asked for, saying that the session
ended, so that an upgrade of a session that ended hears a second word for its ending. The headline
that an ended session answers every request and touches nothing rejects it. -/
@[expose]
def refusesUpgrade {V Plan : Type} (M : Machine V Plan) : Machine V Plan :=
  { M with
    step := fun s ev =>
      match ev with
      | .msg id (.upgrade _) =>
        ((M.step s ev).1, [.send id (.err "the session ended".toUTF8.toList)])
      | _ => M.step s ev }

end Machine

end Linger.Session
