module

public import Input.CoreSpec
public import Linger.Display.CoreSpec
public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec.Events
public import Linger.Session.CoreSpec.Frozen
public import Linger.Session.CoreSpec.Migrate
public import Linger.Session.CoreSpec.Names
public import Linger.Session.CoreSpec.Values
public import Linger.Target.CoreSpec
public import Os.CoreSpec
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Ops

public section

/-! # What session headlines are stated in

Predicates over the session's operations, which they take as parameters: the bounds a state keeps,
the events a session handles when every effect succeeds, what changes the screen and what reaches
the program, and the reachable states and histories of the daemon's byte queues. Bodies are
exposed: each definition here is its own specification. The client records, events and effects a
session exchanges with its clients and its runtime, the caps its state keeps and how long its
changes may go unsaved, the time its events tell it, where the state a daemon runs comes from and
the states it reaches, what a session does as an event ends it, what a connection may do after its
messages and the sizes a message owes the pty are in `Linger.Session.CoreSpec.Events`, which this
module imports. What the headlines assume of the world,
the effect executor's answers among it, is in `Linger.Session.WorldSpec`, the other values a
session exchanges, a start's answer, how its processes end, the wire and the end record's bytes in
`Linger.Session.CoreSpec.Values`, the bytes older lingers wrote in
`Linger.Session.CoreSpec.Frozen`, what every format linger writes reads back as and what every
format an older linger wrote reads as in `Linger.Session.CoreSpec.Formats`, which imports this
module, how daemons and offline readers claim a session's resources and
the names that lead to sessions' IDs in `Linger.Session.CoreSpec.Names`, and the wrong parts the
kills put in place of the program's in `Linger.Session.CoreSpec.Wrong`. -/

namespace Linger.Session

open Linger.Session.Wire (Msg)

/-! ## The terminal a resume starts its program on -/

/-- How many rows of a screen of `count` rows, `row` each of them from the top, reach down to the
last that shows something: that holds a cell other than a blank one (`Terminal.Render.written`). -/
@[expose]
def shownRows (count : Nat) (row : Nat → Terminal.Vt.Row) : Nat :=
  ((List.range count).reverse.dropWhile fun y =>
      (Terminal.Render.written (row y) .hard).isEmpty).length

/-- What moves the cursor below all that a screen of `count` rows shows, `row` each of them from the
top: to the start of the row below the last that shows something (`shownRows`), or, where that is
the last row, to its start and a line feed, which moves the screen up by a row, its top one into
the history. -/
@[expose]
def below (count : Nat) (row : Nat → Terminal.Vt.Row) : List Terminal.Render.Write :=
  if shownRows count row < count then [.csi false [shownRows count row + 1, 1] [] 0x48]
  else [.csi false [count, 1] [] 0x48, .control 0x0A]

/-- **The terminal a resume starts its program on**, of the emulator `T`, from the terminal `v` that
the session's checkpoint holds: `v` handed back to a shell as linger hands a person's terminal back
(`Terminal.Render.handback`), then with its cursor below all that its screen shows (`below`). The
program that used `v` ended without setting it back, as every program does as its host loses power,
and the one a resume starts expects a terminal of its own: the main screen, no mode, colour, tab
stop, keyboard protocol or title another program set, and a row of its own to begin on. What the
main screen and the history show stays. -/
@[expose]
def renewed {V : Type} (T : Terminal.Ops V) (v : V) : V :=
  let back :=
    T.feed v ((Terminal.Render.handback (T.colCount v)).flatMap Terminal.Render.Write.bytes)
  T.feed back ((below (T.rowCount back) (T.getRow back)).flatMap Terminal.Render.Write.bytes)

/-! ## What reaches the screen and the program -/

/-- Whether an effect writes the program's terminal the input of the connection `id`. -/
@[expose]
def Effect.types {Plan : Type} (id : Nat) : Effect Plan → Bool
  | .typePty i _ => i == id
  | _ => false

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

/-- The text of a paste's pieces the daemon holds after keys, from the text `held` before them, as
`Hears.keys` writes them: a piece's text added to the text held, while the two take at most
`Wire.pasteCap` bytes, and none after any other key. -/
@[expose]
def Hears.kept : String → List Wire.Key → String
  | held, [] => held
  | held, .piece text :: rest =>
    Hears.kept (if held.utf8ByteSize + text.utf8ByteSize ≤ Wire.pasteCap then held ++ text else "")
      rest
  | _, .event _ :: rest => Hears.kept "" rest

/-- The text of a paste's pieces the daemon holds of a connection after a message from it, from the
text `held` before it, with the rights `r` the connection sends it with: what its keys leave held
(`Hears.kept`), and none after its input, when it is no watcher; and `held` after any other
message. -/
@[expose]
def Hears.held (r : Rights) (held : String) : Wire.Msg → String
  | .input _ => if r.mode == .readOnly then held else ""
  | .keys ks => if r.mode == .readOnly then held else Hears.kept held ks
  | _ => held

/-- The text of a paste's pieces the daemon holds of the connection `id`, whose record is `c`, after
an event: what a message from it leaves held (`Hears.held`), and what its record held at any other
event. -/
@[expose]
def Hears.heldAt (id : Nat) (c : Peer) : Event → String
  | .msg i m => if i = id then Hears.held (Rights.of c) c.held m else c.held
  | _ => c.held

/-- **What messages write the program**, read in order from the rights `r` of the connection that
sent them and the text `held` of a paste's pieces the daemon holds of it, to a program whose
terminal holds the modes `modes` and whose size is `size`, when `others` says whether another
connection can type: in one write, of each input message from a connection that is no watcher, the
text held, as a paste of its own when any was held (`Hears.enc`), then its bytes, and of each
`keys` message from one that writes anything (`Hears.writes`), the bytes of its keys
(`Hears.keys`); `focusIn` when an attach of a connection not yet attached, asking to write, makes
it the first that can, and `focusOut` when a writer's `detachAll` detaches every connection that
can, to a program that asked for focus reports; and nothing after a message that ends what the
connection does, a kill from a connection that is no watcher or a `detachAll` from an attached one
(`Rights.read`). -/
@[expose]
def Hears.msgs (modes : Terminal.Vt.Modes) (size : Nat × Nat) (others : Bool) :
    Rights → String → List Wire.Msg → List (List UInt8)
  | _, _, [] => []
  | r, held, .input bytes :: rest =>
    if r.mode == .readOnly then Hears.msgs modes size others r held rest
    else
      ((if held.isEmpty then [] else Hears.enc modes size (.paste held)) ++ bytes) ::
        Hears.msgs modes size others r "" rest
  | r, held, .keys keys :: rest =>
    if r.mode == .readOnly then Hears.msgs modes size others r held rest
    else
      (if Hears.writes (Hears.enc modes size) held keys then
          [Hears.keys (Hears.enc modes size) held keys]
        else []) ++
        Hears.msgs modes size others r (Hears.kept held keys) rest
  | r, held, .attach asked _ _ :: rest =>
    if r.attached then Hears.msgs modes size others r held rest
    else
      (if modes.focusEvents && !others && asked == .writable then [focusIn] else []) ++
        Hears.msgs modes size others ⟨true, asked⟩ held rest
  | r, held, .kill :: rest =>
    if r.mode == .readOnly then Hears.msgs modes size others r held rest else []
  | r, held, .detachAll :: rest =>
    if r.mode == .readOnly then Hears.msgs modes size others r held rest
    else
      (if modes.focusEvents && (others || r.attached) then [focusOut] else []) ++
        if r.attached then [] else Hears.msgs modes size false r held rest
  | r, held, _ :: rest => Hears.msgs modes size others r held rest

/-- **What the program is owed at an event**, in order, at a state whose records `client?` finds
and whose connections are `roster`, whose terminal holds the modes `modes` and has the size `size`
as the program reads the event, and whose screen and scanner are `m`: at a message from a
connection the state holds a record of, what `Hears.msgs` gives that message from the rights of its
record and the text its record holds; at bytes from it its framer cannot read, which
the session closes, and at its close, the report it owes as it leaves (`Hears.left`), to a program
that asked for focus reports; at a chunk of output, in one write, the answers the mediation
`mediate` gives to the queries in it, if any; and nothing at any other event. -/
@[expose]
def Hears.owed {V : Type}
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (modes : Terminal.Vt.Modes) (size : Nat × Nat) (client? : Nat → Option Peer)
    (roster : List Peer) (m : V × Terminal.Mediation.Scan) : Event → List (List UInt8)
  | .msg id m =>
    (client? id).elim [] fun c =>
      Hears.msgs modes size (Hears.others roster id) (Rights.of c) c.held [m]
  | .malformed id | .closed id =>
    (client? id).elim [] (Hears.left modes.focusEvents (Hears.others roster id))
  | .ptyOut chunk =>
    if (mediate m.1 m.2 chunk).replies.isEmpty then [] else [(mediate m.1 m.2 chunk).replies]
  | _ => []

/-- **The program hears exactly its input, its focus reports and its answers**
(`program_hears_exactly`), of a machine, how it boots, how it loads a handoff and its transition,
whose records `client?` finds and whose connections are `roster`, and whose screen, scanner,
terminal modes and terminal size `screen`, `scanner`, `modes` and `size` observe, with the mediation
`mediate`: at every state the machine reaches, each event writes the program's terminal exactly
what `Hears.owed` gives, under the modes the screen holds as the event comes and at the size the
size rule leaves it (`Size.after`), and nothing once an event ended the session
(`Trace.unended`); a chunk of output asks those writes before any other effect
(`Effect.ptyLeads`); before the session ended, an input or `keys` message asks nothing but the
pty's resize the size rule owes it, first, then the restarts that resize owes the connections that
follow the session's size (`Effect.restarts`), and writes to the program's terminal of its
connection's input (`Effect.types`), and each event leaves a connection the text of a paste's
pieces `Hears.heldAt` gives it, and a new connection none; and no connection's record holds more
than `Wire.pasteCap` bytes of it. -/
@[expose, reducible]
def HearsExactly {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (roster : S → List Peer) (screen : S → V)
    (scanner : S → Terminal.Mediation.Scan) (modes : V → Terminal.Vt.Modes) (size : S → Nat × Nat)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (ev : Event) (id : Nat) (chunk : List UInt8)
    (keys : List Wire.Key),
    (reach boot load step o pre).map (fun s => (step s ev).2.filterMap Effect.pty?) =
        (reach boot load step o pre).map
          (fun s =>
            bif Trace.unended pre then
              Hears.owed mediate (modes (screen s))
                (Size.after (modes (screen s)) (client? s) (roster s) (size s) ev) (client? s)
                (roster s) (screen s, scanner s) ev
            else []) ∧
      (reach boot load step o pre).all
          (fun s =>
            Effect.ptyLeads (step s (.ptyOut chunk)).2 &&
              (!Trace.unended pre ||
                ((((step s (.msg id (.input chunk))).2.dropWhile (·.resizes)).dropWhile
                        (·.restarts)).all
                    (·.types id) &&
                  (((step s (.msg id (.keys keys))).2.dropWhile (·.resizes)).dropWhile
                        (·.restarts)).all
                    (·.types id))) &&
              (!Trace.unended pre ||
                (client? (step s ev).1 id).all fun c' =>
                  c'.held == (client? s id).elim "" fun c => Hears.heldAt id c ev) &&
              (roster s).all fun c => decide (c.held.utf8ByteSize ≤ Wire.pasteCap)) =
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
`fresh` whether the connection attached in them, `modes` the modes the terminal holds, and `size`
and `v` the terminal's size and screen: at each message, the new size the size rule gives it, if
any (`Size.ask`), as a resize of the pty, then, at the message that attaches the connection, the
repaint (`start`) of the screen as that size leaves it (`resize`), to that connection; and nothing
after a message that ends what the connection does. -/
@[expose]
def Repaint.msgs {V Plan : Type} (resize : V → Nat → Nat → V) (start : V → Plan)
    (modes : Terminal.Vt.Modes) (roster : List Peer) (id : Nat) :
    Peer → Bool → Nat × Nat → V → List Wire.Msg → List (Effect Plan)
  | _, _, _, _, [] => []
  | c, fresh, size, v, m :: rest =>
    match Size.ask modes roster c fresh size m with
    | none => []
    | some (next, c', fresh') =>
      next.toList.map (fun size => Effect.resizePty (UInt32.ofNat size.1) (UInt32.ofNat size.2)) ++
        (if !c.attached && c'.attached then
          [Effect.replay id (start (next.elim v fun size => resize v size.1 size.2))]
        else []) ++
        Repaint.msgs resize start modes roster id c' fresh' (next.getD size)
          (next.elim v fun size => resize v size.1 size.2) rest

/-- **The pty's resizes and the repaints owed at an event**, in order, at a state whose records
`client?` finds and whose connections are `roster`, with a terminal that holds the modes `modes`,
whose size is `size` and whose screen is `v`: at a message from a connection the state holds a
record of, what that message asks (`Repaint.msgs`), from its record; as a connection leaves, closed
or for bytes its framer cannot read, the pty's resize its leaving owes (`Size.heir`); none at any
other event. -/
@[expose]
def Repaint.owed {V Plan : Type} (resize : V → Nat → Nat → V) (start : V → Plan)
    (modes : Terminal.Vt.Modes) (client? : Nat → Option Peer) (roster : List Peer)
    (size : Nat × Nat) (v : V) : Event → List (Effect Plan)
  | .msg id m =>
    match client? id with
    | none => []
    | some c => Repaint.msgs resize start modes roster id c false size v [m]
  | .malformed id | .closed id =>
    (Size.heir roster id size).map fun size =>
      Effect.resizePty (UInt32.ofNat size.1) (UInt32.ofNat size.2)
  | _ => []

/-- Whether a message attaches a connection not yet attached, from the connection whose record
`c` the session holds: the message is an attach, and the connection is not attached. -/
@[expose]
def Repaint.first (c : Option Peer) : Wire.Msg → Bool
  | .attach .. => c.any (!·.attached)
  | _ => false

/-- Whether effects ask nothing before their first repaint but the pty's resizes, then the restarts
of the connections that follow the session's size (`Peer.follows`), then writes of the focus-in
report (`focusIn`) to the program's terminal, then the size the repaint shows. -/
@[expose]
def Repaint.leads {Plan : Type} (effs : List (Effect Plan)) : Bool :=
  ((((effs.takeWhile (!·.replays)).dropWhile (·.resizes)).dropWhile (·.restarts)).dropWhile
        (·.pty? == some focusIn)).all
    (·.sizes)

/-- Whether each repaint among effects comes right after the size `size` of the screen it shows,
told to its connection (`Wire.Msg.sized`), and a size is told only right before such a repaint. -/
@[expose]
def Repaint.sized {Plan : Type} (size : Nat × Nat) : List (Effect Plan) → Bool
  | [] => true
  | .send id (.sized cols rows) :: .replay to _ :: rest =>
    id == to && cols == UInt32.ofNat size.1 && rows == UInt32.ofNat size.2 &&
      Repaint.sized size rest
  | .send _ (.sized ..) :: _ | .replay .. :: _ => false
  | _ :: rest => Repaint.sized size rest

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
whose screen and scanner `screen` and `scanner` observe, with a terminal that holds the modes
`modes`, of `cols` columns and `rows` rows, that `resize` resizes, the mediation `mediate`, which
`finish` ends, the repaint `start` of a screen, the text `screenText` a capture of a screen shows
and the text `historyText` a capture of its history shows: at every state the machine reaches, each
event asks the pty's resizes and the repaints `Repaint.owed` gives, in order, so that an attach is
answered by a repaint of the screen as its size leaves it, to its connection alone, and, once an
event ended the session (`Trace.unended`), no resize and a repaint of the screen as it is; an attach
of a connection not yet attached (`Repaint.first`) asks nothing before its repaint but the pty's
resize, the restarts it owes, the focus-in report and the size the repaint shows, in that order
(`Repaint.leads`); a chunk of output asks nothing but writes to the program's terminal and output
frames; at every event but a connection's message or bytes its framer cannot read, the output
frames are the bytes the event releases (`Output.released`), the same frames to each attached
connection, in roster order, in frames that fit and that cut no UTF-8 character and no whole OSC
that fits a frame (`Output.Sent`), so that a client that leaves between two frames leaves its
terminal outside both, but to a connection that attached while the scanner passed a string
(`Output.passes`), which it never was inside, the bytes the event releases to a connection outside
the string (`Output.outside`) until the string ends (`Output.joinedAfter`); the output frames of a
message, and of bytes a framer cannot read, go to its connection alone; a capture of the screen,
from a connection the state holds a record of that did not attach, carries the screen's text, its
output frames' payloads (`Effect.outputPayload`) joined in order; a capture of the history, from
such a connection, carries the history's text likewise; a capture from an attached connection is
refused, with an error alone, so that every output frame an attached connection is sent is the
session's output or its repaint, never an answer; and a resize from an attached connection asks
nothing but the pty's resize and the restarts it owes the connections that follow the session's
size (`ClientsFollowSize`), neither an output frame nor a repaint: a client keeps the screen it
holds and lays it out at its new size itself. -/
@[expose, reducible]
def ClientsSeeScreen {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (client? : S → Nat → Option Peer) (roster : S → List Peer) (screen : S → V)
    (scanner : S → Terminal.Mediation.Scan) (modes : V → Terminal.Vt.Modes) (cols rows : V → Nat)
    (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan) (start : V → Plan)
    (screenText historyText : V → List UInt8) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (s : S),
    reach boot load step o pre = some s →
      ∀ (ev : Event) (id : Nat) (m : Wire.Msg) (chunk : List UInt8),
        (step s ev).2.filter (fun e => e.resizes || e.replays) =
            (bif Trace.unended pre then
              Repaint.owed resize start (modes (screen s)) (client? s) (roster s)
                (cols (screen s), rows (screen s)) (screen s) ev
            else
              (Repaint.owed (fun v _ _ => v) start (modes (screen s)) (client? s) (roster s)
                    (cols (screen s), rows (screen s)) (screen s) ev).filter
                (·.replays)) ∧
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
          ((client? s id).any (!·.attached) = true →
            ((step s (.msg id .screen)).2.filterMap Effect.outputPayload).flatten =
              screenText (screen s)) ∧
          ((client? s id).any (!·.attached) = true →
            ((step s (.msg id .history)).2.filterMap Effect.outputPayload).flatten =
              historyText (screen s)) ∧
          ((client? s id).any (·.attached) = true →
            (∃ why, (step s (.msg id .screen)).2 = [.send id (.err why)]) ∧
              ∃ why, (step s (.msg id .history)).2 = [.send id (.err why)]) ∧
          ((client? s id).any (·.attached) = true →
            ∀ cols rows,
              (step s (.msg id (.resize cols rows))).2.all (fun e => e.resizes || e.restarts) =
                true)

/-- **A client with no size of its own follows the session's terminal at its size**
(`clients_follow_size`), of a machine, how it boots, how it loads a handoff and its transition,
whose connections are `roster`, whose screen `screen` observes, of `cols` columns and `rows` rows,
which counts the rows that entered its history (`pushes`) and left it back to its screen
(`takes`): at every state the machine reaches, each event tells a connection the size of the
screen it leaves right before each repaint it asks, to the repaint's connection, and at no other
place (`Repaint.sized`), so that a client lays each repaint out at the size it shows; and an event
that resizes the session's terminal as the size rule owes (`Size.owed`), asking the pty's resize
(`Effect.resizes`), which `WritersOnly` and `ClientsSeeScreen` tie to the screen's size, restarts
each connection after it that follows the session's terminal at its size (`Peer.follows`), in
roster order, from the counts of the screen before it, which the output the connection was sent
leaves (`Effect.restart`), and any other event restarts none, so that such a client, as a watch
is, is shown the screen anew at its new size, after what it missed of the history, and a client
with a size of its own, whose terminal lays the screen out itself, is never restarted. -/
@[expose, reducible]
def ClientsFollowSize {V S W Plan : Type}
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (roster : S → List Peer) (screen : S → V) (cols rows pushes takes : V → Nat) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (s : S),
    reach boot load step o pre = some s →
      ∀ ev : Event,
        Repaint.sized (cols (screen (step s ev).1), rows (screen (step s ev).1)) (step s ev).2 =
            true ∧
          (step s ev).2.filter Effect.restarts =
            bif (step s ev).2.any (·.resizes) then
              ((roster (step s ev).1).filter Peer.follows).map fun c =>
                Effect.restart c.id (pushes (screen s), takes (screen s))
            else []

/-- **The session's bounds**, at every state a daemon runs, given how it boots, how it loads a
handoff and its transition, read through its fields and its next tick: it holds at most `maxFields`
fields of its own; every event asks only effects a connection can read (`Effect.Fits`); a message
answers its connection once at most (`Effect.OneReply`) and resizes the pty once at most; and once a
tick leaves the session asking for another, that one, when it comes, leaves it asking for none. -/
@[expose, reducible]
def Bounds {V S W Plan : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Event → S × List (Effect Plan))
    (fields : S → List (String × String)) (nextTick : S → Option Nat) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (s : S),
    reach boot load step o pre = some s →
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
handler ends at exec by itself, but an ignored signal, the signal mask, each open descriptor and an
opt-out of transparent huge pages survive exec. -/
structure Spawn.Reset where
  /-- Every signal goes back to its default action. -/
  dispositions : Bool
  /-- No signal stays blocked. -/
  mask : Bool
  /-- No descriptor stays open from 3 up, past the three of the program's terminal. -/
  descriptors : Bool
  /-- Whether the program's opt-out of transparent huge pages is cleared. -/
  hugePages : Bool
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
  /-- Whether its opt-out of transparent huge pages is clear: on Linux with transparent huge pages,
  whether its `/proc` status reads `THP_enabled: 1`. -/
  hugePages : Bool

end Linger.Session

namespace Linger.Session.Start

/-- What a start of a name comes to, from what it heard of the daemon that answers for the name,
whether a saved session holds it and how its program's start went: the program runs, a session
holds the name, as the plan says which, or no session holds it and the program could not start,
for this reason. -/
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
no descriptor stays open past the three of the program's terminal, and the program's opt-out of
transparent huge pages is cleared. -/
@[expose]
def cleanReset : Spawn.Reset :=
  { dispositions := true, mask := true, descriptors := true, hugePages := true }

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

/-- What `start` does with a name, from what it heard of the daemon that answers for it and
whether a saved session holds it: a live session comes first, its daemon owning the saved state
too, then one that ended, whose daemon holds the name until its last writes are over, then a saved
one, and a name no session holds is taken. -/
@[expose]
def planOf (heard : Heard) (saved : Bool) : Plan :=
  match heard with
  | .live => .running
  | .ended => .ending
  | .nobody => if saved then .saved else .take

/-- What a start of a name comes to, from what it heard of the daemon that answers for it, whether
a saved session holds it and how its program's start went: a session that holds the name keeps
it, as `planOf` says which, and under a name no session holds the program runs, or fails for its
own reason. -/
@[expose]
def expected (heard : Heard) (saved : Bool) (fails : Option Spawn.Failure) : Result :=
  if heard != .nobody || saved then .held (planOf heard saved) else fails.elim .started .failed

/-- What a resume of a name comes to, from what it heard of the daemon that answers for it and
whether a saved session holds it: the session a start would find holding the name (`planOf`)
decides, a live one before one that ended, whose daemon holds the name until its last writes are
over, and that before a saved one, so that a resume runs a saved session again exactly
where a start would refuse the name for that saved session, and starts nothing where a start would
take the name. -/
@[expose]
def resumeOf (heard : Heard) (saved : Bool) : Resumption :=
  match planOf heard saved with
  | .running => .running
  | .ending => .ending
  | .saved => .resume
  | .take => .missing

end Linger.Session.Start

namespace Linger.Session.Driver

/-- A transport operation reports whether its target disconnected, and a write of a connection's
input whether it was dropped. Other effects cannot enqueue feedback: a stop asks the program to end
and waits for nothing, and the program's end is a later round's event (`Event.stopped`); a
checkpoint is handed to the disk's writer, which tells the session how its save ended in a later
round (`Event.checkpointSaved`, `Event.checkpointFailed`), never as its reply. -/
abbrev Reply {Plan : Type} : Effect Plan → Type
  | .send .. | .replay .. | .close .. | .typePty .. => Bool
  | _ => Unit

/-- The reply of an effect that succeeded: its target stayed connected, or its input was kept. -/
@[expose]
def success {Plan : Type} : (eff : Effect Plan) → Reply eff
  | .send .. | .replay .. | .close .. | .typePty .. => false
  | .restart .. | .writePty .. | .resizePty .. | .stopProgram | .hangUp | .checkpoint |
    .dropCheckpoint | .finalScreen | .dropFinalScreen | .record _ | .exit | .upgrade .. => ()

/-- A transition whose effects each carry the state its event leaves, the state a driver executes
them with. -/
@[expose]
def withState {S E F : Type} (step : S → E → S × List F) (s : S) (ev : E) : S × List (S × F) :=
  ((step s ev).1, (step s ev).2.map ((step s ev).1, ·))

/-- The events a session handles when a driver hands it `events` and every effect succeeds:
`Handles step s events handled exits` says that from state `s` a session with transition `step`
handles `handled`, which is `events` in order, up to the first whose effects ask the daemon to
exit, and `exits` says whether one did. At most one `handled` and `exits` fit `s` and `events`. -/
inductive Handles {S Plan : Type} (step : S → Event → S × List (Effect Plan)) :
    S → List Event → List Event → Bool → Prop where
  /-- No event is left, and none asked the daemon to exit. -/
  | done (s : S) : Handles step s [] [] false
  /-- An event whose effects ask the daemon to exit is the last one handled. -/
  |
  exit (s : S) (ev : Event) (rest : List Event) (asks : Effect.exit ∈ (step s ev).2) :
    Handles step s (ev :: rest) [ev] true
  /-- Any other event is handled, then the events after it. -/
  |
  next (s : S) (ev : Event) (rest handled : List Event) (exits : Bool)
    (stays : Effect.exit ∉ (step s ev).2) (later : Handles step (step s ev).1 rest handled exits) :
    Handles step s (ev :: rest) (ev :: handled) exits

/-- The driver's state between events. -/
structure Result (S World : Type) where
  /-- The session state. -/
  st : S
  /-- The interpreter's world. -/
  world : World
  /-- An event's effects requested exit, so no later event is consumed. -/
  exiting : Bool := false

/-- The events an effect's reply feeds back to the session: a transport effect whose connection
went away feeds back its close, and a write of a connection's input that was dropped the drop. -/
@[expose]
def feedback {Plan : Type} : (eff : Effect Plan) → Reply eff → List Event
  | .send id _, gone => if gone then [.closed id] else []
  | .replay id _, gone => if gone then [.closed id] else []
  | .close id, gone => if gone then [.closed id] else []
  | .typePty id bytes, dropped => if dropped then [.dropped id bytes.length] else []
  | .restart .., _ | .writePty _, _ | .resizePty .., _ | .stopProgram, _ | .hangUp, _ | .checkpoint,
    _ | .dropCheckpoint, _ | .finalScreen, _ | .dropFinalScreen, _ | .record _, _ | .exit, _ |
    .upgrade .., _ => []

/-- How deep an event is in the chain of feedback: an event from outside, the program's end and how
a save ended among them; a connection's close; a dropped input. -/
@[expose]
def eventDepth : Event → Nat
  | .dropped .. => 0
  | .closed _ => 1
  | _ => 2

/-- A strict upper bound on the depth of the events an effect's reply feeds back. -/
@[expose]
def effectDepth {Plan : Type} : Effect Plan → Nat
  | .send .. | .replay .. | .close .. => 2
  | .typePty .. => 1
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

/-- What a checkpoint holds, given the terminal type: the terminal, the working directory, the
fields of the session's record and when its daemon asked for it. It derives no `Inhabited`: a
default terminal is a choice, not a state the emulator reaches. -/
structure Ckpt (V : Type) where
  /-- The terminal state; its parser state is not saved. -/
  vt : V
  /-- The directory the restored session's child starts in. -/
  cwd : String
  /-- The fields of the session's record, as key/value pairs whose keys are `recordField`s. -/
  fields : List (String × String)
  /-- When the daemon asked for this checkpoint, by the real-time clock in seconds since the
  epoch: the moment whose state it holds, which a daemon writes as it saves its session's
  checkpoint; none for one no daemon dated, as a session's snapshot (`Machine.snapshot`) and a
  checkpoint of a format before 13 hold. -/
  asked : Option Nat := none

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
how a name's end record is written (`writeRecord`), what a summary reads from it of what the
session's daemon saw (`published`), what a daemon's answer tells that its session leaves once it
ended (`told`), the row a listing shows a saved session with (`savedRow`) and when a checkpoint's
daemon asked for it, read from its first bytes (`asked`); every reader of the
file at a name's end record path reads it as the spec decodes it (`Record.decode`). -/
structure Store (V : Type) where
  /-- The bytes a checkpoint is saved as. -/
  save : Ckpt V → ByteArray
  /-- The checkpoint these bytes hold, or `none` for bytes that hold none. -/
  load : ByteArray → Option (Ckpt V)
  /-- Whether a terminal is one the store keeps a checkpoint of: within its resource bounds, and
  each of its cells of at most eight marks, none of them a control, and of width 0, 1 or 2. The
  reader refuses a checkpoint of any other terminal before it holds the terminal in memory. -/
  within : V → Bool
  /-- The bytes a name's end record is written as. -/
  writeRecord : Record → List UInt8
  /-- What a summary reads from an end record's bytes of what the session's daemon saw, which it
  would otherwise ask the daemon: `none` for a record that publishes nothing, or bytes that are no
  record, so that the summary asks. -/
  published : List UInt8 → Option Seen
  /-- What the fields of a daemon's `info` answer tell that its last writes leave of its session
  once it ended (`Effect.leaves`): its end record and whether its checkpoint is kept, so that a
  listing shows the session by the row it has once they land; none while the session runs. -/
  told : List (String × String) → Option (Record × Bool)
  /-- The row a listing shows a saved session with, no daemon answering for it, and the fields it
  adds to the row, of what a read of its end record found, no record, its bytes, or a failure,
  which tells nothing of what is there, and of the first bytes of its checkpoint, of which it reads
  at most `askedSpan`, which say when its daemon asked for it. -/
  savedRow :
    Os.Found (List UInt8) → List UInt8 → Linger.Display.Listing.Row × List (String × String)
  /-- When the daemon asked for the checkpoint these bytes begin (`Ckpt.asked`), read from its
  first `askedSpan` bytes, so that a listing need not read the rest of it: none for bytes that
  begin no checkpoint that holds such a time. -/
  asked : List UInt8 → Option Nat

/-- The format of the checkpoints this version writes. -/
@[expose]
def version : Nat := 13

/-- The most bytes of a checkpoint that a reader of when its daemon asked for it reads
(`Store.asked`): its header, then whether it holds that time and the time, below `2 ^ 64` seconds
since the epoch, as the real-time clock gives one. -/
@[expose]
def askedSpan : Nat := 16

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

/-- The format of a checkpoint a newer linger wrote, of its bytes: the number its header gives,
past `version`, of bytes that begin with the header of that format (`headed`); `none` for bytes
that begin with no such header. -/
@[expose]
def newer (bytes : List UInt8) : Option Nat :=
  ((bytes.drop 4).head?.map (·.toNat)).filter fun v => decide (version < v) && headed v bytes

/-- The bytes of `a` that `b` holds at the same place, in order: of two records of one length, what
is left once each byte where they differ is taken out. -/
@[expose]
def common (a b : List UInt8) : List UInt8 :=
  (a.zip b).filterMap fun p => if p.1 = p.2 then some p.1 else none

/-- The labels `labels` of a record of format `v`, as they meant when it was written: all of them
from format 5, all but `started_by` before it, and, before format 4, also the description a tmux
import gives a record that holds none (`importDescription`). -/
@[expose]
def labelsOf (v : Nat) (labels : List (String × String)) : List (String × String) :=
  if v < 4 ∧ labels.lookup "description" = none then
    labels.filter (·.1 != "started_by") ++ importDescription labels
  else if v < 5 then labels.filter (·.1 != "started_by") else labels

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
what a checkpoint without it loads as. The checkpoint of format 4, 5, 6, 7, 8, 9, 10, 11 or 12 is
of the session whose handoff of format 4, 5, 8, 9, 10, 11, 12, 13 or 14 is frozen too, and saves as
that handoff's snapshot does; the checkpoint of format 13, which holds when its daemon asked for
it, saves as it was written. A second of format 8, which build 535 wrote of characters build 537
widened (`Frozen.checkpoint535`), saves laid out at these widths, each row that holds one printed
anew (`Frozen.saved535`), and so do a third of format 8 and a second of format 9, which builds 537
and 541 wrote of characters this version widens (`Frozen.checkpoint537`, `Frozen.saved537`,
`Frozen.checkpoint541`, `Frozen.saved541`). -/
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
    { format := 10, bytes := Frozen.checkpoint10, saved := Frozen.snapshot12 },
    { format := 11, bytes := Frozen.checkpoint11, saved := Frozen.snapshot13 },
    { format := 12, bytes := Frozen.checkpoint12, saved := Frozen.snapshot14 },
    { format := 13, bytes := Frozen.checkpoint13, saved := Frozen.checkpoint13 },
    { format := 8, bytes := Frozen.checkpoint535, saved := Frozen.saved535 },
    { format := 8, bytes := Frozen.checkpoint537, saved := Frozen.saved537 },
    { format := 9, bytes := Frozen.checkpoint541, saved := Frozen.saved541 }]

/-- **A saved title loads cut between glyphs**, given what linger keeps on disk (`store`), a
terminal's title (`title`) and the terminal with its title set (`retitle`): a checkpoint whose
terminal's title is set to `t` loads exactly when the checkpoint does, whatever `t` is, and its
title loads as a run sets one of `t`'s characters but those that end or cancel an OSC
(`Terminal.Vt.Ref.titleStop`): their longest start within `Terminal.Vt.Ref.titleCap` bytes that
ends between glyphs (`Terminal.Vt.Ref.titleCut`). A linger through step 563 cut a title at a
character to the 2046 bytes it kept, so that every title it cut holds more bytes than this
one's `Terminal.Vt.Ref.titleCap` and loads cut between the glyphs of the title it was cut from. -/
@[expose, reducible]
def TitlesCut {V : Type} (store : Store V) (title : V → String) (retitle : V → String → V) : Prop :=
  ∀ (c : Ckpt V) (t : String),
    (store.load (store.save { c with vt := retitle c.vt t })).map (fun d => title d.vt) =
      (store.load (store.save c)).map fun _ =>
        String.ofList
          (Terminal.Vt.Ref.titleCut (t.toList.filter fun x => !Terminal.Vt.Ref.titleStop x))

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

/-- What a daemon hands on beside the session's state, to the image that replaces it or to the next
worker (`Hold.Start`): the descriptors it holds of the session, by number, its program's id, what it
still owes its program and its connections, and who asked for the image. -/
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
  /-- The signal pipe's read end and write end, both 0 for none. -/
  signals : Nat × Nat
  /-- The descriptors that hold the session's locks. -/
  locks : List Nat
  /-- Every connection the daemon owns, in admission order. -/
  conns : List Conn
  /-- The bytes the daemon still owes its program, in order: none of a session whose holder keeps
  them (`Hold.Start.owed`). -/
  ptyIn : List UInt8
  /-- Whether the session's program is its login shell: it started with no command. -/
  login : Bool
  /-- The connection that asked for the upgrade, which the new image answers. -/
  asker : Nat
  deriving DecidableEq, Repr

/-- Every descriptor a handoff names, which its new image serves the session with: the listening
socket, the pty, both ends of the signal pipe, the locks, every connection and the program's pidfd,
if any. -/
@[expose]
def World.fds (w : World) : List Nat :=
  [w.listenFd, w.ptyFd, w.signals.1, w.signals.2] ++ w.locks ++ w.conns.map (·.fd) ++
    w.programFd.toList

/-- What begins every handoff: `"LNGH"`, then its format's number, one byte. -/
@[expose]
def magic : List UInt8 := [0x4C, 0x4E, 0x47, 0x48]

/-- The format of the handoffs this version writes, in which a worker packs its session for its
holder and for the image an upgrade replaces it with (`Machine.pack`). Its layout is format 16's: it
is a format of its own since what the image that replaces a worker is started as is new too
(`Hold.Talk.begins`), so that no worker replaces itself with a binary that would not take its place
as one. -/
@[expose]
def version : Nat := 17

/-- The formats of the handoffs this version reads: every format from the first to the one it
writes, so that a newer version reads every older format, and a daemon hands its session only to
a binary that lists the format it writes. -/
@[expose]
def formats : List Nat := List.range' 1 version

/-- The first bytes of a handoff of format `v`. -/
@[expose]
def header (v : Nat) : List UInt8 := magic ++ [UInt8.ofNat v]

/-- A count as a handoff writes one before the bytes it counts: seven bits a byte, the lowest
first, each byte but the last with its high bit set (LEB128). -/
@[expose]
def count (n : Nat) : List UInt8 :=
  if h : n < 128 then [UInt8.ofNat n] else UInt8.ofNat (128 + n % 128) :: count (n / 128)
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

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

/-- **A handoff an older linger wrote**, frozen: the format its header names, its bytes, what comes
after they load, and what a session machine shows of the state they load once it came. -/
structure Reference where
  /-- The format its header names. -/
  format : Nat
  /-- Its bytes, as a linger of that format wrote them (`Linger.Session.Frozen`). -/
  bytes : List UInt8
  /-- The events after the load, none but of a handoff written while its program was within a
  sequence: the rest of it, so that what the state then shows tells that it held what came before.
  -/
  after : List Event := []
  /-- What a session machine shows of the state they load, and of the world they load with. -/
  loaded : Loaded

/-- **A handoff of each format**, from the first to this version's, as a linger that writes it wrote
it, and what a session machine shows of the state each loads: what the linger that wrote it held, as
its own decoder reads the bytes, with what a later format added at what a handoff without it loads
as. The handoff of format 16, whose program was within a control sequence as its daemon wrote it, is
here twice: as it loads, and once the program ended the sequence. -/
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
             ("savefailed", "false"), ("savelate", "false"), ("title", "t198"), ("idle", "14"),
             ("lastout", "1797283531"), ("fg", "sleep 7171"), ("fgpid", "165740"),
             ("fgdir", "/usr/bin"), ("ready", "false")],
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
              ("savefailed", "false"), ("savelate", "false"), ("title", "t206"), ("idle", "61"),
              ("lastout", "1797282999"), ("fg", "sleep 7171"), ("fgpid", "120610"),
              ("fgdir", "/srv"), ("echo", "false"), ("ready", "false")],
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
              ("outseq", "1"), ("savefailed", "false"), ("savelate", "false"), ("title", "t214"),
              ("idle", "17"), ("lastout", "1797283832"), ("fg", "sleep 7171"), ("fgpid", "120938"),
              ("fgdir", "/usr/lib"), ("echo", "false"), ("ready", "false")],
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
              ("outseq", "2"), ("savefailed", "false"), ("savelate", "false"), ("title", "t241"),
              ("idle", "72"), ("lastout", "1797284021"), ("fg", "sleep 7171"), ("fgpid", "116566"),
              ("fgdir", "/usr/share"), ("echo", "false"), ("ready", "false")],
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
              ("savefailed", "false"), ("savelate", "false"), ("title", "t439"), ("idle", "25"),
              ("lastout", "1797284343"), ("fg", "sleep 7171"), ("fgpid", "2327"), ("fgdir", "/etc"),
              ("echo", "false"), ("ready", "false"), ("started_by", "cli")],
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
              ("savefailed", "false"), ("savelate", "false"), ("title", "t452"), ("idle", "54"),
              ("lastout", "1797284607"), ("fg", "sleep 7171"), ("fgpid", "72506"),
              ("fgdir", "/var"), ("echo", "false"), ("ready", "false"), ("started_by", "cli")],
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
              ("outseq", "2"), ("savefailed", "false"), ("savelate", "false"), ("title", "t454"),
              ("idle", "65"), ("lastout", "1797284829"), ("fg", "sleep 7171"), ("fgpid", "191297"),
              ("fgdir", "/usr/sbin"), ("echo", "false"), ("ready", "false"), ("started_by", "cli")],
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
              ("outseq", "1"), ("savefailed", "false"), ("savelate", "false"), ("title", "t455"),
              ("idle", "53"), ("lastout", "1797285104"), ("fg", "sleep 7171"), ("fgpid", "125944"),
              ("fgdir", "/usr/local"), ("echo", "false"), ("ready", "false"),
              ("started_by", "cli")],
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
              ("outseq", "1"), ("savefailed", "false"), ("savelate", "false"), ("title", "t512"),
              ("idle", "1"), ("lastout", "1797472222"), ("fg", "sleep 7171"), ("fgpid", "69774"),
              ("fgdir", "/usr/libexec"), ("echo", "false"), ("ready", "false"),
              ("started_by", "cli")],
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
              ("outseq", "1"), ("savefailed", "false"), ("savelate", "false"), ("title", "t533"),
              ("idle", "3"), ("lastout", "1797555277"), ("fg", "sleep 7171"), ("fgpid", "81555"),
              ("fgdir", "/usr/include"), ("echo", "false"), ("ready", "false"),
              ("started_by", "cli")],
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
              ("outseq", "2"), ("savefailed", "false"), ("savelate", "false"), ("title", "t538"),
              ("idle", "671"), ("lastout", "1797632547"), ("fg", "sleep 7171"), ("fgpid", "40037"),
              ("fgdir", "/usr/src"), ("echo", "false"), ("ready", "false"), ("started_by", "cli")],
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
              ptyIn := [], login := false, asker := 19 } } },
    { format := 12, bytes := Frozen.handoff12,
      loaded :=
        {
          peers :=
            [{ id := 19, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
               waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot12, scan := .ground,
          status :=
            { progress := none, running := false, unseen := true, asks := false, askedAt := none },
          owned :=
            { title := "t10", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 2893680622, wallS := 1797751856, login := false,
                    foreground :=
                      some { pid := 165905, argv := ["sleep", "7171"], dir := "/var/local" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := some 2893737925,
          record :=
            [("name", "f10"), ("pid", "165905"), ("created", "1797751853"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'ab\\346\\227\\245e\\314\\201cdef\\346\\227\\245g\
               \\r\\n\\360\\237\\207\\253\\360\\237\\207\\267\\360\\237\\207\\251h\\342\\270\\272\
               \\342\\235\\244\\357\\270\\217i\\r\\njklmnopqr\\342\\235\\244\\357\\270\\217s\\r\
               \\n1234567890123\\r\\n\\033]2;t10\\007\\033[1;32m\\360\\237\\207\\256\\360\\237\\207\
               \\271\\360\\237\\207\\252w\\342\\270\\273\\346\\227\\245\
               \\033[2;3H'; exec sleep 7171"),
              ("start_dir", "/var/local"), ("clients", "0"), ("unseen", "true"),
              ("running", "false"), ("asks", "false"), ("behind", "2"), ("progress", "none"),
              ("cols", "10"), ("rows", "5"), ("cursorx", "2"), ("cursory", "1"), ("alt", "false"),
              ("outseq", "2"), ("savefailed", "false"), ("savelate", "false"), ("title", "t10"),
              ("idle", "1"), ("lastout", "1797751855"), ("fg", "sleep 7171"), ("fgpid", "165905"),
              ("fgdir", "/var/local"), ("echo", "false"), ("ready", "false"),
              ("started_by", "cli")],
          metadata :=
            [("name", "f10"), ("pid", "165905"), ("created", "1797751853"),
              ("cmd",
                "sh -c stty -echo; read x; printf 'ab\\346\\227\\245e\\314\\201cdef\\346\\227\\245g\
               \\r\\n\\360\\237\\207\\253\\360\\237\\207\\267\\360\\237\\207\\251h\\342\\270\\272\
               \\342\\235\\244\\357\\270\\217i\\r\\njklmnopqr\\342\\235\\244\\357\\270\\217s\\r\
               \\n1234567890123\\r\\n\\033]2;t10\\007\\033[1;32m\\360\\237\\207\\256\\360\\237\\207\
               \\271\\360\\237\\207\\252w\\342\\270\\273\\346\\227\\245\
               \\033[2;3H'; exec sleep 7171"),
              ("start_dir", "/var/local")],
          world :=
            { listenFd := 13, ptyFd := 18, childPid := 165905, programFd := none,
              signals := (16, 17), locks := [3, 12, 14],
              conns := [{ fd := 19, owed := [], closeBy := none }], ptyIn := [], login := false,
              asker := 19 } } },
    { format := 13, bytes := Frozen.handoff13,
      loaded :=
        {
          peers :=
            [{ id := 19, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
               waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot13, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t11", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 3008129950, wallS := 1797866305, login := false,
                    foreground :=
                      some { pid := 137131, argv := ["sleep", "7171"], dir := "/var/opt" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := some 3008186581,
          record :=
            [("name", "w11"), ("pid", "137131"), ("created", "1797866302"),
              ("cmd",
                "sh -c stty -echo; read x; printf '\\033]2;t11\\007\\033[1;33mabcdef\
               \\0337\\033[?7l\\r\\nghijkl'; exec sleep 7171"),
              ("start_dir", "/var/opt"), ("clients", "0"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "0"), ("progress", "none"),
              ("cols", "6"), ("rows", "3"), ("cursorx", "5"), ("cursory", "1"), ("alt", "false"),
              ("outseq", "1"), ("savefailed", "false"), ("savelate", "false"), ("title", "t11"),
              ("idle", "3"), ("lastout", "1797866302"), ("fg", "sleep 7171"), ("fgpid", "137131"),
              ("fgdir", "/var/opt"), ("echo", "false"), ("ready", "false"), ("started_by", "cli")],
          metadata :=
            [("name", "w11"), ("pid", "137131"), ("created", "1797866302"),
              ("cmd",
                "sh -c stty -echo; read x; printf '\\033]2;t11\\007\\033[1;33mabcdef\
               \\0337\\033[?7l\\r\\nghijkl'; exec sleep 7171"),
              ("start_dir", "/var/opt")],
          world :=
            { listenFd := 13, ptyFd := 18, childPid := 137131, programFd := none,
              signals := (16, 17), locks := [3, 12, 14],
              conns := [{ fd := 19, owed := [], closeBy := none }], ptyIn := [], login := false,
              asker := 19 } } },
    { format := 14, bytes := Frozen.handoff14,
      loaded :=
        {
          peers :=
            [{ id := 19, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
               waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot14, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t12", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 3022468846, wallS := 1797880644, login := false,
                    foreground :=
                      some { pid := 69177, argv := ["sleep", "7272"], dir := "/usr/share" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := some 3022524801,
          record :=
            [("name", "w12"), ("pid", "69177"), ("created", "1797880640"),
              ("cmd",
                "sh -c stty -echo; read x; printf '\\033]2;t12\\007a1\\r\\na2\\r\\na3\\r\\na4'; \
                read y; printf '\\033[3J\\r\\nb1\\r\\nb2\\r\\nb3'; exec sleep 7272"),
              ("start_dir", "/usr/share"), ("clients", "0"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "0"), ("progress", "none"),
              ("cols", "6"), ("rows", "3"), ("cursorx", "2"), ("cursory", "2"), ("alt", "false"),
              ("outseq", "3"), ("savefailed", "false"), ("savelate", "false"), ("title", "t12"),
              ("idle", "3"), ("lastout", "1797880641"), ("fg", "sleep 7272"), ("fgpid", "69177"),
              ("fgdir", "/usr/share"), ("echo", "false"), ("ready", "false"),
              ("started_by", "cli")],
          metadata :=
            [("name", "w12"), ("pid", "69177"), ("created", "1797880640"),
              ("cmd",
                "sh -c stty -echo; read x; printf '\\033]2;t12\\007a1\\r\\na2\\r\\na3\\r\\na4'; \
                read y; printf '\\033[3J\\r\\nb1\\r\\nb2\\r\\nb3'; exec sleep 7272"),
              ("start_dir", "/usr/share")],
          world :=
            { listenFd := 13, ptyFd := 18, childPid := 69177, programFd := none,
              signals := (16, 17), locks := [3, 12, 14],
              conns := [{ fd := 19, owed := [], closeBy := none }], ptyIn := [], login := false,
              asker := 19 } } },
    { format := 15, bytes := Frozen.handoff15,
      loaded :=
        {
          peers :=
            [{ id := 19, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
               waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot15, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t13", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 3209896985, wallS := 1798068072, login := false,
                    foreground :=
                      some { pid := 80396, argv := ["sleep", "7373"], dir := "/usr/include" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := some 3209956483,
          record :=
            [("name", "w13"), ("pid", "80396"), ("created", "1798068072"),
              ("cmd",
                "sh -c stty -echo; read x; printf '\\033]2;t13\\007s1\\r\\ns2\\r\\ns3'; \
                exec sleep 7373"),
              ("start_dir", "/usr/include"), ("clients", "0"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "1"), ("progress", "none"),
              ("cols", "6"), ("rows", "3"), ("cursorx", "2"), ("cursory", "2"), ("alt", "false"),
              ("outseq", "1"), ("savefailed", "false"), ("savelate", "false"),
              ("lastsave", "1798068073"), ("title", "t13"), ("idle", "0"),
              ("lastout", "1798068072"), ("fg", "sleep 7373"), ("fgpid", "80396"),
              ("fgdir", "/usr/include"), ("echo", "false"), ("ready", "false"),
              ("started_by", "cli")],
          metadata :=
            [("name", "w13"), ("pid", "80396"), ("created", "1798068072"),
              ("cmd",
                "sh -c stty -echo; read x; printf '\\033]2;t13\\007s1\\r\\ns2\\r\\ns3'; \
                exec sleep 7373"),
              ("start_dir", "/usr/include")],
          world :=
            { listenFd := 13, ptyFd := 18, childPid := 80396, programFd := none,
              signals := (16, 17), locks := [3, 12, 14],
              conns := [{ fd := 19, owed := [], closeBy := none }], ptyIn := [], login := false,
              asker := 19 } } },
    { format := 16, bytes := Frozen.handoff16,
      loaded :=
        {
          peers :=
            [{ id := 18, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
               waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot16, scan := .csi [0x33, 0x5B, 0x1B],
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t16", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 543001856, wallS := 1798251707, login := false,
                    foreground :=
                      some { pid := 1859387, argv := ["sleep", "7373"], dir := "/usr/include" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := some 543061311,
          record :=
            [("name", "w16"), ("pid", "1859387"), ("created", "1798251707"),
              ("cmd",
                "sh -c stty -echo; read x; printf '\\033]2;t16\\007v1\\r\\nv2\\r\\nv3\\033[3'; \
                exec sleep 7373"),
              ("start_dir", "/usr/include"), ("clients", "0"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "0"), ("progress", "none"),
              ("cols", "6"), ("rows", "3"), ("cursorx", "2"), ("cursory", "2"), ("alt", "false"),
              ("outseq", "1"), ("savefailed", "false"), ("savelate", "false"),
              ("lastsave", "1798251707"), ("title", "t16"), ("idle", "0"),
              ("lastout", "1798251707"), ("fg", "sleep 7373"), ("fgpid", "1859387"),
              ("fgdir", "/usr/include"), ("echo", "false"), ("ready", "false"),
              ("started_by", "cli")],
          metadata :=
            [("name", "w16"), ("pid", "1859387"), ("created", "1798251707"),
              ("cmd",
                "sh -c stty -echo; read x; printf '\\033]2;t16\\007v1\\r\\nv2\\r\\nv3\\033[3'; \
                exec sleep 7373"),
              ("start_dir", "/usr/include")],
          world :=
            { listenFd := 12, ptyFd := 17, childPid := 1859387, programFd := none,
              signals := (15, 16), locks := [3, 11, 13],
              conns := [{ fd := 18, owed := [], closeBy := none }], ptyIn := [], login := false,
              asker := 18 } } },
    { format := 16, bytes := Frozen.handoff16, after := [.ptyOut [0x31, 0x6D, 0x72]],
      loaded :=
        {
          peers :=
            [{ id := 18, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
               waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot16Ended, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t16", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 543001856, wallS := 1798251707, login := false,
                    foreground :=
                      some { pid := 1859387, argv := ["sleep", "7373"], dir := "/usr/include" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := some 543061311,
          record :=
            [("name", "w16"), ("pid", "1859387"), ("created", "1798251707"),
              ("cmd",
                "sh -c stty -echo; read x; printf '\\033]2;t16\\007v1\\r\\nv2\\r\\nv3\\033[3'; \
                exec sleep 7373"),
              ("start_dir", "/usr/include"), ("clients", "0"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "1"), ("progress", "none"),
              ("cols", "6"), ("rows", "3"), ("cursorx", "3"), ("cursory", "2"), ("alt", "false"),
              ("outseq", "2"), ("savefailed", "false"), ("savelate", "false"),
              ("lastsave", "1798251707"), ("title", "t16"), ("idle", "0"),
              ("lastout", "1798251707"), ("fg", "sleep 7373"), ("fgpid", "1859387"),
              ("fgdir", "/usr/include"), ("echo", "false"), ("ready", "false"),
              ("started_by", "cli")],
          metadata :=
            [("name", "w16"), ("pid", "1859387"), ("created", "1798251707"),
              ("cmd",
                "sh -c stty -echo; read x; printf '\\033]2;t16\\007v1\\r\\nv2\\r\\nv3\\033[3'; \
                exec sleep 7373"),
              ("start_dir", "/usr/include")],
          world :=
            { listenFd := 12, ptyFd := 17, childPid := 1859387, programFd := none,
              signals := (15, 16), locks := [3, 11, 13],
              conns := [{ fd := 18, owed := [], closeBy := none }], ptyIn := [], login := false,
              asker := 18 } } },
    { format := 17, bytes := Frozen.handoff17,
      loaded :=
        {
          peers :=
            [{ id := 16, cols := 80, rows := 24, attached := false, mode := .writable, seq := 0,
               waiting := false, dropped := 0 }],
          snapshot := Frozen.snapshot17, scan := .ground,
          status :=
            { progress := none, running := false, unseen := false, asks := false, askedAt := none },
          owned :=
            { title := "t17", asks := false, notice := none,
              commands := { running := none, finished := none },
              observed :=
                some
                  { nowMs := 555220279, wallS := 1798263926, login := false,
                    foreground :=
                      some { pid := 3385058, argv := ["sleep", "7474"], dir := "/usr/include" },
                    echo := some false },
              ready := false, status := none, progress := none },
          wake := some 555279757,
          record :=
            [("name", "w17"), ("pid", "3385058"), ("created", "1798263925"),
              ("cmd",
                "sh -c stty -echo; read x; printf '\\033]2;t17\\007v1\\r\\nv2\\r\\nv3'; \
                exec sleep 7474"),
              ("start_dir", "/usr/include"), ("clients", "0"), ("unseen", "false"),
              ("running", "false"), ("asks", "false"), ("behind", "0"), ("progress", "none"),
              ("cols", "6"), ("rows", "3"), ("cursorx", "2"), ("cursory", "2"), ("alt", "false"),
              ("outseq", "1"), ("savefailed", "false"), ("savelate", "false"),
              ("lastsave", "1798263925"), ("title", "t17"), ("idle", "0"),
              ("lastout", "1798263926"), ("fg", "sleep 7474"), ("fgpid", "3385058"),
              ("fgdir", "/usr/include"), ("echo", "false"), ("ready", "false"),
              ("started_by", "cli")],
          metadata :=
            [("name", "w17"), ("pid", "3385058"), ("created", "1798263925"),
              ("cmd",
                "sh -c stty -echo; read x; printf '\\033]2;t17\\007v1\\r\\nv2\\r\\nv3'; \
                exec sleep 7474"),
              ("start_dir", "/usr/include")],
          world :=
            { listenFd := 12, ptyFd := 17, childPid := 3385058, programFd := none,
              signals := (14, 15), locks := [3, 11, 13],
              conns := [{ fd := 16, owed := [], closeBy := none }], ptyIn := [], login := false,
              asker := 16 } } }]

end Linger.Session.Handoff

namespace Linger.Session.Upgrade

/-! ## What an upgrade's probes print and how a daemon reads them

Before a daemon replaces its image with the binary an upgrade names, it runs that binary as
`__handoff-formats`, which prints the formats it reads, and reads what it printed, holding no more
of it than the cap. The daemon of a linger before 607, which leaves its session in a file for the
image that replaces it, then runs it as `__handoff-takes PATH`, which prints whether it takes the
handoff there. -/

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

/-! ## A connection's framing

The daemon reads each connection's bytes into a framing of its own, which holds the messages they
carry until the session steps them, a round at a time, and at the session's ending gives it the
fences it holds. -/

namespace Linger.Session

/-- Whether an event is a fence of the connection `id`: its `info` request, which a client writes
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

/-- **A byte queue**, as a session's holder keeps its input to its program: its states (`B`) and the
empty one (`empty`), a capped offer of a frame (`offer`), which says whether the queue refused it,
and whether it takes a frame (`admits`), which the session's worker asks before it hands its holder
one, a flush of the bytes written (`advance`), and the bytes it owes (`owed`) and holds (`pending`).
-/
structure Queue where
  /-- The queue's states. -/
  B : Type
  /-- The empty queue. -/
  empty : B
  /-- The queue once a frame is offered under the cap, and whether it refused the frame. -/
  offer : Nat → B → ByteArray → B × Bool
  /-- Whether a queue under the cap that owes so many bytes takes a frame of so many. -/
  admits : Nat → Nat → Nat → Bool
  /-- The queue once the given number of bytes written are dropped. -/
  advance : B → Nat → B
  /-- How many bytes the queue owes. -/
  owed : B → Nat
  /-- The bytes the queue holds. -/
  pending : B → ByteArray

/-- **The program reads exactly the input its queue accepted** (`queue_exact`), of a queue (`Q`)
that a session's input is kept in, which starts `empty`, takes capped offers (`offer`), flushes
(`advance`), and owes (`owed`) and holds (`pending`) bytes, to a program that reads the bytes it is
written as `reads` delivers them: after any operations under any cap, the bytes the queue handed the
kernel, as a raw program reads them, followed by those it holds, are the input it accepted (`run`),
so it accepts or refuses each frame whole; it refuses a frame exactly when holding it would pass the
cap, as whoever counts what it owes tells without it (`admits`); and it owes what it holds, never
more than the cap. -/
@[expose, reducible]
def QueueExact (Q : Queue) (reads : Pty.Mode → ByteArray → ByteArray) : Prop :=
  ∀ (cap : Nat) (ops : List Op) (frame : ByteArray),
    reads .raw (run Q.empty Q.offer Q.advance Q.pending cap ops).2.2 ++
          Q.pending (run Q.empty Q.offer Q.advance Q.pending cap ops).1 =
        (run Q.empty Q.offer Q.advance Q.pending cap ops).2.1 ∧
      ((Q.offer cap (run Q.empty Q.offer Q.advance Q.pending cap ops).1 frame).2 = true ↔
        cap < Q.owed (run Q.empty Q.offer Q.advance Q.pending cap ops).1 + frame.size) ∧
      (∀ owed size, Q.admits cap owed size = true ↔ owed + size ≤ cap) ∧
      Q.owed (run Q.empty Q.offer Q.advance Q.pending cap ops).1 =
        (Q.pending (run Q.empty Q.offer Q.advance Q.pending cap ops).1).size ∧
      Q.owed (run Q.empty Q.offer Q.advance Q.pending cap ops).1 ≤ cap

end Linger.Session.Buf

/-! ## What the daemon owes a client

The daemon keeps what it owes each client in an outbox: the bytes it committed to write, then the
messages, repaints and marks it holds, in order. A client that falls behind is never cut. At the
end of the events at hand, the daemon marks each outbox whose client is shown output with the
counts of the session's terminal as they left it. An outbox that then owes more than the cap drops
the output it holds after its first mark, and a restart takes its place, which the outbox makes,
once it comes to write it, a repaint of the session's terminal as it then stands, as an attach's
repaint, after a message that tells the client what it missed of the history since the mark and
one that tells it the terminal's size. A client that follows the session's terminal at its size,
having no size of its own, is restarted as that size changes, after the output it was sent. A reply
or a notice, how the session ended among them, is never dropped, and the daemon reads no request
of a client while the replies and notices it holds for it pass the cap. -/

namespace Linger.Session

/-- What a client's outbox holds after what it committed to write. -/
inductive Outbox.Held (Plan : Type) where
  /-- A message, encoded, and whether it is output the client is shown, which a restart drops. -/
  | frame (bytes : ByteArray) (shown : Bool)
  /-- A repaint, and whether the outbox has streamed any of it. -/
  | repaint (plan : Plan) (begun : Bool)
  /-- A repaint of the session's terminal as it stands when the outbox writes it, in place of the
  output the outbox dropped, and the counts of the terminal its client was shown before it, as a
  mark holds them, none when it was shown none. -/
  | restart (since : Option (Nat × Nat))
  /-- The end of the events at hand, and the counts of the session's terminal as they left it: the
  rows that entered its history and those that left it back to its screen, which the output held
  before the mark shows. -/
  | mark (counts : Nat × Nat)

namespace Outbox.Held

variable {Plan : Type}

/-- Whether a restart drops the held item: output the client is shown, a repaint the outbox has
not begun, a restart and a mark, each of which the restart's repaint shows anew. -/
@[expose]
def drops : Held Plan → Bool
  | .frame _ shown => shown
  | .repaint _ begun => !begun
  | .restart _ | .mark _ => true

/-- Whether a restart may take the held item's place: a repaint the outbox has not begun, a restart
and a mark, up to which the client is shown the output held before it. -/
@[expose]
def starts : Held Plan → Bool
  | .frame _ _ => false
  | .repaint _ begun => !begun
  | .restart _ | .mark _ => true

/-- Whether the held item is a restart. -/
@[expose]
def restarts : Held Plan → Bool
  | .restart _ => true
  | _ => false

/-- Whether the held item is a mark. -/
@[expose]
def marks : Held Plan → Bool
  | .mark _ => true
  | _ => false

/-- The counts a restart in the held item's place starts from: a mark's and a restart's, and none
of a repaint, which shows its client the session's terminal anew. -/
@[expose]
def since : Held Plan → Option (Nat × Nat)
  | .mark counts => some counts
  | .restart since => since
  | _ => none

/-- How many bytes the held item owes: a message's, and none of a repaint, which the outbox renders
only as it streams it, of a restart or of a mark. -/
@[expose]
def weight : Held Plan → Nat
  | .frame bytes _ => bytes.size
  | _ => 0

/-- How many bytes of output the client is shown the held item owes. -/
@[expose]
def shownWeight : Held Plan → Nat
  | .frame bytes true => bytes.size
  | _ => 0

/-- How many bytes of a message the client is not shown, a reply or a notice, the held item
owes. -/
@[expose]
def keptWeight : Held Plan → Nat
  | .frame bytes false => bytes.size
  | _ => 0

/-- The held items once `x` takes the place of those a restart drops (`drops`): the items before
the first of them, `x`, then the items after it that it keeps, in order. -/
@[expose]
def place (x : Held Plan) (held : List (Held Plan)) : List (Held Plan) :=
  held.takeWhile (!·.drops) ++ x :: (held.dropWhile (!·.drops)).filter (!·.drops)

end Outbox.Held

/-- Whether the message is output, which a client that attached is shown. -/
@[expose]
def Outbox.output : Wire.Msg → Bool
  | .output _ => true
  | _ => false

/-- What an outbox that holds `held` holds once it takes the message encoded as `frame`, output the
client is shown when `shown`: output that comes while a restart is held is dropped, since the
restart's repaint shows it, and any other message joins the end. -/
@[expose]
def Outbox.hold {Plan : Type} (frame : ByteArray) (shown : Bool) (held : List (Outbox.Held Plan)) :
    List (Outbox.Held Plan) :=
  if shown && held.any Outbox.Held.restarts then held else held ++ [.frame frame shown]

/-- The held items once a restart takes the place of the first that it may (`Held.starts`): the
items before it, whose output the client is shown to its end, the restart, from the counts of the
item it replaces (`Held.since`), then the items after it that the restart keeps (`Held.drops`), in
order. -/
@[expose]
def Outbox.restartAt {Plan : Type} (held : List (Outbox.Held Plan)) : List (Outbox.Held Plan) :=
  held.takeWhile (!·.starts) ++
    .restart ((held.dropWhile (!·.starts)).head?.bind Outbox.Held.since) ::
      (held.dropWhile (!·.starts)).filter (!·.drops)

/-- What an outbox that owes `owed` bytes under the cap `cap` and holds `held` holds once the events
at hand end with the session's terminal at the counts `counts`: what it holds while it holds a
restart; past the cap, a restart in place of the first mark and what it drops after it
(`Outbox.restartAt`), the mark of these events at the end first; and else that mark at the end,
unless a mark ends what it holds already. -/
@[expose]
def Outbox.marked {Plan : Type} (cap owed : Nat) (counts : Nat × Nat)
    (held : List (Outbox.Held Plan)) : List (Outbox.Held Plan) :=
  if held.any Outbox.Held.restarts then held
  else
    if cap < owed then Outbox.restartAt (held ++ [.mark counts])
    else if held.getLast?.any Outbox.Held.marks then held else held ++ [.mark counts]

/-- What an outbox that holds `held` holds once its client, which follows the session's terminal at
its size, is restarted as that size changes, from the counts `since` of the terminal as the output
it was sent leaves it: what it holds while it holds a restart, whose repaint shows the terminal at
its size when it is written; and else what it holds, then a restart from `since`, so that its
client is written the output it was sent, at the size it was sent at, before the terminal anew at
its new size. -/
@[expose]
def Outbox.restarted {Plan : Type} (since : Nat × Nat) (held : List (Outbox.Held Plan)) :
    List (Outbox.Held Plan) :=
  if held.any Outbox.Held.restarts then held else held ++ [.restart (some since)]

/-- The counts of a terminal a mark holds: the rows that entered its history (`pushes`) and those
that left it back to its screen (`takes`). -/
@[expose]
def Outbox.count {V : Type} (pushes takes : V → Nat) (v : V) : Nat × Nat := (pushes v, takes v)

/-- What a restart tells its client of the history of the terminal `v` its repaint shows, since the
counts `since` of the terminal it was shown (`Wire.Msg.missed`): how many rows entered the history
since, and how many of the newest of them the repaint's history (`history`) holds, none when a row
left the history back to the screen since, which leaves which of its rows are new unknown. -/
@[expose]
def Outbox.missed {V R : Type} (pushes takes : V → Nat) (history : V → Array R) (since : Nat × Nat)
    (v : V) : Wire.Msg :=
  .missed (pushes v - since.1)
    (if takes v = since.2 then min (history v).size (pushes v - since.1) else 0)

/-- The size a restart tells its client of the terminal `v` its repaint shows, `cols` columns wide
and `rows` rows high (`Wire.Msg.sized`). -/
@[expose]
def Outbox.sized {V : Type} (cols rows : V → Nat) (v : V) : Wire.Msg :=
  .sized (UInt32.ofNat (cols v)) (UInt32.ofNat (rows v))

/-- The bytes a restart's client is told first, encoded as `codec` encodes them: what it missed
(`missed`) since the counts `since`, when it was shown the terminal, and nothing when it was
shown none; then the size of the terminal `v` the repaint shows (`sized`). -/
@[expose]
def Outbox.told {V : Type} (codec : Wire.Codec) (sized : V → Wire.Msg)
    (missed : Nat × Nat → V → Wire.Msg) (since : Option (Nat × Nat)) (v : V) : List UInt8 :=
  since.elim [] (fun counts => codec.encode (missed counts v)) ++ codec.encode (sized v)

/-- What an outbox that holds `held` and wrote all it committed commits to write next, and what it
holds after it, with the session's terminal at `at?`, none while the events at hand run: the first
message whole; past a mark, what follows it; of a repaint first, the next chunk `step` streams as
one output message, nothing of an empty chunk, and nothing once the repaint ends, which it then
drops; of a restart first, once the session's terminal stands at `v`, what it tells the client it
missed and the size of `v` (`Outbox.told`) with the first chunk of the repaint of `v` (`start`),
which it then holds as begun, and the mark of `v` (`count`) after it; none when it holds nothing,
or a restart first while the events at hand run. -/
@[expose]
def Outbox.commit {V Plan : Type} (codec : Wire.Codec) (start : V → Plan) (count : V → Nat × Nat)
    (sized : V → Wire.Msg) (missed : Nat × Nat → V → Wire.Msg)
    (step : Plan → Option (List UInt8 × Plan)) (at? : Option V) :
    List (Outbox.Held Plan) → Option (ByteArray × List (Outbox.Held Plan))
  | [] => none
  | .frame bytes _ :: rest => some (bytes, rest)
  | .mark _ :: rest => Outbox.commit codec start count sized missed step at? rest
  | .repaint plan _ :: rest =>
    match step plan with
    | none => some (.empty, rest)
    | some (chunk, next) =>
      some
        (if chunk.isEmpty then .empty else ByteArray.mk (codec.encode (.output chunk)).toArray,
          .repaint next true :: rest)
  | .restart since :: rest =>
    match at? with
    | none => none
    | some v =>
      match step (start v) with
      | none =>
        some
          (ByteArray.mk (Outbox.told codec sized missed since v).toArray, .mark (count v) :: rest)
      | some (chunk, next) =>
        some
          (ByteArray.mk
              (Outbox.told codec sized missed since v ++
                  if chunk.isEmpty then [] else codec.encode (.output chunk)).toArray,
            .repaint next true :: .mark (count v) :: rest)

/-- **A client's outbox**, as the daemon keeps what it owes a client: its states (`O`), one that
owes a debt whole (`owing`), its client shown output or not; a message sent under a cap (`send`),
none when it cuts the client; a repaint begun (`repaint`); the end of the events at hand, with the
session's terminal as they left it, under a cap (`mark`); a restart of a client that follows the
session's terminal at its size, as that size changes, from the counts of the terminal as the output
it was sent leaves it (`restart`); the next frame committed to write (`fill`), with the session's
terminal as it stands, none while the events at hand run, a repaint streamed as a step function
streams it, none when it commits nothing; the bytes written dropped (`advance`); the bytes it
committed to write (`pending`); whether it has anything to write (`busy`); whether the daemon reads
the client's requests under a cap (`reads`); and, of each state, what it holds after what it
committed, in order (`held`), and whether its client is shown output (`shows`). -/
structure Outbox (V Plan : Type) where
  /-- The outbox's states. -/
  O : Type
  /-- An outbox that owes the debt whole, its client shown output when the flag says so. -/
  owing : ByteArray → Bool → O
  /-- The outbox once the message is sent under the cap; none when it cuts the client. -/
  send : Nat → O → Wire.Msg → Option O
  /-- The outbox once the repaint is begun. -/
  repaint : O → Plan → O
  /-- The outbox once the events at hand ended, the session's terminal as they left it, under the
  cap. -/
  mark : Nat → O → V → O
  /-- The outbox once its client, which follows the session's terminal at its size, is restarted as
  that size changes, from the counts of the terminal as the output it was sent leaves it. -/
  restart : O → Nat × Nat → O
  /-- The outbox once it committed the next frame, with the session's terminal as it stands, none
  while the events at hand run, a repaint streamed as the step function streams it; none when it
  commits nothing. -/
  fill : Option V → (Plan → Option (List UInt8 × Plan)) → O → Option O
  /-- The outbox once the given number of bytes written are dropped. -/
  advance : O → Nat → O
  /-- The bytes the outbox committed to write. -/
  pending : O → ByteArray
  /-- Whether the outbox has anything to write. -/
  busy : O → Bool
  /-- Whether the daemon reads the client's requests under the cap. -/
  reads : Nat → O → Bool
  /-- What the outbox holds after what it committed, in order. -/
  held : O → List (Outbox.Held Plan)
  /-- Whether the outbox's client is shown output. -/
  shows : O → Bool

/-- One operation the daemon performs on a client's outbox: a message sent, a repaint begun, the end
of the events at hand, a restart as the session's size changes, the next frame committed, and bytes
written. -/
inductive Outbox.Op (V Plan : Type) where
  /-- A message sent. -/
  | send (m : Wire.Msg)
  /-- A repaint begun. -/
  | repaint (plan : Plan)
  /-- The end of the events at hand, the session's terminal as they left it. -/
  | mark (v : V)
  /-- A restart of a client that follows the session's terminal at its size, as that size changes,
  from the counts of the terminal as the output it was sent leaves it. -/
  | restart (since : Nat × Nat)
  /-- The next frame committed, with the session's terminal as it stands, none while the events at
  hand run, a repaint streamed as `step` streams it. -/
  | fill (at? : Option V) (step : Plan → Option (List UInt8 × Plan))
  /-- The first `n` bytes committed written. -/
  | write (n : Nat)

/-- **A client's outbox after operations** `ops` from `o` under the cap `cap`, while the daemon
keeps it: a send it refuses cuts the client, whose outbox the daemon drops (none), and a fill that
commits nothing leaves it as it is. -/
@[expose]
def Outbox.reach {V Plan : Type} (X : Outbox V Plan) (cap : Nat) :
    X.O → List (Outbox.Op V Plan) → Option X.O
  | o, [] => some o
  | o, .send m :: ops => (X.send cap o m).bind fun o' => Outbox.reach X cap o' ops
  | o, .repaint plan :: ops => Outbox.reach X cap (X.repaint o plan) ops
  | o, .mark v :: ops => Outbox.reach X cap (X.mark cap o v) ops
  | o, .restart since :: ops => Outbox.reach X cap (X.restart o since) ops
  | o, .fill at? step :: ops => Outbox.reach X cap ((X.fill at? step o).getD o) ops
  | o, .write n :: ops => Outbox.reach X cap (X.advance o n) ops

/-- How many bytes the outbox owes: those it committed and those of the messages it holds. -/
@[expose]
def Outbox.owed {V Plan : Type} (X : Outbox V Plan) (o : X.O) : Nat :=
  (X.pending o).size + ((X.held o).map Outbox.Held.weight).sum

/-- The most bytes of output, encoded as `codec` encodes it, that the operations send between two
marks, before the first or after the last, `run` sent already: what the events at hand send a
client at most. -/
@[expose]
def Outbox.burst {V Plan : Type} (codec : Wire.Codec) (run : Nat) : List (Outbox.Op V Plan) → Nat
  | [] => run
  | .send m :: ops =>
    Outbox.burst codec (run + if Outbox.output m then (codec.encode m).length else 0) ops
  | .mark _ :: ops => max run (Outbox.burst codec 0 ops)
  | _ :: ops => Outbox.burst codec run ops

/-- **A client that falls behind is never cut** (`outbox_exact`), of an outbox (`X`) that encodes
messages as `codec` does, repaints a terminal as `start` captures it, whose size is `cols` columns
by `rows` rows, and counts the rows that entered a terminal's history (`pushes`) and left it back
to its screen (`takes`), whose replay holds `history` of it: an outbox that owes a debt holds it
whole and nothing after it; and at every outbox the daemon keeps under a cap, from one that owes a
debt, a send never cuts its client and holds the message after what it holds, but for output that
comes while a restart is held, which it drops (`Outbox.hold`), so that no reply or notice, how the
session ended among them, is ever dropped; a repaint takes the place of what a restart drops, and
its client is shown output; at the end of the events at hand, an outbox whose client is shown
output and that owes more than the cap drops the output it holds after its first mark, a restart
taking their place, and else marks the counts of the session's terminal (`Outbox.marked`); a
restart of a client that follows the session's terminal at its size, as that size changes, joins
the end, from the counts of the terminal as the output the client was sent leaves it, while the
outbox holds no restart (`Outbox.restarted`); once it wrote all it committed, a fill commits the
next frame (`Outbox.commit`): the first message held, or the next chunk of the repaint first as
one output message, or, of a restart first with the session's terminal as it stands, what its
client missed of the history since the counts the restart holds (`Outbox.missed`), the terminal's
size (`Outbox.sized`) and the first chunk of a repaint of the terminal (`start`), as an attach's,
so that what the client is written after a restart is the session's replay (`Replay.Emits`), of
which `replay_history` and `replay_trims` speak, at a size it is told; a write drops the bytes
written; it has something to write exactly when it committed or holds something but marks; the
daemon reads the client's requests exactly while the replies and notices it holds come to at most
the cap; and the output it holds never passes the cap by more than what the events at hand send at
most (`Outbox.burst`). -/
@[expose, reducible]
def Outbox.Exact {V Plan R : Type} (X : Outbox V Plan) (codec : Wire.Codec) (start : V → Plan)
    (cols rows pushes takes : V → Nat) (history : V → Array R) : Prop :=
  (∀ (debt : ByteArray) (shows : Bool),
      X.pending (X.owing debt shows) = debt ∧
        X.held (X.owing debt shows) = [] ∧ X.shows (X.owing debt shows) = shows) ∧
    ∀ (cap : Nat) (debt : ByteArray) (shows : Bool) (ops : List (Outbox.Op V Plan)) (o : X.O),
      Outbox.reach X cap (X.owing debt shows) ops = some o →
        (∀ m : Wire.Msg,
            ∃ o',
              X.send cap o m = some o' ∧
                X.pending o' = X.pending o ∧
                X.shows o' = X.shows o ∧
                X.held o' =
                  Outbox.hold (ByteArray.mk (codec.encode m).toArray) (X.shows o && Outbox.output m)
                    (X.held o)) ∧
          (∀ plan : Plan,
            X.pending (X.repaint o plan) = X.pending o ∧
              X.shows (X.repaint o plan) = true ∧
              X.held (X.repaint o plan) = Outbox.Held.place (.repaint plan false) (X.held o)) ∧
          (∀ v : V,
            X.pending (X.mark cap o v) = X.pending o ∧
              X.shows (X.mark cap o v) = X.shows o ∧
              X.held (X.mark cap o v) =
                if X.shows o = true then
                  Outbox.marked cap (Outbox.owed X o) (Outbox.count pushes takes v) (X.held o)
                else X.held o) ∧
          (∀ since : Nat × Nat,
            X.pending (X.restart o since) = X.pending o ∧
              X.shows (X.restart o since) = X.shows o ∧
              X.held (X.restart o since) =
                if X.shows o = true then Outbox.restarted since (X.held o) else X.held o) ∧
          (∀ (at? : Option V) (step : Plan → Option (List UInt8 × Plan)),
            (X.fill at? step o).map (fun o' => (X.pending o', X.shows o', X.held o')) =
              (if (X.pending o).isEmpty = true then
                    Outbox.commit codec start (Outbox.count pushes takes) (Outbox.sized cols rows)
                      (Outbox.missed pushes takes history) step at? (X.held o)
                  else none).map
                fun c => (c.1, X.shows o, c.2)) ∧
          (∀ n : Nat,
            X.pending (X.advance o n) = (X.pending o).extract n (X.pending o).size ∧
              X.shows (X.advance o n) = X.shows o ∧ X.held (X.advance o n) = X.held o) ∧
          X.busy o = (!(X.pending o).isEmpty || (X.held o).any (!·.marks)) ∧
          X.reads cap o = decide (((X.held o).map Outbox.Held.keptWeight).sum ≤ cap) ∧
          ((X.held o).map Outbox.Held.shownWeight).sum ≤ cap + Outbox.burst codec 0 ops

end Linger.Session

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
its socket, `<id>.sock`, a stream socket that takes its clients' connections, its keyboard,
`<id>.keys`, a stream socket on which each client that types has a line of its own
(`Hold.Event.opened`), and the socket its program's notifications come to, `<id>.notify`, a datagram
socket: three Unix sockets in `dir`, and nothing else. -/
@[expose]
def listensOf (dir id : String) : List Os.Listen.Endpoint :=
  [.unix (dir ++ "/" ++ id ++ ".sock") true, .unix (dir ++ "/" ++ id ++ ".keys") true,
    .unix (dir ++ "/" ++ id ++ ".notify") false]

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

/-- How long a look at a name that others wait for waits for the daemon that listens there to answer
its `info`, before it tells nothing of it (`Start.Look.silent`): the hang bound. Such a look is
taken holding the name's locks or the names lock, as a daemon that claims a name, a resume that asks
whether any session holds it and a rename onto it take one, or by a daemon that takes a session
over, whose command waits for it. One that told nothing decides nothing (`Start.heardOf`): the claim
of the name's locks does, which a daemon holds for its life. It is also how long an attach client
that leaves gives its daemon to take what it holds, and how long `serve`, its client gone, gives an
output that takes nothing. A command that asks a session's daemon for anything, holding nothing,
waits for its answer as long as that takes (`Start.asksAgain`). `patient` holds a process's
`replyMs` to it. -/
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

namespace Attach

/-- How many bytes of its terminal an attach client reads at once: one read, 64 KiB, the most a
read of the os package takes. -/
@[expose]
def readCap : Nat := 65536

/-- How many bytes of frames an attach client holds that its connection has not taken before it
reads its terminal no further: 1 MiB, so that it hears the detach key through all but the longest
paste into a daemon that reads nothing. -/
@[expose]
def holdCap : Nat := 1048576

/-- **How many bytes an attach client reads next of its terminal**, holding `held` bytes of the
frames it made of what it read before that its connection has not yet taken: a whole read,
`readCap` bytes, while it holds less than `holdCap`, so that no read of its own splits a key the
terminal wrote at once, the detach key among them, and none once it holds as much, so that it holds
less than `holdCap` and one read's frame. A daemon that reads nothing, as a stopped or stuck one
reads nothing, fills the connection and then the client's hold, and then holds the terminal back,
where what a person types waits, as it waits for any program that reads slowly: the client drops
none of it, hears every key in what it reads, and hears its daemon and the signals that end it in
every round, writing to its connection only what the connection takes at once. A client that
leaves holding bytes gives its daemon `replyMs` of silence to take them, as a command gives it its
request; one whose hold filled then reads what its terminal still holds, until it holds nothing,
so that nothing typed for the session reaches the shell that ran the attach, and the attach tells
how many bytes of both its daemon did not take. -/
@[expose]
def room (held : Nat) : Nat := if held < holdCap then readCap else 0

end Attach

namespace Disk

/-- How long after a daemon asked a save it tells that the save is late: five seconds, which decides
nothing: each attached client's title says so (`Event.checkpointLate`), and the daemon goes on
waiting for the save's end. -/
@[expose]
def lateMs : Nat := 5000

/-- The margin each client's patience keeps over the longest path to a fence's answer: one reply's
silence (`replyMs`), the longest a client's last look waits for its answer. -/
@[expose]
def marginMs : Nat := Session.replyMs

/-- The kinds of a daemon's disk writes, each done off its loop: a save of one kind at a time, the
latest asked waiting for the one that runs (`Offloop`), and the lines of its log in the order its
loop offered them (`Loop.Lines`). -/
inductive Kind where
  /-- A checkpoint: a save of the session, or its removal. -/
  | checkpoint
  /-- The name's end record. -/
  | record
  /-- The name's final screen: its save, or its removal. -/
  | final
  /-- The lines of the daemon's log that its loop handed its log's writer, on disk once the writer
  has written each, with the notes of those it dropped. -/
  | log
  deriving Repr, DecidableEq

/-- Every kind of a daemon's disk writes, each once. -/
@[expose]
def kinds : List Kind := [.checkpoint, .record, .final, .log]

/-- The points at which a daemon waits for its writes before it goes on, each named for what it
guards. -/
inductive Fence where
  /-- A new program's start, once its running record is in place and the name's earlier final
  screen is gone. -/
  | begin
  /-- Giving the name up, once the checkpoint, the end record and the final screen are on disk, each
  save of them flushed. -/
  | release
  /-- The end of a daemon's image, by its process's end or by the exec that replaces it, once its
  log holds each line its loop offered it and none of its other writes is under way. -/
  | exit
  deriving Repr, DecidableEq

/-- Whether a fence waits for a write of a kind in flight: a new program's start, for its running
record and the removal of the name's earlier final screen, neither flushed to the device, and for no
save: a start waits for no checkpoint, and its session's first save follows it; giving the name up,
for each write in flight but the lines of its log, so that a log that stalls holds up no name; and
the end of a daemon's image, for every one: for those lines, so that none is lost with it, and for
the others, since an exec first ends each thread of the image it replaces, and a thread that waits
on a disk ends only once the disk answers, so that an exec over a write in flight would hold the
session up for as long as the disk takes, while a daemon that waits for the write serves on. The
image that replaces one saves its session anew as it starts. Telling how a session ended waits for
no write: its daemon answers of the ended session from memory for as long as it holds the name, and
gives it up only once the final screen is on disk. -/
@[expose]
def waitsFor : Fence → Kind → Bool
  | .begin, .record => true
  | .begin, .final => true
  | .begin, _ => false
  | .release, .log => false
  | .release, _ => true
  | .exit, _ => true

/-- Whether a save of a kind that a fence waits for is flushed to the device before the fence
decides: a save of the checkpoint, the end record or the final screen at the fence that gives the
name up, which whoever takes it next finds on the device. A start of a program, which answers a
person, waits for no flush: what it waits for is placed whole, where every process on the host reads
it, so that a device slow to flush holds up no answer, and the flushed save of what a start that
began placed follows the answer, which giving the name up waits for as for each write in flight
(`waitsFor`); a start that began nothing puts back what the name held, and flushes nothing. The
lines of a log are flushed at no fence, and neither is a removal. -/
@[expose]
def flushes : Fence → Kind → Bool
  | .begin, _ => false
  | .exit, _ => false
  | .release, .log => false
  | .release, _ => true

/-- How the last write of a kind that a daemon asked stands. -/
inductive Stands where
  /-- It is in flight: it was asked, and it is not over. -/
  | running
  /-- It is over and in place, flushed to the device where its fence flushes it (`flushes`); or none
  was asked. -/
  | landed
  /-- It is over and failed, leaving the disk as it was. -/
  | failed
  deriving Repr, DecidableEq

/-- How many of the writes a fence waits for are in flight, of how the last write of each kind
stands. -/
@[expose]
def inFlight (f : Fence) (w : Kind → Stands) : Nat :=
  kinds.countP fun k => waitsFor f k && w k == .running

/-- Whether a write a fence waits for failed, of how the last write of each kind stands. -/
@[expose]
def anyFailed (f : Fence) (w : Kind → Stands) : Bool :=
  kinds.any fun k => waitsFor f k && w k == .failed

/-- Whether what a fence guards goes ahead though a write it waited for failed: giving the name up
and the end of an image, which no later write would make good, and which the daemon's log tells; and
not a program's start, which a write that failed refuses. -/
@[expose]
def survives : Fence → Bool
  | .begin => false
  | .release => true
  | .exit => true

/-- **What a fence decides of its writes**, of how the last write of each kind stands, and of
nothing else, no clock among it: nothing while one it waits for is in flight, however long that one
takes, and once none is, whether what it guards goes ahead: it does when each landed, and, where one
failed, as `survives` says. -/
@[expose]
def decides (f : Fence) (w : Kind → Stands) : Option Bool :=
  if inFlight f w = 0 then some (survives f || !anyFailed f w) else none

/-- Whether a fence whose guarded step was refused puts back a write of a kind that landed: a
refused start's, its running record and the removal of the name's earlier final screen, so that the
name holds what it held. -/
@[expose]
def undoes : Fence → Kind → Bool
  | .begin, .record => true
  | .begin, .final => true
  | _, _ => false

/-- What the disk holds of a kind once a fence's writes are over, of how the last write of each kind
stands (`w`), what the disk held before the fence (`before`), what each write writes (`writes`) and
whether the daemon then puts the kind's write back (`back`): a write that landed left its bytes, one
that failed changed nothing, and a write put back leaves what was there before it. -/
@[expose]
def left (back : Kind → Bool) (w : Kind → Stands) (before writes : Kind → Option (List UInt8))
    (k : Kind) : Option (List UInt8) :=
  if w k = .landed ∧ back k = false then writes k else before k

end Disk

namespace Loop

/-- What a daemon's loop asks of the system that can wait on a disk or on another process: a write
of its files, a refresh of their times, the name that leads to its ID, a look at its program's
foreground and an upgrade's probe of a binary. Its sockets, its
program's terminal, its pipes, its signals, those it sends its program among them, and its clocks
wait on neither, and its loop uses them itself. -/
inductive Call where
  /-- A write of this kind, or a removal: a save, the end record, the final screen, or lines of its
  log. -/
  | write (k : Disk.Kind)
  /-- A refresh of the times of the files it keeps where a cleaner may clean, its sockets and its
  locks (`Process.refreshed`). -/
  | refresh
  /-- A read of the name that leads to its ID, which a line of its log says, in the names
  directory. -/
  | name
  /-- A look at its program's foreground, its words and its directory, in `/proc`, which waits on
  the memory of the foreground's process. -/
  | look
  /-- A probe of the binary an upgrade names, which runs it. -/
  | probe
  deriving Repr, DecidableEq

/-- The threads a daemon starts as its image starts, before its first round, each running the
calls its loop hands it, one at a time. -/
inductive Writer where
  /-- The disk's: its saves, its records, its removals and its refreshes. -/
  | disk
  /-- The log's: its lines, and the names they say. -/
  | log
  /-- A look's at its program's foreground. -/
  | look
  /-- An upgrade's probes. -/
  | probe
  deriving Repr, DecidableEq

/-- The writer each call is for, by what it waits on: the disk's writes and refreshes on the disk,
whose device a save flushes to, the log's lines and the names they say on the log, a look on the
foreground's process and a probe on the binary it runs. -/
@[expose]
def Call.writer : Call → Writer
  | .write .log => .log
  | .write _ => .disk
  | .refresh => .disk
  | .name => .log
  | .look => .look
  | .probe => .probe

/-- How a daemon's loop waits for a call it handed off. -/
inductive Await where
  /-- It never waits for it: it hears the call's end in a later round. -/
  | never
  /-- It waits for it this many milliseconds at most. -/
  | upTo (ms : Nat)
  deriving Repr, DecidableEq

/-- The longest a daemon's loop waits for a look at its program's foreground: a tenth of a second,
after which it answers as for a look that failed, so that a process whose memory is held up holds
up none of the daemon's answers. -/
@[expose]
def lookMs : Nat := 100

/-- The lines a daemon holds for its log's writer, of a type of line: each with how many lines the
daemon dropped just before it, as they did not fit, and how many it dropped since the last line
the queue took. -/
structure Lines (L : Type) where
  /-- The lines held, in the order offered, each with how many were dropped just before it. -/
  queue : List (Nat × L) := []
  /-- How many lines were dropped since the last line the queue took. -/
  dropped : Nat := 0

/-- What a daemon's log's writer writes, of a type of line: a line, or a note of how many lines
were dropped there. -/
inductive Entry (L : Type) where
  /-- A line. -/
  | line (l : L)
  /-- A note that this many lines were dropped there. -/
  | dropped (n : Nat)
  deriving Repr, DecidableEq

/-- What the lines a daemon holds for its log hear: a line its loop offers, or its log's writer's
take of what it writes next. -/
inductive LineOp (L : Type) where
  /-- The loop offers this line. -/
  | offer (l : L)
  /-- The log's writer takes what it writes next. -/
  | take
  deriving Repr, DecidableEq

/-- The most bytes of lines a daemon holds for its log's writer: 256 KiB, so that a log that stalls
costs a bounded part of the daemon's memory however much its loop has to say. -/
@[expose]
def logCap : Nat := 262144

end Loop

/-- How a session's daemon runs its program and itself, apart from its state machine: what a kill
asks of its program and how the program's end is told, how long it drains its connections, how long
its poll waits, what it makes of the signals its signal pipe carried, when a poll round asks after
its program's end and what it does at the end of a poll round, how it naps and tells its log after a
poll round that failed, and whether it ever gives its session up for that, and how it decides its
off-loop writes; what a look at a name's socket whose connect failed comes to, what one ask of a
daemon's `info` tells of it and what a start and a resume of a name come to, how a request's ticket
decides whether its program runs and what the command that asked answers, and whether the daemon
keeps the records of a request whose program did not run; the program, environment, reset, metadata
and record fields a start gives and the status of a program that could not start and of a start one
of whose first writes failed; how a command hands its environment to the daemon it begins and how
much of it the daemon reads, and how, and how long it waits for each part; the descriptors an
upgrade's exec keeps, whether a binary takes a handoff and whether an upgrade proceeds, what a
binary's probes print and how a daemon reads the formats one reads, and how much of a probe's answer
it reads and holds; what a session's daemon listens on, and which of its files' times it refreshes,
and when; what a daemon that takes a session over from one that hands nothing over does next; what
its fences decide of its writes, whether those a fence waits for are flushed before it decides and
which a refusal puts back, and when it tells a save late; and the threads it starts as its image
starts and how long after a try to start one that failed it tries again, which of them its loop
hands each call that can wait on a disk or on another process to and how it waits for each, and how
it holds the lines of its log for their writer. -/
structure Process where
  /-- What a kill asks of the session's program, of whether a kill had asked it to end before. -/
  stop : Bool → Stop.Ask
  /-- The event that tells the session its program ended, and how, of whether a kill had asked it
  to end. -/
  programEnd : Bool → Outcome → Event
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
  /-- How long, in milliseconds, a daemon first naps after a poll round that failed, before its
  next round. -/
  failedNapMs : Nat
  /-- The longest, in milliseconds, a daemon naps after a failed round, as its naps double from
  `failedNapMs` while its rounds fail in a row. -/
  failedNapCapMs : Nat
  /-- How long, in milliseconds, a daemon's log lets pass between two lines that tell its failed
  rounds. -/
  failedLogMs : Nat
  /-- How long, in milliseconds, a daemon's rounds may fail in a row before it gives its session
  up, `none` for never. -/
  failedForMs : Option Nat
  /-- What a daemon does with a write of one kind it asks for off its loop: whether the write
  waits, or which write starts now. -/
  ask : {R W : Type} → Offloop R W → W → Offloop R W × Option W
  /-- What a daemon does once its running off-loop write ends: which write starts now, if any. -/
  done : {R W : Type} → Offloop R W → Offloop R W × Option W
  /-- What one ask of the daemon of a name for its `info` tells of the daemon that answers for the
  name, `none` when it tells nothing. -/
  heard : Start.Look → Option Start.Heard
  /-- What a look at a name's socket comes to when the connect fails, of how it failed. -/
  unreached : Os.Connect.Failure → Start.Look
  /-- What a start of a name comes to, from what it heard of the daemon that answers for it,
  whether a saved session holds it and how its program's start went, `none` when it started. -/
  result : Start.Heard → Bool → Option Spawn.Failure → Start.Result
  /-- What a resume of a name comes to, from what it heard of the daemon that answers for it and
  whether a saved session holds it. -/
  resumes : Start.Heard → Bool → Start.Resumption
  /-- Whether a saved session holds a name, of what a start's look at the name's checkpoint found:
  `none` when the look tells nothing of it, and the start then starts nothing. -/
  saved : Os.Found Unit → Option Bool
  /-- How a daemon places its new session's first checkpoint, the first save its loop asks of a
  session it started new (`Names.Call`). -/
  firstSave : Names.Call
  /-- The program a daemon starts, and its arguments, from the session's shell and the words the
  start was given. -/
  programOf : String → List String → String × Array String
  /-- The daemon's decision at its commit point, whether it runs a request's program, from whether
  it took the request's ticket. -/
  runs : Bool → Bool
  /-- The daemon's decision before its session's program starts, whether it starts it, from
  whether a save on disk holds the session: the checkpoint a resume loads, and none yet for a new
  session, whose first save follows its start. -/
  begins : Bool → Bool
  /-- What the command that asked for a program answers once its request is decided, or once its
  waits for the daemon that took the ticket run out, from whether the command took the ticket and
  what it knows of whether the program runs, `none` when that daemon did not say. -/
  answer : Bool → Option Bool → Start.Answer
  /-- The daemon's decision once its request ended without its program running, whether it keeps
  the session's end record, its log and the name that leads to it, from whether the command that
  asked took the request's ticket or the daemon's report of that ending. -/
  keeps : Bool → Bool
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
  /-- What a start answers when one of its session's first writes, which its program waits for,
  failed. -/
  unsaved : Linger.Os.Answer
  /-- What a session's `info` reports of its start, of its name, its program's pid, when it
  started, its command, the directory its program runs in and a resume's saved directory. -/
  metadata : String → String → String → String → String → Option String → List (String × String)
  /-- The fields of its record a session started new holds from its start, of the name of the
  client whose request started it. -/
  started : String → List (String × String)
  /-- The descriptors an upgrade's exec keeps open for the new image, of what the daemon hands
  it. -/
  kept : Handoff.World → List Nat
  /-- Whether this binary takes a handoff's bytes over, as it answers the daemon of an older linger,
  which asks it before the exec. -/
  takes : List UInt8 → Bool
  /-- Whether a daemon hands its session to a binary whose probe answered the formats it reads,
  `none` when it gave no such answer. -/
  proceeds : Option (List Nat) → Bool
  /-- What this binary prints when a daemon asks which handoff formats it reads. -/
  formatsText : String
  /-- The formats a daemon reads in what a binary printed when asked which it reads, `none` for an
  answer that names none. -/
  readFormats : ByteArray → Option (List Nat)
  /-- What this binary prints when a daemon asks whether it takes a handoff, of its answer. -/
  takesLine : Bool → String
  /-- The most bytes a daemon holds of what a probe printed. -/
  answerCap : Nat
  /-- How many bytes a daemon reads next of what a probe printed, of what it holds of it. -/
  room : ByteArray → Nat
  /-- What a daemon holds of what a probe printed once it has read a chunk after what it held,
  `none` once that passes the cap. -/
  gather : ByteArray → ByteArray → Option ByteArray
  /-- What the daemon of the session of an ID listens on or is bound to in a directory. -/
  listens : String → String → List Os.Listen.Endpoint
  /-- How long, in milliseconds, a daemon lets pass between refreshes of the times of the files
  it keeps where a cleaner may clean, its sockets and its locks. -/
  refreshMs : Nat
  /-- Whether a daemon refreshes its files' times in a poll round, of when it last did, `none`
  before it ever did, and the time now, in milliseconds of the monotonic clock. -/
  refreshDue : Option Nat → Nat → Bool
  /-- The files whose times the daemon of the session of an ID refreshes, of the sockets
  directory, the state directory and the ID. -/
  refreshed : String → String → String → List String
  /-- How long, in milliseconds, a starting daemon waits for its name's locks, which another
  process holds, as an offline reader does while it loads a checkpoint, before it gives up its
  start. -/
  claimWaitMs : Nat
  /-- How long, in milliseconds, a daemon waits for each probe of the binary an upgrade names to
  answer, before it refuses the upgrade, and then for one it killed to end. -/
  probeMs : Nat
  /-- How long, in milliseconds, a look at a name that others wait for, as one taken holding its
  locks, waits for the daemon that listens there to answer, before it tells nothing of it. -/
  replyMs : Nat
  /-- Whether a command asks its session's daemon again, of what one look at it heard
  (`Start.asksAgain`). -/
  again : Start.Look → Bool
  /-- How many bytes an attach client reads next of its terminal, of how many bytes of frames it
  holds that its connection has not yet taken (`Attach.room`). -/
  attachRoom : Nat → Nat
  /-- How many connections a daemon takes in one poll round, of how many it holds. -/
  admits : Nat → Nat
  /-- The connections a daemon lets go of at the end of a poll round, by their identifiers, of
  those its session holds (`Peer.excess`). -/
  lets : List Peer → List Nat
  /-- What a daemon that takes a session over from one that hands nothing over does next, of
  whether each step it ran passed, in order (`Takeover.next`). -/
  takeover : List Bool → Takeover.Next
  /-- How long, in milliseconds, after a daemon asked a save it tells that the save is late. -/
  lateMs : Nat
  /-- What a fence decides of how the last write of each kind stands: nothing yet, `none`, or
  whether what it guards goes ahead. -/
  fenceDecides : Disk.Fence → (Disk.Kind → Disk.Stands) → Option Bool
  /-- Whether a daemon puts back a write of a kind that landed at a fence, of whether what the fence
  guards went ahead. -/
  putsBack : Disk.Fence → Bool → Disk.Kind → Bool
  /-- Whether a save of a kind that a fence waits for is flushed to the device before the fence
  decides. -/
  fenceFlushes : Disk.Fence → Disk.Kind → Bool
  /-- The threads a daemon starts as its image starts, before its first round. -/
  writers : List Loop.Writer
  /-- How long, in milliseconds, after a try to start one of those threads that failed, as on a
  host at its limit of processes, a daemon's loop tries again, of how long it let pass before that
  try, `none` when that was its first: a deadline of its poll, and not a nap. -/
  restartAfter : Option Nat → Nat
  /-- The thread a daemon's loop hands each call to, `none` for a call it makes itself. -/
  callOn : Loop.Call → Option Loop.Writer
  /-- How a daemon's loop waits for each call it hands off. -/
  awaits : Loop.Call → Loop.Await
  /-- The most bytes of lines a daemon holds for its log's writer. -/
  logCap : Nat
  /-- What the lines a daemon holds for its log become once its loop offers one, of a measure of
  each line's bytes. -/
  offer : {L : Type} → (L → Nat) → Loop.Lines L → L → Loop.Lines L
  /-- What a daemon's log's writer writes next of the lines held for it, and the lines it leaves,
  `none` when it has nothing to write. -/
  take : {L : Type} → Loop.Lines L → Option (List (Loop.Entry L) × Loop.Lines L)

namespace Failures

/-- How long a daemon first naps after a poll round that failed: a tenth of a second, so that the
next round comes soon after a failure that passes, and one that repeats at once does not spin the
host's processor. -/
@[expose]
def napMs : Nat := 100

/-- The longest a daemon naps after a failed round: a second, so that a failure that persists costs
it a round a second, and the first round after it passes comes within a second. -/
@[expose]
def napCapMs : Nat := 1000

/-- How long a daemon's log lets pass between two lines that tell its failed rounds: a minute, so
that a failure that persists adds a line a minute at most to a log that is never truncated. -/
@[expose]
def logMs : Nat := 60000

/-- How long a daemon naps after a failed round, of how long it napped after the round before it,
when that one failed too, and `none` when it did not: the process's first nap, then twice the nap
before, up to its cap (`Process.failedNapCapMs`). -/
@[expose]
def nap (P : Process) : Option Nat → Nat
  | none => P.failedNapMs
  | some before => min P.failedNapCapMs (2 * before)

/-- How soon after its start a session's worker that ended is one that failed (`soon`): 10 s. It
decides only what the holder starts next and how long it naps before (`Hold.Effect.run`), so that
one that ends at something every worker does as it begins is not started again and again. -/
@[expose]
def soonMs : Nat := 10000

/-- Whether a session's worker that ended at `now` ended soon after it was started, or, one that an
upgrade gave a new image, soon after that image said that it is here. -/
@[expose]
def soon (started now : Nat) : Bool := decide (now < started + soonMs)

/-- Whether a daemon's log tells a failed round at `now`, of the one time it keeps, when its log
last told one, `none` before it told any: the first, and then one at most each
`Process.failedLogMs`, saying how many failed since the line before, so that neither a failure
that persists nor one that comes and goes fills the log, and a streak of failures holds one time
and one count. -/
@[expose]
def tells (P : Process) (last : Option Nat) (now : Nat) : Bool := last.all (· + P.failedLogMs ≤ now)

/-- Whether a daemon whose rounds have failed since `since`, with none between that did not, gives
its session up at `now`, as `Process.failedForMs` says: never, when that is `none`. -/
@[expose]
def givesUp (P : Process) (since now : Nat) : Bool := P.failedForMs.any (since + · ≤ now)

/-- **A failed round ends no session** (`failures_survived`), of a session's process (`P`): a poll
round fails when its poll, a read or a write of the program's terminal, or a step after the poll
raises an error the daemon has no answer for, as the host's pressure may bring; the daemon goes on,
its program running and every input it read kept, once it naps, never for no time and at most
`napCapMs`, its naps doubling from `napMs` while its rounds fail in a row (`nap`); its log tells the
first failure and then a line at most each `logMs`, with how many failed since the line before
(`tells`), so a failure that persists costs neither the host's processor nor its disk; and it never
gives its session up for a failed round (`givesUp`): its program at worst pauses while its output
goes unread. -/
@[expose, reducible]
def Survived (P : Process) : Prop :=
  P.failedNapMs = napMs ∧ P.failedNapCapMs = napCapMs ∧ P.failedLogMs = logMs ∧ P.failedForMs = none

end Failures

namespace Disk

/-- **The last write decides a fence** (`last_write_decides`), of a daemon's process (`P`): a fence
decides once none of the writes it waits for (`waitsFor`) is in flight, and never before, of how
each ended and of nothing else, as `decides` says. No clock decides one, so that a disk that is only
slow refuses nothing, no fence goes ahead over a write in flight, and a write that will never land
lets a release go once it failed; the end of an image, by its process's end or by an exec, which
waits for every write, loses no line of the log, and no exec stands still at a write that a disk
holds up; and giving the name up waits for no line, so that a log that stalls holds up no name. -/
@[expose, reducible]
def LastWriteDecides (P : Process) : Prop := ∀ f w, P.fenceDecides f w = decides f w

/-- **What a fence refused leaves nothing** (`refused_leaves_nothing`), of a daemon's process (`P`):
once a fence's writes are over, the disk holds, of each kind, what a write that landed wrote, and
what it held before where the write failed, or where the daemon refused what the fence guards and
the write is that step's own (`undoes`): a refused start leaves its name's record and final screen
as they were; and a step that went ahead, or a write that is not its own, as an ending's record, is
never put back. -/
@[expose, reducible]
def RefusedLeavesNothing (P : Process) : Prop :=
  ∀ (f : Fence) (ahead : Bool) (w : Kind → Stands) (before writes : Kind → Option (List UInt8))
    (k : Kind),
    left (P.putsBack f ahead) w before writes k =
      if w k = .landed ∧ (ahead = true ∨ undoes f k = false) then writes k else before k

/-- **A fence flushes where it gives something up, and only there** (`flushes_follow`), of a
daemon's process (`P`): a save a fence waits for is flushed to the device before the fence decides
exactly where `flushes` says, at the fence that gives the name up, so that starting a program waits
only until what it waits for is in place, and the flushed save of what it placed follows its answer.
-/
@[expose, reducible]
def FlushesFollow (P : Process) : Prop := P.fenceFlushes = flushes

end Disk

namespace Loop

/-- How a daemon's loop waits for each call it hands off: for a look at its program's foreground,
`lookMs` at most, and then it answers as for a look that failed; and for any other, a write, a
refresh, a name or an upgrade's probe, never, since a later round hears its end, and it goes on
serving meanwhile, at a fence too (`last_write_decides`). -/
@[expose]
def awaitsOf : Call → Await
  | .look => .upTo lookMs
  | _ => .never

/-- **No file system holds up a daemon's loop** (`loop_off_disk`), of its process (`P`): every call
its loop would make that can wait on a disk or on another process, a write or a removal of its
files, its log's lines among them, a refresh of their times, the name a line says, a look at its
program's foreground and an upgrade's probe, it hands to one of the threads it starts as its image
starts (`writers`), and makes none itself unless that thread could not start, as on a host at its
limit of processes: it then makes that thread's calls itself until a try to start it again succeeds,
and it tries again at a deadline of its poll, and not after a nap, as long after each try that
failed as it naps after a failed round (`Failures.nap`), so that a host that stays at its limit
costs it a try a second, and the thread is back within a second of the host's having room; calls
that wait on different things, the disk and the device its saves flush to, the log, another
process's memory or a binary it runs (`Call.writer`), go to different threads, so that none waits
behind another; and its loop waits for a call only as `awaitsOf` says, so that a process that stalls
holds up its answers to its clients and the output it relays no longer than a look's `lookMs`, and a
disk never does, an upgrade's among them. -/
@[expose, reducible]
def OffDisk (P : Process) : Prop :=
  (∀ c : Call, ∃ w ∈ P.writers, P.callOn c = some w) ∧
    (∀ c c' : Call, c.writer ≠ c'.writer → P.callOn c ≠ P.callOn c') ∧
    (∀ c : Call, P.awaits c = awaitsOf c) ∧ P.restartAfter = Failures.nap P

/-- The bytes of the lines a daemon holds for its log, of a measure of each line's (`size`). -/
@[expose]
def Lines.bytes {L : Type} (size : L → Nat) (q : Lines L) : Nat :=
  (q.queue.map fun e => size e.2).sum

/-- The lines a daemon holds for its log, of its process (`P`) and a measure of each line's bytes
(`size`), and what its log's writer wrote so far, once they hear `op`: an offer goes as `P.offer`
says, and a take writes what `P.take` gives, when it gives anything. -/
@[expose]
def lineStep (P : Process) {L : Type} (size : L → Nat) (s : Lines L × List (Entry L)) :
    LineOp L → Lines L × List (Entry L)
  | .offer l => (P.offer size s.1 l, s.2)
  | .take =>
    match P.take s.1 with
    | some (written, q) => (q, s.2 ++ written)
    | none => s

/-- The lines a daemon holds for its log and what its log's writer wrote, in order, once they heard
`ops` one after another, from none (`lineStep`). -/
@[expose]
def runLines (P : Process) {L : Type} (size : L → Nat) (ops : List (LineOp L)) :
    Lines L × List (Entry L) := ops.foldl (lineStep P size) ({}, [])

/-- The lines a daemon's loop offered in `ops`, in order. -/
@[expose]
def offered {L : Type} (ops : List (LineOp L)) : List L :=
  ops.filterMap fun
    | .offer l => some l
    | .take => none

/-- The bytes of each line a queue of at most `cap` bytes holds, in order, and whether each line
offered joined it, once the queue hears `op`, of a measure of each line's bytes (`size`): a line
joins when it fits beside the lines the queue holds, and a take lets the first line held go. -/
@[expose]
def keptStep {L : Type} (cap : Nat) (size : L → Nat) (s : List Nat × List Bool) :
    LineOp L → List Nat × List Bool
  | .offer l =>
    if s.1.sum + size l ≤ cap then (s.1 ++ [size l], s.2 ++ [true]) else (s.1, s.2 ++ [false])
  | .take => (s.1.drop 1, s.2)

/-- Whether each line offered in `ops` joins a queue of at most `cap` bytes, in order (`keptStep`):
exactly the lines that fit when offered, so that a line that joined is never dropped later. -/
@[expose]
def keptOf {L : Type} (cap : Nat) (size : L → Nat) (ops : List (LineOp L)) : List Bool :=
  (ops.foldl (keptStep cap size) ([], [])).2

/-- What a log's entries tell, in order, after what `s` holds: each line, with how many lines the
notes since the line before it say were dropped, and how many the notes since its last line say
were dropped. -/
@[expose]
def tallyStep {L : Type} (s : List (Nat × L) × Nat) : Entry L → List (Nat × L) × Nat
  | .line l => (s.1 ++ [(s.2, l)], 0)
  | .dropped n => (s.1, s.2 + n)

/-- What a log's entries tell, in order (`tallyStep`): each line it holds, with how many lines its
notes say were dropped between it and the line before it, and how many its notes say were dropped
after its last line, as its reader counts them. -/
@[expose]
def tally {L : Type} (entries : List (Entry L)) : List (Nat × L) × Nat :=
  entries.foldl tallyStep ([], 0)

/-- The entries of a log that holds each of `lines` that joined its queue, as `kept` says, in
order, and a note of one line in place of each that did not. -/
@[expose]
def told {L : Type} (lines : List L) (kept : List Bool) : List (Entry L) :=
  (lines.zip kept).map fun p => if p.2 then Entry.line p.1 else Entry.dropped 1

/-- **A log tells each line it drops** (`log_lines_told`), of a daemon's process (`P`): its loop
hands each line of its log to its log's writer through a queue of at most `logCap` bytes, so that a
log that stalls holds up no answer and fills no memory; a line joins the queue when it fits beside
the lines it holds and is otherwise dropped, and a line that joined is never dropped later
(`keptOf`); once the writer has written all the queue holds, its log holds each line that joined, in
the order offered, and tells between any two of them, and after the last, as many lines dropped as
were dropped there (`tally`, `told`), and no note of none dropped. The end of an image, by its
process's end or by an exec, waits until the writer has written them all, and giving the name up
waits for none of them (`last_write_decides`). -/
@[expose, reducible]
def LinesTold (P : Process) : Prop :=
  P.logCap = logCap ∧
    ∀ {L : Type} (size : L → Nat) (ops : List (LineOp L)),
      (runLines P size ops).1.bytes size ≤ P.logCap ∧
        Entry.dropped 0 ∉ (runLines P size ops).2 ∧
        tally (runLines P size (ops ++ List.replicate (ops.length + 1) LineOp.take)).2 =
          tally (told (offered ops) (keptOf P.logCap size ops))

end Loop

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

/-- **Every ending is told once** (`told_once`), of the session's process (`Process`), which tells
whether a daemon keeps a session's records once its request ended without its program running: it
keeps nothing when the command that asked took the request's ticket or the daemon's report of that
ending, since that command told it, and otherwise keeps the session's end record, its log and the
name that leads to it, which tell the ending nothing told until the name is reused or killed. -/
@[expose, reducible]
def ToldOnce (P : Process) : Prop := ∀ taken, P.keeps taken = !taken

/-- **A start never replaces a saved session** (`start_keeps_saved`), of the session's process
(`Process`), which tells what a start reads of its look at a name's checkpoint and how a daemon
places the first checkpoint of a session it starts, when the operating system places names as
`placed` says (`Os.Place.NoReplace`): a start reads a saved session where its look found the
checkpoint, none only where the system said that no file is there, which ENOENT alone says, and
nothing where the look failed otherwise, so that it then starts nothing; and a daemon places its
new session's first checkpoint by a call that fails onto a name that names a file, changing
nothing, so that a checkpoint a look missed, or one that came since, stays as it is. -/
@[expose, reducible]
def KeepsSaved (P : Process)
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)) :
    Prop :=
  P.saved .missing = some false ∧
    P.saved (.found ()) = some true ∧
    (∀ why, P.saved (.failed why) = none) ∧
    ∀ names tmp path, (names path).isSome → Names.Call.run placed P.firstSave names tmp path = none

end Linger.Session.Start

namespace Linger.Session.Cleaner

/-- An entry of a directory that a cleaner of shared directories cleans, as the cleaner finds it:
the newest of its access, modification and status change times, in whole seconds of the wall
clock, and whether it is a directory that holds nothing. -/
structure Entry where
  /-- The newest of the entry's access, modification and status change times, in whole seconds
  of the wall clock. -/
  newest : Nat
  /-- Whether the entry is a directory that holds nothing. -/
  emptyDirectory : Bool
  deriving Repr, DecidableEq

/-- The least age, in seconds, at which a cleaner of a shared directory removes what is kept
there: six hours, within which the XDG Base Directory Specification has a program refresh the
access time of a file it keeps in XDG_RUNTIME_DIR, less than systemd-tmpfiles' ten days and
macOS's three for `/tmp`. -/
@[expose]
def leastAge : Nat := 6 * 60 * 60

end Linger.Session.Cleaner

namespace Linger.Session.Refresh

/-- The files whose times the daemon of the session with ID `id` refreshes, in the sockets directory
`sockets` and the state directory `state`: its socket, its keyboard and its notifications' socket,
which it listens on (`listensOf`), and its socket lock, beside them, and its checkpoint lock and its
daemon lock, in `state`'s `.locks`. These are what it keeps for its life in directories a cleaner
may clean: the sockets directory is below XDG_RUNTIME_DIR or `/tmp` unless LINGER_DIR names another,
and the state directory may be below `/tmp` too. -/
@[expose]
def filesOf (sockets state id : String) : List String :=
  [sockets ++ "/" ++ id ++ ".sock", sockets ++ "/" ++ id ++ ".keys",
    sockets ++ "/" ++ id ++ ".notify", sockets ++ "/" ++ id ++ ".lock",
    state ++ "/.locks/" ++ id ++ ".lock", state ++ "/.locks/" ++ id ++ ".daemon"]

/-- Whether a daemon refreshes its files' times in a poll round at `now`, in milliseconds of the
monotonic clock, given when it last did, `last`: in its first round, `none`, as a new image's
first round is after an upgrade, and then once `refreshMs` has passed since the last. -/
@[expose]
def dueOf (refreshMs : Nat) (last : Option Nat) (now : Nat) : Bool := last.all (· + refreshMs ≤ now)

/-- **A live daemon's files outlast the cleaners of shared directories**
(`files_outlast_cleaners`), given whether a run of a cleaner at a time, in seconds of the wall
clock, removes an entry it finds (`removes`), and the session's process (`P`): its daemon
refreshes the times of the files it keeps where a cleaner may clean, its sockets and its locks
(`filesOf`), in its first poll round and then once `P.refreshMs` has passed since the last
(`dueOf`); a poll whose deadlines hold the next refresh's waits, and no longer than until it is
due, so that no poll sleeps past it; and no run of the cleaner removes an entry, other than an
empty directory, whose newest time is within `P.refreshMs` of the run, and the second whole
seconds may lose. So a cleaner `Cleaner.Ages` admits, which removes only what has aged
`Cleaner.leastAge`, removes none of them while the daemon lives, and a live session keeps its
sockets and its name's locks. -/
@[expose, reducible]
def Outlasts (removes : Nat → Cleaner.Entry → Bool) (P : Process) : Prop :=
  (∀ sockets state id, P.refreshed sockets state id = filesOf sockets state id) ∧
    (∀ last now, P.refreshDue last now = dueOf P.refreshMs last now) ∧
    (∀ now last deadlines,
      last + P.refreshMs ∈ deadlines →
        0 ≤ (P.pollTimeout now deadlines).toInt ∧
          (P.pollTimeout now deadlines).toInt ≤ ((last + P.refreshMs - now : Nat) : Int)) ∧
    ∀ now (e : Cleaner.Entry),
      e.emptyDirectory = false →
        now * 1000 < e.newest * 1000 + P.refreshMs + 1000 → removes now e = false

end Linger.Session.Refresh

namespace Linger.Session

/-! ## What a session tells of its saves -/

/-- What a session tells of the saves of its checkpoint (`saves_told`): whether the last one that
ended failed, so that the checkpoint a crash or a reboot would bring it back from is older than
it asked for; whether the one that runs is late, its deadline past (`Event.checkpointLate`); and
when the last one that landed was asked, by the real-time clock in seconds since the epoch, the
moment whose state that checkpoint holds, none before one landed. -/
structure Saves where
  /-- Whether the last save that ended failed. -/
  failed : Bool := false
  /-- Whether the save that runs is late. -/
  late : Bool := false
  /-- When the last save that landed was asked, in seconds since the epoch. -/
  landed : Option Nat := none
  deriving DecidableEq, Repr

/-- What a session tells of its saves once it hears an event: a save that failed is told failed,
and no longer late; a save that landed, asked at `wallS`, clears both and is the last that landed;
a late save is told late; and every other event, a tick, a reading of the world, a request and
every repetition of one among them, leaves what it tells as it was. -/
@[expose]
def Saves.hear (v : Saves) : Event → Saves
  | .checkpointFailed =>
    { v with
      failed := true, late := false }
  | .checkpointSaved wallS => { failed := false, late := false, landed := some wallS }
  | .checkpointLate => { v with late := true }
  | _ => v

/-- The keys under which a session's record tells its saves. -/
@[expose]
def Saves.keys : List String := ["savefailed", "savelate", "lastsave"]

/-- The fields of a session's record that tell its saves, in order: whether the last save failed
and whether the one that runs is late, always, as flags, and when the last that landed was asked,
as a count of seconds since the epoch, once one landed. -/
@[expose]
def Saves.fields (v : Saves) : List (String × String) :=
  [("savefailed", toString v.failed), ("savelate", toString v.late)] ++
    v.landed.toList.map fun wallS => ("lastsave", toString wallS)

/-- What a session tells an attached client of its saves (`Wire.Msg.saving`): whether its last save
failed and whether the one that runs is late, as its record tells them (`Saves.fields`). -/
@[expose]
def Saves.flags (v : Saves) : Bool × Bool := (v.failed, v.late)

/-- What an effect tells the connection `id` of its session's saves: the flags a `saving` message
sent to it carries (`Saves.flags`), and nothing for any other effect. -/
@[expose]
def Effect.savesTo {Plan : Type} (id : Nat) : Effect Plan → Option (Bool × Bool)
  | .send to (.saving failed late) => if to = id then some (failed, late) else none
  | _ => none

/-! ## The session machine -/

/-- **A session machine**: what a session's daemon runs, over a terminal of type `V` whose repaints
it plans as `Plan`. Its states; how it boots and loads a handoff, and its transition; what the
protocol shows of its connections; what a checkpoint of it saves, its snapshot; its scanner, its
status, what its owners told it, what it tells of its saves and the tick it asks for; what its
`info` answer lists, the metadata that begins it, and the text it carries; the record fields a
program's outcome and a session's ending give; the terminal a boot starts from; and how a state's
handoff is saved. -/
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
  /-- The state with no text of a paste held of any connection. -/
  unheld : State → State
  /-- What a checkpoint of a state saves, and a program's end leaves as its final screen: the
  session's terminal, the directory it started in and its own record fields. -/
  snapshot : State → Checkpoint.Ckpt V
  /-- The scanner of the program's output, whose answers the program hears. -/
  scan : State → Terminal.Mediation.Scan
  /-- What a daemon last saw of its program, which it publishes to the end record. -/
  status : State → Seen
  /-- What the session's owners told it. -/
  owned : State → Owned
  /-- What a state tells of the saves of its checkpoint. -/
  saves : State → Saves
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
  /-- The handoff a state saves, with what the old image keeps for it; none for a state that ended.
  -/
  save : State → Handoff.World → Option (List UInt8)
  /-- `save`, in a byte array, as a worker packs its session for its holder. -/
  pack : State → Handoff.World → Option ByteArray
  /-- `load`, of a byte array. -/
  unpack : ByteArray → Option (State × Handoff.World)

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

/-- What the machine `M` shows of the state a handoff's bytes load, once the events `after` came,
and of the world they load with (`Handoff.Loaded`), given what linger keeps on disk (`store`): its
connections, its snapshot as the store saves it, its scanner, its status, what its owners told it,
the tick it asks for, its record but the fields the build that answers gives of itself
(`Info.built`), its metadata and the world; none for bytes it refuses. -/
@[expose, reducible]
def loaded {V Plan : Type} (M : Machine V Plan) (store : Checkpoint.Store V) (bytes : List UInt8)
    (after : List Event) : Option Handoff.Loaded :=
  ((M.load bytes).map fun r => ((trace M.step r.1 after).1, r.2)).map fun r =>
    { peers := M.peers r.1, snapshot := (store.save (M.snapshot r.1)).data.toList,
      scan := M.scan r.1, status := M.status r.1, owned := M.owned r.1, wake := M.wake r.1,
      record := (M.record r.1).filter fun field => !Info.built.contains field.1,
      metadata := M.metadata r.1, world := r.2 }

end Machine

/-- **A session tells its saves as they went** (`saves_told`), of a session machine `M`: a boot
tells no save, none failed, none late and none landed; at every state a daemon runs, its record,
past the metadata that begins it, holds under the keys of its saves (`Saves.keys`) exactly the
fields that tell them (`Saves.fields`): whether its last save failed and whether the one that runs
is late, always, and when the last that landed was asked, once one did; and each event changes
what it tells as `Saves.hear` says: a failure sets it failed, a landing clears what failed or was
late and dates it, a save's deadline passing sets it late, and no other event, a tick, a reading of
the world or a request, a refresh among them, nor a repetition of one, changes it. -/
@[expose, reducible]
def SavesTold.of {V Plan : Type} (M : Machine V Plan) : Prop :=
  (∀ (vt : V) (fields metadata : List (String × String)),
      M.saves (M.boot vt fields metadata) = {}) ∧
    ∀ (o : Origin V) (pre : List Event) (s : M.State),
      M.reach o pre = some s →
        (∃ rest,
            M.record s = M.metadata s ++ rest ∧
              rest.filter (fun kv => Saves.keys.contains kv.1) = (M.saves s).fields) ∧
          ∀ ev, M.saves (M.step s ev).1 = (M.saves s).hear ev

/-- **A session shows each attached client its saves as they change** (`saves_shown`), of a session
machine `M`: at every state a daemon runs, what an event tells a connection of the session's saves
(`Effect.savesTo`) is, before the session ended, what the session tells of them once the event is
over (`Saves.flags`), once, exactly where the connection is attached once the event is over and
either it was not attached before it, so that it attached, or the event changed them; and nothing
otherwise, nor anything once the session ended. So a client holds what its session tells of its
saves from its attach on, hearing them once as it attaches and once at each change, and nothing
while they stay as they were, as a view changes only on an event that changes its meaning. -/
@[expose, reducible]
def SavesShown.of {V Plan : Type} (M : Machine V Plan) : Prop :=
  ∀ (o : Origin V) (pre : List Event) (s : M.State),
    M.reach o pre = some s →
      ∀ (ev : Event) (id : Nat),
        (M.step s ev).2.filterMap (Effect.savesTo id) =
          if
              Trace.unended pre = true ∧
                (M.client? (M.step s ev).1 id).any (·.attached) = true ∧
                ((M.client? s id).any (·.attached) = false ∨
                  (M.saves (M.step s ev).1).flags ≠ (M.saves s).flags) then
            [(M.saves (M.step s ev).1).flags]
          else []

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
    (cols rows : V → Nat)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V) : Prop :=
  HearsExactly M.boot M.load M.step M.client? M.peers M.screen M.scan modes
    (fun s => (cols (M.screen s), rows (M.screen s))) mediate

/-- **A connection's `info` tells how much of its input the daemon dropped, and carries the
session's record** (`CountsDrops`), of a session machine `M`: its records of connections, its
record, which its `info` answer lists, and the text its `info` answers carry. -/
@[expose, reducible]
def CountsDrops.of {V Plan : Type} (M : Machine V Plan) : Prop :=
  CountsDrops M.boot M.load M.step M.client? M.record M.infoText

/-- **Clients see the screen** (`ClientsSeeScreen`), of a session machine `M` whose terminal holds
the modes `modes`: its connections, its screen, the terminal its snapshot holds, and its
scanner. -/
@[expose, reducible]
def ClientsSeeScreen.of {V Plan : Type} (M : Machine V Plan) (modes : V → Terminal.Vt.Modes)
    (cols rows : V → Nat) (resize : V → Nat → Nat → V)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan) (start : V → Plan)
    (screenText historyText : V → List UInt8) : Prop :=
  ClientsSeeScreen M.boot M.load M.step M.client? M.peers M.screen M.scan modes cols rows resize
    mediate finish start screenText historyText

/-- **A client with no size of its own follows the session's terminal at its size**
(`ClientsFollowSize`), of a session machine `M` whose terminal has `cols` columns and `rows` rows
and counts the rows that entered its history (`pushes`) and left it back to its screen (`takes`):
its connections and its screen. -/
@[expose, reducible]
def ClientsFollowSize.of {V Plan : Type} (M : Machine V Plan) (cols rows pushes takes : V → Nat) :
    Prop := ClientsFollowSize M.boot M.load M.step M.peers M.screen cols rows pushes takes

/-- **What a connection may do** (`WritersOnly`), of a session machine `M` whose terminal holds the
modes `modes` and has `cols` columns and `rows` rows: the record an identifier finds among its
connections, its connections, its screen, the screen's size and its modes, the tick it asks for,
and the terminals a live session can hold (`Terminal.Vt.Live`), of the terminal's operations
`init`, `feed`, `resize`, `quiesce` and `decodable`. -/
@[expose, reducible]
def WritersOnly.of {V Plan : Type} [DecidableEq Plan] (M : Machine V Plan)
    (modes : V → Terminal.Vt.Modes) (cols rows : V → Nat) (init : Nat → Nat → V)
    (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V) (quiesce : V → V)
    (decodable : V → Prop) : Prop :=
  WritersOnly M.boot M.load M.step M.client? M.peers M.screen
    (fun s => (cols (M.screen s), rows (M.screen s))) (fun s => modes (M.screen s)) M.wake
    (Terminal.Vt.Live init feed resize quiesce decodable)

/-- **Typed input is never recorded** (`InputUnrecorded`), of a session machine `M`: how it boots,
loads a handoff and steps, its connections and its state with no text of a paste held. -/
@[expose, reducible]
def InputUnrecorded.of {V Plan : Type} (M : Machine V Plan) : Prop :=
  InputUnrecorded M.boot M.load M.step M.peers M.unheld

/-- **The ending protocol** (`EndingProtocol`), of a session machine `M`: its connections and its
screen. -/
@[expose, reducible]
def EndingProtocol.of {V Plan : Type} (M : Machine V Plan) : Prop :=
  EndingProtocol M.boot M.load M.step M.peers M.screen

/-- **Linger ends no program by itself** (`StopsExactly`), of a session machine `M` and the process
`P` that runs its program: the record an identifier finds among its connections, its screen, what
a kill asks of the program and how the program's end is told. -/
@[expose, reducible]
def StopsExactly.of {V Plan : Type} (M : Machine V Plan) (P : Process) (o : Origin V)
    (pre : List Event) (ev : Event) (id : Nat) (m : Wire.Msg) (gone : UInt32 → Nat → Nat → Bool)
    (member reaches : Nat → Nat → Bool) : Prop :=
  StopsExactly M.boot M.load M.step M.client? M.screen P.stop P.programEnd o pre ev id m gone member
    reaches

/-- **An ended session answers every request and touches nothing** (`EndedAnswers`), of a session
machine `M`: the record an identifier finds among its connections. -/
@[expose, reducible]
def EndedAnswers.of {V Plan : Type} [DecidableEq Plan] (M : Machine V Plan) : Prop :=
  EndedAnswers M.boot M.load M.step M.client?

end Linger.Session

namespace Linger.Session.Migrate

/-! ## An older linger's state, moved whole

Each command whose state is in the account's home moves into it what an older linger left below
`/tmp/linger-$UID/state/<host>`, each session ID's files and names entries as a whole
(`MovesWhole`): a session keeps each name its new place does not go by, and takes for each other
the first of that name's candidates that is free (`Names.candidate`), as a command's load moves a
name that holds a bidirectional control. -/

/-- Whether `new` is the first of the candidates of `name` (`Names.candidate`), for k = 1, 2 and
on, that `taken` does not hold. -/
@[expose]
def FirstFree (taken : List String) (name new : String) : Prop :=
  ∃ k,
    1 ≤ k ∧
      new = Names.candidate name k ∧
      new ∉ taken ∧ ∀ j, 1 ≤ j → j < k → Names.candidate name j ∈ taken

/-- Whether each pair of `names`, in order, gives the name it moves the first of that name's
candidates (`FirstFree`) that `taken` does not hold, nor a pair before it gave, nor one of the IDs
`ids` of the sessions that arrive with it, but the name itself where it is one of those IDs, as a
session's ID is the name of a session that no entry names. -/
@[expose]
def Assigns (ids : List String) : List String → List (String × String) → Prop
  | _, [] => True
  | taken, p :: rest =>
    FirstFree (taken ++ ids.filter (· != p.1)) p.1 p.2 ∧ Assigns ids (taken ++ [p.2]) rest

/-- **A migration moves each session ID whole**, as it plans (`relocate`) from the old place's
groups, one for each session ID, with no file in two of them or twice in one and no name twice,
and from what the target holds: every file of an ID a live process holds a lock of stays; the lock
files of an ID that no process holds and that has no record go, and none of them moves, and so do
its names entries, which lead nowhere; every file of an ID that no process holds and that has
records stays, if the target holds one of its files or its ID (`Group.blocked`), and otherwise
moves exactly once, to the same name in the target, and none goes; nothing moves onto a file the
target holds, and nothing moves but a file of an ID; the plan moves a names entry exactly once for
each name of an ID that moves and for no other, the old place's entry going and the target gaining
one that leads to the ID unless the name it takes is the ID, each the first of that name's
candidates that the target does not go by, that no name the plan gave before took and that is no
ID arriving with it but its own (`Assigns`), so that a session whose name the target goes by moves
under another; nothing goes but the lock files and names entries of an ID that no process holds
and that has no record; and each ID moves as a whole or not at all. -/
@[expose]
def MovesWhole (relocate : List Group → Target → Plan) : Prop :=
  ∀ (old : List Group) (target : Target),
    (old.flatMap Group.files).Nodup →
      (old.flatMap Group.names).Nodup →
      (∀ g ∈ old,
          g.held = true →
            ∀ f ∈ g.files, f ∉ (relocate old target).moves ∧ f ∉ (relocate old target).removes) ∧
        (∀ g ∈ old,
          g.held = false →
            g.records = [] →
            (∀ f ∈ g.locks, f ∈ (relocate old target).removes ∧ f ∉ (relocate old target).moves) ∧
              ∀ n ∈ g.names, n ∈ (relocate old target).unnames) ∧
        (∀ g ∈ old,
          g.held = false →
            g.records ≠ [] →
            g.blocked target = true →
            ∀ f ∈ g.files, f ∉ (relocate old target).moves ∧ f ∉ (relocate old target).removes) ∧
        (∀ g ∈ old,
          g.held = false →
            g.records ≠ [] →
            g.blocked target = false →
            (∀ f ∈ g.files,
                (relocate old target).moves.count f = 1 ∧ f ∉ (relocate old target).removes) ∧
              ∀ n ∈ g.names, ((relocate old target).names.map Prod.fst).count n = 1) ∧
        (∀ f ∈ (relocate old target).moves, f ∉ target.files ∧ ∃ g ∈ old, f ∈ g.files) ∧
        (∀ p ∈ (relocate old target).names,
          ∃ g ∈ old, g.held = false ∧ g.records ≠ [] ∧ g.blocked target = false ∧ p.1 ∈ g.names) ∧
        Assigns ((old.filter (·.moving target)).map Group.id) target.taken
          (relocate old target).names ∧
        (∀ f ∈ (relocate old target).removes,
          ∃ g ∈ old, g.held = false ∧ g.records = [] ∧ f ∈ g.locks) ∧
        (∀ n ∈ (relocate old target).unnames,
          ∃ g ∈ old, g.held = false ∧ g.records = [] ∧ n ∈ g.names) ∧
        ∀ g ∈ old,
          (∀ f ∈ g.files, f ∈ (relocate old target).moves) ∨
            ∀ f ∈ g.files, f ∉ (relocate old target).moves

end Linger.Session.Migrate
