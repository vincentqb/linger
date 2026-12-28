module

public import Os.CoreSpec
public import Linger.Session.CoreCode.Wire
public import Linger.Session.CoreCode.Record
import Terminal.CoreCode.Ops
public import Terminal.CoreCode.Vt
public import Terminal.CoreCode.Replay
import Linger.Session.CoreCode.Build
import Input.CoreCode.Encode
import Terminal.CoreCode.Mediation
import Terminal.CoreCode.Render

public section

/-! # Linger.Session — the daemon's brain, as data

One daemon = one session = one pty + one `Vt` + attached clients. This
module is the session's decision logic:
`step : State → Event → State × List (Effect Plan)`. The daemon
(`Linger/Session/WorldCode/Daemon.lean`) is a poll loop that turns fds into `Event`s and
`Effect`s into syscalls.

What `step` keeps:
* A session with zero clients still advances; detach never touches the screen; attach
  touches only the dimensions (resize).
* Record fields ≤ `maxFields`, and the pty scanner stays within its caps: `Bounded`, which every
  state a daemon runs keeps (`reach_bounded`). The headline `bounded` (`Challenge.lean`, part 7)
  states the fields (`Linger.Session.Bounds`); the scanner is internal. How many connections there
  are is the daemon's to decide (`Process.admits`, `Process.lets`), and the session turns none away.
  A state holds no part of a frame: each connection's framer holds it in front of the session, and
  a peer whose bytes do not decode is closed (`.malformed`), not buffered.
* An `unknown` message is refused and changes nothing (`onMsg_unknown`); its event answers only
  the refusal and keeps the terminal (`step_unknown`), and at every state a daemon reaches it
  does so (`writers_only`, part 2).
-/

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)

/-- Largest payload of one `output` or `infoReply` frame, 64 KiB, and the byte budget of
each replay step. -/
def outputChunk : Nat := 65536

/-- How long a daemon's poll sleeps, from the time now and the deadlines the daemon holds: until
the earliest of them, at once for one already past, and for an event however long that takes,
`-1`, when it holds none. A deadline beyond `Int32`'s range of milliseconds, about 24.8 days,
waits the most a poll can, and the daemon then looks again. -/
def pollTimeout (now : Nat) (deadlines : List Nat) : Int32 :=
  (deadlines.min?.map fun due => Int32.ofNat (min (due - now) 2147483647)).getD (-1)

/-- What a daemon does with a write of one kind it asks for off its loop: while one runs, the new
write waits in place of any that waited, so writes never queue and the latest state is the one
that reaches the disk; otherwise it starts now, as the write this returns. -/
def Offloop.ask {R W : Type} (o : Offloop R W) (w : W) : Offloop R W × Option W :=
  if o.running.isSome then ({ o with waiting := some w }, none) else (o, some w)

/-- What a daemon does once its running off-loop write ends: the write that waited, if any, starts
now, as the write this returns, and none waits. -/
def Offloop.done {R W : Type} (o : Offloop R W) : Offloop R W × Option W := ({}, o.waiting)

/-- Maximum encoded info answer, shared by the producer and the CLI accumulator. -/
def infoReplyCap : Nat := 1048576

/-- The session's whole state, sealed: the bookkeeping fields, the unread counter among them,
and every helper that rewrites the state are `private`; the private fields make the anonymous
constructor private too — outside this module and its friends
(`Linger/Session/Proofs/Session.lean`, `Linger/Session/Tests/Session.lean`,
`Linger/App/Proofs/Wait.lean`, via `import all`) a `State` can only be `State.boot`ed
and `step`ped, never forged or field-poked, so
`run_wf`'s well-formedness is a fact about every state the daemon can possess
rather than about the states it politely constructs. `vt`, `fields`, `metaKv`, `scan` and
`clients` stay public-read, because the parts the headline theorems name read them
(`State.terminal`, `State.fieldList`, `State.metadata`, `snapshot`, `State.scanner`,
`State.peers`). -/
structure StateRec where
  /-- The emulator, fed every byte the child writes. -/
  vt : Vt.Vt
  /-- One bounded scanner owned by the PTY-facing virtual terminal. -/
  scan : Terminal.Mediation.Scan := .ground
  /-- The connected clients, in arrival order. -/
  clients : List Peer := []
  /-- The fields of the session's record, at most `maxFields`, those it started with
  (`Start.started`) or a restored checkpoint holds: its starter, the description an older linger
  saved, and a tmux import's provenance. No message changes them. -/
  fields : List (String × String) := []
  /-- name/pid/created/cwd…, set once by the runtime at boot. -/
  metaKv : List (String × String) := []
  /-- How the session ended, once it did, and whether the save its ending left is kept since. -/
  private ended : Option (Ending × Bool) := none
  /-- Persistent screen or record changes since the last checkpoint? A boot is one
  (`State.boot`): no save of its daemon holds the session yet. -/
  private dirty : Bool := false
  private lastCkptMs : Nat := 0
  /-- The least place in the activity order the next connection made the one active last takes
  (`State.nextSeq`), above every attached record's, for size ownership. -/
  private attachSeq : Nat := 0
  /-- Monotone output counter: bumped once per pty-output event. A counter
  rather than a timestamp, so "has anything happened since you looked" is
  determined by the event list alone — `.tick` already carries time for the
  checkpoint clock, but this needs no tick to be *correct*, only to be
  reported. -/
  private outSeq : Nat := 0
  /-- The `outSeq` as of the last look: caught up on attach, on each output while a
  client is attached, and on capture. `outSeq > lookSeq` is "unread", which is a
  property of the **session**, not of a viewer — "last looked" is a session
  event, so no per-client bookkeeping is created for a one-off connection. -/
  private lookSeq : Nat := 0
  /-- Whether the program rang the bell or posted a desktop notification since the last look:
  `⚑`, which `info` reports as `asks`. Output with nobody attached raises it, as the mediator
  hears it, and every look clears it, as it catches `lookSeq` up. -/
  private asking : Bool := false
  /-- The text of the program's last notification since the last look, as the mediator heard
  it, which `info` reports as `notice`. Every look clears it with `asking`. -/
  private notice : Option (List UInt8) := none
  /-- The command the shell's last `C` mark started, with its command line, while no `D` or `A`
  has followed it, as the mediator heard the marks. -/
  private running : Option Mediation.Cmdline := none
  /-- The ending of the shell's last command that finished since the last look, which `info`
  reports as `lastcmd` and `lastexit`: output with nobody attached sets it as the shell's marks
  tell it, a later `C` replaces it, and every look clears it, as it catches `lookSeq` up. -/
  private finished : Option Finished := none
  /-- `outSeq` as of the previous `.tick`. Output since then is what the next tick records as
  the time of the last output (`lastOutMs`), so the output event itself needs no clock. -/
  private tickOutSeq : Nat := 0
  /-- When the last output arrived, as the first tick after it saw it, which `info` reports as
  the age `idle`; `none` before any. No status reads it. -/
  private lastOutMs : Option Nat := none
  /-- What the daemon last read of the world, as it was about to answer; `none` before it read
  any. -/
  private observed : Option Observation := none
  /-- Whether the program said it is ready, `READY=1`, in a notification it sent. -/
  private ready : Bool := false
  /-- The status text the program gave in the last notification it sent with one, `STATUS=`. -/
  private status : Option (List UInt8) := none
  /-- Whether new lines entered the terminal's history since the last look: `∙`, which `info`
  reports as `unseen`. Output with nobody attached that adds lines to the history raises it, as
  the mediator reads the terminal, and every look clears it. -/
  private unseenLines : Bool := false
  /-- The progress the program last declared with ConEmu's OSC `9;4`, as the mediator heard it;
  `none` before any report and after one that removes it. -/
  private progress : Option Mediation.Progress := none
  /-- What the session tells of the saves of its checkpoint, as it heard them (`Saves.hear`): only
  a save's end and its deadline, which the runtime feeds it, change it. -/
  private told : Saves := {}

/-- The session's state, as the headline theorems name it: a definition over the sealed record
`StateRec`, because `Challenge.lean` declares the type as a hole the program fills. -/
abbrev State : Type := StateRec

/-- The session's terminal, as the headline theorems observe it. -/
def State.terminal (s : State) : Vt.Vt := s.vt

/-- The connected clients, in arrival order, as the protocol shows them and the headline
theorems observe them. -/
@[expose]
def State.peers (s : State) : List Peer := s.clients

/-- The state with no text of a paste held of any connection. -/
def State.unheld (s : State) : State := { s with clients := s.clients.map Peer.unheld }

/-- The fields of the session's record, as the headline theorems observe them. -/
def State.fieldList (s : State) : List (String × String) := s.fields

/-- The metadata the session holds, as the headline theorems observe it: what the runtime recorded
of its start, its program's pid and the directory it started in among them. -/
def State.metadata (s : State) : List (String × String) := s.metaKv

/-- What a checkpoint of the session saves, and its program's end leaves as its final screen, as
the headline theorems observe it: its terminal, the directory the daemon recorded it started in,
and its own record fields. -/
def snapshot (s : State) : Checkpoint.Ckpt Vt.Vt :=
  { vt := s.terminal, cwd := (s.metaKv.lookup "start_dir").getD "", fields := s.fieldList }

/-- The pty scanner's state, as the headline theorems observe it. -/
def State.scanner (s : State) : Mediation.Scan := s.scan

/-- What the session heard of its shell's commands, as the headline theorems observe it: the
command that runs and the ending of the last one that finished since the last look. -/
def State.commands (s : State) : Commands := { running := s.running, finished := s.finished }

/-- What the session's program owns, as the headline theorems observe it: the terminal's title,
the ask and its notification's text, the commands, the latest reading of the world, and whether
it said it is ready and the status text it last gave. -/
def State.owned (s : State) : Owned :=
  { title := s.vt.windowTitle, asks := s.asking, notice := s.notice, commands := s.commands,
    observed := s.observed, ready := s.ready, status := s.status, progress := s.progress }

/-- What the session tells of the saves of its checkpoint, as the headline theorems observe it. -/
def State.saves (s : State) : Saves := s.told

-- No `deriving` clause at all. `Inhabited` would need `Inhabited Vt`, a public door out of
-- the `Vt` seal admitting a zero-column screen, and `Repr` would need `Repr Vt`, whose
-- absence is what makes the seal hide reads. A `State` has exactly one door, `State.boot`.

/-- The one public door into a `State`: a fresh or restored emulator, the
restored record fields, the boot-time metadata. Everything else a `State` ever holds
is `step`'s doing (the private fields above make the constructor private).

Restored fields are kept to the record's own and capped HERE: `Checkpoint.loadBytes` is
deliberately total on arbitrary bytes, so a corrupt
or forged checkpoint could carry any list, and a checkpoint an older linger saved holds the
labels it had, any key. Only `recordField`s are restored, and over the cap, the first
`maxFields` of them. `boot_wf` is the claim; composed with `run_wf`
(`run_boot_wf`), every state the daemon can hold is well-formed.

The boot counts as unsaved work, as a change does (`dirty`), so that the first tick saves the
session, whose save clock reads 0 (`boot_due`): a session saved only once it changed would leave
one whose program never writes unsaved, which a crash then loses. -/
def State.boot (vt : Vt.Vt) (fields : List (String × String)) (metaKv : List (String × String)) :
    State :=
  { vt, fields := (fields.filter (recordField ·.1)).take maxFields, metaKv, dirty := true }

/-- The emulator a daemon boots with: a restored checkpoint's, made ready for the program a resume
starts (`renewed`), else a fresh 80×24 screen. -/
def bootVt (restored : Option Vt.Vt) : Vt.Vt :=
  (restored.map (renewed Terminal.ops)).getD (Vt.Vt.init 80 24)

/-! ## Helpers -/

/-- Consecutive pieces of `n` elements, the last possibly shorter. A list of at most `n`
elements is one piece, as is any list when `n = 0`, so `[]` gives `[[]]`. -/
private def chunksOf {α : Type} (n : Nat) (l : List α) : List (List α) :=
  if _h : l.length ≤ n ∨ n = 0 then [l]
  else
    let rest := chunksOf n (l.drop n)
    l.take n :: rest
termination_by l.length
decreasing_by simp only [List.length_drop]; omega

/-- The length of the whole OSC whose payload and end `l` begins with, `n` the bytes before them,
its `ESC ]` among them: up to the BEL or ST that ends it, its payload without BEL, ESC, CAN or
SUB, when the whole OSC fits one frame, `outputChunk` bytes; `none` for any other bytes, past a
frame's bytes unread. -/
private def oscRun : List UInt8 → Nat → Option Nat
  | [], _ => none
  | b :: rest, n =>
    if b == 0x07 then if n + 1 ≤ outputChunk then some (n + 1) else none
    else
      if b == 0x1B then
        if rest.head? == some 0x5C && n + 2 ≤ outputChunk then some (n + 2) else none
      else if b == 0x18 || b == 0x1A || outputChunk < n + 1 then none else oscRun rest (n + 1)

/-- How many bytes after its first the unit `l` begins with holds, which no frame cuts
(`Output.Splits`): the rest of a whole OSC that fits one frame, from its `ESC ]`; the continuation
bytes, `80` to `BF`, at most three, after a UTF-8 lead byte, `C0` or above; and none after any
other byte. -/
private def unitRest (l : List UInt8) : Nat :=
  match l with
  | 0x1B :: 0x5D :: rest => (oscRun rest 2).getD 1 - 1
  | b :: rest =>
    if 0xC0 ≤ b then ((rest.take 3).takeWhile fun x => 0x80 ≤ x && x ≤ 0xBF).length else 0
  | [] => 0

/-- `taken` and the bytes of `l` a frame of at most `budget` more takes: the whole units `unitRest`
reads, one after another, as many as fit. -/
private def frameLen (l : List UInt8) (budget taken : Nat) : Nat :=
  match l with
  | [] => taken
  | b :: rest =>
    if 1 + unitRest (b :: rest) ≤ budget then
      frameLen ((b :: rest).drop (1 + unitRest (b :: rest))) (budget - (1 + unitRest (b :: rest)))
        (taken + (1 + unitRest (b :: rest)))
    else taken
termination_by l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- Output bytes as the frames that carry them, each at most `outputChunk` bytes: bytes that fit
one frame are one, as `[]` is, and longer ones are cut after the whole units that fit the first
frame (`frameLen`), so that no cut falls within a UTF-8 character or a whole OSC that fits a
frame (`Output.Sent`): a client that leaves between two frames, as a detach does, leaves its
terminal outside both. -/
private def frames (bytes : List UInt8) : List (List UInt8) :=
  if bytes.length ≤ outputChunk then [bytes]
  else
    bytes.take (max 1 (frameLen bytes outputChunk 0)) ::
      frames (bytes.drop (max 1 (frameLen bytes outputChunk 0)))
termination_by bytes.length
decreasing_by simp only [List.length_drop]; omega

/-- The record of the connection with this identifier, if it is connected: the first of the
state's peers with it, as the headlines find one (`Machine.client?`). -/
@[expose]
def State.client? (s : State) (id : Nat) : Option Peer := s.clients.find? (·.id == id)

/-- Replace the record that has `c`'s identifier with `c`; a record is never added. -/
private def State.setClient (s : State) (c : Peer) : State :=
  { s with clients := s.clients.map (fun c' => if c'.id == c.id then c else c') }

/-- The place in the activity order (`Peer.seq`) the connection made the one active last takes:
`attachSeq` or more, and above every record's, so that its record ranks above every other. -/
private def State.nextSeq (s : State) : Nat :=
  s.clients.foldl (fun n c => max n (c.seq + 1)) s.attachSeq

/-- Count, in the record of the connection `id`, `bytes` more of its input the daemon dropped, as
many as `Peer.droppedCap` at most; every other record stays as it is. -/
private def State.countDrop (s : State) (id bytes : Nat) : State :=
  { s with
    clients :=
      s.clients.map fun c =>
        if c.id == id then { c with dropped := min (c.dropped + bytes) Peer.droppedCap } else c }

/-- Remove the record of the connection with this identifier. -/
private def State.dropClient (s : State) (id : Nat) : State :=
  { s with clients := s.clients.filter (·.id != id) }

/-- The report a terminal sends a program that enabled focus reporting (private mode 1004) when
its window gains focus (`CSI I`) or loses it (`CSI O`). -/
def focusReport (focused : Bool) : List UInt8 := [0x1B, 0x5B, if focused then 0x49 else 0x4F]

/-- Whether someone can type into the session: a writable client is attached, whatever its size,
as a window has focus while it gets the keys. A watcher cannot type, so it never counts. -/
def State.focused (s : State) : Bool := s.clients.any (fun c => c.attached && c.mode == .writable)

/-- What a client that can type owes the program when it attaches or leaves, from focus `before`:
its focus report, when focus changed and the program enabled focus reporting. A watcher, which
cannot type, owes nothing (`typist` is false). -/
private def focusEffects (typist before : Bool) (s : State) : List (Effect Plan) :=
  if typist && before != s.focused && s.vt.getModes.focusEvents then
    [.writePty (focusReport s.focused)]
  else []

/-- The session with every connection's record detached, as a writer's `detachAll` leaves it. -/
private def detachEvery (s : State) : State :=
  { s with clients := s.clients.map fun c => { c with attached := false } }

/-- Whether a writer's `detachAll` saves the session: before the session ended, it detaches an
attached connection from a session holding a change no save holds, as the last attached
connection's leaving saves it (`dropConnection`). -/
private def State.detachSaves (s : State) : Bool :=
  s.ended.isNone && s.dirty && s.clients.any (·.attached)

/-- One disconnect transition for EOF and malformed traffic, but for the size the leaving owes the
pty (`closeClient`). Decide whether the last attacher needs a checkpoint before removing its
record, and tell a program that enabled focus reporting when the last client that could type
leaves. The record the identifier finds decides whether the leaver could type, as it does for
every message. -/
private def dropConnection (s : State) (id : Nat) : State × List (Effect Plan) :=
  let hadAttached := s.clients.any (fun c => c.id == id && c.attached)
  let s' := s.dropClient id
  let focus := focusEffects ((s.client? id).any (·.mode == .writable)) s.focused s'
  if s.dirty && hadAttached && s'.clients.all (fun c => !c.attached) then
    ({ s' with dirty := false }, focus ++ [.checkpoint])
  else (s', focus)

/-- Unread: new lines entered the history while nobody was watching. What
a row's unread attention, `∙`, is derived from — a property of the **session**, since
"last looked" is a session event rather than a viewer attribute, so a one-off
connection creates no state. A redraw in place, a title, a cursor move and anything on the
alternate screen, which keeps no history, add no line. -/
private def unseen (s : State) : Bool := s.unseenLines

/-- How much arrived unseen — free from the counter, where a boolean would
have thrown it away. -/
private def behind (s : State) : Nat := s.outSeq - s.lookSeq

/-- What a session hears of its shell's commands in one mark, from what it heard before, the
command that runs and the last ending nobody saw: a prompt ends what ran, a `C` starts a command
and replaces that ending, and a `D` ends the command a `C` started, with its status, and is no
ending with none running. `Commands.hear` is what each mark means. -/
private def hearMark (heard : Option Mediation.Cmdline × Option Finished) :
    Mediation.Mark → Option Mediation.Cmdline × Option Finished
  | .prompt => (none, heard.2)
  | .input => heard
  | .runs cmdline => (some cmdline, none)
  | .finished status =>
    match heard.1 with
    | some cmdline => (none, some ⟨cmdline, status⟩)
    | none => heard

/-- What a tick at `now` observes: output since the previous tick makes `now` the time of the
last output, which `info` reports as an age and no status reads. -/
private def State.ticked (s : State) (now : Nat) : State :=
  let lastOut := if s.tickOutSeq < s.outSeq then some now else s.lastOutMs
  { s with
    lastOutMs := lastOut, tickOutSeq := s.outSeq }

/-- When the session next needs a tick, if ever: when its checkpoint falls due while it has
unsaved changes. `none` otherwise, and the daemon then waits only for events. No status waits
on a clock. -/
def State.nextTick (s : State) : Option Nat :=
  if s.dirty then some (s.lastCkptMs + ckptIntervalMs) else none

/-- What the daemon sees of its program, which its name's end record publishes for a summary
that reads the record instead of asking: the `progress`, `running`, `unseen` and `asks` that
`info` reports (`infoFields_seen`), each from its signal: the program's declared progress, its
shell's marks, the lines that entered the history, and its bells and notifications. It dates no
ask: the machine's clock is its last tick's, and the daemon dates the ask it publishes
(`Record.askStart`). -/
def State.seen (s : State) : Seen :=
  { progress := s.progress, running := s.running.isSome, unseen := unseen s, asks := s.asking }

/-- How `info` reports the progress the program last declared: the state's name, or `none`. -/
def progressText : Option Mediation.Progress → String
  | some .normal => "normal"
  | some .error => "error"
  | some .indeterminate => "indeterminate"
  | some .paused => "paused"
  | none => "none"

/-- How `info` reports the title the session's program last gave its window: `title`, when it
gave a nonempty one. -/
def titleFields (title : String) : List (String × String) :=
  if title.isEmpty then [] else [("title", title)]

/-- How `info` reports the program's last notification since the session was last looked at:
`notice`, its text (`noticeText`), when it has one that is not empty. -/
def noticeFields (notice : Option (List UInt8)) : List (String × String) :=
  match notice.bind noticeText with
  | some text => if text.isEmpty then [] else [("notice", text)]
  | none => []

/-- How `info` reports the ending of the shell's last command since the session was last looked
at: `lastcmd`, its command line (`cmdlineText`), when one reads, and `lastexit`, the exit status
its `D` gave, when it gave one. -/
def finishedFields : Option Finished → List (String × String)
  | none => []
  | some f =>
    ((cmdlineText f.cmdline).map (("lastcmd", ·))).toList ++
      (f.status.map (("lastexit", toString ·))).toList

/-- How `info` reports the session's present, as the daemon last read it before it answered:
`idle`, the whole seconds since the program last wrote, and `lastout`, that time on the real-time
clock in seconds, once it wrote at all; `login` when the session's program is its login shell;
the foreground of its terminal, `fg` its words joined by spaces, `fgpid` its process and
`fgdir` its directory, when the operating system reports one; and `echo`, whether its terminal
echoes what is typed, when the operating system reports it. -/
def presentFields (observed : Option Observation) (lastOutMs : Option Nat) :
    List (String × String) :=
  match observed with
  | none => []
  | some o =>
    (match lastOutMs with
      | some t =>
        [("idle", toString ((o.nowMs - t) / 1000)),
          ("lastout", toString (o.wallS - (o.nowMs - t) / 1000))]
      | none => []) ++
      (if o.login then [("login", "true")] else []) ++
      (match o.foreground with
      | some fg =>
        [("fg", String.intercalate " " fg.argv), ("fgpid", toString fg.pid), ("fgdir", fg.dir)]
      | none => []) ++
      match o.echo with
      | some echo => [("echo", toString echo)]
      | none => []

/-- How `info` reports what the program said through `sd_notify`: `ready`, whether it said it is
ready, and `status_text`, its last status text as UTF-8 (`noticeText`), when it gave one that is
not empty. -/
def notifiedFields (ready : Bool) (status : Option (List UInt8)) : List (String × String) :=
  [("ready", toString ready)] ++
    match status.bind noticeText with
    | some text => if text.isEmpty then [] else [("status_text", text)]
    | none => []

/-- The fields one listing record carries, as a named stage. Split out from
`infoText` because the framing below is only unambiguous if no field contains a
framing byte, and that is a claim about *these* — see `infoText_framing`. -/
def infoFields (s : State) : List (String × String) :=
  s.metaKv ++ [("clients", toString (s.clients.filter (·.attached)).length)]
    -- what a client needs before sending a request this daemon may not serve
    ++
    [("wire", toString Wire.protocol), ("version", Terminal.Mediation.versionNumber),
      ("build", toString Build.number), ("handoff", toString Handoff.version), ("renames", "true")]
    -- the observations `Status.classify` needs from the daemon; the rest
    -- (reachability, checkpoint loadability) only the caller can know
    ++
    [("unseen", toString (unseen s)), ("running", toString s.running.isSome),
      ("asks", toString s.asking), ("behind", toString (behind s)),
      ("progress", progressText s.progress)]
    -- what an agent needs to see the session:
    -- geometry + cursor for `capture`, `alt` for "a full-screen app is live",
    -- `outseq` as the change cursor ("re-capture only when it moved"). Values
    -- are read at reply time, so they are current as of this `.info`.
    ++
    [("cols", toString s.vt.colCount), ("rows", toString s.vt.rowCount),
      ("cursorx", toString s.vt.cursorPos.1), ("cursory", toString s.vt.cursorPos.2),
      ("alt", toString s.vt.inAlt), ("outseq", toString s.outSeq)] ++
    -- what the session tells of its saves, as it heard them (`saves_told`)
    s.told.fields ++
    -- how the session ended, and whether what it left is kept (`saved_listed`)
    (match s.ended with
    | some ended => endingFields ended.1 ++ [("kept", toString ended.2)]
    | none => []) ++
    -- what the program owns, each from its one source (`fields_from_owners`)
    titleFields s.owned.title ++
    noticeFields s.owned.notice ++
    finishedFields s.owned.commands.finished ++
    presentFields s.owned.observed s.lastOutMs ++
    notifiedFields s.owned.ready s.owned.status ++
    s.fields.filter (recordField ·.1)

/-- Frame the fields as `k` TAB `v` LF records.

**The two framing bytes are emitted structurally, and nothing else can produce
them.** Every character of a key or a value goes through `Render.textChar` and
`Render.utf8s`, which replace a C0 control — tab and newline included — with
U+FFFD, and a C1 control too, since `ls --porcelain` prints these records to a terminal. So
a description containing a newline shows a replacement
character instead of **forging an extra record**, and in particular cannot forge a
`status`/`state` pair that the listing would then display as a session's state.

Established here rather than where a field is read, for the same reason `Render.gridAnsi`
establishes its own pen instead of trusting its callers: a guard at the emit site
needs no invariant about where the field came from, and it covers fields nobody has
added yet. `Status.name_clean` proves the *status* column carries no framing byte;
this is the same promise for every other column.

The records are built as `List UInt8` directly, not through a `String`: a `String` does not
reduce in the kernel, so no theorem could see its bytes, which is the argument in
`packages/terminal/Terminal/CoreCode/Render.lean`'s header. -/
def infoText (s : State) : List UInt8 :=
  (infoFields s).flatMap
    (fun (k, v) =>
      Render.utf8s (k.toList.map Render.textChar) ++ [0x09] ++
        Render.utf8s (v.toList.map Render.textChar) ++
        [0x0A])

/-- Whether a client sizes the session: attached, writable, and with a terminal that has a size.
A watcher never does, and nor does a terminal that has no size yet, whose 0 must not reach the
pty. -/
private def Peer.sizes (c : Peer) : Bool :=
  c.attached && c.mode == .writable && c.cols != 0 && c.rows != 0

/-- Resize the pty only on behalf of the size owner: of the clients that size the session, the
most recently attached (a watcher or an older mirror must not fight the active user's size). -/
private def sizeOwner (s : State) : Option Peer :=
  (s.clients.filter (·.sizes)).foldl
    (fun best c =>
      match best with
      | none => some c
      | some b => if c.seq ≥ b.seq then some c else some b)
    none

/-- One geometry transition for attach, attached resize and control resize.
An exact or clamped same size changes nothing: `Vt.resize` is the identity
there (`resize_same`), and the pty already has that size, so nothing is dirty or sent.
A genuine change marks the screen dirty, sends the pty the emulator's
effective dimensions, never an unclamped wire value, and restarts each client that follows the
session's size (`Peer.follows`), from the counts of the terminal before it, which the output the
client was sent leaves (`clients_follow_size`). -/
private def resize (s : State) (cols rows : UInt32) : State × List (Effect Plan) :=
  if
      (s.vt.colCount == cols.toNat && s.vt.rowCount == rows.toNat) ||
        (s.vt.colCount == Vt.clampDim cols.toNat && s.vt.rowCount == Vt.clampDim rows.toNat) then
    (s, [])
  else
    let vt := s.vt.resize cols.toNat rows.toNat
    ({ s with
        vt, dirty := true },
      .resizePty (UInt32.ofNat vt.colCount) (UInt32.ofNat vt.rowCount) ::
        (s.clients.filter Peer.follows).map fun c => .restart c.id (s.vt.pushes, s.vt.takes))

/-- Only the size owner applies its size, and only a real one. -/
private def resizeOwned (s : State) (c : Peer) : State × List (Effect Plan) :=
  if c.sizes && (sizeOwner s).any (·.id == c.id) then resize s c.cols c.rows else (s, [])

/-- The control-resize decision (`linger resize`, from a NON-attached
connection). The size-owner rule extends rather than
bends: while an attached client sizes the session it always wins (refuse, loudly — a
silent drop would let an agent believe a size it never got); with nobody
sizing it there is nobody to fight, and the requested size applies. The
same-size branch leaves the emulator alone, as `Vt.resize` would, and sends no pty resize:
the pty already is that size. Zero is refused: a zero dimension is never a size. -/
private def controlResize (s : State) (c : Peer) (cols rows : UInt32) :
    State × List (Effect Plan) :=
  if (sizeOwner s).isSome then
    (s, [.send c.id (.err "an attached client owns the size".toUTF8.toList)])
  else
    if cols == 0 || rows == 0 then (s, [.send c.id (.err "size must be nonzero".toUTF8.toList)])
    else
      let r := resize s cols rows
      (r.1, r.2 ++ [.send c.id .done])

/-- What the connection `id`'s leaving owes the pty, from the session `s` it leaves to the session
`t` its leaving left: before the session ended, when its record owned the size, the size of the
record that owns it in `t`, as a resize gives it (`Size.heir`); nothing else. -/
private def inherit (s t : State) (id : Nat) : State × List (Effect Plan) :=
  if s.ended.isNone && (sizeOwner s).any (·.id == id) then
    match sizeOwner t with
    | some c => resize t c.cols c.rows
    | none => (t, [])
  else (t, [])

/-- One disconnect transition for EOF and malformed traffic: the record's removal and what it
owes the program and the store (`dropConnection`), then the size its leaving owes the pty
(`inherit`). -/
private def closeClient (s : State) (id : Nat) : State × List (Effect Plan) :=
  let r := dropConnection s id
  let h := inherit s r.1 id
  (h.1, r.2 ++ h.2)

/-- The connection whose record is `c` made the one active last: its record takes the next place
in the activity order (`Peer.seq`), above every other's, and the pty takes its size when it sizes
the session. The state, the record and the pty's resize, if any. -/
private def freshen (s : State) (c : Peer) : State × Peer × List (Effect Plan) :=
  let c := { c with seq := s.nextSeq }
  let s := { s.setClient c with attachSeq := s.nextSeq + 1 }
  let r := if c.sizes then resize s c.cols c.rows else (s, [])
  (r.1, c, r.2)

/-- The bytes the program reads of a key event from a terminal that holds the modes `modes` and
whose size is `size`, by the input package's encoder: those `Hears.enc` gives. -/
private def encAt (modes : Vt.Modes) (size : Nat × Nat) (e : Input.Event) : List UInt8 :=
  Input.encode (keyModes modes) (Hears.onScreen size e)

/-- Whether keys from the connection whose record is `c` take the session's size, at the state `s`:
they hold a piece of a paste, or they write the program anything at the record's size, the size the
terminal takes of it when it sizes the session, as `Size.takes` says. -/
private def takesSize (s : State) (c : Peer) (ks : List Wire.Key) : Bool :=
  ks.any Wire.Key.isPiece ||
    !(Hears.keys
          (encAt s.vt.getModes
            ((if c.sizes then Size.next (s.vt.colCount, s.vt.rowCount) c.cols c.rows else none).getD
              (s.vt.colCount, s.vt.rowCount)))
          c.held ks).isEmpty

/-- Send a byte payload as ≤ 64 KiB `output` frames (`Msg.WF`), cut between whole units
(`frames`). -/
private def outputMsgs (id : Nat) (bytes : List UInt8) : List (Effect Plan) :=
  (frames bytes).map (fun c => .send id (.output c))

/-- Preflight the whole info answer before emitting any bytes. An answer tells first how many
bytes of the connection's input the daemon dropped, `dropped`, when it dropped any
(`Effect.dropsTold`), so that a connection that never typed, as an older listing's, hears no
message it does not know. Accepted answers then stream bounded byte chunks, then `done`; records
and UTF-8 may cross frames, so consumers decode text only after joining the payloads. A refusal
is the spec's `Wire.infoRefusal` alone, with no prefix or `done`, and fits one frame. -/
private def infoMsgs (id : Nat) (bytes : List UInt8) (dropped : Nat) : List (Effect Plan) :=
  Effect.dropsTold id dropped ++
    if bytes.length > infoReplyCap then [.send id (.err Wire.infoRefusal)]
    else (chunksOf outputChunk bytes).map (fun c => .send id (.infoReply c)) ++ [.send id .done]

/-- The output frames presentation bytes are sent in: none when there are none.

The empty guard is load-bearing, not defensive tidiness: `frames [] = [[]]`,
so without it a chunk consisting *entirely* of an owned query — whose visible
bytes are empty by design — would push a zero-length `output` frame to every
attached client on every terminal query. The runtime raises `.ptyOut` only for a
non-empty read, so empty bytes come only from the mediator.
Pinned by `broadcast_empty` and by a Session fixture. -/
private def outFrames (bytes : List UInt8) : List (List UInt8) :=
  if bytes.isEmpty then [] else frames bytes

/-- Broadcast presentation bytes to the attached clients: `bytes` to each, but `after` to each that
attached while the scanner passed a string (`Peer.joined`), what a client outside the string is
shown (`Output.outside`), each in its `outFrames`. -/
private def broadcast (s : State) (bytes after : List UInt8) : List (Effect Plan) :=
  s.clients.filter (·.attached) |>.flatMap fun c =>
    (if c.joined then outFrames after else outFrames bytes).map fun frame =>
      .send c.id (.output frame)

/-- What each attached client is told as an event leaves the session telling `told` of its saves:
the flags (`Msg.saving`) where they differ from those it told before and the session has not
ended, and nothing otherwise (`saves_shown`). -/
def showSaves (s : State) (told : Saves) : List (Effect Plan) :=
  if s.ended = none ∧ told.flags ≠ s.told.flags then
    s.clients.filter (·.attached) |>.map fun c => .send c.id (.saving told.failed told.late)
  else []

/-! ## Message handling (client → daemon) -/

/-- Handle one client message, each request answered as it comes. A connection's rights are its
mode alone: a watcher, a client that attached read-only, may look and leave, whatever its size:
its keystrokes are dropped and its requests to disconnect every client or end the session are
refused. -/
private def onMsg (s : State) (c : Peer) (m : Msg) : State × List (Effect Plan) :=
  match m with
  | .attach mode cols rows =>
    if c.attached then (s, [.send c.id (.err "already attached".toUTF8.toList)])
    else
      -- the rights are the mode asked for, whatever the size; a watcher mirrors output, and its
      -- keystrokes are dropped
      let typist := mode == .writable
      let before := s.focused
      -- a client that attaches while the scanner passes a string was never inside it
      let c :=
        { c with
          attached := true, mode, seq := s.nextSeq, cols, rows, joined := Output.passes s.scan }
      let s :=
        { s.setClient c with
          attachSeq := s.nextSeq + 1, lookSeq := s.outSeq, asking := false, notice := none,
          finished := none, unseenLines := false }
      match s.ended with
      | some ended =>
        -- an ended session's terminal keeps its size, the attach is told the ending and nothing
        -- else, and nothing the ending kept is discarded: the daemon cannot tell a person's attach
        -- from a program's, and once the name is free a visit does with it what its viewer may
        -- (`ended_answers`)
        (s,
          .send c.id (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount s.vt) ::
            .replay c.id (Replay.start s.vt) :: ended.1.told.map (Effect.send c.id))
      | none =>
        let (s, effs) := resizeOwned s c
        -- the repaint is of the screen as the attach's resize leaves it, after its size, and
        -- then the attach is told what the session tells of its saves (`saves_shown`)
        (s,
          effs ++ focusEffects typist before s ++
            [.send c.id (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount s.vt),
              .replay c.id (Replay.start s.vt), .send c.id (.saving s.told.failed s.told.late)])
  | .input bytes =>
    match s.ended with
    | some ended =>
      -- keys reach no program once the session ended: a control connection is told the ending,
      -- and an attached one is asked nothing
      (s, if c.attached then [] else ended.1.told.map (Effect.send c.id))
    | none =>
      -- a watcher's keystrokes are dropped; a control connection (not attached, as an older
      -- linger's `send` opens) is writable, and an attached writer's input makes it the one active
      -- last; the text of a paste's pieces it held goes first, as a paste
      if c.mode == .readOnly then (s, [])
      else
        let r := if c.attached then freshen s c else (s, c, [])
        let held :=
          if c.held.isEmpty then []
          else encAt r.1.vt.getModes (r.1.vt.colCount, r.1.vt.rowCount) (.paste c.held)
        (r.1.setClient { r.2.1 with held := "" }, r.2.2 ++ [.typePty c.id (held ++ bytes)])
  | .keys ks =>
    match s.ended with
    | some ended =>
      -- as input: keys reach no program once the session ended
      (s, if c.attached then [] else ended.1.told.map (Effect.send c.id))
    | none =>
      -- a watcher's keys are dropped; an attached writer's that take the size make it the one
      -- active last, and the program reads them at the size that leaves
      if c.mode == .readOnly then (s, [])
      else
        let r := if c.attached && takesSize s c ks then freshen s c else (s, c, [])
        let bytes := Hears.keys (encAt r.1.vt.getModes (r.1.vt.colCount, r.1.vt.rowCount)) c.held ks
        (r.1.setClient { r.2.1 with held := Hears.kept c.held ks },
          r.2.2 ++ if bytes.isEmpty then [] else [.typePty c.id bytes])
  | .resize cols rows =>
    match s.ended with
    | some ended =>
      -- an ended session's terminal keeps its size: a control connection is told the ending, and
      -- an attached one is asked nothing
      if c.attached then
        (s.setClient
            { c with
              cols, rows },
          [])
      else (s, ended.1.told.map (Effect.send c.id))
    | none =>
      if c.attached then
        let r :=
          freshen s
            { c with
              cols, rows }
        (r.1, r.2.2)
      else
        -- a control connection (`linger resize`): its record keeps its size, the named stage
        -- above owns the decision, and `controlResize_never_overrides` the invariant
        controlResize s c cols rows
  | .detachAll =>
    if c.mode == .readOnly then (s, [.send c.id (.err "read-only".toUTF8.toList)])
    else
      -- every attached connection is detached at once, before its close: the pty keeps its size;
      -- before the session ended, a program that asked for focus reports hears that nobody can
      -- type, and a change no save holds is saved, as the last attached connection's leaving
      -- saves it (`dropConnection`); and each is told why it closes, so that its client does not
      -- come back
      let t := detachEvery s
      ({ t with dirty := s.dirty && !s.detachSaves },
        (if s.ended.isSome then [] else focusEffects true s.focused t) ++
          (if s.detachSaves then [.checkpoint] else []) ++
          (s.clients.filter (·.attached) |>.flatMap
            (fun c' => [Effect.send c'.id .detached, .close c'.id])) ++
          [.send c.id .done])
  | .kill =>
    -- the runtime asks the program to end, and its end, whenever it comes, ends the session
    -- (`.stopped`), which serves on until then; the kill's connection closes, so nothing it sent
    -- after the kill takes effect
    if c.mode == .readOnly then (s, [.send c.id (.err "read-only".toUTF8.toList)])
    else
      match s.ended with
      | some ended =>
        -- a kill of a session that ended discards what it left, as a kill with no daemon does,
        -- and is told the ending; one that a signal to its daemon ended may still run its program,
        -- which the kill asks to end as any kill does
        ({ s with ended := some (ended.1, false) },
          (if ended.1.outlived then [.stopProgram] else []) ++
            [.dropCheckpoint, .dropFinalScreen] ++
            ended.1.told.map (Effect.send c.id) ++
            [.close c.id])
      | none => (s, [.stopProgram, .close c.id])
  | .info => (s, infoMsgs c.id (infoText s) c.dropped)
  -- a capture answers a connection that did not attach, and an attached one is refused, so that
  -- every output frame an attached connection is sent is the session's output or its repaint
  | .history =>
    if c.attached then (s, [.send c.id (.err "attached".toUTF8.toList)])
    else (s, outputMsgs c.id (Render.history s.vt) ++ [.send c.id .done])
  | .screen =>
    if c.attached then (s, [.send c.id (.err "attached".toUTF8.toList)])
    else
      -- `linger capture`: the grid only, plain text. Delivering the current
      -- screen IS a look, so it catches the read mark up and clears an ask and an
      -- ending — after a capture,
      -- "output arrived while nobody was watching" is false and `behind` counts
      -- from this moment. `.info` must never do this
      -- (`ls` polls every daemon; a listing that marks everything read destroys
      -- the status column) and `.history` stays an export, not an observation.
      ({ s with
          lookSeq := s.outSeq, asking := false, notice := none, finished := none,
          unseenLines := false },
        outputMsgs c.id (Render.screenText s.vt) ++ [.send c.id .done])
  | .wait =>
    match s.ended with
    | some ended => (s, ended.1.told.map (Effect.send c.id))
    | none => (s.setClient { c with waiting := true }, [])
  | .upgrade exe =>
    -- a watcher may not replace the daemon, nor may a client that streams the session; the
    -- runtime carries one upgrade out at a time and refuses the others it is asked for meanwhile
    if c.mode == .readOnly then (s, [.send c.id (.err "read-only".toUTF8.toList)])
    else
      if c.attached then (s, [.send c.id (.err "attached".toUTF8.toList)])
      else
        match s.ended with
        -- an ended session has no image to replace: the upgrade is told the ending
        | some ended => (s, ended.1.told.map (Effect.send c.id))
        | none => (s, [.upgrade c.id exe])
  -- daemon-to-client vocabulary arriving at the daemon is no request and is dropped;
  -- a tag this version does not know is a request it cannot serve, and is refused
  | .output _ | .exited _ | .ended _ | .saved _ | .infoReply _ | .done | .err _ | .dropped _ |
    .missed _ _ | .sized _ _ | .saving _ _ | .detached | .offer _ => (s, [])
  | .unknown _ _ => (s, [.send c.id (.err "unknown message".toUTF8.toList)])

/-- How a session ends, whatever ended it: the scanner's pending bytes reach the attached clients,
every client attached or waiting hears how it ended (`Ending.told`), every connection closes, the
name's end record says how it ended, the session's last screen is saved and kept, or discarded,
as `keep` says, and the daemon exits. -/
private def conclude (s : State) (ending : Ending) (keep : Bool) : State × List (Effect Plan) :=
  let flushed := Terminal.Mediation.finish s.scanner
  -- a client outside the string the scanner passes is owed nothing of it (`Output.outside`)
  let flush := broadcast s flushed.1 (Terminal.Mediation.finish (Output.outside s.scanner)).1
  let notify :=
    s.clients.filter (fun c => c.attached || c.waiting) |>.flatMap
      (fun c => ending.told.map (Effect.send c.id))
  let closes := s.clients.map (fun c => Effect.close c.id)
  ({ s with
      ended := some (ending, keep), scan := flushed.2,
      clients := s.clients.map fun c => { c with joined := false } },
    flush ++ notify ++ closes ++
      [.record ending.record, if keep then .checkpoint else .dropCheckpoint, .exit])

/-- What an event that would end a session that already ended asks: the scanner's pending bytes
reach the attached clients, as at the first ending, and nothing else happens; the state it leaves
is the first ending's (`conclude` of `s.ended`), so that the first ending stands, told and
recorded once (`ended_answers`). -/
private def flushOnly (s : State) : List (Effect Plan) :=
  broadcast s (Terminal.Mediation.finish s.scanner).1
    (Terminal.Mediation.finish (Output.outside s.scanner)).1

/-! ## The step function -/

/-- The daemon's transition: one event in, the next state and the effects to run. -/
def step (s : State) (ev : Event) : State × List (Effect Plan) :=
  match ev with
  | .connected id =>
    -- an identifier names one connection while it is open, as the daemon's descriptors do, so a
    -- second `.connected` under an open one changes nothing
    if s.clients.any (·.id == id) then (s, [])
    else ({ s with clients := s.clients ++ [{ id }] }, [])
  | .msg id m =>
    -- one message the connection's framer read from its bytes: its request, answered as the
    -- connection's record stands; a message from a dropped client changes nothing
    match s.client? id with
    | none => (s, [])
    | some c => onMsg s c m
  | .malformed id =>
    -- bytes the connection's framer cannot read close the connection
    match s.client? id with
    | none => (s, [])
    | some _ =>
      let r := closeClient s id
      -- an ended session saves nothing more and has no program to tell of focus
      (r.1, .close id :: if s.ended.isSome then [] else r.2)
  | .closed id =>
    let r := closeClient s id
    (r.1, if s.ended.isSome then [] else r.2)
  | .ptyOut chunk =>
    -- output while a client is attached is a look: it is seen as it arrives, and a bell, a
    -- notification, a command's ending or lines in it leave nothing to tell
    let r := Terminal.Mediation.feed s.vt s.scan chunk
    -- a client that attached while the scanner passed a string is shown what a client outside it
    -- is shown, and from the string's end what every client is (`Output.joinedAfter`): the
    -- scanner outside it is the scanner's own once the string ends, and differs from it before
    let gated := s.clients.any (·.joined)
    let outside := if gated then Terminal.Mediation.feed s.vt (Output.outside s.scan) chunk else r
    ({ s with
        vt := r.vt, scan := r.scan, dirty := true, outSeq := s.outSeq + 1,
        clients :=
          if gated then
            s.clients.map fun c => { c with joined := c.joined && outside.scan != r.scan }
          else s.clients,
        lookSeq := if s.clients.any (·.attached) then s.outSeq + 1 else s.lookSeq,
        asking := !s.clients.any (·.attached) && (s.asking || r.asks),
        notice := if s.clients.any (·.attached) then none else r.notice.or s.notice,
        running := (r.marks.foldl hearMark (s.running, s.finished)).1,
        finished :=
          if s.clients.any (·.attached) then none
          else (r.marks.foldl hearMark (s.running, s.finished)).2,
        progress := r.progress.getD s.progress,
        unseenLines := !s.clients.any (·.attached) && (s.unseenLines || r.lines) },
      -- the answers to the terminal's queries go to no program once the session ended
      (if r.replies.isEmpty || s.ended.isSome then [] else [.writePty r.replies]) ++
        broadcast s r.visible outside.visible)
  | .childExited outcome =>
    -- the session ends with its program, whatever the program left running: a program that exited
    -- by itself leaves a result until someone sees it: told to an attached client, it is discarded
    -- as a kill discards it; with nobody attached its last screen is saved, until a typist's
    -- attach shows it; a program a signal linger did not send ended, or whose end it did not see,
    -- leaves its session saved to resume, seen or not; either way the terminal it left is the
    -- name's final screen, which the daemon saves once it has told how the session ended and
    -- answers with until then; once the session ended, the first ending stands (`flushOnly`)
    let ended := s.ended.getD (.program outcome, !seenBy s.clients || outcome.interrupts)
    let r := conclude s ended.1 ended.2
    (r.1, if s.ended.isSome then flushOnly s else .finalScreen :: r.2)
  | .stopped outcome =>
    -- a program that ended after a kill asked it to ends the session the same way, and it is
    -- discarded, leaving no final screen
    let ended := s.ended.getD (.program outcome, false)
    let r := conclude s ended.1 ended.2
    (r.1, if s.ended.isSome then flushOnly s else r.2)
  | .signal signal =>
    -- the environment stopping linger, not the program ending: the program is hung up, and the
    -- session ends the same way at once, saving the screen the signal found, to resume, while the
    -- program ends in its own time
    let ended := s.ended.getD (.saved signal, true)
    let r := conclude s ended.1 ended.2
    (r.1, if s.ended.isSome then flushOnly s else .hangUp :: r.2)
  | .tick now =>
    -- the activity fields are refreshed in both branches by one helper: a `let` before the
    -- `if` would hide the `if` from the proofs that `split` on this handler; an ended session
    -- saves nothing more, which would bring back what its ending or a kill discarded
    if s.dirty && now ≥ s.lastCkptMs + ckptIntervalMs then
      ({ s.ticked now with
          dirty := false, lastCkptMs := now },
        if s.ended.isSome then [] else [.checkpoint])
    else (s.ticked now, [])
  | .observed observation => ({ s with observed := some observation }, [])
  | .checkpointFailed =>
    -- Keep the attempt time: retry at the next cadence, without needing more
    -- output and without spinning while storage remains unavailable; the record tells it, and
    -- each attached client is told where it changes what they hold (`saves_shown`)
    ({ s with
        dirty := true, told := s.told.hear .checkpointFailed },
      showSaves s (s.told.hear .checkpointFailed))
  | .notified datagram =>
    ({ s with
        ready := s.ready || Notify.ready [datagram],
        status := (Notify.status [datagram]).or s.status },
      [])
  | .dropped id bytes =>
    -- the connection's record counts what the daemon dropped of its input, which its `info`
    -- answers tell; a drop of a connection the session holds no record of changes nothing
    (s.countDrop id bytes, [])
  | .checkpointSaved wallS =>
    -- the save asked at `wallS` landed: the session's checkpoint holds its state as of then
    ({ s with told := s.told.hear (.checkpointSaved wallS) },
      showSaves s (s.told.hear (.checkpointSaved wallS)))
  | .checkpointLate =>
    -- the save that runs passed its deadline: the record tells it late until it ends
    ({ s with told := s.told.hear .checkpointLate }, showSaves s (s.told.hear .checkpointLate))

/-- `step` with the terminal taken out of the state before the program's output is fed to it, so
that a terminal only the caller holds is updated in place: `step` reads the state after it fed the
terminal, which copies the history's rows, `sbCap` of them, for every piece of output. -/
def stepInPlace (s : State) (ev : Event) : State × List (Effect Plan) :=
  match ev with
  | .ptyOut chunk =>
    if s.clients.any (·.joined) then step s (.ptyOut chunk)
    else
      let vt := s.vt
      let s := { s with vt := Terminal.Vt.Vt.init 1 1 }
      let r := Terminal.Mediation.feed vt s.scan chunk
      ({ s with
          vt := r.vt, scan := r.scan, dirty := true, outSeq := s.outSeq + 1,
          lookSeq := if s.clients.any (·.attached) then s.outSeq + 1 else s.lookSeq,
          asking := !s.clients.any (·.attached) && (s.asking || r.asks),
          notice := if s.clients.any (·.attached) then none else r.notice.or s.notice,
          running := (r.marks.foldl hearMark (s.running, s.finished)).1,
          finished :=
            if s.clients.any (·.attached) then none
            else (r.marks.foldl hearMark (s.running, s.finished)).2,
          progress := r.progress.getD s.progress,
          unseenLines := !s.clients.any (·.attached) && (s.unseenLines || r.lines) },
        (if r.replies.isEmpty || s.ended.isSome then [] else [.writePty r.replies]) ++
          broadcast s r.visible r.visible)
  | ev => step s ev

/-- `step` and `stepInPlace` are the same function, so compiled code runs the latter. Global, so
callers in other modules run it too; a `@[csimp]` theorem must then be public. -/
@[csimp]
theorem step_eq_stepInPlace : @step = @stepInPlace := by
  funext s ev
  cases ev with
  | ptyOut chunk =>
    simp only [stepInPlace]
    split
    · rfl
    · rename_i none
      simp only [step, none]
      rfl
  | _ => rfl

/-- Removing a client can only take focus away. -/
private theorem focused_dropClient (s : State) (id : Nat) (h : (s.dropClient id).focused = true) :
    s.focused = true := by
  simp only [State.focused, State.dropClient, List.any_eq_true, List.mem_filter] at h ⊢
  obtain ⟨c, ⟨hc, _⟩, hf⟩ := h
  exact ⟨c, hc, hf⟩

/-- Disconnect feedback can request persistence, tell the program it lost focus and give the pty
the size of the record that owns it once the owner left, with the restarts that size owes the
clients that follow it, but cannot create more transport work. Used by the driver's termination
argument. -/
theorem closed_effects (s : State) (id : Nat) :
    ∀ eff ∈ (step s (.closed id)).2,
      eff = .checkpoint ∨
        eff = .writePty (focusReport false) ∨
        (∃ cols rows, eff = .resizePty cols rows) ∨ ∃ to since, eff = .restart to since := by
  have hfocus :
    ∀ eff ∈ focusEffects ((s.client? id).any (·.mode == .writable)) s.focused (s.dropClient id),
      eff = .writePty (focusReport false) := by
    intro eff h
    unfold focusEffects at h
    split at h
    · rename_i hc
      simp only [List.mem_singleton] at h
      subst h
      cases hd : (s.dropClient id).focused
      · rfl
      · simp [focused_dropClient s id hd, hd] at hc
    · simp at h
  have hinherit :
    ∀ t : State,
      ∀ eff ∈ (inherit s t id).2,
        (∃ cols rows, eff = .resizePty cols rows) ∨ ∃ to since, eff = .restart to since := by
    intro t eff h
    unfold inherit at h
    split at h
    · split at h
      · unfold resize at h
        dsimp only at h
        split at h
        · simp at h
        · rcases List.mem_cons.mp h with h | h
          · exact .inl ⟨_, _, h⟩
          · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
            exact .inr ⟨_, _, rfl⟩
      · simp at h
    · simp at h
  intro eff h
  simp only [step, closeClient] at h
  split at h
  · simp at h
  · rcases List.mem_append.mp h with h | h
    · simp only [dropConnection] at h
      split at h
      · rcases List.mem_append.mp h with h | h
        · exact .inr (.inl (hfocus eff h))
        · simp only [List.mem_singleton] at h
          exact .inl h
      · exact .inr (.inl (hfocus eff h))
    · exact .inr (.inr (hinherit _ eff h))

/-- A failed checkpoint marks the state dirty without immediately retrying, and asks for nothing
but what it tells the attached clients. -/
theorem checkpointFailed_effects (s : State) :
    (step s .checkpointFailed).2 = showSaves s (s.saves.hear .checkpointFailed) := by rfl

/-- A drop of a connection's input is counted and asks for nothing. Used by the driver's
termination argument. -/
theorem dropped_effects (s : State) (id bytes : Nat) : (step s (.dropped id bytes)).2 = [] := by rfl

/-- Fold the supplied event trace through `step`, preserving effect order.
For the runtime this trace consists of the events actually consumed, including
effect feedback: `pump` stops before consuming any event after exit. `run` does
not model that queue or choose its stopping prefix. The state projection is
recursive, so preservation lifts directly from `step`. -/
def run (s : State) : List Event → State × List (Effect Plan)
  | [] => (s, [])
  | ev :: evs =>
    let r := step s ev
    let rest := run r.1 evs
    (rest.1, r.2 ++ rest.2)

end Linger.Session
