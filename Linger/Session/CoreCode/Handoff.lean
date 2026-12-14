module

public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Checkpoint
-- A friend import: the handoff carries every field of the sealed `State`, so it reads them all and
-- builds the state its new image resumes from out of what it decoded. It assigns no `Vt` field:
-- the terminal goes through the checkpoint codec, whose decoder validates it.
import all Linger.Session.CoreCode

public section

/-! # Linger.Session.Handoff — the session a daemon hands the image that replaces it

A daemon that upgrades replaces its own image with a newer linger's, by `execve`, which keeps its
process, its program and its descriptors (the world claim `Os.Exec.Keeps`). The new image resumes
from the handoff: the session's whole state and the descriptors and bytes the daemon kept for it
(`World`), so the session goes on where the old image left it, carried rather than rebuilt. The
terminal goes through the checkpoint codec, which keeps every field the emulator keeps but its
partial parser state, so a daemon hands its session over only while its parser is quiet
(`Vt.quiet`); every other field is written here, and the round trip is exact (`decode_encode`). A
handoff begins with its format (`Handoff.header`): a binary decodes the formats it lists
(`Handoff.formats`) and refuses any other (`decode_unknown`). A daemon writes one only through
`save`, which refuses a session the handoff would lose part of: an ended one, one whose parser is
partway through a sequence, or one that owes its program input. A state holds no part of a frame:
each connection's framer holds it in front of the session, and the daemon starts no upgrade while
one holds any, so the handoff writes each connection's decoder empty. The new image resumes only
from a session a daemon hands over (`load`): one within the bounds every state keeps, unended, and
holding its connections as a boot's trace holds them, none partway through a frame. A daemon hands
its session only to a binary whose probe lists the format it writes and which, asked about the
handoff written for it, answers that it takes it, its own `load` resuming a session from it
(`Upgrade.takes`, `Upgrade.proceeds`). -/

namespace Linger.Session.Handoff

open Terminal
open Linger.Session.Checkpoint

/-- One byte as itself. -/
def wByte (b : UInt8) : List UInt8 := [b]

/-- Inverse of `wByte`. -/
def rByte : R UInt8 := fun l =>
  match l with
  | [] => none
  | b :: rest => some (b, rest)

/-- Bytes as their count, then each. -/
def wBytes (bs : List UInt8) : List UInt8 := wList wByte bs

/-- Inverse of `wBytes`. -/
def rBytes : R (List UInt8) := fun l => rList rByte l

/-- A 32-bit number as a `Nat`. -/
def wU32 (n : UInt32) : List UInt8 := wNat n.toNat

/-- Inverse of `wU32`. -/
def rU32 : R UInt32 := fun l => do
  let (n, rest) ← rNat l
  some (UInt32.ofNat n, rest)

/-- How a program ended: its kind, then its code or signal. -/
def wOutcome : Outcome → List UInt8
  | .exited code => [0, code]
  | .signaled signal => [1, signal]
  | .unknown => [2]

/-- Inverse of `wOutcome`. -/
def rOutcome : R Outcome := fun l =>
  match l with
  | 0 :: code :: rest => some (.exited code, rest)
  | 1 :: signal :: rest => some (.signaled signal, rest)
  | 2 :: rest => some (.unknown, rest)
  | _ => none

/-- How a session ended: its kind, then the program's ending or the signal; 2 alone for a dismissed
tmux pane, which no daemon carries. -/
def wEnding : Ending → List UInt8
  | .program outcome => 0 :: wOutcome outcome
  | .saved signal => [1, signal]
  | .dismissed => [2]

/-- Inverse of `wEnding`. -/
def rEnding : R Ending := fun l =>
  match l with
  | 0 :: rest => (rOutcome rest).map fun (o, rest) => (.program o, rest)
  | 1 :: signal :: rest => some (.saved signal, rest)
  | 2 :: rest => some (.dismissed, rest)
  | _ => none

/-- A client's mode, as the wire writes it: 0 writable, 1 read-only. -/
def wMode : Mode → List UInt8
  | .writable => [0]
  | .readOnly => [1]

/-- Inverse of `wMode`. -/
def rMode : R Mode := fun l =>
  match l with
  | 0 :: rest => some (.writable, rest)
  | 1 :: rest => some (.readOnly, rest)
  | _ => none

/-- A decoder's incomplete frame and whether it errored. -/
def wDecoder (d : Wire.Decoder) : List UInt8 := wBytes d.buf ++ wBool d.errored

/-- Inverse of `wDecoder`. -/
def rDecoder : R Wire.Decoder := fun l => do
  let (buf, l) ← rBytes l
  let (errored, l) ← rBool l
  some ({ buf, errored }, l)

/-- A connection's record, field by field, with a byte that once said whether the connection's
last read had a request answered, written false, since a session answers every request, and the
empty decoder, since a state holds no part of a frame, which the connection's framer holds in front
of the session, before how many bytes of its input the daemon dropped: the format keeps both, so
that a daemon of an earlier build reads what this one writes. -/
def wClient (c : Peer) : List UInt8 :=
  wNat c.id ++ wU32 c.cols ++ wU32 c.rows ++ wBool c.attached ++ wMode c.mode ++ wNat c.seq ++
    wBool c.waiting ++
    wBool false ++
    wDecoder {} ++
    wNat c.dropped

/-- Inverse of `wClient` in a handoff of format `v`: the byte before the decoder is read as a flag
and dropped, whatever it says, as a daemon of an earlier build wrote it, a decoder that holds part
of a frame or failed is refused, as no daemon hands one over, and a record of a format before 5
holds no count of dropped input: nothing then counted, so the connection starts with none. -/
def rClient (v : Nat) : R Peer := fun l => do
  let (id, l) ← rNat l
  let (cols, l) ← rU32 l
  let (rows, l) ← rU32 l
  let (attached, l) ← rBool l
  let (mode, l) ← rMode l
  let (seq, l) ← rNat l
  let (waiting, l) ← rBool l
  let (_, l) ← rBool l
  let (decoder, l) ← rDecoder l
  let (dropped, l) ←
    if v < 5 then
      some (0, l)
    else
      rNat l
  if decoder.buf.isEmpty && !decoder.errored then
    some ({ id, cols, rows, attached, mode, seq, waiting, dropped }, l)
  else
    none

/-- The mediator's scanner: its kind, then what it holds. -/
def wScan : Mediation.Scan → List UInt8
  | .ground => [0]
  | .esc => [1]
  | .csi rev => 2 :: wBytes rev
  | .csiPass => [3]
  | .osc rev escSeen => 4 :: (wBytes rev ++ wBool escSeen)
  | .oscPass escSeen => 5 :: wBool escSeen
  | .dcsIntro => [6]
  | .dcsKind kind => [7, kind]
  | .dcs kind payloadRev escSeen => 8 :: kind :: (wBytes payloadRev ++ wBool escSeen)
  | .strPass escSeen => 9 :: wBool escSeen

/-- Inverse of `wScan`. -/
def rScan : R Mediation.Scan := fun l =>
  match l with
  | 0 :: rest => some (.ground, rest)
  | 1 :: rest => some (.esc, rest)
  | 2 :: rest => (rBytes rest).map fun (rev, rest) => (.csi rev, rest)
  | 3 :: rest => some (.csiPass, rest)
  | 4 :: rest => do
    let (rev, rest) ← rBytes rest
    let (escSeen, rest) ← rBool rest
    some (.osc rev escSeen, rest)
  | 5 :: rest => (rBool rest).map fun (escSeen, rest) => (.oscPass escSeen, rest)
  | 6 :: rest => some (.dcsIntro, rest)
  | 7 :: kind :: rest => some (.dcsKind kind, rest)
  | 8 :: kind :: rest => do
    let (payloadRev, rest) ← rBytes rest
    let (escSeen, rest) ← rBool rest
    some (.dcs kind payloadRev escSeen, rest)
  | 9 :: rest => (rBool rest).map fun (escSeen, rest) => (.strPass escSeen, rest)
  | _ => none

/-- A command line as the mediator read it. -/
def wCmdline (c : Mediation.Cmdline) : List UInt8 := wBytes c.bytes ++ wBool c.whole

/-- A declared progress state as its number in ConEmu's report, 1 to 4. -/
def wProgress : Mediation.Progress → List UInt8
  | .normal => [1]
  | .error => [2]
  | .indeterminate => [3]
  | .paused => [4]

/-- Inverse of `wProgress`. -/
def rProgress : R Mediation.Progress := fun l =>
  match l with
  | 1 :: rest => some (.normal, rest)
  | 2 :: rest => some (.error, rest)
  | 3 :: rest => some (.indeterminate, rest)
  | 4 :: rest => some (.paused, rest)
  | _ => none

/-- Inverse of `wCmdline`. -/
def rCmdline : R Mediation.Cmdline := fun l => do
  let (bytes, l) ← rBytes l
  let (whole, l) ← rBool l
  some ({ bytes, whole }, l)

/-- The ending of a shell's command. -/
def wFinished (f : Finished) : List UInt8 := wCmdline f.cmdline ++ wOpt wNat f.status

/-- Inverse of `wFinished`. -/
def rFinished : R Finished := fun l => do
  let (cmdline, l) ← rCmdline l
  let (status, l) ← rOpt rNat l
  some ({ cmdline, status }, l)

/-- A terminal's foreground, as the operating system reported it. -/
def wForeground (f : Foreground) : List UInt8 := wNat f.pid ++ wList wStr f.argv ++ wStr f.dir

/-- Inverse of `wForeground`. -/
def rForeground : R Foreground := fun l => do
  let (pid, l) ← rNat l
  let (argv, l) ← rList rStr l
  let (dir, l) ← rStr l
  some ({ pid, argv, dir }, l)

/-- What the daemon last read of the world. -/
def wObservation (o : Observation) : List UInt8 :=
  wNat o.nowMs ++ wNat o.wallS ++ wBool o.login ++ wOpt wForeground o.foreground ++
    wOpt wBool o.echo

/-- Inverse of `wObservation` in a handoff of format `v`: one of format 1 holds no echo. -/
def rObservation (v : Nat) : R Observation := fun l => do
  let (nowMs, l) ← rNat l
  let (wallS, l) ← rNat l
  let (login, l) ← rBool l
  let (foreground, l) ← rOpt rForeground l
  let (echo, l) ←
    if v < 2 then
      some (none, l)
    else
      rOpt rBool l
  some ({ nowMs, wallS, login, foreground, echo }, l)

/-- The record's fields or the metadata of a session, as a checkpoint writes its fields. -/
def wFields (kvs : List (String × String)) : List UInt8 := wList (wPair wStr wStr) kvs

/-- Inverse of `wFields`. -/
def rFields : R (List (String × String)) := fun l => rList (rPair rStr rStr) l

/-- The terminal, as the session's checkpoint with no directory and no fields, whose codec keeps
every field of the emulator but the partial parser state. -/
def wTerminal (vt : Vt.Vt) : List UInt8 :=
  wBytes (Checkpoint.saveBytes { vt, cwd := "", fields := [] }).data.toList

/-- Inverse of `wTerminal` for a terminal whose parser is quiet (`rTerminal_wTerminal`). -/
def rTerminal : R Vt.Vt := fun l => do
  let (blob, l) ← rBytes l
  let c ← Checkpoint.loadBytes ⟨blob.toArray⟩
  some (c.vt, l)

/-- The session's state, every field in the order the state declares them. -/
def wState (s : State) : List UInt8 :=
  wTerminal s.vt ++ wScan s.scan ++ wList wClient s.clients ++ wFields s.fields ++
    wFields s.metaKv ++
    wOpt wEnding s.ended ++
    wBool s.dirty ++
    wNat s.lastCkptMs ++
    wNat s.attachSeq ++
    wNat s.outSeq ++
    wNat s.lookSeq ++
    wBool s.asking ++
    wOpt wBytes s.notice ++
    wOpt wCmdline s.running ++
    wOpt wFinished s.finished ++
    wNat s.tickOutSeq ++
    wOpt wNat s.lastOutMs ++
    wOpt wObservation s.observed ++
    wBool s.ready ++
    wOpt wBytes s.status ++
    wBool s.unseenLines ++
    wOpt wProgress s.progress

/-- Inverse of `wState` for a state whose terminal's parser is quiet, in a handoff of format
`v`. A handoff of a format before 4 holds whether output was recent, which no status reads now,
after `tickOutSeq`, and neither lines in the history nor a declared progress: nothing then
recorded either, so the session starts with none. -/
def rState (v : Nat) : R State := fun l => do
  let (vt, l) ← rTerminal l
  let (scan, l) ← rScan l
  let (clients, l) ← rList (rClient v) l
  let (fields, l) ← rFields l
  let (metaKv, l) ← rFields l
  let (ended, l) ← rOpt rEnding l
  let (dirty, l) ← rBool l
  let (lastCkptMs, l) ← rNat l
  let (attachSeq, l) ← rNat l
  let (outSeq, l) ← rNat l
  let (lookSeq, l) ← rNat l
  let (asking, l) ← rBool l
  let (notice, l) ← rOpt rBytes l
  let (running, l) ← rOpt rCmdline l
  let (finished, l) ← rOpt rFinished l
  let (tickOutSeq, l) ← rNat l
  let l ← if v < 4 then (rBool l).map (·.2) else some l
  let (lastOutMs, l) ← rOpt rNat l
  let (observed, l) ← rOpt (rObservation v) l
  -- a handoff of format 1 or 2 holds no notification
  let (ready, l) ← if v < 3 then some (false, l) else rBool l
  let (status, l) ← if v < 3 then some (none, l) else rOpt rBytes l
  let (unseenLines, l) ← if v < 4 then some (false, l) else rBool l
  let (progress, l) ← if v < 4 then some (none, l) else rOpt rProgress l
  some
    ({ vt, scan, clients, fields, metaKv, ended, dirty, lastCkptMs, attachSeq, outSeq, lookSeq,
        asking, notice, running, finished, tickOutSeq, lastOutMs, observed, ready, status,
        unseenLines, progress },
      l)

/-- One connection a daemon hands over. -/
def wConn (c : Conn) : List UInt8 := wNat c.fd ++ wBytes c.owed ++ wOpt wNat c.closeBy

/-- Inverse of `wConn`. -/
def rConn : R Conn := fun l => do
  let (fd, l) ← rNat l
  let (owed, l) ← rBytes l
  let (closeBy, l) ← rOpt rNat l
  some ({ fd, owed, closeBy }, l)

/-- What the daemon hands over beside the state, field by field. -/
def wWorld (w : World) : List UInt8 :=
  wNat w.listenFd ++ wNat w.ptyFd ++ wNat w.childPid ++ wPair wNat wNat w.signals ++
    wList wNat w.locks ++
    wList wConn w.conns ++
    wBytes w.ptyIn ++
    wBool w.login ++
    wNat w.asker

/-- Inverse of `wWorld`. -/
def rWorld : R World := fun l => do
  let (listenFd, l) ← rNat l
  let (ptyFd, l) ← rNat l
  let (childPid, l) ← rNat l
  let (signals, l) ← rPair rNat rNat l
  let (locks, l) ← rList rNat l
  let (conns, l) ← rList rConn l
  let (ptyIn, l) ← rBytes l
  let (login, l) ← rBool l
  let (asker, l) ← rNat l
  some ({ listenFd, ptyFd, childPid, signals, locks, conns, ptyIn, login, asker }, l)

/-- The handoff of a session: the header of the format this version writes, the state, then what
the daemon kept for it. -/
def encode (s : State) (w : World) : List UInt8 := header version ++ wState s ++ wWorld w

/-- The format a handoff names, when it begins with `magic` and names one this version reads,
and what follows its header. -/
def stripHeader (l : List UInt8) : Option (Nat × List UInt8) :=
  match l with
  | a :: b :: c :: d :: v :: rest =>
    if [a, b, c, d] = magic ∧ formats.contains v.toNat then some (v.toNat, rest) else none
  | _ => none

/-- The session and what the daemon kept for it, from a handoff of a format this version reads:
`none` for one of another format, one cut short, or one with bytes after its end. -/
def decode (l : List UInt8) : Option (State × World) := do
  let (v, l) ← stripHeader l
  let (s, l) ← rState v l
  let (w, l) ← rWorld l
  if l.isEmpty then
    some (s, w)
  else
    none

/-- Whether the scanner holds no more of a pending sequence than its cap, as every state keeps it
(`Mediation.Scan.Bounded`, `scanFits_iff`). -/
def scanFits : Mediation.Scan → Bool
  | .csi rev => decide (rev.length ≤ Mediation.csiCap)
  | .osc rev _ => decide (rev.length ≤ Mediation.oscCap)
  | .dcs kind payloadRev escSeen =>
    decide
      (([Mediation.ESC, 0x50, kind, 0x71] ++ payloadRev.reverse ++
            (if escSeen then [Mediation.ESC] else [])).length ≤
        Mediation.dcsCap)
  | _ => true

/-- Whether a session keeps the bounds every state a daemon runs keeps (`bounded_iff`): at most
`maxClients` connections and `maxFields` fields, and the scanner within its caps. -/
def bounded (s : State) : Bool :=
  decide (s.clients.length ≤ maxClients) && decide (s.fields.length ≤ maxFields) && scanFits s.scan

/-- Whether a session holds its connections as every state a boot's trace holds them
(`held_iff`): one record under each identifier, each attached one ranked below the next attach,
and each other one writable. -/
def held (s : State) : Bool :=
  decide (s.clients.map (·.id)).Nodup &&
    s.clients.all fun c => if c.attached then decide (c.seq < s.attachSeq) else c.mode == .writable

/-- Whether a decoded session is one a daemon hands over: within the bounds every state keeps,
unended, and holding its connections as a boot's trace holds them. Its terminal's parser is quiet
already: the terminal's codec forgets a partial sequence (`rTerminal`); and no connection's record
holds part of a frame, which `rClient` refuses. -/
def valid (s : State) : Bool := bounded s && s.ended.isNone && held s

/-- The session and what the daemon kept for it, from a handoff that decodes (`decode`) to a
session a daemon hands over (`valid`), `none` for any other: a new image resumes only from a
state some boot's trace holds (`load_valid`), and every handoff a daemon writes loads
(`load_encode`). -/
def load (l : List UInt8) : Option (State × World) := (decode l).filter fun r => valid r.1

/-- The descriptors an upgrade's exec keeps open for the new image: the listening socket, the pty,
both ends of the signal pipe, the locks and every connection, each one the handoff names
(`upgrade_continues`). -/
def kept (w : World) : List Nat :=
  [w.listenFd, w.ptyFd, w.signals.1, w.signals.2] ++ w.locks ++ w.conns.map (·.fd)

/-- The handoff a daemon writes of its session `s`, with what it kept for it (`w`), when the
handoff loses nothing: the session unended, its terminal's parser quiet, since the terminal's
codec forgets a partial sequence (`Vt.quiet`), and no input owed to its program; none when one of
them fails, and the daemon keeps its image. A state holds no part of a frame: a connection's
framer holds it, and the daemon starts no upgrade while one holds any. The new image loads it as
the very state saved (`saveAt_load`), so it goes on as the old one would (`upgrade_continues`). -/
def save (s : State) (w : World) : Option (List UInt8) :=
  if s.vt.quiet && s.ended.isNone && w.ptyIn.isEmpty then some (encode s w) else none

end Linger.Session.Handoff

namespace Linger.Session.Upgrade

/-- Whether this binary takes the handoff `bytes` over: whether its load resumes a session from
them (`Handoff.load`), as it answers a daemon that asks it before the exec (`takesLine`). -/
def takes (bytes : List UInt8) : Bool := (Handoff.load bytes).isSome

/-- Whether a daemon hands its session to a binary whose probes answered `reported`, the formats
it reads, and `taken`, whether it takes the handoff written for it, each `none` when it gave no
such answer: exactly when it reads the format this version writes and answered that it takes the
handoff (`proceeds_iff`). -/
def proceeds (reported : Option (List Nat)) (taken : Option Bool) : Bool :=
  reported.any (·.contains Handoff.version) && taken == some true

/-- What a binary's probe prints: the formats it reads, in order, separated by spaces. -/
def formatsText : String := " ".intercalate (Handoff.formats.map toString)

/-- The formats a probe printed: its words, each a number, or `none` for an answer with no word
or another word. -/
def readFormats (text : String) : Option (List Nat) :=
  let words := (text.split Char.isWhitespace).toStringList.filter (!·.isEmpty)
  if words.isEmpty then none else words.mapM String.toNat?

/-- What a binary asked whether it takes a handoff prints for its answer `took`: the line `yes`
or the line `no`. -/
def takesLine (took : Bool) : String := if took then "yes\n" else "no\n"

/-- The answer a binary asked whether it takes a handoff printed: `some true` for exactly the line
`yes`, `some false` for exactly the line `no`, and `none` for any other text
(`readTakes_takesLine`). -/
def readTakes (text : String) : Option Bool :=
  if text = takesLine true then some true else if text = takesLine false then some false else none

/-- The most bytes a probe's answer holds. Every answer a build has given fits: the longest, the
formats `1 2 3 4 5 6` and a newline, takes twelve bytes, and a list of formats fits until it names a
thousand of three digits. A daemon refuses a binary whose probe prints more, and kills it and its
process group as soon as its output passes the cap. -/
def answerCap : Nat := 4096

/-- How many bytes a daemon reads next of a probe's answer, having gathered `held`: what the cap
leaves room for and a byte more, which an answer that passes the cap fills, so that a read asks
for at least a byte and the daemon holds at most a byte past the cap (`room_add`). -/
def room (held : ByteArray) : Nat := answerCap + 1 - held.size

/-- What a daemon holds of a probe's answer once it has read `chunk` after `held`: the two joined,
while they fit the cap, or `none` once they pass it, when the daemon refuses the binary
(`gather_eq_some`), so that it holds no more of an answer than the cap (`gather_size`). -/
def gather (held chunk : ByteArray) : Option ByteArray :=
  if held.size + chunk.size ≤ answerCap then some (held ++ chunk) else none

end Linger.Session.Upgrade
