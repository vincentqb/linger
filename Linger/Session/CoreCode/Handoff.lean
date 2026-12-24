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
(`Vt.quiet`), and the mediator's scanner goes as ground (`wScan`), so it hands it over only while
the scanner is outside any sequence too; every other field is written here, and the round trip is
exact (`decode_encode`). A handoff begins with its format (`Handoff.header`): a binary decodes the
formats it lists (`Handoff.formats`) and refuses any other (`decode_unknown`). A daemon writes one
only through `save`, which refuses a session the handoff would lose part of: an ended one, one whose
parser or scanner is partway through a sequence, or one that owes its program input. A state holds
no part of a frame: each connection's framer holds it in front of the session, and the daemon starts
no upgrade while one holds any, so the handoff writes each connection's decoder empty. The new image
resumes only from a session a daemon hands over (`load`): one within the bounds every state keeps,
unended, and holding its connections as a boot's trace holds them, none partway through a frame. A
daemon hands its session only to a binary whose probe lists the format it writes and which, asked
about the handoff written for it, answers that it takes it, its own `load` resuming a session from
it (`Upgrade.takes`, `Upgrade.proceeds`). -/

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
that a daemon of an earlier build reads what this one writes. Whether the connection attached
while the scanner passed a string (`Peer.joined`) is not written: a daemon hands a session over
only with its scanner outside any sequence, where it marks no connection (`reach_gated`). -/
def wClient (c : Peer) : List UInt8 :=
  wNat c.id ++ wU32 c.cols ++ wU32 c.rows ++ wBool c.attached ++ wMode c.mode ++ wNat c.seq ++
    wBool c.waiting ++
    wBool false ++
    wDecoder {} ++
    wNat c.dropped

/-- Inverse of `wClient` in a handoff of format `v`: the byte before the decoder is read as a flag
and dropped, whatever it says, as a daemon of an earlier build wrote it, a decoder that holds part
of a frame or failed is refused, as no daemon hands one over, and a record of a format before 5
holds no count of dropped input: nothing then counted, so the connection starts with none. No
record is marked as attached during a string (`Peer.joined`) or holds part of a paste
(`Peer.held`), as no daemon hands one over. -/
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

/-- The mediator's scanner, as kind 0, ground, the one state a daemon hands over (`save`). Older
lingers wrote kinds 1 to 12, in formats 1 to 8, for a scanner within a sequence, which `rScan`
reads. -/
def wScan (_ : Mediation.Scan) : List UInt8 := [0]

/-- Inverse of `wScan`, which also reads the kinds older lingers wrote for a scanner within a
sequence, each as the state of this scanner that holds what that one held: an ESC (1), a control
sequence (2), an OSC (4), a DCS's head (6, 7) and a request (8), held as they were; and a sequence
or a string an older linger released to clients as it came, a control sequence (3), an OSC (5), an
escape sequence's intermediate bytes (10) and a DCS, SOS, PM or APC string (9, 11), as one this
scanner withholds the rest of, owing clients the CAN that ends it (`Mediation.Scan.cancels`). A
string of format 6 (9) told no SOS apart and owed no bell. -/
def rScan : R Mediation.Scan := fun l =>
  match l with
  | 0 :: rest => some (.ground, rest)
  | 1 :: rest => some (.esc, rest)
  | 2 :: rest => (rBytes rest).map fun (rev, rest) => (.csi rev, rest)
  | 3 :: rest => some (.csiDrop true, rest)
  | 4 :: rest => do
    let (rev, rest) ← rBytes rest
    let (escSeen, rest) ← rBool rest
    some (.osc rev escSeen, rest)
  | 5 :: rest => (rBool rest).map fun (escSeen, rest) => (.oscDrop escSeen true, rest)
  | 6 :: rest => some (.dcsHead [0x50, Mediation.ESC], rest)
  | 7 :: kind :: rest => some (.dcsHead [kind, 0x50, Mediation.ESC], rest)
  | 8 :: kind :: rest => do
    let (payloadRev, rest) ← rBytes rest
    let (escSeen, rest) ← rBool rest
    some (.dcs kind payloadRev escSeen, rest)
  | 9 :: rest => (rBool rest).map fun (escSeen, rest) => (.strDrop false escSeen true false, rest)
  | 10 :: rest => some (.escDrop true, rest)
  | 11 :: rest => do
    let (sos, rest) ← rBool rest
    let (escSeen, rest) ← rBool rest
    let (rang, rest) ← rBool rest
    some (.strDrop sos escSeen true rang, rest)
  | 12 :: rest => (rScan rest).map fun (inner, rest) => (.c1 inner, rest)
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

/-- What a session tells of the saves of its checkpoint: whether its last save failed, whether
the one that runs is late, and when the last that landed was asked. -/
def wSaves (v : Saves) : List UInt8 := wBool v.failed ++ wBool v.late ++ wOpt wNat v.landed

/-- Inverse of `wSaves`. -/
def rSaves : R Saves := fun l => do
  let (failed, l) ← rBool l
  let (late, l) ← rBool l
  let (landed, l) ← rOpt rNat l
  some ({ failed, late, landed }, l)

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
    wOpt wProgress s.progress ++
    wSaves s.told

/-- Inverse of `wState` for a state whose terminal's parser is quiet, in a handoff of format
`v`. A handoff of a format before 4 holds whether output was recent, which no status reads now,
after `tickOutSeq`, and neither lines in the history nor a declared progress: nothing then
recorded either, so the session starts with none. One of a format before 15 holds nothing of the
session's saves, which its daemon told nobody: the session tells none until one ends. -/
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
  let (told, l) ← if v < 15 then some ({}, l) else rSaves l
  some
    ({ vt, scan, clients, fields, metaKv, ended, dirty, lastCkptMs, attachSeq, outSeq, lookSeq,
        asking, notice, running, finished, tickOutSeq, lastOutMs, observed, ready, status,
        unseenLines, progress, told },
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
    wNat w.asker ++
    wOpt wNat w.programFd

/-- Inverse of `wWorld`, in a handoff of format `v`. A handoff of a format before 8 holds no
program's pidfd: its program is its daemon's child. -/
def rWorld (v : Nat) : R World := fun l => do
  let (listenFd, l) ← rNat l
  let (ptyFd, l) ← rNat l
  let (childPid, l) ← rNat l
  let (signals, l) ← rPair rNat rNat l
  let (locks, l) ← rList rNat l
  let (conns, l) ← rList rConn l
  let (ptyIn, l) ← rBytes l
  let (login, l) ← rBool l
  let (asker, l) ← rNat l
  let (programFd, l) ←
    if v < 8 then
      some (none, l)
    else
      rOpt rNat l
  some ({ listenFd, ptyFd, childPid, programFd, signals, locks, conns, ptyIn, login, asker }, l)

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
  let (w, l) ← rWorld v l
  if l.isEmpty then
    some (s, w)
  else
    none

/-- Whether the scanner holds no more of a pending sequence than its cap, as every state keeps it
(`Mediation.Scan.Bounded`, `scanFits_iff`). -/
def scanFits : Mediation.Scan → Bool
  | .lead rev => decide (rev.length ≤ 3)
  | .csi rev => decide (rev.length ≤ Mediation.csiCap)
  | .osc rev _ => decide (rev.length ≤ Mediation.oscCap)
  | .oscHeld _ rev count _ => decide (count = rev.length ∧ rev.length ≤ Mediation.holdCap)
  | .dcsHead rev => decide (rev.length ≤ Mediation.csiCap)
  | .dcs kind payloadRev escSeen =>
    decide
      (([Mediation.ESC, 0x50, kind, 0x71] ++ payloadRev.reverse ++
            (if escSeen then [Mediation.ESC] else [])).length ≤
        Mediation.dcsCap)
  | .c1 inner => scanFits inner
  | _ => true

/-- Whether a session keeps the bounds every state a daemon runs keeps (`bounded_iff`): at most
`maxClients` connections and `maxFields` fields, and the scanner within its caps. -/
def bounded (s : State) : Bool :=
  decide (s.clients.length ≤ maxClients) && decide (s.fields.length ≤ maxFields) && scanFits s.scan

/-- Whether a session holds its connections as every state a boot's trace holds them
(`held_iff`): one record under each identifier, each attached one ranked below the next attach. -/
def held (s : State) : Bool :=
  decide (s.clients.map (·.id)).Nodup &&
    s.clients.all fun c => !c.attached || decide (c.seq < s.attachSeq)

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
both ends of the signal pipe, the locks, every connection and the program's pidfd, if any, each
one the handoff names (`upgrade_continues`). -/
def kept (w : World) : List Nat :=
  [w.listenFd, w.ptyFd, w.signals.1, w.signals.2] ++ w.locks ++ w.conns.map (·.fd) ++
    w.programFd.toList

/-- The handoff a daemon writes of its session `s`, with what it kept for it (`w`), when the handoff
loses nothing: the session unended, its terminal's parser quiet, since the terminal's codec forgets
a partial sequence (`Vt.quiet`), its scanner outside any sequence, since the handoff writes it as
ground (`wScan`), no connection's record holding part of a paste, since the handoff writes none
(`wClient`), and no input owed to its program; none when one of them fails, and the daemon keeps
its image. A state holds no part of a frame: a connection's framer holds it, and the daemon
starts no upgrade while one holds any. The new image loads it as the very state saved
(`saveAt_load`), so it goes on as the old one would (`upgrade_continues`). -/
def save (s : State) (w : World) : Option (List UInt8) :=
  if
      s.vt.quiet && s.scan == .ground && s.ended.isNone && s.clients.all (·.held.isEmpty) &&
        w.ptyIn.isEmpty then
    some (encode s w)
  else none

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

end Linger.Session.Upgrade
