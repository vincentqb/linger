module

public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Checkpoint
-- A friend import: the handoff carries every field of the sealed `State`, so it reads them all and
-- builds the state its new image resumes from out of what it decoded. It assigns no `Vt` field:
-- the terminal goes through the checkpoint codec, whose decoder validates it.
import all Linger.Session.CoreCode

public section

/-! # Linger.Session.Handoff — a session packed for the process that serves it next

A session's worker packs the session for its holder, which starts the next worker from it, and for
the newer linger's image that replaces the worker's own at an upgrade, by `execve`, which keeps its
process and its descriptors (the world claim `Os.Exec.Keeps`). The next one resumes from the
handoff: the session's whole state and the descriptors and connections the worker kept for it
(`World`), so the session goes on where the last left it, carried rather than rebuilt. The terminal
goes through the checkpoint codec, which keeps every field the emulator keeps but its partial parser
state, and that state, what it holds of a sequence or a character begun and not ended (`Vt.begun`),
goes after it (`wTerminal`); every other field is written here, the mediator's scanner within a
sequence and the part of a paste a connection sent too, and the round trip is exact
(`decode_encode`), so a session goes over between any two events. A handoff begins with its format
(`Handoff.header`): a binary decodes the formats it lists (`Handoff.formats`) and refuses any other
(`decode_unknown`). A daemon packs only through `save`, which refuses an ended session, whose
effects its holder's notes hold; and the handoff lies in no file, but in the holder's memory, a
paste's text with it. A state holds no part of a frame: each connection's framer holds it in front
of the session, and a worker starts no upgrade while one holds any, so the handoff writes each
connection's decoder empty. The next one resumes only from a session a daemon hands over (`load`):
one within the bounds every state keeps, unended, and holding its connections as a boot's trace
holds them, none partway through a frame. A worker hands its session only to a binary whose probe
lists the format it packs in (`Upgrade.proceeds`); the daemon of an older linger, which wrote its
handoff to a file, also asked the binary whether it takes that one, its own `load` resuming a
session from it (`Upgrade.takes`). -/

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

/-- Inverse of `wBytes`. It takes the bytes in a loop, so that no number of them, as those a
connection that reads nothing is owed, needs a stack as deep as they are many. -/
def rBytes : R (List UInt8) := fun l => do
  let (n, rest) ← rNat l
  if n ≤ rest.length then
    some (rest.take n, rest.drop n)
  else
    none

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

/-- A connection's record, field by field, with a byte that once said whether the connection's last
read had a request answered, written false, since a session answers every request, and the empty
decoder, since a state holds no part of a frame, which the connection's framer holds in front of the
session, before how many bytes of its input the daemon dropped, whether it attached while the
scanner passed a string (`Peer.joined`) and the text it holds of a paste's pieces (`Peer.held`). -/
def wClient (c : Peer) : List UInt8 :=
  wNat c.id ++ wU32 c.cols ++ wU32 c.rows ++ wBool c.attached ++ wMode c.mode ++ wNat c.seq ++
    wBool c.waiting ++
    wBool false ++
    wDecoder {} ++
    wNat c.dropped ++
    wBool c.joined ++
    wStr c.held

/-- Inverse of `wClient` in a handoff of format `v`: the byte before the decoder is read as a flag
and dropped, whatever it says, as a daemon of an earlier build wrote it, a decoder that holds part
of a frame or failed is refused, as no daemon hands one over, and a record of a format before 5
holds no count of dropped input: nothing then counted, so the connection starts with none. A record
of a format before 16 is not marked as attached during a string and holds no part of a paste, as no
daemon then handed such a one over. -/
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
  let (joined, l) ←
    if v < 16 then
      some (false, l)
    else
      rBool l
  let (held, l) ←
    if v < 16 then
      some ("", l)
    else
      rStr l
  if decoder.buf.isEmpty && !decoder.errored then
    some ({ id, cols, rows, attached, mode, seq, waiting, dropped, joined, held }, l)
  else
    none

/-- What an OSC the scanner holds whole is, as a byte: a title (0), a data string (1) or a control
string (2). -/
def wHeld : Mediation.Held → List UInt8
  | .title => [0]
  | .data => [1]
  | .control => [2]

/-- Inverse of `wHeld`. -/
def rHeld : R Mediation.Held := fun l =>
  match l with
  | 0 :: rest => some (.title, rest)
  | 1 :: rest => some (.data, rest)
  | 2 :: rest => some (.control, rest)
  | _ => none

/-- The mediator's scanner, as its kind and what it holds. The kinds an older linger wrote for a
state this scanner has not, or has with more to it, are read and never written (`rScan`). -/
def wScan : Mediation.Scan → List UInt8
  | .ground => [0]
  | .esc => [1]
  | .csi rev => 2 :: wBytes rev
  | .osc rev escSeen => 4 :: (wBytes rev ++ wBool escSeen)
  | .dcs kind payloadRev escSeen => 8 :: kind :: (wBytes payloadRev ++ wBool escSeen)
  | .c1 inner => 12 :: wScan inner
  | .lead rev => 13 :: wBytes rev
  | .escInter first => [14, first]
  | .escDrop cancels => 15 :: wBool cancels
  | .csiDrop cancels => 16 :: wBool cancels
  | .csiLong => [17]
  | .oscHeld kind rev count escSeen =>
    18 :: (wHeld kind ++ wBytes rev ++ wNat count ++ wBool escSeen)
  | .oscPass escSeen => 19 :: wBool escSeen
  | .oscDrop escSeen cancels => 20 :: (wBool escSeen ++ wBool cancels)
  | .dcsHead rev => 21 :: wBytes rev
  | .apcIntro => [22]
  | .strPass escSeen rang => 23 :: (wBool escSeen ++ wBool rang)
  | .strDrop sos escSeen cancels rang =>
    24 :: (wBool sos ++ wBool escSeen ++ wBool cancels ++ wBool rang)

/-- Inverse of `wScan`, which also reads the kinds older lingers wrote for a scanner within a
sequence, each as the state of this scanner that holds what that one held: a DCS's head (6, 7), held
as it was; and a sequence or a string an older linger released to clients as it came, a control
sequence (3), an OSC (5), an escape sequence's intermediate bytes (10) and a DCS, SOS, PM or APC
string (9, 11), as one this scanner withholds the rest of, owing clients the CAN that ends it
(`Mediation.Scan.cancels`). A string of format 6 (9) told no SOS apart and owed no bell. -/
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
  | 13 :: rest => (rBytes rest).map fun (rev, rest) => (.lead rev, rest)
  | 14 :: first :: rest => some (.escInter first, rest)
  | 15 :: rest => (rBool rest).map fun (cancels, rest) => (.escDrop cancels, rest)
  | 16 :: rest => (rBool rest).map fun (cancels, rest) => (.csiDrop cancels, rest)
  | 17 :: rest => some (.csiLong, rest)
  | 18 :: rest => do
    let (kind, rest) ← rHeld rest
    let (rev, rest) ← rBytes rest
    let (count, rest) ← rNat rest
    let (escSeen, rest) ← rBool rest
    some (.oscHeld kind rev count escSeen, rest)
  | 19 :: rest => (rBool rest).map fun (escSeen, rest) => (.oscPass escSeen, rest)
  | 20 :: rest => do
    let (escSeen, rest) ← rBool rest
    let (cancels, rest) ← rBool rest
    some (.oscDrop escSeen cancels, rest)
  | 21 :: rest => (rBytes rest).map fun (rev, rest) => (.dcsHead rev, rest)
  | 22 :: rest => some (.apcIntro, rest)
  | 23 :: rest => do
    let (escSeen, rest) ← rBool rest
    let (rang, rest) ← rBool rest
    some (.strPass escSeen rang, rest)
  | 24 :: rest => do
    let (sos, rest) ← rBool rest
    let (escSeen, rest) ← rBool rest
    let (cancels, rest) ← rBool rest
    let (rang, rest) ← rBool rest
    some (.strDrop sos escSeen cancels rang, rest)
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

/-- A control sequence's collection, field by field. -/
def wCsi (s : Vt.CsiState) : List UInt8 :=
  wByte s.priv ++ wList (wPair wNat wBool) s.params.toList ++ wNat s.cur ++ wBool s.curSub ++
    wBool s.haveCur ++
    wByte s.inter ++
    wBool s.ignore

/-- Inverse of `wCsi`. -/
def rCsi : R Vt.CsiState := fun l => do
  let (priv, l) ← rByte l
  let (params, l) ← rList (rPair rNat rBool) l
  let (cur, l) ← rNat l
  let (curSub, l) ← rBool l
  let (haveCur, l) ← rBool l
  let (inter, l) ← rByte l
  let (ignore, l) ← rBool l
  some ({ priv, params := params.toArray, cur, curSub, haveCur, inter, ignore }, l)

/-- A parser's state, as its kind and what it holds. -/
def wParser : Vt.PState → List UInt8
  | .ground => [0]
  | .esc => [1]
  | .escInter b => [2, b]
  | .csi s => 3 :: wCsi s
  | .osc acc esc => 4 :: (wBytes acc.toList ++ wBool esc)
  | .str sos esc => 5 :: (wBool sos ++ wBool esc)
  | .c1 inner => 6 :: wParser inner

/-- Inverse of `wParser`. -/
def rParser : R Vt.PState := fun l =>
  match l with
  | 0 :: rest => some (.ground, rest)
  | 1 :: rest => some (.esc, rest)
  | 2 :: b :: rest => some (.escInter b, rest)
  | 3 :: rest => (rCsi rest).map fun (s, rest) => (.csi s, rest)
  | 4 :: rest => do
    let (acc, rest) ← rBytes rest
    let (esc, rest) ← rBool rest
    some (.osc acc.toArray esc, rest)
  | 5 :: rest => do
    let (sos, rest) ← rBool rest
    let (esc, rest) ← rBool rest
    some (.str sos esc, rest)
  | 6 :: rest => (rParser rest).map fun (inner, rest) => (.c1 inner, rest)
  | _ => none

/-- What a terminal holds of a sequence or a character begun and not ended. -/
def wBegun (b : Vt.Begun) : List UInt8 := wParser b.parser ++ wNat b.need ++ wNat b.bits

/-- Inverse of `wBegun`. -/
def rBegun : R Vt.Begun := fun l => do
  let (parser, l) ← rParser l
  let (need, l) ← rNat l
  let (bits, l) ← rNat l
  some ({ parser, need, bits }, l)

/-- The terminal, as the session's checkpoint with no directory and no fields, whose codec keeps
every field of the emulator but the partial parser state, and then that state, what the terminal
holds of a sequence or a character begun (`Vt.begun`). -/
def wTerminal (vt : Vt.Vt) : List UInt8 :=
  wBytes (Checkpoint.saveBytes { vt, cwd := "", fields := [] }).data.toList ++ wBegun vt.begun

/-- Inverse of `wTerminal` in a handoff of format `v` (`rTerminal_wTerminal`): one of a format
before 16 holds nothing of a sequence begun, since no daemon then handed a session over within one,
and what no terminal holds of one (`Vt.recall`) is refused. -/
def rTerminal (v : Nat) : R Vt.Vt := fun l => do
  let (blob, l) ← rBytes l
  let c ← Checkpoint.loadBytes ⟨blob.toArray⟩
  let (begun, l) ←
    if v < 16 then
      some ({}, l)
    else
      rBegun l
  let vt ← c.vt.recall begun
  some (vt, l)

/-- What a session tells of the saves of its checkpoint: whether its last save failed, whether
the one that runs is late, and when the last that landed was asked. -/
def wSaves (v : Saves) : List UInt8 := wBool v.failed ++ wBool v.late ++ wOpt wNat v.landed

/-- Inverse of `wSaves`. -/
def rSaves : R Saves := fun l => do
  let (failed, l) ← rBool l
  let (late, l) ← rBool l
  let (landed, l) ← rOpt rNat l
  some ({ failed, late, landed }, l)

/-- Every field of the session's state but its terminal, in the order the state declares them. -/
def wRest (s : State) : List UInt8 :=
  wScan s.scan ++ wList wClient s.clients ++ wFields s.fields ++ wFields s.metaKv ++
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

/-- The session's state: its terminal, then the rest. -/
def wState (s : State) : List UInt8 := wTerminal s.vt ++ wRest s

/-- Inverse of `wRest` in a handoff of format `v`, of the terminal `vt`. A handoff of a format
before 4 holds whether output was recent, which no status reads now, after `tickOutSeq`, and neither
lines in the history nor a declared progress: nothing then recorded either, so the session starts
with none. One of a format before 15 holds nothing of the session's saves, which its daemon told
nobody: the session tells none until one ends. -/
def rRest (v : Nat) (vt : Vt.Vt) : R State := fun l => do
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

/-- Inverse of `wState` in a handoff of format `v`. -/
def rState (v : Nat) : R State := fun l => do
  let (vt, l) ← rTerminal v l
  rRest v vt l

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

/-- Whether every connection's record holds at most `Wire.pasteCap` bytes of a paste's pieces, as
every state keeps it (`piecesFit_iff`). -/
def piecesFit (s : State) : Bool :=
  s.clients.all fun c => decide (c.held.utf8ByteSize ≤ Wire.pasteCap)

/-- Whether a decoded session is one a daemon hands over: within the bounds every state keeps,
unended, and holding its connections as a boot's trace holds them, no more of a paste with any than
a paste's bytes. What its terminal holds of a sequence begun is something a terminal holds already
(`rTerminal`), and no connection's record holds part of a frame, which `rClient` refuses. -/
def valid (s : State) : Bool := bounded s && s.ended.isNone && held s && piecesFit s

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

/-- The handoff of a session `s`, with what its daemon keeps for it (`w`), between any two bytes its
program wrote: of an unended session, and none of one that ended. A state holds no part of a frame:
a connection's framer holds it. A new image loads it as the very state saved (`saveAt_load`), so it
goes on as the old one would (`upgrade_continues`). -/
def save (s : State) (w : World) : Option (List UInt8) :=
  if s.ended.isNone then some (encode s w) else none

/-! ## The handoff as a byte array

`save` and `load` are the specification, over a list of bytes, a heap cell each. A worker packs its
session again and again, for its holder, so `pack` and `unpack` read and write the same bytes in a
`ByteArray`: the terminal's record, nearly all of them, through the checkpoint's own (`saveBytes`,
`loadBytes`), and what little is left through the lists. `pack_eq` and `unpack_eq` prove that they
are `save` and `load`. -/

/-- `encode`, into a byte array (`encodeB_eq`). -/
def encodeB (s : State) (w : World) : ByteArray :=
  let terminal := Checkpoint.saveBytes { vt := s.vt, cwd := "", fields := [] }
  natB (header version).toByteArray terminal.size ++ terminal ++
    (wBegun s.vt.begun ++ wRest s ++ wWorld w).toByteArray

/-- `save`, into a byte array (`pack_eq`). -/
def pack (s : State) (w : World) : Option ByteArray :=
  if s.ended.isNone then some (encodeB s w) else none

/-- `load`, from a byte array (`unpack_eq`). -/
def unpack (b : ByteArray) : Option (State × World) := do
  let (v, l) ← stripHeader (b.extract 0 (magic.length + 1)).data.toList
  guard l.isEmpty
  let (size, i) ← rNatB b (magic.length + 1)
  guard (i + size ≤ b.size)
  let c ← Checkpoint.loadBytes (b.extract i (i + size))
  let l := (b.extract (i + size) b.size).data.toList
  let (begun, l) ←
    if v < 16 then
      some ({}, l)
    else
      rBegun l
  let vt ← c.vt.recall begun
  let (s, l) ← rRest v vt l
  let (w, l) ← rWorld v l
  if l.isEmpty && valid s then
    some (s, w)
  else
    none

end Linger.Session.Handoff

namespace Linger.Session.Upgrade

/-- Whether this binary takes the handoff `bytes` over: whether its load resumes a session from them
(`Handoff.load`), as it answers the daemon of an older linger, which asks it before the exec
(`takesLine`). -/
def takes (bytes : List UInt8) : Bool := (Handoff.load bytes).isSome

/-- Whether a daemon hands its session to a binary whose probe answered `reported`, the formats it
reads, `none` when it gave no such answer: exactly when it reads the format this version packs a
session in (`proceeds_iff`). -/
def proceeds (reported : Option (List Nat)) : Bool := reported.any (·.contains Handoff.version)

end Linger.Session.Upgrade
