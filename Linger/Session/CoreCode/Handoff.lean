module

public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Checkpoint
import all Linger.Session.CoreCode

public section

namespace Linger.Session.Handoff

open Terminal
open Linger.Session.Checkpoint

def wByte (b : UInt8) : List UInt8 := [b]

def rByte : R UInt8 := fun l =>
  match l with
  | [] => none
  | b :: rest => some (b, rest)

def wBytes (bs : List UInt8) : List UInt8 := wList wByte bs

def rBytes : R (List UInt8) := fun l => do
  let (n, rest) ← rNat l
  if n ≤ rest.length then
    some (rest.take n, rest.drop n)
  else
    none

def wU32 (n : UInt32) : List UInt8 := wNat n.toNat

def rU32 : R UInt32 := fun l => do
  let (n, rest) ← rNat l
  some (UInt32.ofNat n, rest)

def wOutcome : Outcome → List UInt8
  | .exited code => [0, code]
  | .signaled signal => [1, signal]
  | .unknown => [2]

def rOutcome : R Outcome := fun l =>
  match l with
  | 0 :: code :: rest => some (.exited code, rest)
  | 1 :: signal :: rest => some (.signaled signal, rest)
  | 2 :: rest => some (.unknown, rest)
  | _ => none

def wEnding : Ending → List UInt8
  | .program outcome => 0 :: wOutcome outcome
  | .saved signal => [1, signal]
  | .dismissed => [2]

def rEnding : R Ending := fun l =>
  match l with
  | 0 :: rest => (rOutcome rest).map fun (o, rest) => (.program o, rest)
  | 1 :: signal :: rest => some (.saved signal, rest)
  | 2 :: rest => some (.dismissed, rest)
  | _ => none

def wMode : Mode → List UInt8
  | .writable => [0]
  | .readOnly => [1]

def rMode : R Mode := fun l =>
  match l with
  | 0 :: rest => some (.writable, rest)
  | 1 :: rest => some (.readOnly, rest)
  | _ => none

def wDecoder (d : Wire.Decoder) : List UInt8 := wBytes d.buf ++ wBool d.errored

def rDecoder : R Wire.Decoder := fun l => do
  let (buf, l) ← rBytes l
  let (errored, l) ← rBool l
  some ({ buf, errored }, l)

def wClient (c : Peer) : List UInt8 :=
  wNat c.id ++ wU32 c.cols ++ wU32 c.rows ++ wBool c.attached ++ wMode c.mode ++ wNat c.seq ++
    wBool c.waiting ++
    wBool false ++
    wDecoder {} ++
    wNat 0 ++
    wBool c.joined ++
    wStr ""

def rClient : R Peer := fun l => do
  let (id, l) ← rNat l
  let (cols, l) ← rU32 l
  let (rows, l) ← rU32 l
  let (attached, l) ← rBool l
  let (mode, l) ← rMode l
  let (seq, l) ← rNat l
  let (waiting, l) ← rBool l
  let (_, l) ← rBool l
  let (decoder, l) ← rDecoder l
  let (_, l) ← rNat l
  let (joined, l) ← rBool l
  let (_, l) ← rStr l
  if decoder.buf.isEmpty && !decoder.errored then
    some ({ id, cols, rows, attached, mode, seq, waiting, joined }, l)
  else
    none

def wHeld : Mediation.Held → List UInt8
  | .title => [0]
  | .data => [1]
  | .control => [2]

def rHeld : R Mediation.Held := fun l =>
  match l with
  | 0 :: rest => some (.title, rest)
  | 1 :: rest => some (.data, rest)
  | 2 :: rest => some (.control, rest)
  | _ => none

def wScan : Mediation.Scan → List UInt8
  | .ground => [0]
  | .esc => [1]
  | .csi rev => 2 :: wBytes rev
  | .osc rev escSeen => 4 :: (wBytes rev ++ wBool escSeen)
  | .dcs kind payloadRev escSeen => 8 :: kind :: (wBytes payloadRev ++ wBool escSeen)
  | .c1 inner => 12 :: wScan inner
  | .lead rev => 13 :: wBytes rev
  | .escInter first => [14, first]
  | .escDrop => 15 :: wBool false
  | .csiLong => [17]
  | .oscHeld kind rev count escSeen =>
    18 :: (wHeld kind ++ wBytes rev ++ wNat count ++ wBool escSeen)
  | .oscPass escSeen => 19 :: wBool escSeen
  | .oscDrop escSeen => 20 :: (wBool escSeen ++ wBool false)
  | .dcsHead rev => 21 :: wBytes rev
  | .apcIntro => [22]
  | .strPass escSeen rang => 23 :: (wBool escSeen ++ wBool rang)
  | .strDrop sos escSeen => 24 :: (wBool sos ++ wBool escSeen ++ wBool false ++ wBool false)

def rScan : R Mediation.Scan := fun l =>
  match l with
  | 0 :: rest => some (.ground, rest)
  | 1 :: rest => some (.esc, rest)
  | 2 :: rest => (rBytes rest).map fun (rev, rest) => (.csi rev, rest)
  | 4 :: rest => do
    let (rev, rest) ← rBytes rest
    let (escSeen, rest) ← rBool rest
    some (.osc rev escSeen, rest)
  | 8 :: kind :: rest => do
    let (payloadRev, rest) ← rBytes rest
    let (escSeen, rest) ← rBool rest
    some (.dcs kind payloadRev escSeen, rest)
  | 12 :: rest => (rScan rest).map fun (inner, rest) => (.c1 inner, rest)
  | 13 :: rest => (rBytes rest).map fun (rev, rest) => (.lead rev, rest)
  | 14 :: first :: rest => some (.escInter first, rest)
  | 15 :: rest => (rBool rest).map fun (_, rest) => (.escDrop, rest)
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
    let (_, rest) ← rBool rest
    some (.oscDrop escSeen, rest)
  | 21 :: rest => (rBytes rest).map fun (rev, rest) => (.dcsHead rev, rest)
  | 22 :: rest => some (.apcIntro, rest)
  | 23 :: rest => do
    let (escSeen, rest) ← rBool rest
    let (rang, rest) ← rBool rest
    some (.strPass escSeen rang, rest)
  | 24 :: rest => do
    let (sos, rest) ← rBool rest
    let (escSeen, rest) ← rBool rest
    let (_, rest) ← rBool rest
    let (_, rest) ← rBool rest
    some (.strDrop sos escSeen, rest)
  | _ => none

def wCmdline (c : Mediation.Cmdline) : List UInt8 := wBytes c.bytes ++ wBool c.whole

def wProgress : Mediation.Progress → List UInt8
  | .normal => [1]
  | .error => [2]
  | .indeterminate => [3]
  | .paused => [4]

def rProgress : R Mediation.Progress := fun l =>
  match l with
  | 1 :: rest => some (.normal, rest)
  | 2 :: rest => some (.error, rest)
  | 3 :: rest => some (.indeterminate, rest)
  | 4 :: rest => some (.paused, rest)
  | _ => none

def wSaid : Option Mediation.Progress → List UInt8
  | none => [0]
  | some progress => wProgress progress

def rSaid : R (Option Mediation.Progress) := fun l =>
  match l with
  | 0 :: rest => some (none, rest)
  | _ => (rProgress l).map fun (progress, rest) => (some progress, rest)

def rCmdline : R Mediation.Cmdline := fun l => do
  let (bytes, l) ← rBytes l
  let (whole, l) ← rBool l
  some ({ bytes, whole }, l)

def wFinished (f : Finished) : List UInt8 := wCmdline f.cmdline ++ wOpt wNat f.status

def rFinished : R Finished := fun l => do
  let (cmdline, l) ← rCmdline l
  let (status, l) ← rOpt rNat l
  some ({ cmdline, status }, l)

def wForeground (f : Foreground) : List UInt8 := wNat f.pid ++ wList wStr f.argv ++ wStr f.dir

def rForeground : R Foreground := fun l => do
  let (pid, l) ← rNat l
  let (argv, l) ← rList rStr l
  let (dir, l) ← rStr l
  some ({ pid, argv, dir }, l)

def wObservation (o : Observation) : List UInt8 :=
  wNat o.nowMs ++ wNat o.wallS ++ wBool o.login ++ wOpt wForeground o.foreground ++
    wOpt wBool o.echo

def rObservation : R Observation := fun l => do
  let (nowMs, l) ← rNat l
  let (wallS, l) ← rNat l
  let (login, l) ← rBool l
  let (foreground, l) ← rOpt rForeground l
  let (echo, l) ← rOpt rBool l
  some ({ nowMs, wallS, login, foreground, echo }, l)

def wFields (kvs : List (String × String)) : List UInt8 := wList (wPair wStr wStr) kvs

def rFields : R (List (String × String)) := fun l => rList (rPair rStr rStr) l

def wCsi (s : Vt.CsiState) : List UInt8 :=
  wByte s.priv ++ wList (wPair wNat wBool) s.params.toList ++ wNat s.cur ++ wBool s.curSub ++
    wBool s.haveCur ++
    wByte s.inter ++
    wBool s.ignore

def rCsi : R Vt.CsiState := fun l => do
  let (priv, l) ← rByte l
  let (params, l) ← rList (rPair rNat rBool) l
  let (cur, l) ← rNat l
  let (curSub, l) ← rBool l
  let (haveCur, l) ← rBool l
  let (inter, l) ← rByte l
  let (ignore, l) ← rBool l
  some ({ priv, params := params.toArray, cur, curSub, haveCur, inter, ignore }, l)

def wParser : Vt.PState → List UInt8
  | .ground => [0]
  | .esc => [1]
  | .escInter b => [2, b]
  | .csi s => 3 :: wCsi s
  | .osc acc esc => 4 :: (wBytes acc.toList ++ wBool esc)
  | .str sos esc => 5 :: (wBool sos ++ wBool esc)
  | .c1 inner => 6 :: wParser inner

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

def wBegun (b : Vt.Begun) : List UInt8 := wParser b.parser ++ wNat b.need ++ wNat b.bits

def rBegun : R Vt.Begun := fun l => do
  let (parser, l) ← rParser l
  let (need, l) ← rNat l
  let (bits, l) ← rNat l
  some ({ parser, need, bits }, l)

def wTerminal (vt : Vt.Vt) : List UInt8 :=
  wBytes (Checkpoint.saveBytes { vt, cwd := "", fields := [] }).data.toList ++ wBegun vt.begun

def rTerminal : R Vt.Vt := fun l => do
  let (blob, l) ← rBytes l
  let c ← Checkpoint.loadBytes ⟨blob.toArray⟩
  let (begun, l) ← rBegun l
  let vt ← c.vt.recall begun
  some (vt, l)

def wSaves (v : Saves) : List UInt8 := wBool v.failed ++ wBool false ++ wOpt wNat v.landed

def rSaves : R Saves := fun l => do
  let (failed, l) ← rBool l
  let (_, l) ← rBool l
  let (landed, l) ← rOpt rNat l
  some ({ failed, landed }, l)

def wRest (s : State) : List UInt8 :=
  wScan s.scan ++ wList wClient s.clients ++ wFields s.fields ++ wFields s.metaKv ++
    wOpt (wPair wEnding wBool) s.ended ++
    wBool s.dirty ++
    wNat s.lastCkptMs ++
    wNat s.attachSeq ++
    wNat s.outSeq ++
    wNat s.lookSeq ++
    wBool s.asking ++
    wOpt wBytes s.notice ++
    wOpt wCmdline s.commands.running ++
    wOpt wFinished s.commands.finished ++
    wNat s.tickOutSeq ++
    wOpt wNat s.lastOutMs ++
    wOpt wObservation s.observed ++
    wBool s.ready ++
    wOpt wBytes s.status ++
    wBool s.unseenLines ++
    wOpt wSaid s.commands.said ++
    wSaves s.told

def wState (s : State) : List UInt8 := wTerminal s.vt ++ wRest s

def rRest (vt : Vt.Vt) : R State := fun l => do
  let (scan, l) ← rScan l
  let (clients, l) ← rList rClient l
  let (fields, l) ← rFields l
  let (metaKv, l) ← rFields l
  let (ended, l) ← rOpt (rPair rEnding rBool) l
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
  let (lastOutMs, l) ← rOpt rNat l
  let (observed, l) ← rOpt rObservation l
  let (ready, l) ← rBool l
  let (status, l) ← rOpt rBytes l
  let (unseenLines, l) ← rBool l
  let (said, l) ← rOpt rSaid l
  let (told, l) ← rSaves l
  some
      ({ vt, scan, clients, fields, metaKv, ended, dirty, lastCkptMs, attachSeq, outSeq, lookSeq,
         asking, notice, commands := { running, finished, said }, tickOutSeq, lastOutMs, observed,
         ready, status, unseenLines, told },
        l)

def rState : R State := fun l => do
  let (vt, l) ← rTerminal l
  rRest vt l

def wConn (c : Conn) : List UInt8 := wNat c.fd ++ wBytes c.owed ++ wOpt wNat c.closeBy

def rConn : R Conn := fun l => do
  let (fd, l) ← rNat l
  let (owed, l) ← rBytes l
  let (closeBy, l) ← rOpt rNat l
  some ({ fd, owed, closeBy }, l)

def wWorld (w : World) : List UInt8 :=
  wNat w.listenFd ++ wNat w.ptyFd ++ wNat w.childPid ++ wPair wNat wNat w.signals ++
    wList wNat w.locks ++
    wList wConn w.conns ++
    wBytes w.ptyIn ++
    wBool w.login ++
    wNat w.asker ++
    wBool false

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
  let (_, l) ← rBool l
  some ({ listenFd, ptyFd, childPid, signals, locks, conns, ptyIn, login, asker }, l)

def encode (s : State) (w : World) : List UInt8 := header version ++ wState s ++ wWorld w

def stripHeader (l : List UInt8) : Option (List UInt8) := (header version).isPrefixOf? l

def decode (l : List UInt8) : Option (State × World) := do
  let l ← stripHeader l
  let (s, l) ← rState l
  let (w, l) ← rWorld l
  if l.isEmpty then
    some (s, w)
  else
    none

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

def bounded (s : State) : Bool := decide (s.fields.length ≤ maxFields) && scanFits s.scan

def held (s : State) : Bool :=
  decide (s.clients.map (·.id)).Nodup &&
    s.clients.all fun c => !c.attached || decide (c.seq < s.attachSeq)

def valid (s : State) : Bool := bounded s && s.ended.isNone && held s

def load (l : List UInt8) : Option (State × World) := (decode l).filter fun r => valid r.1

def kept (w : World) : List Nat :=
  [w.listenFd, w.ptyFd, w.signals.1, w.signals.2] ++ w.locks ++ w.conns.map (·.fd)

def save (s : State) (w : World) : Option (List UInt8) :=
  if s.ended.isNone then some (encode s w) else none

def encodeB (s : State) (w : World) : ByteArray :=
  let terminal := Checkpoint.saveBytes { vt := s.vt, cwd := "", fields := [] }
  natB (header version).toByteArray terminal.size ++ terminal ++
    (wBegun s.vt.begun ++ wRest s ++ wWorld w).toByteArray

def pack (s : State) (w : World) : Option ByteArray :=
  if s.ended.isNone then some (encodeB s w) else none

def unpack (b : ByteArray) : Option (State × World) := do
  let l ← stripHeader (b.extract 0 (magic.length + 1)).data.toList
  guard l.isEmpty
  let (size, i) ← rNatB b (magic.length + 1)
  guard (i + size ≤ b.size)
  let c ← Checkpoint.loadBytes (b.extract i (i + size))
  let l := (b.extract (i + size) b.size).data.toList
  let (begun, l) ← rBegun l
  let vt ← c.vt.recall begun
  let (s, l) ← rRest vt l
  let (w, l) ← rWorld l
  if l.isEmpty && valid s then
    some (s, w)
  else
    none

end Linger.Session.Handoff

namespace Linger.Session.Upgrade

def proceeds (reported : Option (List Nat)) : Bool := reported.any (·.contains Handoff.version)

end Linger.Session.Upgrade
