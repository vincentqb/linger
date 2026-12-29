module

import Os.WorldCode
import Os.CoreCode.Write
public import Linger.Session.CoreCode.Outbox
import Linger.Session.CoreCode.Driver
public import Linger.Session.CoreCode.Wire
public import Terminal.CoreCode.Replay
import Linger.Session.CoreCode.Process
public import Linger.Session.CoreCode.Hold
import Linger.Session.CoreCode.Offer
public import Linger.Session.CoreSpec.Offer
public import Linger.Session.WorldCode.Daemon.Hold
import Linger.Session.WorldCode.Daemon.Writers

public section

namespace Linger.Session.Shell.Daemon

open Os.Shell (POLLIN POLLOUT POLLERR POLLHUP closedFd close read poll write writeAll winsizeSet
  signalRead echoOf monotonicMs realtimeS execImage)
open Linger.Session (Event Effect)
open Terminal
open Terminal.Replay (Plan)

private def writeBox (fd : UInt32) (b : Outbox.Box) (sent : Nat) : IO Os.Write.Result :=
  write fd (Session.outbox.pending b) (USize.ofNat sent)

def outbufCap : Nat := Session.Outbox.limits.cap

def ptyInCap : Nat := outbufCap

abbrev Offloop : Type :=
  Linger.Session.Offloop (Task (Except IO.Error Unit)) (Linger.Session.Loop.Call × IO Unit)

def Offloop.ask (w : Offloop) (c : Linger.Session.Loop.Call) (write : IO Unit) : IO Offloop := do
  match Linger.Session.process.ask w (c, write) with
  | (w, none) =>
    return w
  | (w, some (c, write)) =>
    return { w with running := some (← Writers.call c write) }

def Offloop.collect (w : Offloop) (block : Bool := false) :
    IO (Offloop × Option (Except IO.Error Unit)) := do
  let some task := w.running | return (w, none)
  unless block || (← IO.hasFinished task) do
    return (w, none)
  let ended ← IO.wait task
  match Linger.Session.process.done w with
  | (w, some (c, write)) =>
    return ({ w with running := some (← Writers.call c write) }, some ended)
  | (w, none) =>
    return (w, some ended)

structure SaveAsk where
  mono : Nat
  wall : Nat
  saves : Bool
  late : Bool := false

def SaveAsk.now (saves : Bool) : IO SaveAsk := do
  return { mono := ← monotonicMs, wall := (← realtimeS).toNat, saves }

structure Save where
  wall : Nat
  ran : Linger.Session.Offer.Ran

structure Conn where
  fd : UInt32
  framer : Linger.Session.Framer := Session.framer.start
  box : Outbox.Box := Session.outbox.owing .empty false
  closeBy : Option Nat := none
  deriving Inhabited

def Conn.closing (c : Conn) : Bool := c.closeBy.isSome

def Conn.pending (c : Conn) : Bool := Session.outbox.busy c.box

def Conn.ready (at? : Option Terminal.Vt.Vt) (c : Conn) : Bool := Session.outbox.ready at? c.box

def Conn.reads (c : Conn) : Bool := Session.outbox.reads outbufCap c.box

structure Rt (M : Session.Machine Terminal.Vt.Vt Plan) where
  st : M.State
  paint : Replay.Cache := Replay.Cache.empty
  world : Linger.Session.Handoff.World
  listenFd : UInt32
  ptyFd : UInt32
  chan : UInt32
  part : ByteArray := .empty
  items : Hold.Waiting := .none
  deaths : Nat := 0
  waited : Nat := 0
  taken : Nat := 0
  owed : Nat := 0
  round : Hold.Round := {}
  stepped : Array Event := #[]
  said : Bool := false
  nudged : Bool := false
  noted : Nat × Nat := (0, 0)
  packing : Option (Task (Option ByteArray) × Nat × Nat) := none
  marked : Bool := false
  lost : Bool := false
  ended : Bool := false
  conns : List Conn := []
  letAt : Option Nat := none
  owned : IO.Ref (List UInt32)
  acceptAfter : Option Nat := none
  ptyInFull : Bool := false
  failed : List Nat := []
  signals : Option UInt32 := none
  signalWrite : Option UInt32 := none
  stops : List UInt8 := []
  upgrades : List (Nat × List UInt8) := []
  probing : Option (Task (Except IO.Error (Except String ByteArray))) := none
  childArgs : List String := []
  exe : String := ""
  exiting : Bool := false
  offer : Option Linger.Session.Offer.Due := none
  seen : Linger.Session.Offer.Seen := {}
  dir : String := ""
  wroteAt : Nat := 0
  lookedAt : Nat := 0
  ran : Option Linger.Session.Offer.Ran := none
  look : Option (Linger.Session.Offer.Seen → IO (Option Linger.Session.Offer.Seen × String)) := none
  looking : Option (Task (Except IO.Error (Option Linger.Session.Offer.Seen × String))) := none
  saveCkpt : M.State → Save → IO Unit
  dropCkpt : IO Unit
  saves : Offloop := {}
  saveAsks : Option SaveAsk × Option SaveAsk := (none, none)
  saveRaised : Bool := false
  saveRecord : Linger.Session.Record → IO Unit := fun _ => pure ()
  saveFinal : Bool → M.State → IO Unit := fun _ _ => pure ()
  dropFinal : IO Unit := pure ()
  refreshFiles : IO Unit := pure ()
  refreshedAt : Option Nat := none
  refreshing : Option (Task (Except IO.Error Unit)) := none
  finals : Offloop := {}
  finalDue : Option M.State := none
  recorded : Bool := false
  failing : List Linger.Session.Disk.Kind := []
  records : Offloop := {}
  published : Option Linger.Session.Seen := none
  ask : Option (Option Nat) := some none
  recordFailed : Bool := false
  final : Option Linger.Session.Record := none
  rounds : Rounds := {}

variable {M : Session.Machine Terminal.Vt.Vt Plan}

def Rt.fails (rt : Rt M) (what : String) : Rt M := { rt with rounds := rt.rounds.fails what }

def Rt.conn? (rt : Rt M) (fd : UInt32) : Option Conn := rt.conns.find? (·.fd == fd)

def Rt.setConn (rt : Rt M) (c : Conn) : Rt M :=
  { rt with conns := rt.conns.map (fun c' => if c'.fd == c.fd then c else c') }

def Rt.closeConn (rt : Rt M) (fd : UInt32) : IO (Rt M) := do
  if ← rt.owned.modifyGet fun fds => (fds.contains fd, fds.erase fd) then
    close fd
  return { rt with conns := rt.conns.filter (·.fd != fd) }

def Rt.admit (rt : Rt M) (c : Conn) : IO (Rt M) := do
  rt.owned.modify (· ++ [c.fd])
  return { rt with conns := rt.conns ++ [c] }

def Offloop.finish (w : Offloop) (what : String) : IO (List (Except IO.Error Unit)) := do
  let mut w := w
  let mut ended : List (Except IO.Error Unit) := []
  let mut told := false
  for _ in [0:2] do
    let some task := w.running | break
    unless told do
      unless ← within 1000 10 (IO.hasFinished task) do
        report s!"linger: waiting for {what} to reach the disk"
        told := true
    let (next, result) ← w.collect true
    w := next
    ended := ended ++ result.toList
  return ended

private def withKind (kinds : List Linger.Session.Disk.Kind) (k : Linger.Session.Disk.Kind) :
    List Linger.Session.Disk.Kind := if kinds.contains k then kinds else kinds ++ [k]

private def Rt.heard (rt : Rt M) (k : Linger.Session.Disk.Kind) :
    Option (Except IO.Error Unit) → Rt M
  | some (.ok ()) => { rt with failing := rt.failing.erase k }
  | some (.error _) => { rt with failing := withKind rt.failing k }
  | none => rt

private def Rt.saveWrite (rt : Rt M) (st : M.State) (asked : Save) : IO Unit := do
  try
    rt.saveCkpt st asked
  catch err =>
    throw (IO.userError s!"checkpoint save failed: {err}")

private def Rt.dropWrite (rt : Rt M) : IO Unit := do
  try
    rt.dropCkpt
  catch err =>
    throw (IO.userError s!"checkpoint delete failed: {err}")

def Rt.askSave (rt : Rt M) (write : IO Unit) (ask : SaveAsk) : IO (Rt M) := do
  let saves ← rt.saves.ask (.write .checkpoint) write
  return { rt with
      saves,
      saveAsks := if rt.saves.running.isSome then (rt.saveAsks.1, some ask) else (some ask, none) }

private def Rt.running (rt : Rt M) (st : M.State) : Linger.Session.Offer.Ran :=
  let over :=
    match rt.final with
    | some (.ended outcome) => !outcome.interrupts
    | _ => false
  (Session.offer.holds (M.screen st)
      { rt.seen with
        due := rt.offer.isSome, over },
    rt.dir)

def Rt.saveAt (rt : Rt M) (st : M.State) : IO (Rt M) := do
  let ask ← SaveAsk.now true
  let ran := rt.running st
  let rt ← rt.askSave (rt.saveWrite st { wall := ask.wall, ran }) ask
  return { rt with ran := some ran }

def Rt.saveNow (rt : Rt M) : IO (Rt M) := rt.saveAt rt.st

private def Rt.finalWrite (rt : Rt M) (flush : Bool) (st : M.State) : IO Unit := do
  try
    rt.saveFinal flush st
  catch err =>
    throw (IO.userError s!"saving the final screen failed: {err}")

private def Rt.dropFinalWrite (rt : Rt M) : IO Unit := do
  try
    rt.dropFinal
  catch err =>
    throw (IO.userError s!"removing the final screen failed: {err}")

def Rt.askDue (rt : Rt M) : IO (Rt M) := do
  let some st := rt.finalDue | return rt
  let finals ←
    rt.finals.ask (.write .final)
        (rt.finalWrite (Linger.Session.process.fenceFlushes .release .final) st)
  return { rt with
      finals, finalDue := none }

def collectSave (rt : Rt M) (block : Bool := false) : IO (Rt M × List Event) := do
  let (saves, ended) ← rt.saves.collect block
  let ask := rt.saveAsks.1
  let raised := if rt.saveRaised && !rt.recorded then [Event.checkpointFailed] else []
  let rt :=
    ({ rt with
            saves, saveAsks := if ended.isSome then (rt.saveAsks.2, none) else rt.saveAsks,
            saveRaised := false } :
          Rt M).heard
      .checkpoint ended
  match ended with
  | some (.error err) =>
    report s!"linger: {err}"
    return (rt, (if rt.recorded then [] else [.checkpointFailed]) ++ raised)
  | some (.ok ()) =>
    match ask with
    | some ask =>
      return (rt, (if ask.saves && !rt.recorded then [.checkpointSaved ask.wall] else []) ++ raised)
    | none =>
      return (rt, raised)
  | none =>
    return (rt, raised)

private def Rt.saveLateAt (rt : Rt M) : Option Nat :=
  (rt.saveAsks.1.filter fun ask => ask.saves && !ask.late && !rt.recorded).map
    (·.mono + Linger.Session.process.lateMs)

def lateSave (rt : Rt M) (now : Nat) : Rt M × List Event :=
  if rt.saveLateAt.any (now ≥ ·) then
    let told := rt.saveAsks.1.map ({ · with late := true })
    ({ rt with saveAsks := (told, rt.saveAsks.2) }, [.checkpointLate])
  else (rt, [])

def finishSaves (rt : Rt M) : IO (Rt M) := do
  for ended in ← rt.saves.finish "the session's checkpoint" do
    if let .error err := ended then
      report s!"linger: {err}"
  return { rt with
      saves := {}, saveAsks := (none, none) }

def publish (rt : Rt M) (now : Nat) : IO (Rt M) := do
  if rt.recorded then
    return rt
  let status := M.status rt.st
  let ask := Linger.Session.Record.askStart rt.ask status.asks now
  let seen := { status with askedAt := ask.join }
  if rt.published == some seen then
    return { rt with ask }
  let records ← rt.records.ask (.write .record) (rt.saveRecord (.running (some seen)))
  return { rt with
      records, published := some seen, ask }

def collectRecord (rt : Rt M) (block : Bool := false) : IO (Rt M) := do
  let (records, ended) ← rt.records.collect block
  let rt := rt.heard .record ended
  match ended with
  | some (.error err) =>
    unless rt.recordFailed do
      report s!"linger: writing the session's record failed: {err}"
    return { rt with
        records, published := none, recordFailed := true }
  | some (.ok ()) =>
    return { rt with
        records, recordFailed := false }
  | none =>
    return { rt with records }

def collectFinal (rt : Rt M) (block : Bool := false) : IO (Rt M) := do
  let (finals, ended) ← rt.finals.collect block
  if let some (.error err) := ended then
    report s!"linger: {err}"
  return ({ rt with finals } : Rt M).heard .final ended

private def Rt.inFlight (rt : Rt M) : Linger.Session.Disk.Kind → Bool
  | .checkpoint => rt.saves.running.isSome
  | .record => rt.records.running.isSome
  | .final => rt.finals.running.isSome
  | .log => false

private def Rt.stands (rt : Rt M) (k : Linger.Session.Disk.Kind) : Linger.Session.Disk.Stands :=
  if rt.inFlight k then .running else if rt.failing.contains k then .failed else .landed

private def collectAll (rt : Rt M) : IO (Rt M × List Event) := do
  let (rt, events) ← collectSave rt
  return (← collectFinal (← collectRecord rt), events)

def flushConn (paint : Replay.Cache) (now : Nat) (at? : Option Terminal.Vt.Vt) (c : Conn) :
    IO (Option Conn) := do
  let mut c := c
  let mut fresh := 0
  while true do
    if (Session.outbox.pending c.box).isEmpty then
      if fresh ≥ Linger.Session.outputChunk then
        break
      match
        Session.outbox.fill now at? (Replay.nextWith paint Linger.Session.outputChunk) c.box with
      | none =>
        break
      | some box =>
        c := { c with box }
        fresh := fresh + (Session.outbox.pending box).size
      continue
    let mut wrote := 0
    let owed := (Session.outbox.pending c.box).size
    while wrote < owed do
      let written ←
        try
          writeBox c.fd c.box wrote
        catch err =>
          report s!"linger: writing to a client failed; dropping it: {err}"
          return none
      match Os.Write.next owed wrote written with
      | .write to =>
        wrote := to
      | .done =>
        wrote := owed
      | .await =>
        break
      | .gone =>
        return some { c with box := Session.outbox.owing .empty false }
    c := { c with box := Session.outbox.advance c.box wrote }
    if wrote < owed then
      break
  return some c

def queuePty (rt : Rt M) (bytes : List UInt8) : IO (Rt M) := do
  let more := bytes.toByteArray
  if Session.queue.admits ptyInCap rt.owed more.size then
    let round := { rt.round with input := rt.round.input ++ more }
    return { rt with
        round, owed := rt.owed + more.size }
  if !rt.ptyInFull then
    report
        s!"linger: pty input buffer full ({rt.owed} B, cap {ptyInCap}); \
      the child is not reading — dropping its terminal's answers until it does"
  return { rt with ptyInFull := true }

private def Rt.asks (rt : Rt M) (ask : Hold.Ask) : Rt M :=
  { rt with round := { rt.round with asks := rt.round.asks ++ [ask] } }

private def perform (st : M.State) (rt : Rt M) : (eff : Effect Plan) → IO (Rt M × Driver.Reply eff)
  | .send id m => do
    let some c := rt.conn? (UInt32.ofNat id) | return (rt, false)
    if c.closing then
      return (rt, false)
    let some box := Session.outbox.send outbufCap c.box m | return (← rt.closeConn c.fd, true)
    return (rt.setConn { c with box }, false)
  | .replay id plan => do
    let some c := rt.conn? (UInt32.ofNat id) | return (rt, false)
    if c.closing then
      return (rt, false)
    let paint := rt.paint
    let rt := { rt with paint := Replay.Cache.empty }
    let rt := { rt with paint := paint.fill (M.screen st) }
    return (rt.setConn { c with box := Session.outbox.repaint c.box plan }, false)
  | .restart id since => do
    let some c := rt.conn? (UInt32.ofNat id) | return (rt, ())
    if c.closing then
      return (rt, ())
    return (rt.setConn { c with box := Session.outbox.restart c.box since }, ())
  | .close id => do
    let some c := rt.conn? (UInt32.ofNat id) | return (rt, false)
    if c.closing then
      return (rt, false)
    let deadline := (← monotonicMs) + Linger.Session.process.drainTimeoutMs
    return (rt.setConn
          { c with
            closeBy := some deadline, framer := Session.framer.start },
        true)
  | .writePty bytes => do
    return (← queuePty rt bytes, ())
  | .resizePty cols rows => do
    try
      winsizeSet rt.ptyFd cols rows
    catch err =>
      report s!"linger: pty resize failed: {err}"
    return (rt, ())
  | .stopProgram => do
    return (rt.asks .stop, ())
  | .hangUp => do
    return (rt.asks .hangUp, ())
  | .checkpoint => do
    return (← rt.saveAt st, ())
  | .dropCheckpoint => do
    return (← rt.askSave rt.dropWrite (← SaveAsk.now false), ())
  | .finalScreen => do
    return ({ rt with finalDue := some st }, ())
  | .dropFinalScreen => do
    let finals ← rt.finals.ask (.write .final) rt.dropFinalWrite
    return ({ rt with
          finals, finalDue := none, round := { rt.round with discards := true } },
        ())
  | .record r => do
    let records ← rt.records.ask (.write .record) (rt.saveRecord r)
    return ({ rt with
          records, final := some r, recorded := true },
        ())
  | .exit => do
    return (rt, ())
  | .upgrade id exe => do
    return ({ rt with upgrades := rt.upgrades ++ [(id, exe)] }, ())

private def failed (rt : Rt M) : (eff : Effect Plan) → BaseIO (Rt M × Driver.Reply eff)
  | .send id _ | .replay id _ | .close id => do
    let fd := UInt32.ofNat id
    match ← (rt.closeConn fd).toBaseIO with
    | .ok rt =>
      return (rt, true)
    | .error _ =>
      return ({ rt with conns := rt.conns.filter (·.fd != fd) }, true)
  | .checkpoint => do
    return ({ rt with saveRaised := true }, ())
  | .stopProgram | .writePty _ | .resizePty .. | .restart .. | .hangUp | .dropCheckpoint |
    .finalScreen | .dropFinalScreen | .record _ | .exit | .upgrade .. => do
    return (rt, ())

private def executeEffect (st : M.State) (rt : Rt M) (eff : Effect Plan) :
    BaseIO (Rt M × Driver.Reply eff) :=
  (perform st rt eff).catchExceptions fun err => do
    discard <| (report s!"linger: an effect failed: {err}").toBaseIO
    failed rt eff

def runEffect (rt : Rt M) (eff : Effect Plan) : BaseIO (Rt M × List Event) := do
  let (next, reply) ← executeEffect rt.st rt eff
  return ({ next with exiting := rt.exiting || eff == .exit }, Driver.feedback eff reply)

private def noting (s : M.State × Array Event) (e : Event) :
    (M.State × Array Event) × List (Effect Plan) :=
  let (st, effects) := M.step s.1 e
  ((st, s.2.push e), effects)

def pump (rt : Rt M) (evs : List Event) : BaseIO (Rt M) := do
  let notes := !rt.recorded
  let exiting := rt.exiting
  let begun := (rt.st, rt.stepped)
  let world :=
    { rt with
      st := M.boot (Terminal.Vt.Vt.init 1 1) [] [], stepped := #[] }
  let ⟨(st, stepped), world, exiting⟩ ←
    Session.drive.run noting (fun s => executeEffect s.1) { st := begun, world, exiting } evs
  let paint := world.paint
  let world := { world with paint := Replay.Cache.empty }
  return { world with
      st, exiting, stepped := if notes then stepped else #[], paint := paint.follow (M.screen st) }

def Rt.standing (rt : Rt M) : Option Terminal.Vt.Vt :=
  if Linger.Session.Output.passes (M.scan rt.st) then none else some (M.screen rt.st)

def observing (rt : Rt M) (events : List Event) : IO (List Event) := do
  let asks :=
    events.any fun
      | .msg id _ => !(((M.peers rt.st).find? (·.id == id)).any (·.attached))
      | _ => false
  if !asks then
    return events
  let reported ← Writers.look rt.ptyFd
  let echo ←
    try
      echoOf rt.ptyFd
    catch _ =>
      pure none
  let observation : Linger.Session.Observation :=
    { nowMs := ← monotonicMs, wallS := (← realtimeS).toNat, login := rt.world.login,
      foreground := reported.map fun (pid, argv, dir) => { pid := pid.toNat, argv, dir }, echo }
  return .observed observation :: events

private def refreshRound (rt : Rt M) (now : Nat) : IO (Rt M) := do
  let mut rt := rt
  if let some task := rt.refreshing then
    if ← IO.hasFinished task then
      if let .error err← IO.wait task then
        report s!"linger: refreshing the times of the session's files failed: {err}"
      rt := { rt with refreshing := none }
  unless Linger.Session.process.refreshDue rt.refreshedAt now do
    return rt
  if rt.refreshing.isSome then
    return { rt with refreshedAt := some now }
  let refreshing ← Writers.call .refresh rt.refreshFiles
  return { rt with
      refreshing := some refreshing, refreshedAt := some now }

private def lookRound (rt : Rt M) (now : Nat) : IO (Rt M × Option Nat) := do
  let some look := rt.look | return (rt, none)
  if rt.recorded then
    return (rt, none)
  let mut rt := rt
  if let some task := rt.looking then
    unless ← IO.hasFinished task do
      return (rt, none)
    rt := { rt with looking := none }
    if let .ok (seen, dir)← IO.wait task then
      rt :=
        { rt with
          seen := seen.getD rt.seen, dir := if dir.isEmpty then rt.dir else dir }
    if Session.offer.saves rt.ran (rt.running rt.st) then
      rt ← rt.saveNow
  unless rt.upgrades.isEmpty do
    return (rt, none)
  let some due := Session.offer.looks rt.wroteAt rt.lookedAt | return (rt, none)
  if now < due then
    return (rt, some due)
  let wrote := (M.record rt.st).lookup "outseq" != some "0"
  let looking ← Writers.call .look (look { rt.seen with wrote })
  return ({ rt with
        looking := some looking, lookedAt := now },
      none)

def Rt.say (rt : Rt M) (word : Hold.Said) : IO (Rt M) := do
  if rt.lost then
    return rt
  let chunks := Session.talk.say word
  let small := decide ((chunks.map (·.size)).sum ≤ 65536)
  try
    for chunk in if small then [chunks.foldl (· ++ ·) .empty] else chunks do
      writeAll rt.chan chunk
    return rt
  catch _ =>
    return { rt with lost := true }

def Rt.hears (rt : Rt M) : Hold.Told → Rt M
  | .start s =>
    { rt with
      items := .none, owed := s.owed, deaths := s.deaths, waited := s.waiting, taken := 0 }
  | .item note => { rt with items := rt.items.push note }
  | .took bytes =>
    let owed := rt.owed - bytes
    { rt with
      owed, ptyInFull := rt.ptyInFull && owed != 0, nudged := rt.nudged || bytes == 0 }
  | .mark => { rt with marked := true }

private def Rt.listen (rt : Rt M) : IO (Rt M) := do
  let gone := { rt with lost := true }
  let .ok (some bytes) ← (read rt.chan 65536).toBaseIO | return gone
  let part := rt.part
  let rt := { rt with part := .empty }
  let some (words, part) := Session.talk.told (part ++ bytes) | return gone
  return words.foldl Rt.hears { rt with part }

private def Rt.alone (rt : Rt M) : Bool := decide (rt.taken < rt.waited)

private def Rt.takeItems (rt : Rt M) : IO (Rt M × List Event) := do
  let ahead := if rt.alone then rt.items.first 1 else rt.items.toList
  let n := Session.worker.takes rt.waited rt.taken (ahead.map (·.size))
  if n = 0 then
    return (rt, [])
  let some events :=
    (ahead.take n).mapM
      Session.eventNotes.events | throw (IO.userError "its holder told an item this image does not read")
  let events := events.flatten
  let steps := events.flatMap (Session.worker.steps rt.deaths rt.taken)
  let rt ←
    if rt.alone then
      do
        if rt.taken == 0 && Session.eventNotes.note steps != Session.eventNotes.note events then
          report
              s!"linger: passing over {(ahead.headD .empty).size} bytes of what the program wrote, \
                at which {rt.deaths} workers in a row ended"
        rt.say .alone
    else
      pure rt
  let ended :=
    events.any fun
      | .childExited _ | .stopped _ => true
      | _ => false
  return ({ rt with
        items := rt.items.drop n, taken := rt.taken + n, ended := rt.ended || ended,
        round := { rt.round with took := rt.round.took + n } },
      steps)

private def Rt.replacing (rt : Rt M) : IO Bool := do
  let some probe := rt.probing | return false
  let busy ← Writers.logBusy
  let stands : Linger.Session.Disk.Kind → Linger.Session.Disk.Stands := fun
    | .log => if busy then .running else .landed
    | k => rt.stands k
  return !rt.upgrades.isEmpty && (← IO.hasFinished probe) && rt.refreshing.isNone &&
      rt.looking.isNone &&
      (Linger.Session.process.fenceDecides .exit stands).isSome

def pollRound (rt : Rt M) (limitMs : Option Nat := none) : IO (Rt M × List Event) := do
  let P := Linger.Session.process
  let now ← monotonicMs
  let restartAt ← Writers.restart now
  let rt ← refreshRound rt now
  let (rt, lookAt) ← lookRound rt now
  let (rt, saved) ← collectSave rt
  let (rt, late) := lateSave rt now
  let held := rt.failed.map Event.closed ++ saved ++ late
  let rt ← collectFinal (← collectRecord { rt with failed := [] })
  let replacing ← rt.replacing
  let waiting := rt.alone || replacing
  let mut deadlines : List Nat := (M.wake rt.st).toList ++ rt.saveLateAt.toList ++ lookAt.toList
  if let some limit := limitMs then
    deadlines := (now + limit) :: deadlines
  if let some due := restartAt then
    deadlines := due :: deadlines
  for c in rt.conns do
    if let some deadline := c.closeBy then
      deadlines := deadline :: deadlines
  if let some retryAt := rt.acceptAfter then
    if now < retryAt then
      deadlines := retryAt :: deadlines
  if rt.conns.any fun c => Session.framer.holds c.framer && c.reads then
    deadlines := now :: deadlines
  if !held.isEmpty || rt.items.size != 0 || replacing || !rt.stops.isEmpty then
    deadlines := now :: deadlines
  deadlines := (rt.refreshedAt.getD now + P.refreshMs) :: deadlines
  let accepting := P.admits rt.conns.length != 0 && rt.acceptAfter.all (now ≥ ·) && !waiting
  let polled := rt.conns
  let standing := rt.standing
  let mut fds : Array UInt32 := #[rt.listenFd, rt.chan, rt.signals.getD closedFd, ← Writers.bell]
  let mut evts : Array UInt32 := #[(if accepting then POLLIN else 0), POLLIN, POLLIN, POLLIN]
  for c in polled do
    fds := fds.push c.fd
    evts :=
      evts.push
        ((if c.closing || Session.framer.holds c.framer || waiting || !c.reads then 0
          else POLLIN) |||
          (if c.ready standing then POLLOUT else 0))
  let mut rt := rt
  let mut revs := (Array.replicate fds.size 0).set! 2 (if rt.signals.isSome then POLLIN else 0)
  try
    revs ← poll fds evts (P.pollTimeout now deadlines)
  catch err =>
    rt := rt.fails s!"its poll failed: {err}"
  let ready : UInt32 := POLLIN ||| POLLHUP ||| POLLERR
  let mut events : List Event := held
  if revs[0]! &&& POLLIN != 0 then
    for _ in List.range (P.admits rt.conns.length) do
      try
        let some fd ← takeConn rt.listenFd | break
        rt ← rt.admit { fd }
        rt := { rt with acceptAfter := none }
        events := events ++ [.connected fd.toNat]
      catch err =>
        if rt.acceptAfter.isNone then
          report s!"linger: client admission paused; retrying: {err}"
        rt := { rt with acceptAfter := some ((← monotonicMs) + acceptRetryMs) }
        break
  if revs[1]! &&& ready != 0 then
    rt ← rt.listen
  let (rt', items) ← rt.takeItems
  rt := rt'
  let (output, ended) := items.span fun e => (e.ends true).isNone
  events := events ++ output
  if revs[3]! &&& ready != 0 then
    Writers.hear
  let mut idx := 4
  for c in polled do
    let r := revs[idx]!
    idx := idx + 1
    let some current := rt.conn? c.fd | continue
    if current.closing then
      if r &&& (POLLHUP ||| POLLERR) != 0 then
        rt ← rt.closeConn c.fd
      continue
    let hungUp := r &&& (POLLHUP ||| POLLERR) != 0 && !current.reads
    let current :=
      if hungUp then { current with box := Session.outbox.owing .empty false } else current
    if hungUp then
      rt := rt.setConn current
    if r &&& ready != 0 && !Session.framer.holds current.framer && !waiting then
      let received ←
        try
          read c.fd 65536
        catch _ =>
          pure none
      match received with
      | some bs =>
        if bs.size > 0 then
          rt := rt.setConn { current with framer := Session.framer.take current.framer bs.toList }
      | none =>
        rt ← rt.closeConn c.fd
        events := events ++ [.closed c.fd.toNat]
    if let some current := (rt.conn? c.fd).filter (·.reads) then
      let (framer, released) := Session.framer.release current.framer c.fd.toNat
      rt := rt.setConn { current with framer }
      events := events ++ released
  let mut heard := rt.stops
  rt := { rt with stops := [] }
  if rt.signals.isSome && revs[2]! &&& ready != 0 then
    if let .ok bytes← (signalRead (rt.signals.getD closedFd)).toBaseIO then
      heard := heard ++ bytes.toList
  let (fenced, told) := P.endOfRound (P.stopOf heard) ended
  if fenced then
    for c in rt.conns do
      if !c.closing then
        let received ←
          try
            read c.fd 65536
          catch _ =>
            pure none
        let (framer, fences) :=
          Session.framer.fences c.framer c.fd.toNat [(received.getD ByteArray.empty).toList]
        rt := rt.setConn { c with framer }
        events := events ++ fences
  return (rt, events ++ told)

def notedCap (base : Nat) : Nat := min 1048576 (max 262144 (base / 2))

def settle (rt : Rt M) : IO (Rt M) := do
  let note := if rt.stepped.isEmpty then .empty else Session.eventNotes.note rt.stepped.toList
  let round := { rt.round with note }
  let asked := rt.nudged
  let mut rt :=
    { rt with
      round := {}, stepped := #[], nudged := false }
  if !rt.said || round != {} || asked then
    rt ← rt.say (.round round)
    unless note.isEmpty do
      rt :=
        { rt with
          noted := (rt.noted.1 + note.size, rt.noted.2),
          packing :=
            rt.packing.map fun (task, rounds, bytes) => (task, rounds + 1, bytes + note.size) }
    rt := { rt with said := true }
  if rt.lost then
    return rt
  let now ← monotonicMs
  let standing := rt.standing
  for c in rt.conns do
    if c.ready standing then
      match ← flushConn rt.paint now standing c with
      | none =>
        rt ← rt.closeConn c.fd
        if !c.closing then
          rt := { rt with failed := rt.failed ++ [c.fd.toNat] }
      | some c =>
        rt := rt.setConn c
    if let some c := rt.conn? c.fd then
      if c.closing && (!c.pending || c.closeBy.any (now ≥ ·)) then
        rt ← rt.closeConn c.fd
  let screen := M.screen rt.st
  let marked (c : Conn) : Conn :=
    { c with box := Session.outbox.mark Session.Outbox.limits now c.box screen }
  rt := { rt with conns := rt.conns.map marked }
  return rt

def rebase (rt : Rt M) : IO (Rt M) := do
  if rt.recorded || rt.lost then
    return rt
  match rt.packing with
  | some (task, rounds, bytes) =>
    unless ← IO.hasFinished task do
      return rt
    let rt := { rt with packing := none }
    let some packed := task.get | return rt
    return { (← rt.say (.base rounds packed)) with noted := (bytes, packed.size) }
  | none =>
    if rt.noted.1 < notedCap rt.noted.2 then
      return rt
    let pack : IO (Option ByteArray) := IO.lazyPure fun _ => M.pack rt.st rt.world
    let task ←
      match ← (Os.Shell.dedicated "the session's packing" pack).toBaseIO with
      | .ok task =>
        pure (task.map (·.toOption.join))
      | .error _ =>
        pure (Task.pure (← pack))
    return { rt with packing := some (task, 0, 0) }

private def refuse (rt : Rt M) (id : Nat) (why : String) : IO (Rt M) := do
  let (rt, events) ← runEffect rt (.send id (.err why.toUTF8.toList))
  pump rt events

private def owedOf (paint : Replay.Cache) (now : Nat) (at? : Option Terminal.Vt.Vt) (c : Conn) :
    IO (Option (List UInt8)) := do
  let mut chunks : Array (List UInt8) := #[]
  let mut box := c.box
  repeat
    chunks := chunks.push (Session.outbox.pending box).toList
    box := Session.outbox.advance box (Session.outbox.pending box).size
    match Session.outbox.fill now at? (Replay.nextWith paint Linger.Session.outputChunk) box with
    | none =>
      break
    | some next =>
      box := next
  return if Session.outbox.busy box then none else some chunks.toList.flatten

private def upgradeBlocked (rt : Rt M) : Option String :=
  if rt.exiting || rt.ended then some "the session is ending"
  else
    if rt.conns.any (Session.framer.holds ·.framer) then
      some "a connection's requests are still being answered; try again"
    else
      if rt.conns.any (!·.framer.decoder.buf.isEmpty) then
        some "a connection's request is on its way; try again"
      else none

def notAbsolute (exe : String) : String := s!"the binary's path {exe} is not absolute"

private def upgradeTo (id : String) (rt : Rt M) (asker : Nat) (exe : String)
    (answered : Except String ByteArray) : IO (Rt M × String) := do
  if let some why := upgradeBlocked rt then
    return (rt, why)
  let formats ←
    match answered with
    | .error why =>
      return (rt, s!"{exe} {why}, so the session keeps running")
    | .ok answer =>
      match Linger.Session.process.readFormats answer with
      | some formats =>
        pure formats
      | none =>
        return (rt, s!"{exe} names no handoff format, so the session keeps running")
  unless Linger.Session.process.proceeds (some formats) do
    let why :=
      s!"{exe} reads handoff formats {formats}, not format {Linger.Session.Handoff.version}, so \
        the session keeps running"
    return (rt, why)
  let mut conns : List Linger.Session.Handoff.Conn := []
  let now ← monotonicMs
  for c in rt.conns do
    let some owed :=
      ←
        owedOf rt.paint now rt.standing
            c | return (rt, "a client's repaint waits for the program to end a string; try again")
    conns := conns ++ [{ fd := c.fd.toNat, owed, closeBy := c.closeBy }]
  let signals :=
    match rt.signals, rt.signalWrite with
    | some sigRead, some sigWrite => (sigRead.toNat, sigWrite.toNat)
    | _, _ => (0, 0)
  let world : Linger.Session.Handoff.World :=
    { rt.world with
      signals, conns, asker }
  let some packed := M.pack rt.st world | return (rt, "the session is ending")
  let mut rt ← (← rt.say (.base 0 packed)).say .pause
  rt :=
    { rt with
      marked := false, packing := none, noted := (0, packed.size) }
  while !rt.marked && !rt.lost do
    rt ← rt.listen
  if rt.lost then
    return (rt, "the session is ending")
  let keep := ((Linger.Session.process.kept world).map UInt32.ofNat).toArray.push rt.chan
  let why ←
    try
      execImage exe (rt.childArgs ++ Session.talk.begins id rt.chan.toNat true).toArray keep
      pure "returned from its exec"
    catch err =>
      pure s!"could not replace the daemon: {err}"
  rt ← rt.say (.here rt.exe)
  return ({ rt with
        items := .none, said := false },
      s!"{exe} {why}, so the session keeps running")

private def upgradeAsked (id : String) (rt : Rt M) : IO (Rt M) := do
  let (asker, exe) :: others := rt.upgrades | return rt
  let mut rt := { rt with upgrades := [(asker, exe)] }
  for (other, _) in others do
    rt ← refuse rt other "another upgrade is under way"
  unless others.isEmpty do
    rt ← settle rt
  let refused (rt : Rt M) (why : String) : IO (Rt M) := do
    reportNamed id "linger: session '" s!"' did not upgrade: {why}"
    settle
        (←
          refuse
              { rt with
                upgrades := [], probing := none }
              asker why)
  let some exe :=
    String.fromUTF8? exe.toByteArray | return (← refused rt "the binary's path is not text")
  unless exe.startsWith "/" do
    return (← refused rt (notAbsolute exe))
  if rt.exiting || rt.ended then
    return (← refused rt "the session is ending")
  let some probe :=
    rt.probing | return { rt with probing := some (← Writers.probe exe #["__handoff-formats"]) }
  unless ← rt.replacing do
    return (← settle rt)
  if rt.conns.any fun c => Session.framer.holds c.framer && c.reads then
    return (← settle rt)
  let answered :=
    match probe.get with
    | .ok answered => answered
    | .error err => .error s!"cannot be run: {err}"
  let (rt', why) ← upgradeTo id rt asker exe answered
  refused rt' why

def waitAgainMs : Nat := 1000

def crowded : String := s!"{Linger.Session.maxClients / 2} clients already watch this session"

private def letGo (now : Nat) (rt : Rt M) : IO (Rt M) := do
  let peers := M.peers rt.st
  let gone := Linger.Session.process.lets peers
  if rt.exiting || gone.isEmpty then
    return rt
  let watches (id : Nat) : Bool := peers.any fun peer => peer.id == id && peer.attached
  let refused (box : Outbox.Box) : Outbox.Box :=
    let box := Session.outbox.owing (Session.outbox.pending box) true
    (Session.outbox.send outbufCap box (.err crowded.toUTF8.toList)).getD box
  let closing (c : Conn) : Conn :=
    let id := c.fd.toNat
    if !gone.contains id then c
    else
      { c with
        box := if watches id then refused c.box else c.box
        framer := Session.framer.start, closeBy := some now }
  pump
      { rt with
        conns := rt.conns.map closing, letAt := if gone.all watches then rt.letAt else some now }
      (gone.map Event.closed)

private def endedRound (limitMs : Option Nat) (rt : Rt M) : IO (Rt M) := do
  let (rt, events) ← pollRound rt limitMs
  let now ← monotonicMs
  let events ← observing rt events
  let stepped ← settle (← letGo now (← pump { rt with exiting := false } (events ++ [.tick now])))
  let (rt, _) ← collectAll { stepped with exiting := true }
  return { rt with rounds := ← rt.rounds.after }

def drain (rt : Rt M) : IO (Rt M) := do
  let mut rt := rt
  for c in rt.conns do
    rt := (← runEffect rt (.close c.fd.toNat)).1
  let gone := (M.peers rt.st).map fun peer => Event.closed peer.id
  rt ← settle (← pump { rt with exiting := false } gone)
  rt := { rt with exiting := true }
  let deadline := (← monotonicMs) + Linger.Session.process.drainTimeoutMs
  while !rt.lost && rt.conns.any (·.closeBy.any (· ≤ deadline)) do
    rt ← endedRound none rt
  return rt

private def Rt.passing (rt : Rt M) (events : List Event) (now : Nat) : Rt M :=
  let wrote : List UInt8 :=
    events.flatMap fun
      | .ptyOut bytes => bytes
      | _ => []
  { rt with
    wroteAt := if wrote.isEmpty then rt.wroteAt else now,
    offer := rt.offer.bind (Linger.Session.Offer.still (M.screen rt.st) wrote) }

private def offering (rt : Rt M) : IO (Rt M) := do
  let some due := rt.offer | return rt
  if rt.exiting then
    return rt
  let (offered, offer) := Session.offer.next (M.screen rt.st) (M.peers rt.st) due
  let rt := { rt with offer }
  let some (id, bytes) := offered | return rt
  let (rt, events) ← runEffect rt (.send id (.offer bytes))
  pump rt events

def heldLine (running : Bool) : String :=
  if running then "' holds its name until its program has ended"
  else "' holds its name until its last writes are over"

private def release (id : String) (rt : Rt M) : IO (Rt M) := do
  let written (rt : Rt M) : Bool := (Linger.Session.process.fenceDecides .release rt.stands).isSome
  let mut rt ← (← drain rt).askDue
  let heldTo := (rt.letAt.map (· + 2 * waitAgainMs)).getD 0
  let over (rt : Rt M) (now : Nat) : Bool := rt.lost || rt.ended && written rt && now ≥ heldTo
  let mut now ← monotonicMs
  let lateAt := now + Linger.Session.process.lateMs
  let mut told := false
  while !over rt now do
    while !over rt now do
      if !told && now ≥ lateAt then
        reportNamed id "linger: session '" (heldLine !rt.ended)
        told := true
      let dues := (if told then [] else [lateAt]) ++ [heldTo].filter (now < ·)
      rt ← endedRound (dues.min?.map (· - now)) rt
      now ← monotonicMs
    rt ← drain rt
  return rt

def run (id : String) (rt : Rt M) : IO Unit := do
  let mut rt ← publish (← settle rt) (← monotonicMs)
  while !rt.exiting && !rt.lost do
    let (polled, events) ← pollRound rt
    let events ← observing polled events
    let now ← monotonicMs
    rt := polled
    unless events.isEmpty && (M.wake rt.st).all (now < ·) do
      rt ← letGo now (← offering (← pump (rt.passing events now) (events ++ [.tick now])))
    rt ← upgradeAsked id (← settle rt)
    rt ← publish (← rebase rt) now
    rt := { rt with rounds := ← rt.rounds.after }
  unless rt.lost do
    rt ← release id rt
  for fd in ← rt.owned.modifyGet fun fds => (fds, []) do
    close fd
  if rt.lost && !rt.recorded then
    report "linger: the session's holder ended before its session did; saving it to resume"
    rt ← rt.saveNow
  rt ← finishSaves rt
  for ended in ← rt.records.finish "the session's record" do
    if let .error err := ended then
      report s!"linger: writing the session's record failed: {err}"
  rt ← rt.askDue
  for ended in ← rt.finals.finish "the session's final screen" do
    if let .error err := ended then
      report s!"linger: {err}"

end Linger.Session.Shell.Daemon
