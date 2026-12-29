module

import Os.CoreCode.Write
import Os.WorldCode
import Std.Sync.Mutex
public import Linger.Session.CoreCode.Attach -- shake: keep
import Linger.Session.CoreCode.Buf
public import Linger.Session.CoreCode.Wire -- shake: keep
public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Vt
import Linger.Os.CoreCode.Env
import Terminal.CoreCode.Replay
import Terminal.CoreCode.Title
import Terminal.CoreCode.Render
import Linger.Target.CoreCode.Remote
import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreSpec
import Linger.Display.CoreCode.Status
import Linger.Session.CoreCode.Hold
import Linger.Session.CoreCode.Process
import Linger.Session.WorldCode.Paths

public section

namespace Linger.Session.Shell.Client

open Os.Shell
open Linger.Session.Wire (Msg Decoder)
open Linger.Session.Buf (Buf)

private def connectTo (path : String) : IO (Except Os.Connect.Failure UInt32) := do
  let connected ← unixConnect path true
  if let .ok fd := connected then
    try
      Paths.checkSpelling path
    catch err =>
      close fd
      throw err
  return connected

def reach (id : String) : IO (Except Os.Connect.Failure UInt32) := do
  connectTo (← Paths.socketPath id)

def openLine (id : String) : IO (Except Os.Connect.Failure UInt32) := do
  connectTo (← Paths.keysPath id)

def queued (failure : Os.Connect.Failure) : Bool :=
  Linger.Session.process.again (Linger.Session.process.unreached failure)

def knock (opening : IO (Except Os.Connect.Failure UInt32)) : IO Unit := do
  if let .ok (.ok fd)← opening.toBaseIO then
    discard <| (close fd).toBaseIO

def unknocked (now : Nat) : Nat × Nat := (0, now + Linger.Session.process.knocks 0)

def knockDue (knocks : IO.Ref (Nat × Nat)) (now : Nat)
    (opening : IO (Except Os.Connect.Failure UInt32)) : IO Unit := do
  let (knocked, due) ← knocks.get
  if due ≤ now then
    knocks.set (knocked + 1, now + Linger.Session.process.knocks (knocked + 1))
    knock opening

structure Waiting where
  due : IO.Ref (Option Nat)
  quiet : Nat := 0
  tell : IO Unit := pure ()
  stopAt : Option Nat := none
  left : Option UInt32 := none
  id : Option String := none
  knocks : IO.Ref (Nat × Nat)

def Waiting.quietly (stopAt : Option Nat) (id : Option String := none) : IO Waiting := do
  return { due := ← IO.mkRef none, stopAt, id, knocks := ← IO.mkRef (unknocked (← monotonicMs)) }

def Waiting.renew (w : Waiting) : IO Unit := do
  let now ← monotonicMs
  w.due.modify (·.map fun _ => now + w.quiet)
  w.knocks.set (unknocked now)

private def Waiting.next (w : Waiting) : IO (Option Nat) := do
  let now ← monotonicMs
  if (← w.due.get).any (· ≤ now) then
    w.due.set none
    w.tell
  let mut knocksAt := none
  if let some id := w.id then
    if w.stopAt.all (now < ·) then
      knockDue w.knocks now (openLine id)
    knocksAt := some (← w.knocks.get).2
  return ((← w.due.get).toList ++ w.stopAt.toList ++ knocksAt.toList).min?.map (· - now)

def Waiting.ready (w : Waiting) (fd event : UInt32) : IO Bool := do
  let fds := #[fd] ++ w.left.toArray
  let events := #[event] ++ w.left.toArray.map fun _ => POLLIN
  repeat
    let left := (← w.next).map fun ms => Int32.ofNat (min ms 0x7FFFFFFF)
    let revs ← poll fds events (left.getD (-1))
    if (revs[0]?.getD 0) != 0 then
      return true
    if (revs[1]?.getD 0) != 0 || w.stopAt.any (· ≤ (← monotonicMs)) then
      return false
  return false

def askAgainMs : Nat := 20

def Waiting.again (w : Waiting) : IO Bool := do
  let left := min askAgainMs ((← w.next).getD askAgainMs)
  let gone ← poll w.left.toArray (w.left.toArray.map fun _ => POLLIN) (Int32.ofNat left)
  return gone.all (· == 0) && w.stopAt.all ((← monotonicMs) < ·)

inductive Ending where
  | outcome (outcome : Linger.Session.Outcome)
  | saved (signal : UInt8)
  deriving Repr, Inhabited

def Ending.describe : Ending → String
  | .outcome (.exited code) => s!"status {code}"
  | .outcome (.signaled signal) => s!"killed by signal {signal}"
  | .outcome .unknown => "outcome unknown"
  | .saved signal => s!"saved: signal {signal} stopped its daemon"

inductive Drained where
  | done
  | exited (ending : Ending)
  | refused (why : String)
  | lost (why : String)
  | silent

def replyText (fallback : String) (bytes : List UInt8) : String :=
  Linger.Target.Remote.scrub (String.fromUTF8? (ByteArray.mk bytes.toArray) |>.getD fallback)

def replySilenceMs : Int32 := Int32.ofNat Linger.Session.process.replyMs

private def drainReplies (fd : UInt32) (untilDone : Bool) (sink : ByteArray → IO Unit)
    (waiting : Waiting) : IO Drained := do
  let mut dec : Decoder := Linger.Session.wire.start
  waiting.renew
  repeat
    unless ← waiting.ready fd POLLIN do
      return .silent
    let received ←
      try
        read fd 65536
      catch _ =>
        pure none
    match received with
    | none =>
      return .lost "connection lost"
    | some bs =>
      if bs.isEmpty then
        continue
      waiting.renew
      let (dec', msgs) := Linger.Session.wire.feed dec bs.toList
      dec := dec'
      if Linger.Session.wire.failed dec then
        return .lost "invalid response from daemon"
      for m in msgs do
        match m with
        | .output payload | .infoReply payload =>
          sink (ByteArray.mk payload.toArray)
        | .ended outcome =>
          return .exited (.outcome outcome)
        | .saved signal =>
          return .exited (.saved signal)
        | .done =>
          if untilDone then
            return .done
        | .err msg =>
          return .refused (replyText "request refused" msg)
        | _ =>
          pure ()

private def writeWithin (fd : UInt32) (bytes : ByteArray) (waiting : Waiting) :
    IO (Option Drained) := do
  let mut off : Nat := 0
  waiting.renew
  repeat
    let wrote ←
      try
        write fd bytes (USize.ofNat off)
      catch _ =>
        pure .gone
    match Os.Write.next bytes.size off wrote with
    | .write to =>
      off := to
      waiting.renew
    | .await =>
      unless ← waiting.ready fd POLLOUT do
        return some .silent
    | .done =>
      return none
    | .gone =>
      return some (.lost "connection lost")
  return none

def sendMsg (fd : UInt32) (m : Msg) : IO Unit := do
  let waiting ← Waiting.quietly (some ((← monotonicMs) + Linger.Session.process.replyMs))
  let frame := ByteArray.mk (Linger.Session.wire.encode m).toArray
  if let some ended← writeWithin fd frame waiting then
    match ended with
    | .lost why =>
      throw (IO.userError why)
    | _ =>
      throw (IO.userError "the daemon took nothing written to it in time")

private def lineCount (fd : UInt32) (waiting : Waiting) : IO (Option Nat) := do
  let mut said := ByteArray.empty
  waiting.renew
  repeat
    unless ← waiting.ready fd POLLIN do
      return none
    let some more := (← (read fd 64).toBaseIO).toOption.join | return none
    said := said ++ more
    if let some count := Session.talk.answered said then
      return some count
  return none

def typeOn (fd : UInt32) (text : Option ByteArray) (waiting : Waiting) : IO (Nat × Option Nat) := do
  let type (bytes : ByteArray) : IO (Option (Option Nat)) := do
    if (← writeWithin fd bytes waiting).isNone then
      return none
    return some (← lineCount fd waiting)
  let mut total := 0
  let mut closed : Option (Option Nat) := none
  if let some bytes := text then
    total := bytes.size
    closed ← type bytes
  else
    while closed.all (· == some total) do
      let line := if closed.isNone then fd else closedFd
      let revs ← poll #[stdinFd, line] #[POLLIN, POLLIN] (-1)
      if revs[1]! != 0 then
        closed := some (← lineCount fd waiting)
      else if revs[0]! != 0 then
        let some bytes ← read stdinFd 65536 | break
        total := total + bytes.size
        if closed.isNone then
          closed ← type bytes
  if let some count := closed then
    return (total, count)
  discard <| (shutWrite fd).toBaseIO
  return (total, ← lineCount fd waiting)

def oneShotOn (fd : UInt32) (m : Msg) (sink : ByteArray → IO Unit) (waiting : Waiting)
    (untilDone : Bool := true) : IO Drained := do
  let frame := ByteArray.mk (Linger.Session.wire.encode m).toArray
  if let some ended← writeWithin fd frame waiting then
    return ended
  drainReplies fd untilDone sink waiting

def awaitClosed (fd : UInt32) (waiting : Waiting) : IO Unit := do
  repeat
    unless ← waiting.ready fd POLLIN do
      return
    match ← (read fd 65536).toBaseIO with
    | .ok (some _) =>
      continue
    | _ =>
      return

private def owing (rest : Buf) (bytes : ByteArray) : Buf :=
  (Session.queue.offer (Session.queue.owed rest + bytes.size) rest bytes).1

private def writeSome (fd : UInt32) (rest : Buf) : IO (Buf × Bool) := do
  let bytes := Session.queue.pending rest
  let mut taken := 0
  repeat
    let wrote ←
      try
        write fd bytes (USize.ofNat taken)
      catch _ =>
        pure .gone
    match Os.Write.next bytes.size taken wrote with
    | .write to =>
      taken := to
    | .done =>
      return (Session.queue.empty, false)
    | .await =>
      return (Session.queue.advance rest taken, false)
    | .gone =>
      return (Session.queue.advance rest taken, true)
  return (rest, false)

structure Awaits where
  fds : Array (UInt32 × UInt32) := #[]
  ms : Option Nat := none

structure Person where
  connect : IO (Except Os.Connect.Failure UInt32)
  awaits : Attach.Wants → IO Awaits
  did : Array UInt32 → (Attach.Event → IO Unit) → IO Unit
  type : List UInt8 → IO Nat
  tell : List Msg → Terminal.Vt.Parser → IO Nat
  drop : IO Unit := pure ()
  settle : Array UInt32 → (Attach.Event → IO Unit) → IO Awaits := fun _ _ => pure {}

def run (mode : Linger.Session.Mode) (cols rows : UInt32) (person : Person) : IO Attach.End := do
  let client ← IO.mkRef (Session.attach.start mode cols rows)
  let over ← IO.mkRef (none : Option Attach.End)
  let connection ← IO.mkRef (none : Option UInt32)
  let begun ← IO.mkRef (none : Option Buf)
  let step (e : Attach.Event) : IO Unit := do
    let effects ← client.modifyGet fun c => (Session.attach.step c e).swap
    let told :=
      effects.filterMap fun
        | .tell m => some m
        | _ => none
    let mut showed := 0
    unless told.isEmpty do
      showed ← person.tell told (Session.attach.seen (← client.get))
    let mut keyed := 0
    for effect in effects do
      match effect with
      | .type bytes =>
        keyed := keyed + (← person.type bytes)
      | .over why =>
        over.set (some why)
        if let some fd← connection.modifyGet (·, none) then
          close fd
        unless why.shows do
          person.drop
      | .tell _ | .connect =>
        pure ()
    if showed != 0 then
      client.modify fun c => (Session.attach.step c (.showed showed)).1
    if keyed != 0 then
      client.modify fun c => (Session.attach.step c (.keyed keyed)).1
  let push (fd : UInt32) : IO (Option UInt32) := do
    repeat
      let part ← begun.get
      let waits := Session.attach.waits (← client.get)
      let says := if part.isSome then none else waits.head?
      let frame (m : Msg) := owing Session.queue.empty (Linger.Session.wire.encode m).toByteArray
      let some next := part <|> says.map frame | return none
      let (rest, gone) ← writeSome fd next
      let left := Session.queue.owed rest
      if left < Session.queue.owed next then
        if says.isSome then
          step .took
        begun.set (if left > 0 then some rest else none)
      if gone then
        return none
      if left > 0 then
        return some fd
    return none
  try
    while (← over.get).isNone do
      if (← connection.get).isNone then
        match ← person.connect with
        | .ok fd =>
          connection.set (some fd)
          step .joined
        | .error failure =>
          unless queued failure do
            step .gone
            continue
      let fd ← connection.get
      let waits ← fd.bindM push
      let wants := Session.attach.wants (← client.get)
      let reads := wants.hears
      let { fds := theirs, ms } ← person.awaits wants
      let ms := (ms.toList ++ if fd.isNone then [askAgainMs] else []).min?
      let timeout := (ms.map fun ms => Int32.ofNat (min ms 0x7FFFFFFF)).getD (-1)
      let events := (if reads then POLLIN else 0) ||| (if waits.isSome then POLLOUT else 0)
      let ours := if events == 0 then closedFd else fd.getD closedFd
      let fds := theirs.map (·.1)
      let evts := theirs.map (·.2)
      let revs ← poll (fds.push ours) (evts.push events) timeout
      let brought : Option (Option ByteArray) ←
        if reads && revs.back! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
          pure (some (← (read (fd.getD closedFd) 65536).toBaseIO).toOption.join)
        else
          pure none
      let mut done := revs.pop
      if brought.isSome then
        done ← poll fds evts 0
      person.did done step
      match brought with
      | none =>
        pure ()
      | some (some bytes) =>
        unless bytes.isEmpty do
          step (.heard bytes.toList)
      | some none =>
        if let some fd← connection.modifyGet (·, none) then
          close fd
        begun.set none
        step .parted
    let late := (← monotonicMs) + Session.attach.patience
    let mut found : Array UInt32 := #[]
    while (Session.attach.wants (← client.get)).stays do
      let { fds, ms } ← person.settle found step
      unless (Session.attach.wants (← client.get)).stays do
        break
      let now ← monotonicMs
      if late ≤ now then
        step .late
      else
        let wait := min (late - now) (ms.getD (late - now))
        found ← poll (fds.map (·.1)) (fds.map (·.2)) (Int32.ofNat (min wait 0x7FFFFFFF))
    return (← over.get).getD .lost
  finally
    if let some fd← connection.get then
      close fd

def beginningWith {α : Type} (first : UInt32) (again : IO (Except Os.Connect.Failure UInt32))
    (go : IO (Except Os.Connect.Failure UInt32) → IO α) : IO α := do
  let left ← IO.mkRef (some first)
  try
    go do
        if let some fd← left.modifyGet (·, none) then
          return .ok fd
        again
  finally
    if let some fd← left.get then
      close fd

def onKeyboard {α : Type} (id : String)
    (go : Option (IO (Except Os.Connect.Failure UInt32)) → IO α) : IO α := do
  match ← openLine id with
  | .ok fd =>
    beginningWith fd (openLine id) fun line => go (some line)
  | .error failure =>
    go (if queued failure then some (openLine id) else none)

private def detachKeys : List (List UInt8) :=
  [[0x1C], "\x1b[27;5;92~".toUTF8.toList, "\x1b[92;5u".toUTF8.toList, "\x1b[92;5:1u".toUTF8.toList,
    "\x1b[92;5:2u".toUTF8.toList]

private def detachAt : List UInt8 → Nat → Option Nat
  | [], _ => none
  | l@(_ :: rest), i => if detachKeys.any (·.isPrefixOf l) then some i else detachAt rest (i + 1)

private def splitDetach (bs : ByteArray) (enabled : Bool) : ByteArray × Bool :=
  if !enabled then (bs, false)
  else
    match detachAt bs.toList 0 with
    | none => (bs, false)
    | some i => (ByteArray.mk (bs.toList.take i).toArray, true)

structure Sample where
  summary : String
  statuses : List (String × Linger.Display.Status.Attention)
  known : List (String × Nat)
  alerts : List (List UInt8)

def alertCap : Nat := 16

private structure Sampling where
  asked :
    Option (Nat × Option (List (String × Linger.Display.Status.Attention)) × List (String × Nat)) :=
    none
  given : Option (Except IO.Error Sample) := none
  busy : Bool := false
  done : Bool := false

private structure Sampler where
  state : Std.Mutex Sampling
  wake : Std.Condvar

private def Sampler.start
    (sample :
      Nat →
        Option (List (String × Linger.Display.Status.Attention)) →
        List (String × Nat) → IO Sample) :
    IO (Option Sampler) := do
  let state ← Std.Mutex.new ({} : Sampling)
  let wake ← Std.Condvar.new
  let loop : IO Unit := do
    repeat
      let asked ←
        state.atomicallyOnce wake
            (do
              return (← get).done || (← get).asked.isSome)
            do
            let now ← get
            let asked := if now.done then none else now.asked
            set
                { now with
                  asked := none, busy := asked.isSome }
            return asked
      let some (since, previous, known) := asked | return
      let made ← (sample since previous known).toBaseIO
      state.atomically
          (modify fun now =>
            { now with
              given := some made, busy := false })
  match ← (Os.Shell.dedicated "the attach's sampler" loop).toBaseIO with
  | .ok _ =>
    return some { state, wake }
  | .error _ =>
    return none

private def Sampler.ask (s : Sampler) (since : Nat)
    (previous : Option (List (String × Linger.Display.Status.Attention)))
    (known : List (String × Nat)) : IO Unit := do
  s.state.atomically (modify fun now => { now with asked := some (since, previous, known) })
  s.wake.notifyAll

private def Sampler.take (s : Sampler) : IO (Option (Except IO.Error Sample)) :=
  s.state.atomically (modifyGet fun now => (now.given, { now with given := none }))

private def Sampler.stop (s : Sampler) : IO Bool := do
  let busy ←
    s.state.atomically do
        modify fun now => { now with done := true }
        return (← get).busy
  s.wake.notifyAll
  return busy

private initialize left : IO.Ref Bool ←
  IO.mkRef false

def sampling : BaseIO Bool := left.get

private def drained (fd : UInt32) (deadline : Nat) : IO Nat := do
  let mut count := 0
  repeat
    if deadline ≤ (← monotonicMs) then
      break
    let ready ← poll #[fd] #[POLLIN] 100
    if ready[0]! &&& POLLIN == 0 then
      break
    match ← (read fd 65536).toBaseIO with
    | .ok (some bytes) =>
      if bytes.isEmpty then
        break
      count := count + bytes.size
    | _ =>
      break
  return count

structure Reaches where
  view : IO (Except Os.Connect.Failure UInt32)
  ready : IO (Option UInt32) := pure none
  line : Option (IO (Except Os.Connect.Failure UInt32)) := none

private structure Line where
  fd : Option UInt32 := none
  keys : Buf := Session.queue.empty
  over : Option Nat := none

private def Line.close (line : IO.Ref Line) : IO Unit := do
  let { fd, keys, over } ← line.get
  if over.isNone then
    line.set { over := some (Session.queue.owed keys) }
  if let some fd := fd then
    Os.Shell.close fd

private def Line.push (line : IO.Ref Line) (opening : IO (Except Os.Connect.Failure UInt32)) :
    IO Nat := do
  if (← line.get).fd.isNone && (← line.get).over.isNone then
    match ← opening with
    | .ok fd =>
      line.modify ({ · with fd := some fd })
    | .error failure =>
      unless queued failure do
        Line.close line
  let { fd := some fd, keys := held, .. } ← line.get | return 0
  if Session.queue.owed held == 0 then
    return 0
  let (keys, _) ← writeSome fd held
  line.modify ({ · with keys })
  return Session.queue.owed held - Session.queue.owed keys

private structure Tty where
  fd : UInt32
  own : Bool

private def Tty.of (fd : UInt32) : IO Tty := do
  match ← ttyOpenAgain fd with
  | some again =>
    return { fd := again, own := true }
  | none =>
    return { fd, own := false }

private def Tty.close (t : Tty) : IO Unit := do
  if t.own then
    Os.Shell.close t.fd

private def pieceCap : Nat := 512

private def writeOut (t : Tty) (bytes : ByteArray) (stop piece : Nat) (late : Option Nat) :
    IO Nat := do
  let mut sent := 0
  while sent < stop do
    let wait ←
      if let some late := late then
        (late - ·) <$> monotonicMs
      else
        pure 0
    let found ← poll #[t.fd] #[POLLOUT] (Int32.ofNat (min wait 0x7FFFFFFF))
    if found[0]! == 0 then
      if wait == 0 then
        break
      continue
    let most := if t.own then stop - sent else min piece (stop - sent)
    match ← writePiece t.fd bytes sent most with
    | .wrote count =>
      if count == 0 then
        break
      sent := sent + count
    | .full =>
      let some late := late | break
      unless ← nap late askAgainMs do
        break
    | .gone =>
      throw (IO.userError s!"the terminal is gone (fd {t.fd})")
  return sent

private initialize leaving : IO.Ref (Option Nat) ←
  IO.mkRef none

def sayBack (text : String) : IO Unit := do
  let bytes := text.toUTF8
  let limit := (← leaving.get).getD ((← monotonicMs) + Session.attach.patience)
  let errors ← Tty.of stderrFd
  try
    discard <| writeOut errors bytes bytes.size 1 (some limit)
  finally
    errors.close

private structure Screen where
  bytes : Buf := Session.queue.empty
  before : Nat := 0
  extra : Nat := 0
  cut : Bool := false

private def Screen.owed (s : Screen) : Nat := Session.queue.owed s.bytes

private def Screen.waits (s : Screen) (fd : UInt32) : UInt32 × UInt32 :=
  (if s.owed == 0 then closedFd else fd, POLLOUT)

private def Screen.offer (s : Screen) (more : ByteArray) (own : Bool) : Screen :=
  if own then
    { s with
      bytes := owing s.bytes more, before := s.owed, extra := more.size }
  else { s with bytes := owing s.bytes more }

private def Screen.took (s : Screen) (count : Nat) : Screen × Nat :=
  let first := min count s.before
  let own := min (count - first) s.extra
  ({ s with
      bytes := Session.queue.advance s.bytes count, before := s.before - first,
      extra := s.extra - own },
    count - own)

private def Screen.drop (s : Screen) : Screen := { cut := s.cut || s.owed != 0 }

private def Screen.push (screen : IO.Ref Screen) (out : Tty) : IO Nat := do
  let s ← screen.get
  if s.owed == 0 then
    return 0
  let sent ← writeOut out (Session.queue.pending s.bytes) (min s.owed Attach.readCap) pieceCap none
  if sent == 0 then
    return 0
  screen.modifyGet fun s => (s.took sent).swap

private structure Shows where
  seen : Terminal.Vt.Parser := .of (Terminal.Vt.Vt.init 1 1)
  drew : Bool := false
  stale : Bool := false
  saves : Bool × Bool := (false, false)
  summary : String := ""
  alerts : List (List UInt8) := []
  previous : Option (List (String × Linger.Display.Status.Attention)) := none
  known : List (String × Nat) := []
  due : Option Nat := some 0

private def Shows.told (s : Shows) (messages : List Msg) (shown : List UInt8)
    (seen : Terminal.Vt.Parser) : Shows :=
  let flags :=
    messages.filterMap fun
      | .saving failed late => some (failed, late)
      | _ => none
  let saves := flags.getLast?.getD s.saves
  { s with
    seen, saves, drew := s.drew || !shown.isEmpty,
    stale := s.stale || !shown.isEmpty || saves != s.saves }

private def Shows.sampled (s : Shows) (made : Except IO.Error Sample) (due : Nat) : Shows :=
  let (s, summary) :=
    match made with
    | .ok made =>
      ({ s with
          previous := some made.statuses, known := made.known,
          alerts := (s.alerts ++ made.alerts).take alertCap },
        made.summary)
    | .error _ => (s, String.singleton (Linger.Display.status.icon .unknown))
  { s with
    summary, stale := s.stale || summary != s.summary, due := some due }

private def Shows.sample (shows : IO.Ref Shows) (sampler : Sampler) (since : Nat) : IO Unit := do
  if (← shows.get).due.isNone then
    if let some made← sampler.take then
      let due := (← monotonicMs) + 1000
      shows.modify (·.sampled made due)
  let now ← shows.get
  if now.due.any (· ≤ (← monotonicMs)) then
    sampler.ask since now.previous now.known
    shows.modify ({ · with due := none })

private def Shows.dress (shows : IO.Ref Shows) (name : String) (screen : IO.Ref Screen) : IO Unit :=
  do
  if (← screen.get).extra != 0 then
    return
  let now ← shows.get
  let title :=
    if now.drew && now.stale then
      Terminal.Title.update now.seen
        (Linger.Display.listing.compose name now.seen.windowTitle
          (Linger.Display.listing.attention now.summary now.saves.1 now.saves.2)
          Terminal.Title.maxChars)
    else []
  let alerts := if now.seen.atBoundary then now.alerts else []
  let own := title ++ alerts.flatten
  unless own.isEmpty do
    shows.modify fun s =>
        { s with
          stale := s.stale && title.isEmpty, alerts := if alerts.isEmpty then s.alerts else [] }
    screen.modify (·.offer own.toByteArray true)

private def converse (name : String) (reaches : Reaches) (sampler : Option Sampler)
    (readOnly : Bool) (unsent : Nat → IO Unit) : IO (Except UInt8 Attach.End) :=
  watching handbackSignals Except.error fun stops => do
    let detachEnabled := Linger.Os.Env.detachEnabled readOnly (← IO.getEnv "LINGER_NO_DETACH_KEY")
    let mode : Linger.Session.Mode := if readOnly then .readOnly else .writable
    let (cols, rows) ← winsizeGet stdinFd
    let width ← IO.mkRef cols.toNat
    let shows ← IO.mkRef ({} : Shows)
    let screen ← IO.mkRef ({} : Screen)
    let line ← IO.mkRef ({ over := if reaches.line.isSome then none else some 0 } : Line)
    let unkeyed ← IO.mkRef false
    let knocks ← IO.mkRef (unknocked 0)
    let room ← IO.mkRef 0
    let heldBack ← IO.mkRef false
    let untaken ← IO.mkRef 0
    leaving.set none
    let saved ← termRaw stdinFd
    let input ← Tty.of stdinFd
    let output ← Tty.of stdoutFd
    let why ←
      try
        let since ← monotonicMs
        let push : IO Nat := (reaches.line.map (Line.push line)).getD (pure 0)
        let takes (found : UInt32) (say : Attach.Event → IO Unit) : IO Unit := do
          if found &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
            Line.close line
          else
            let count ← push
            if count != 0 then
              say (.keyed count)
          if (← line.get).over.isSome && !(← unkeyed.get) then
            unkeyed.set true
            knocks.set (unknocked (← monotonicMs))
            say .unkeyed
          let count ← Screen.push screen output
          if count != 0 then
            say (.showed count)
        discard push
        let why ←
          run mode cols rows
              { connect := do
                  knocks.set (unknocked (← monotonicMs))
                  reaches.view
                awaits := fun wants => do
                  if let some s := sampler then
                    Shows.sample shows s since
                  Shows.dress shows name screen
                  room.set wants.keys
                  if wants.keys == 0 then
                    heldBack.set true
                  let { fd, keys, over } ← line.get
                  let typed := if wants.keys == 0 then 0 else POLLIN
                  let taken := if Session.queue.owed keys == 0 then POLLIN else POLLIN ||| POLLOUT
                  let ready := (← reaches.ready).getD closedFd
                  let opening := reaches.line.isSome && fd.isNone && over.isNone
                  let roundMs := 200
                  return {
                      fds :=
                        #[(input.fd, typed), (fd.getD closedFd, taken),
                          (← screen.get).waits output.fd, (ready, POLLIN)],
                      ms := some (if opening then askAgainMs else roundMs) }
                did := fun found say => do
                  if (← stops.came).isSome then
                    say .left
                    return
                  let size ← winsizeGet stdinFd
                  width.set size.1.toNat
                  say (.sized size.1 size.2)
                  if found[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
                    let bytes ←
                      if (← room.get) == 0 then
                        pure none
                      else
                        read input.fd (USize.ofNat (← room.get))
                    let (typed, leaves) :=
                      (bytes.map (splitDetach · detachEnabled)).getD (.empty, true)
                    unless typed.isEmpty do
                      say (.typed typed.toList)
                    if leaves then
                      say .left
                  takes found[1]! say
                  if let some opening := reaches.line then
                    if ← unkeyed.get then
                      knockDue knocks (← monotonicMs) opening
                type := fun bytes => do
                  line.modify fun l =>
                      if l.over.isSome then l else { l with keys := owing l.keys bytes.toByteArray }
                  push
                tell := fun messages seen => do
                  let shown := Linger.Session.Wire.shown messages
                  shows.modify (·.told messages shown seen)
                  if shown.isEmpty then
                    return 0
                  screen.modify (·.offer (ByteArray.mk shown.toArray) false)
                  Screen.push screen output
                drop := screen.modify Screen.drop
                settle := fun found say => do
                  takes (found[0]?.getD 0) say
                  let { fd, keys, over } ← line.get
                  let held := Session.queue.owed keys != 0
                  let opening := held && reaches.line.isSome && fd.isNone && over.isNone
                  return {
                      fds :=
                        #[(if held then fd.getD closedFd else closedFd, POLLIN ||| POLLOUT),
                          (← screen.get).waits output.fd],
                      ms := if opening then some askAgainMs else none } }
        let { keys, over, .. } ← line.get
        untaken.set (over.getD (Session.queue.owed keys))
        pure why
      finally
        try
          let limit := (← monotonicMs) + Session.attach.patience
          leaving.set (some limit)
          let cut ← screen.modifyGet fun s => (s.drop.cut, s.drop)
          let leave :=
            (Terminal.Render.leaveFrom (!cut && (← shows.get).seen.atBoundary)
                (← width.get)).toByteArray
          discard <| writeOut output leave leave.size pieceCap (some limit)
        finally
          try
            if ← heldBack.get then
              let held ← drained input.fd ((← monotonicMs) + Linger.Session.process.replyMs)
              untaken.modify (· + held)
          finally
            if let some fd := (← line.get).fd then
              close fd
            input.close
            output.close
            termRestore stdinFd saved
    let told ← untaken.get
    if told > 0 then
      unsent told
    return .ok why

def attach (name : String) (reaches : Reaches)
    (sample :
      Nat →
        Option (List (String × Linger.Display.Status.Attention)) → List (String × Nat) → IO Sample)
    (readOnly : Bool := false) (unsent : Nat → IO Unit := fun _ => pure ()) :
    IO (Except UInt8 Attach.End) := do
  let sampler ← Sampler.start sample
  try
    converse name reaches sampler readOnly unsent
  finally
    if let some s := sampler then
      if ← s.stop then
        left.set true

def viewSaved (name : String) (snapshot : Terminal.Vt.Vt) (status : Linger.Display.Status.Status) :
    IO (Except UInt8 Unit) :=
  watching handbackSignals Except.error fun stops => do
    let lastWidth ← IO.mkRef 0
    let screen ← IO.mkRef ({} : Screen)
    leaving.set none
    let saved ← termRaw stdinFd
    let output ← Tty.of stdoutFd
    let sizes ← resizes
    try
      let mut lastSize : Option (UInt32 × UInt32) := none
      let mut due := true
      while true do
        let resized ← sizes.came
        let size ← winsizeGet stdinFd
        lastWidth.set size.1.toNat
        if resized || !sizes.heard && lastSize != some size then
          due := true
        discard <| Screen.push screen output
        if due && (← screen.get).owed == 0 then
          let cols := if size.1 == 0 then snapshot.colCount else size.1.toNat
          let rows := if size.2 == 0 then snapshot.rowCount else size.2.toNat
          let view :=
            if snapshot.colCount == cols && snapshot.rowCount == rows then snapshot
            else snapshot.resize cols rows
          let mut repaint := Terminal.Replay.start view
          repeat
            match Terminal.Replay.next 65536 repaint with
            | none =>
              break
            | some (bytes, next) =>
              if !bytes.isEmpty then
                screen.modify (·.offer bytes.toByteArray false)
              repaint := next
          let title :=
            Linger.Display.listing.compose name view.windowTitle
              (String.singleton (Linger.Display.status.icon status.state)) Terminal.Title.maxChars
          screen.modify (·.offer (Terminal.Title.update (.of view) title).toByteArray false)
          lastSize := some size
          due := false
          discard <| Screen.push screen output
        let (room, events) := (← screen.get).waits output.fd
        let ready ← poll #[stdinFd, room] #[POLLIN, events] 200
        if let some signal← stops.came then
          return .error signal
        if ready[0]! &&& POLLNVAL != 0 then
          throw (IO.userError "viewer input descriptor became invalid")
        if ready[0]! &&& (POLLIN ||| POLLHUP ||| POLLERR) != 0 then
          match ← read stdinFd 65536 with
          | none =>
            return .ok ()
          | some bytes =>
            if (splitDetach bytes true).2 then
              return .ok ()
      return .ok ()
    finally
      sizes.stop
      try
        let limit := (← monotonicMs) + Session.attach.patience
        leaving.set (some limit)
        let cut ← screen.modifyGet fun s => (s.drop.cut, s.drop)
        let leave := (Terminal.Render.leaveFrom (!cut) (← lastWidth.get)).toByteArray
        discard <| writeOut output leave leave.size pieceCap (some limit)
      finally
        output.close
        termRestore stdinFd saved

end Linger.Session.Shell.Client
