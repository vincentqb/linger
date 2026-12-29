module

import Os.WorldCode
public import Linger.Session.CoreSpec.Hold
public import Linger.Session.CoreCode.Buf
public import Linger.Session.CoreCode.Hold
import Os.CoreCode.Write
import Linger.Session.CoreCode.Process
import Linger.Session.WorldCode.Daemon.Writers

public section

namespace Linger.Session.Shell.Daemon

open Os.Shell (POLLIN POLLOUT POLLERR POLLHUP closedFd close setNonblock read poll write accept
  socketPair signalGroup signalChild sigcont signalRead peekNohang reapNohang monotonicMs
  spawnKeeping spawnReport ptyPeer noCore nap)
open Linger.Session (Event Outcome)
open Linger.Session.Buf (Buf)

structure Streak where
  since : Nat
  napped : Nat
  count : Nat
  told : Bool

structure Rounds where
  failure : Option String := none
  streak : Option Streak := none
  told : Option Nat := none
  untold : Nat := 0

def Rounds.fails (r : Rounds) (what : String) : Rounds :=
  { r with failure := r.failure <|> some what }

private def roundsText (n : Nat) : String :=
  if n == 1 then "1 failed round" else s!"{n} failed rounds"

def Rounds.ends (r : Rounds) : IO (Rounds × Option Nat) := do
  let P := Linger.Session.process
  let some err := r.failure |
    do
      if let some streak := r.streak then
        if streak.told then
          report s!"linger: the session's loop runs again after {roundsText streak.count}"
      return ({ r with streak := none }, none)
  let now ← monotonicMs
  let since := (r.streak.map (·.since)).getD now
  if Linger.Session.Failures.givesUp P since now then
    throw (IO.userError s!"the session's loop failed for {now - since} ms: {err}")
  let untold := r.untold + 1
  let tell := Linger.Session.Failures.tells P r.told now
  if tell then
    let more := if untold == 1 then "" else s!" ({untold} failed since the line before)"
    report s!"linger: a round of the session's loop failed, and it tries again{more}: {err}"
  let napped := Linger.Session.Failures.nap P (r.streak.map (·.napped))
  let streak : Streak :=
    { since, napped, count := (r.streak.map (·.count)).getD 0 + 1,
      told := tell || r.streak.any (·.told) }
  return ({ failure := none, streak := some streak, told := if tell then some now else r.told,
            untold := if tell then 0 else untold },
      some (now + napped))

def Rounds.after (r : Rounds) : IO Rounds := do
  let (r, due) ← r.ends
  if let some due := due then
    discard <| nap due (due - (← monotonicMs))
  return r

def acceptRetryMs : Nat := 1000

def takeConn (fd : UInt32) : IO (Option UInt32) := do
  let taken ← accept fd
  if taken < 0 then
    return none
  let conn := taken.toUInt64.toUInt32
  try
    setNonblock conn
  catch err =>
    close conn
    throw err
  return some conn

private def programEnd (pid : UInt32) : IO (Option Outcome) := do
  match ← peekNohang pid with
  | .running =>
    return none
  | .exited code =>
    return some (.exited code)
  | .signaled signal =>
    return some (.signaled signal)
  | .unreapable =>
    return some .unknown

structure Holding where
  id : String
  own : String
  kept : Session.holder.State
  ptyFd : UInt32
  program : UInt32
  signals : Option UInt32 := none
  notifyFd : Option UInt32 := none
  keysFd : Option UInt32 := none
  lines : List UInt32 := []
  acceptAfter : Option Nat := none
  handed : Array UInt32
  childArgs : List String := []
  input : Buf := Session.queue.empty
  chan : Option UInt32 := none
  worker : UInt32 := 0
  starting : Option UInt32 := none
  gone : List UInt32 := []
  out : Array ByteArray := #[]
  sent : Nat := 0
  part : ByteArray := .empty
  ptyOpen : Bool := true
  hung : Bool := false
  heldSince : Option Nat := none
  ending : Option Outcome := none
  killed : Bool := false
  reapWaitMs : Nat := 10
  due : Option (Option String × Nat) := none
  startedAt : Nat := 0
  napped : Option Nat := none
  told : Option Nat := none
  toldStart : Option Nat := none
  silence : Hold.Silence := {}
  buries : Bool := false
  over : Bool := false
  rounds : Rounds := {}
  rests : Option Nat := none
  rested : Bool := false

private def chunkCap : Nat := 65536

def linesCap : Nat := 2 * Linger.Session.maxClients

private def Holding.owe (h : Holding) (bytes : ByteArray) : Holding :=
  if h.out.back?.any fun last => last.size + bytes.size ≤ chunkCap then
    { h with out := h.out.modify (h.out.size - 1) (· ++ bytes) }
  else { h with out := h.out.push bytes }

private def Holding.hush (h : Holding) : IO Holding := do
  if let some fd := h.notifyFd then
    close fd
  return { h with notifyFd := none }

private def Holding.askProgram (h : Holding) (ask : Linger.Session.Stop.Ask) : IO Unit := do
  try
    discard <| signalGroup h.program ask.signal
    if ask == .hangUp then
      discard <| signalGroup h.program sigcont
  catch err =>
    report s!"linger: signalling the program's process group failed: {err}"

private def Holding.perform (h : Holding) : Hold.Effect → IO Holding
  | .tell word => do
    if h.chan.isNone then
      return h
    return (Session.talk.tell word).foldl Holding.owe h
  | .give bytes => do
    let (input, dropped) :=
      Session.queue.offer (Session.queue.owed h.input + bytes.size) h.input bytes
    if dropped then
      report s!"linger: {bytes.size} bytes of input could not be queued"
    return { h with input }
  | .ask .stop => do
    if h.ending.isNone then
      h.askProgram (Linger.Session.process.stop h.killed)
    return { h with killed := true }
  | .ask .hangUp => do
    if h.ending.isNone then
      h.askProgram .hangUp
    h.hush
  | .run exe failed => do
    let napped :=
      if failed < 2 then none
      else some (Linger.Session.Failures.nap Linger.Session.process h.napped)
    return { h with
        napped, due := some (exe, (← monotonicMs) + napped.getD 0) }
  | .over => do
    return { h with over := true }
  | .answer line typed => do
    let fd := UInt32.ofNat line
    discard <| (write fd (Session.talk.answer typed) 0).toBaseIO
    close fd
    return { h with lines := h.lines.erase fd }
  | .bury => do
    return { h with buries := true }

private def Holding.hear (h : Holding) (e : Hold.Event) : IO Holding := do
  let kept := h.kept
  let h := { h with kept := Session.holder.begin "" false .empty }
  let (kept, effects) := Session.holder.step kept e
  effects.foldlM Holding.perform { h with kept }

private def Holding.died (h : Holding) : IO Holding := do
  h.hear (.died (Linger.Session.Failures.soon h.startedAt (← monotonicMs)))

private def Holding.tellUnstarted (h : Holding) (why : String) : IO Holding := do
  let now ← monotonicMs
  unless Linger.Session.Failures.tells Linger.Session.process h.toldStart now do
    return h
  reportNamed h.id "linger: session '" s!"': its worker could not start: {why}"
  return { h with toldStart := some now }

private def Holding.launch (h : Holding) (exe : Option String) : IO Holding := do
  let h := { h with startedAt := ← monotonicMs }
  let started ←
    (do
          let (ours, theirs) ← socketPair
          try
            setNonblock ours
            let words := h.childArgs ++ Session.talk.begins h.id theirs.toNat false
            let (pid, starting) ←
              spawnKeeping (exe.getD h.own) words.toArray (h.handed ++ #[theirs])
            return (ours, pid, starting)
          catch err =>
            close ours
            throw err
          finally
            close theirs).toBaseIO
  match started with
  | .ok (ours, pid, starting) =>
    return { h with
        chan := some ours, worker := pid, starting := some starting, due := none, out := #[],
        sent := 0, part := .empty }
  | .error err =>
    let h ← h.tellUnstarted (toString err)
    { h with due := none }.died

private def Holding.unstarted (h : Holding) : IO (Holding × Option String) := do
  let some starting := h.starting | return (h, none)
  let why ← (spawnReport starting).toBaseIO
  close starting
  return ({ h with starting := none }, why.toOption.join)

private def Holding.bury (h : Holding) (why : String) : IO Holding := do
  let some chan := h.chan | return h
  close chan
  discard <| (signalChild h.worker 9).toBaseIO
  let now ← monotonicMs
  let (h, unstarted) ← h.unstarted
  let mut h :=
    { h with
      chan := none, gone := h.gone ++ [h.worker], out := #[] }
  if let some why := unstarted then
    h ← h.tellUnstarted why
  else if !h.over && Linger.Session.Failures.tells Linger.Session.process h.told now then
    reportNamed h.id "linger: session '" s!"': its worker {why}; another goes on from there"
    h := { h with told := some now }
  h.died

def silentLine (ms : Nat) : String := s!"got nowhere for {ms} ms"

private def Holding.count (h : Holding) (now : Nat) : Holding × Bool :=
  let (silence, silent) :=
    Session.holder.counts h.silence now h.chan.isSome (Session.holder.awaits h.kept)
  ({ h with silence }, silent)

private def Holding.silentAt (h : Holding) (now : Nat) : Option Nat :=
  if h.chan.isNone then none
  else h.silence.wait.map fun wait => now + min (wait.ms - h.silence.ms) Linger.Session.Hold.heldMs

private def Holding.silenced (h : Holding) (now : Nat) : IO Holding := do
  let (h, silent) := h.count now
  let some wait := h.silence.wait | return h
  unless silent do
    return h
  let mut h ← h.hear .silent
  if h.buries then
    h ← { h with buries := false }.bury (silentLine wait.ms)
  return h

private def Holding.flush (h : Holding) : IO Holding := do
  let some chan := h.chan | return h
  let mut next := 0
  let mut sent := h.sent
  while next < h.out.size do
    let chunk := h.out[next]!
    let written ←
      try
        write chan chunk (USize.ofNat sent)
      catch _ =>
        pure .full
    match Os.Write.next chunk.size sent written with
    | .write to =>
      sent := to
    | .done =>
      next := next + 1
      sent := 0
    | .await | .gone =>
      break
  if next == 0 then
    return { h with sent }
  return { h with
      out := h.out.drop next, sent }

private def Holding.feed (h : Holding) : IO Holding := do
  if h.hung then
    return h
  let mut h := h
  let mut wrote := 0
  let owed := Session.queue.owed h.input
  while wrote < owed do
    let written ←
      try
        write h.ptyFd (Session.queue.pending h.input) (USize.ofNat wrote)
      catch err =>
        h := { h with rounds := h.rounds.fails s!"writing to the program's terminal failed: {err}" }
        pure .full
    match Os.Write.next owed wrote written with
    | .write to =>
      wrote := to
    | .done =>
      wrote := owed
    | .await | .gone =>
      break
  if wrote == 0 then
    return h
  { h with input := Session.queue.advance h.input wrote }.hear (.took wrote)

private def readsPerRound : Nat := 16

private def Holding.listen (h : Holding) : IO Holding := do
  let mut h := h
  for _ in [0:readsPerRound] do
    let some chan := h.chan | break
    match ← (read chan (USize.ofNat chunkCap)).toBaseIO with
    | .ok (some bytes) =>
      let part := h.part
      h := { h with part := .empty }
      match Session.talk.said (part ++ bytes) with
      | some (words, part) =>
        h := { h with part }
        for word in words do
          if let .here _ := word then
            h := { (← h.unstarted).1 with startedAt := ← monotonicMs }
          h ← h.hear (.said word)
      | none =>
        h ← h.bury "said what is no word"
      if bytes.size < chunkCap then
        break
    | _ =>
      h ← h.bury "ended"
  return h

private def Holding.admit (h : Holding) : IO Holding := do
  let some keysFd := h.keysFd | return h
  let mut h := h
  for _ in [h.lines.length:linesCap] do
    match ← (takeConn keysFd).toBaseIO with
    | .ok (some fd) =>
      h ←
        { h with
                lines := h.lines ++ [fd], acceptAfter := none }.hear
            (.opened fd.toNat)
    | .ok none =>
      break
    | .error err =>
      if h.acceptAfter.isNone then
        report s!"linger: what is typed on a new line waits; retrying: {err}"
      h := { h with acceptAfter := some ((← monotonicMs) + acceptRetryMs) }
      break
  return h

private def Holding.hearTyping (h : Holding) (lines : List UInt32) : IO Holding := do
  let mut h := h
  for fd in lines do
    if (Session.holder.hears h.kept).contains fd.toNat then
      match ← (read fd (USize.ofNat chunkCap)).toBaseIO with
      | .ok (some bytes) =>
        unless bytes.isEmpty do
          h ← h.hear (.typed fd.toNat bytes)
      | _ =>
        h ← h.hear (.left fd.toNat)
  return h

private def Holding.drain (h : Holding) (last : Bool := false) : IO Holding := do
  let mut h := h
  for _ in [0:readsPerRound] do
    unless h.ptyOpen && (last || Session.holder.reads h.kept) do
      break
    match ← (read h.ptyFd (USize.ofNat chunkCap)).toBaseIO with
    | .ok (some bytes) =>
      if bytes.isEmpty then
        break
      h ← h.hear (.read (.ptyOut bytes.data.toList))
    | .ok none =>
      h := { h with ptyOpen := false }
    | .error err =>
      h := { h with rounds := h.rounds.fails s!"reading the program's terminal failed: {err}" }
      break
  return h

def Holding.round (h : Holding) : IO Holding := do
  let P := Linger.Session.process
  let now ← monotonicMs
  let restartAt ← Writers.restart now
  let rests := h.rests.filter (now < ·)
  let h :=
    { h with
      rests := none, rested := rests.isSome }
  let mut h := (h.count now).1
  if let some (exe, at?) := h.due then
    if at? ≤ now then
      h ← h.launch exe
  let mut deadlines : List Nat := (h.due.map (·.2)).toList ++ (h.silentAt now).toList
  if let some due := restartAt then
    deadlines := due :: deadlines
  if h.signals.isNone && (h.ending.isNone || !h.gone.isEmpty) then
    deadlines := (now + if h.ptyOpen then 1000 else h.reapWaitMs) :: deadlines
  let heldSince := if Session.holder.reads h.kept then none else h.heldSince <|> some now
  h := { h with heldSince }
  if let some since := heldSince then
    let lateAt := since + Session.holder.patience
    if lateAt ≤ now then
      h ← { h with heldSince := none }.hear .late
    else
      deadlines := lateAt :: deadlines
  let reads := Session.holder.reads h.kept
  let pty :=
    (if reads then POLLIN else 0) |||
      if Session.queue.owed h.input != 0 && !h.hung then POLLOUT else 0
  let watchSignals := h.signals.isSome && (h.ending.isNone || !h.gone.isEmpty)
  let owes := !h.out.isEmpty
  let admits := h.lines.length < linesCap && h.acceptAfter.all (now ≥ ·)
  if let some retryAt := h.acceptAfter then
    if now < retryAt then
      deadlines := retryAt :: deadlines
  let lines := (Session.holder.hears h.kept).map UInt32.ofNat
  let others : Array UInt32 :=
    #[h.chan.getD closedFd, if h.ptyOpen && pty != 0 then h.ptyFd else closedFd,
      if watchSignals then h.signals.getD closedFd else closedFd,
      if reads then h.notifyFd.getD closedFd else closedFd]
  let fds : Array UInt32 :=
    (if rests.isSome then others.map fun _ => closedFd else others) ++
      #[if admits then h.keysFd.getD closedFd else closedFd] ++
      lines.toArray
  if let some due := rests then
    deadlines := [due]
  let evts : Array UInt32 :=
    #[POLLIN ||| (if owes then POLLOUT else 0), pty, POLLIN, POLLIN, POLLIN] ++
      Array.replicate lines.length POLLIN
  let some' : UInt32 := POLLIN ||| POLLHUP ||| POLLERR
  let mut revs : Array UInt32 :=
    #[if h.chan.isSome then POLLIN else 0, 0, if watchSignals then POLLIN else 0, 0,
        if admits then POLLIN else 0] ++
      Array.replicate lines.length POLLIN
  try
    revs ← poll fds evts (P.pollTimeout now deadlines)
  catch err =>
    if let some due := rests then
      discard <| nap due (due - now)
    else
      h := { h with rounds := h.rounds.fails s!"its poll failed: {err}" }
  if rests.isSome then
    return h
  if revs[0]! &&& some' != 0 then
    h ← h.listen
  h ← h.silenced now
  if fds[1]! != closedFd then
    h := { h with hung := revs[1]! &&& POLLHUP != 0 }
  if revs[4]! &&& some' != 0 then
    h ← h.admit
  h ←
    h.hearTyping
        ((lines.zip (revs.toList.drop 5)).filterMap fun (fd, r) =>
          if r &&& some' != 0 then some fd else none)
  h ← h.feed
  let mut closed := false
  if reads && revs[1]! &&& some' != 0 then
    h ← h.drain
    closed := !h.ptyOpen
  if revs[3]! &&& POLLIN != 0 then
    if let some fd := h.notifyFd then
      try
        for _ in [0:Linger.Session.Notify.perRound] do
          let some bytes ← read fd (USize.ofNat Linger.Session.Notify.cap) | continue
          if bytes.isEmpty then
            break
          h ← h.hear (.read (.notified bytes.data.toList))
      catch err =>
        report s!"linger: reading the program's notifications failed: {err}"
  let mut heard : List UInt8 := []
  let carried := watchSignals && revs[2]! &&& some' != 0
  if carried then
    if let .ok bytes← (signalRead (h.signals.getD closedFd)).toBaseIO then
      heard := bytes.toList
  let mut ended : List Event := []
  if h.ending.isNone && P.asks { piped := h.signals.isSome, carried, closed } then
    match ← (programEnd h.program).toBaseIO with
    | .error err =>
      h := { h with rounds := h.rounds.fails s!"asking whether the program ended failed: {err}" }
    | .ok none =>
      if !h.ptyOpen then
        h := { h with reapWaitMs := min 1000 (2 * h.reapWaitMs) }
    | .ok (some outcome) =>
      h ← { h with ending := some outcome }.drain (last := true)
      ended := [P.programEnd h.killed outcome]
  let told := (P.endOfRound (P.stopOf heard) ended).2
  unless told.isEmpty do
    h ← h.hush
  for e in told do
    h ← h.hear (.read e)
  let gone ← h.gone.filterM fun pid => return (← reapNohang pid) == .running
  h := { h with gone }
  h.flush

def Holding.after (h : Holding) : IO Holding := do
  if h.rested then
    return h
  let (rounds, rests) ← h.rounds.ends
  return { h with
      rounds, rests }

private def Holding.keepOpen (h : Holding) : IO (Option UInt32) := do
  if h.signals.isNone then
    return none
  match ← (ptyPeer h.ptyFd).toBaseIO with
  | .ok peer =>
    return some peer
  | .error err =>
    report s!"linger: a program that closes its terminal and opens it again is not heard: {err}"
    return none

def hold (h : Holding) (exe : String) : IO Unit := do
  let peer ← h.keepOpen
  try
    Writers.beginLoop
    if let .error err← noCore.toBaseIO then
      report s!"linger: a worker of the session that crashes may dump a core: {err}"
    setNonblock h.ptyFd
    let mut h ← h.launch exe
    while !h.over do
      h ← (← h.round).after
    for fd in h.lines do
      close fd
    discard <| h.hush
  finally
    close h.ptyFd
    if let some fd := peer then
      close fd
    discard <| reapNohang h.program

end Linger.Session.Shell.Daemon
